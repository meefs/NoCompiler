import NoCompiler.Typed.Point.Bindings
import NoCompiler.Typed.Point.Access
import NoCompiler.Typed.Point.Memory
import NoCompiler.Typed.Point.Basic
import NoCompiler.ISA.Armv7EM.Typed.Sem
import NoCompiler.ISA.Armv7EM.Lowering.BranchTransfer
import NoCompiler.Typed.Point.Affine
import NoCompiler.Typed.Checker.State
import NoCompiler.Core.Rank

/-
The Lean kernel-checkable typed assembly checker for ARMv7E-M / Thumb-2.

Reuses `NoCompiler.Typed` (`IExpr`, `Constr`, `Sig`, `Loop`, `Query.decide`) and
`NoCompiler.Core.Rank` (`Span`, `rank`, `RankLt`) while handling:
* Mixed-width 16-bit / 32-bit Thumb-2 instruction offsets (`NoCompiler.ISA.Armv7EM.Typed.Fn.offsets`)
* 32-bit modular arithmetic (`HasInt32`, `mod 2^32`) and 32-bit memory regions
* Explicit `Profile` gating (`.base` vs `.dsp`; `.fp` and `.system` rejected)
* Static `IT` block tracking (`NoCompiler.ISA.Armv7EM.Typed.Ty.it`) with flag-suppression and taken/skipped path checking
* AAPCS32 (`r4..r11, sp`, 8-byte SP alignment at calls, Thumb bit 0 in `lr` and `blx` targets)
* Stack frames (`push`, `pop`, `pop {..., pc}`, `str`/`ldr` pre/post/offset, `ldrd`/`strd`)
* Loop invariants and termination measures (`Core.Rank`)

Not trusted: `Sound.lean` proves `Fn.check_sound` and `Prog.check_sound`.
-/
namespace NoCompiler.ISA.Armv7EM.Typed
open NoCompiler.Typed NoCompiler.Logic

/-- NZCV for subtraction, or Z for the 32-bit sum `a + b`. Logical results use `b = 0`. -/
structure Flags32 where
  sub : Bool
  a : IExpr
  b : IExpr
  deriving DecidableEq, Repr

/-- A known field of the signature's borrow number `cap`: the aligned word (`byte = false`) or the
    byte at `base + off` is `int32(val)` (resp. exactly `val`). -/
structure FieldFact where
  cap : Nat
  off : Int
  val : IExpr
  byte : Bool := false
  deriving DecidableEq, Repr

/-- The bytes a field fact covers. -/
def FieldFact.width (g : FieldFact) : Nat := if g.byte then 1 else 4

/-- Abstract state at a program point. -/
structure Ty extends NoCompiler.Typed.Ty Reg4 where
  facts := []
  flags : Option Flags32 := none
  it : BitVec 8 := 0#8
  /-- 4-byte aligned stack slots at `sp₀ + c` (`-stack ≤ c < 0`, `4 ∣ c`) holding `int32(e)`. -/
  slots4 : NoCompiler.Typed.Slots Int := []
  /-- Known fields of borrowed capabilities (`FieldFact`). -/
  fld : List FieldFact := []
  deriving DecidableEq, Repr

namespace Ty
def reg (S : Ty) (r : Reg4) : Option IExpr := S.regs.lookup r

def setReg (S : Ty) (r : Reg4) (e : IExpr) : Ty :=
  { S with regs := NoCompiler.Typed.setBinding S.regs r e }

def dropReg (S : Ty) (r : Reg4) : Ty :=
  { S with regs := NoCompiler.Typed.dropBinding S.regs r }

def addFacts (S : Ty) (ps : List Constr) : Ty :=
  { S with facts := ps ++ S.facts }

def setSlot4 (S : Ty) (off : Int) (e : IExpr) : Ty :=
  -- Drop any slot overlapping [off, off + 4)
  { S with slots4 := NoCompiler.Typed.Slots.after S.slots4 4 (some off) 4 (some e) }

def killSlots (S : Ty) (lo hi : Int) : Ty :=
  { S with slots4 := NoCompiler.Typed.Slots.keep S.slots4 4 lo hi }

def clearSlots (S : Ty) : Ty := { S with slots4 := [] }

def getSlot4 (S : Ty) (off : Int) : Option IExpr := S.slots4.lookup off

def flagsMaxVar : Option Flags32 → Nat
  | none => 0
  | some fl => max fl.a.maxVar fl.b.maxVar

def maxVar (S : Ty) : Nat :=
  max (S.regs.foldr (fun p m => max p.2.maxVar m) 0)
    (max (S.facts.foldr (fun p m => max p.maxVar m) 0)
      (max (flagsMaxVar S.flags)
        (max (S.slots4.foldr (fun p m => max p.2.maxVar m) 0)
          (S.fld.foldr (fun g m => max g.val.maxVar m) 0))))
end Ty

end NoCompiler.ISA.Armv7EM.Typed

namespace NoCompiler.ISA.Armv7EM.Lowering
open NoCompiler.Typed NoCompiler.Logic NoCompiler.ISA.Armv7EM.Typed

/-- Physical registers with a symbolic type. The pipeline PC is supplied separately. -/
def typedReg (S : Typed.Ty) : Reg → Option IExpr
  | some r => if r = NoCompiler.ISA.Armv7EM.Reg4.pc then none else S.reg r
  | none => none

def typedOperand (S : Typed.Ty) (scratch : Option IExpr) : Reg → Option IExpr
  | none => scratch
  | some r => typedReg S (some r)

def constantWord : IExpr → Option Word32
  | ⟨c, []⟩ => some (BitVec.ofInt 32 c)
  | _ => none

def knownTypedReg (S : Typed.Ty) (scratch : Option IExpr) (r : Reg) : Option Word32 :=
  (typedOperand S scratch r).bind constantWord

def foldKnown (reg : Reg → Option Word32) (pc : Addr32) (e : Machine.VExp 32 Reg) :
    Machine.VExp 32 Reg :=
  match NoCompiler.Machine.Known.eval reg pc (fun _ => none) e with
  | some w => .lit w
  | none => e

/-- Fold known operands before the second affine attempt. This includes a constant shifted
    operand of an otherwise symbolic binary expression. -/
def foldOperands (reg : Reg → Option Word32) (pc : Addr32) :
    Machine.VExp 32 Reg → Machine.VExp 32 Reg
  | .bin op a b => .bin op (foldKnown reg pc (foldOperands reg pc a))
      (foldKnown reg pc (foldOperands reg pc b))
  | e => e

def affine (S : Typed.Ty) (pc : Addr32) (e : Machine.VExp 32 Reg) (scratch : Option IExpr := none) : Option IExpr :=
  let reg := knownTypedReg S scratch
  let affineEval := NoCompiler.Typed.Affine.eval (fun x : Word32 => .lit x.toInt)
    (typedOperand S scratch) (.lit (Int.ofNat pc.toNat))
  match NoCompiler.Machine.Known.eval reg pc (fun _ => none) e with
  | some x => some (.lit (Int.ofNat x.toNat))
  | none => (affineEval e).orElse fun _ => affineEval (foldOperands reg pc e)

end NoCompiler.ISA.Armv7EM.Lowering

namespace NoCompiler.ISA.Armv7EM.Typed
open NoCompiler.Typed NoCompiler.Logic

/-- Check `a ≡ b (mod 2^32)`. -/
def eqMod32 (a b : IExpr) : Constr := .dvd (2 ^ 32) (a.sub b)

/-- A 32-bit unsigned range constraint `0 ≤ e < 2^32`. -/
def inU32 (e : IExpr) : List Constr := [.le (.lit 0) e, .lt e (.lit (2 ^ 32))]

/-- Entailment `hyps ⊢ goal` via `Logic.Query.decide` with a fast syntactic equality shortcut. -/
def entD (hyps : List Constr) (goal : Constr) : Bool :=
  match goal with
  | .tt => true
  | .eq a b => if IExpr.same a b then true else ({ hyps, goal } : Query).decide
  | .dvd _ e => if IExpr.same e (.lit 0) then true else ({ hyps, goal } : Query).decide
  | _ =>
    if hyps.any (· == goal) then true
    else ({ hyps, goal } : Query).decide

/-- The variables reached from `vs` through the hypotheses that are not disjunctions, `n` rounds. -/
def reachVars (hyps : List Constr) : Nat → List Var → List Var
  | 0, vs => vs
  | n + 1, vs => reachVars hyps n (hyps.foldl (fun acc p => match p with
      | .or .. => acc
      | _ => if p.vars.any (acc.contains ·) then acc ++ p.vars else acc) vs)

/-- The hypotheses for the goal, as conjuncts: every one that is not a disjunction, and the disjunctions over a
    variable the goal reaches (`reachVars`). Many disjunctions (apart conditions of parameters and
    statics) multiply the cases of each query; the search gives up past 256 of them. -/
def relevantHyps (hyps : List Constr) (goal : Constr) : List Constr :=
  let cs := hyps.flatMap Constr.conjuncts
  let vs := reachVars cs 3 goal.vars
  cs.filter fun p => match p with
    | .or .. => p.vars.any (vs.contains ·)
    | _ => true

/-- A disjunctive goal from one disjunction among the hypotheses: each of its sides, with the
    hypotheses that are not disjunctions, gives the goal (an apart condition the caller states,
    when it is not written as the goal is). -/
def splitOne (hyps : List Constr) (goal : Constr) : Bool :=
  let cs := hyps.flatMap Constr.conjuncts
  let base := cs.filter fun p => match p with | .or .. => false | _ => true
  cs.any fun d => match d with
    | .or a b => entD (a :: base) goal && entD (b :: base) goal
    | _ => false

/-- `hyps ⊢ goal` from fewer hypotheses, as conjuncts: without the disjunctions, with only those
    the goal reaches (`relevantHyps`), or, for a disjunctive goal, by cases on one of them
    (`splitOne`). Each only drops hypotheses. -/
def entFew (hyps : List Constr) (goal : Constr) : Bool :=
  entD ((hyps.flatMap Constr.conjuncts).filter fun p => match p with
      | .or .. => false | _ => true) goal ||
    entD (relevantHyps hyps goal) goal ||
    (match goal with | .or .. => true | _ => false) && splitOne hyps goal

/-- Entailment `hyps ⊢ goal`: `entD`, or by a lemma among the hypotheses (`byImp`: the
    function's residual obligations, `Fn.lemmas`, are hypotheses of every point, `NoCompiler.ISA.Armv7EM.Typed.Fn.baseFacts`),
    or, when some hypotheses are disjunctions (apart conditions of parameters and statics, whose
    cases multiply), each conjunct of the goal from fewer of them (`entFew`). -/
def ent (hyps : List Constr) (goal : Constr) : Bool :=
  entD hyps goal || byImp hyps goal ||
    ((hyps.flatMap Constr.conjuncts).any (fun p => match p with | .or .. => true | _ => false) &&
      goal.conjuncts.all (entFew hyps))

/-- The variables mentioned by a capability. -/
def capVars (c : Cap) : List Var :=
  c.guard.vars ++ match c.kind with
    | .bytes b => b.base.vars ++ b.len.vars ++ b.fields.flatMap (·.ty.vars)
    | .token _ => []

/-- A verified ARMv7E-M function record (not trusted: checked against decoded ELF `Code`). -/
structure Fn where
  sig : NoCompiler.Typed.Sig
  entry : Addr32
  /-- Cumulative byte offsets `[0, off_1, ..., byteSize]` of each instruction (length = size + 1). -/
  offsets : List Nat
  /-- Entry variables for `preservedRegs` (`r4..r11, sp`) and `lr`. -/
  regVar : List (Reg4 × Var)
  loops : List NoCompiler.Typed.Loop := []
  /-- Known callees in the image: `(evenEntry, sig)`. -/
  callees : List (Addr32 × NoCompiler.Typed.Sig) := []
  fresh : Var
  types : List (Nat × Ty)
  /-- Entailments proved outside the checker (residual obligations; `Fn.assuming`): facts of
      every point (`Lemma.fact`, in `baseFacts`), used by `byImp`. -/
  lemmas : List Lemma := []
  deriving DecidableEq, Repr

namespace Fn

def size (f : Fn) : Nat := f.offsets.length - 1

def offOf (f : Fn) (k : Nat) : Nat := f.offsets.getD k 0

def byteSize (f : Fn) : Nat := f.offOf f.size

def pcOf (f : Fn) (k : Nat) : Addr32 := f.entry + BitVec.ofNat 32 (f.offOf k)

def indexOfPc (f : Fn) (tgt : Addr32) : Option Nat :=
  (List.range f.size).find? fun k => f.pcOf k == tgt

def tyAt (f : Fn) (k : Nat) : Option Ty := f.types.lookup k

def spVar (f : Fn) : Option Var := f.regVar.lookup NoCompiler.ISA.Armv7EM.Reg4.sp
def lrVar (f : Fn) : Option Var := f.regVar.lookup NoCompiler.ISA.Armv7EM.Reg4.lr

def spExpr (f : Fn) : Option IExpr := f.spVar.map IExpr.var
def lrExpr (f : Fn) : Option IExpr := f.lrVar.map IExpr.var

def protectedVars (f : Fn) : List Var :=
  f.sig.params ++ f.regVar.map (·.2)

/-- Capability validity facts that hold throughout the function (for unconditional borrowed byte
    capabilities). -/
def capFacts (f : Fn) : List Constr :=
  f.sig.borrow.flatMap fun b =>
    match b.cap.kind with
    | .bytes bc =>
      if b.cap.guard == .tt then
        [.le (.lit 0) bc.base, .le (.lit 0) bc.len, .le (bc.base.add bc.len) (.lit (2 ^ 32))]
      else []
    | .token _ => []

/-- For each `in` binding `(r, e)` of a register with an entry variable `x` (`regVar`), the fact
    `x ≡ e (mod 2^32)`: `in sp: int(e)` names the caller's stacked arguments. -/
def inKept (f : Fn) : List Constr :=
  f.sig.inRegs.filterMap fun p => (f.regVar.lookup (regOfTyped p.1)).map fun x => eqMod32 (.var x) p.2

/-- The entry `sp` variable and its `in sp` value, if the signature binds one. -/
def spAlias (f : Fn) : Option (Var × IExpr) :=
  f.sig.inRegs.findSome? fun p =>
    if regOfTyped p.1 = NoCompiler.ISA.Armv7EM.Reg4.sp then
      (f.regVar.lookup NoCompiler.ISA.Armv7EM.Reg4.sp).map fun x => (x, p.2)
    else none

/-- Base facts that always hold from `Entry` and `NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre`:
    `stack ≤ sp₀ < 2^32`, `8 ∣ sp₀`, `0 ≤ lr₀ < 2^32`, unconditional borrow bounds, and the
    lemmas (valid under every valuation). -/
def baseFacts (f : Fn) : List Constr :=
  let spF := match f.spExpr with
    | some sp => [.le (.lit (Int.ofNat f.sig.stack)) sp, .lt sp (.lit (2 ^ 32)), .dvd 8 sp]
    | none => []
  let lrF := match f.lrExpr with
    | some lr => [.le (.lit 0) lr, .lt lr (.lit (2 ^ 32))]
    | none => []
  spF ++ lrF ++ f.capFacts ++ f.lemmas.map Lemma.fact ++ f.inKept

def hypsOf (f : Fn) (S : Ty) : List Constr := S.facts ++ f.baseFacts

/-- Signature restrictions: `borrow` of unguarded `.bytes` capabilities, no `take`/`give`/tokens/
    heap (all checked explicitly, fail-closed). With `fields` (the checked function's own
    signature), borrows may carry `fields` and `outFields` (docs/implementation/isa.md, M1);
    a callee's may carry only `i32` fields (`w4`), which each call discharges from the caller's
    field facts (`calleeFieldOk`). -/
def sigOkWith (fields : Bool) (σ : NoCompiler.Typed.Sig) : Bool :=
  σ.take.isEmpty && σ.give.isEmpty &&
  σ.borrow.all (fun b =>
    (fields || b.outFields.isEmpty) &&
    match b.cap.kind with
    | .bytes bc =>
      (fields || bc.fields.all (fun g => g.w4 && !g.byte)) && !bc.heap &&
        (fields || b.cap.guard == .tt)
    | .token _ => false) &&
  σ.inRegs.all (fun p => p.1.val < 14) &&
  σ.outRegs.all (fun p => p.1.val < 15) &&
  σ.outRegs.all (fun p => p.2.vars.all (fun v => v ∈ σ.params || v ∈ σ.outVars)) &&
  σ.post.vars.all (fun v => v ∈ σ.params || v ∈ σ.outVars) &&
  σ.inRegs.all (fun p => p.2.vars.all (fun v => v ∈ σ.params)) &&
  σ.pre.vars.all (fun v => v ∈ σ.params) &&
  σ.borrow.all (fun b => (capVars b.cap).all (fun v => v ∈ σ.params)) &&
  σ.borrow.all (fun b => b.outFields.all fun g => g.ty.vars.all fun v => v ∈ σ.params || v ∈ σ.outVars)

/-- A callee's signature: only `i32` fields. -/
def sigOk (σ : NoCompiler.Typed.Sig) : Bool := sigOkWith false σ

/-- Check that `offsets` starts at 0 and advances by 2 or 4 at each step. -/
def offsetsOk : List Nat → Bool
  | [] => false
  | [_] => true
  | a :: b :: rest => (b == a + 2 || b == a + 4) && offsetsOk (b :: rest)

def loopsOrdered : List NoCompiler.Typed.Loop → Bool
  | [] => true
  | L :: rest =>
    rest.all (fun L' => decide (L.head < L'.head ∧ (L.last < L'.head ∨ L'.last ≤ L.last))) &&
      loopsOrdered rest

/-- Every annotated state outside an IT block has `it = 0#8`
    (`!inITBlock → S.it = 0#8`). Part of `structOk`, so `Fn.check` acceptance implies it. -/
def itTypesWf (f : Fn) : Bool :=
  f.types.all fun p => (p.2.it.toNat &&& 0xF) != 0 || p.2.it == 0#8

/-- Check all structural invariants of `Fn`. -/
def structOk (f : Fn) : Bool :=
  let needRegs := NoCompiler.ISA.Armv7EM.Reg4.lr :: preservedRegs
  let rvars := f.regVar.map (·.2)
  sigOkWith true f.sig &&
  !f.entry.getLsbD 0 &&
  f.offsets.length ≥ 2 &&
  f.offsets.head? == some 0 &&
  offsetsOk f.offsets &&
  decide (f.entry.toNat + f.byteSize < 0xF0000000) &&
  needRegs.all (fun r => (f.regVar.lookup r).isSome) &&
  f.regVar.all (fun p => p.1 != NoCompiler.ISA.Armv7EM.Reg4.pc) &&
  f.types.all (fun p => p.2.regs.all (fun q => q.1 != NoCompiler.ISA.Armv7EM.Reg4.pc)) &&
  rvars.Nodup &&
  f.sig.params.Nodup &&
  rvars.all (fun v => v ∉ f.sig.params && v < f.fresh) &&
  f.sig.params.all (fun v => v < f.fresh) &&
  f.sig.outVars.all (fun v => v ∉ f.protectedVars && v < f.fresh) &&
  f.loops.all (fun L =>
    decide (L.head ≤ L.last ∧ L.last < f.size) &&
    L.vars.all (fun v => v < f.fresh) &&
    L.meas.vars.all (fun v => v < f.fresh)) &&
  loopsOrdered f.loops &&
  f.callees.all (fun p => !p.1.getLsbD 0 && decide (p.1.toNat < 0xF0000000) &&
    sigOk p.2 && (!p.2.isPartial || f.sig.isPartial) && p.2.params.Nodup && p.2.outVars.Nodup &&
    p.2.outVars.all (fun v => v ∉ p.2.params)) &&
  f.itTypesWf

/-- Loops as `Core.Span`s. -/
def spans (f : Fn) : List (Core.Span Val) :=
  f.loops.map fun L => { head := L.head, last := L.last, meas := fun ι => L.meas.eval ι }

/-- The fields of the signature's borrows, as field facts: an `i32` field (`w4`) is a word field,
    its value modulo `2^32`. -/
def entryFields (f : Fn) : List FieldFact :=
  f.sig.borrow.zipIdx.flatMap fun (b, i) =>
    match b.cap.kind with
    | .bytes bc =>
      if b.cap.guard == .tt then
        bc.fields.map fun g => ⟨i, Int.ofNat g.off, g.ty, g.byte⟩
      else []
    | .token _ => []

/-- Entry abstract state built directly from `f.sig`. -/
def entryTy (f : Fn) : Ty :=
  let keptRegs : List (Reg4 × IExpr) := f.regVar.map fun (r, v) => (r, .var v)
  let inRegs : List (Reg4 × IExpr) := f.sig.inRegs.map fun (r, e) => (regOfTyped r, e)
  -- `inRegs` come before `keptRegs` only if they don't overwrite sp/lr; keptRegs have entry vars
  -- Wait: if an `in` clause types a preserved reg, both facts hold via `facts`!
  let extraFacts : List Constr :=
    f.sig.inRegs.filterMap fun (r, e) =>
      let r4 := regOfTyped r
      match f.regVar.lookup r4 with
      | some v => some (eqMod32 (.var v) e)
      | none => none
  let baseRegs := keptRegs ++ inRegs.filter (fun p => (f.regVar.lookup p.1).isNone)
  { regs := baseRegs, facts := f.sig.pre :: extraFacts, flags := none, it := 0#8, slots4 := [],
    fld := f.entryFields }

/-! ## Subtyping and edges -/

/-- Infer substitution `θ` for target variables from matching registers and stack slots. -/
def inferSubst (f : Fn) (S S' : Ty) : Subst :=
  let prot := f.protectedVars
  let fromRegs := S'.regs.filterMap fun (r, e') =>
    match e'.asVar, S.reg r with
    | some x, some e => if x ∉ prot then some (x, e) else none
    | _, _ => none
  let fromSlots := S'.slots4.filterMap fun (c, e') =>
    match e'.asVar, S.getSlot4 c with
    | some x, some e => if x ∉ prot then some (x, e) else none
    | _, _ => none
  let fromFlags :=
    match S'.flags, S.flags with
    | some fl', some fl =>
      if fl'.sub == fl.sub then
        (match fl'.a.asVar with | some x => if x ∉ prot then [(x, fl.a)] else [] | none => []) ++
        (match fl'.b.asVar with | some x => if x ∉ prot then [(x, fl.b)] else [] | none => [])
      else []
    | _, _ => []
  -- Deduplicate by variable (first binding wins)
  (fromRegs ++ fromSlots ++ fromFlags).foldl
    (fun acc p => if acc.any (fun q => q.1 == p.1) then acc else acc ++ [p]) []

/-- Check that `S` entails `θ(S')` (subtyping `S ≤_θ S'`). -/
def sub (f : Fn) (S S' : Ty) (θ : Subst) : Bool :=
  let H := f.hypsOf S
  let prot := f.protectedVars
  θ.all (fun p => p.1 ∉ prot) &&
  S.it == S'.it &&
  S'.regs.all (fun (r, e') =>
    match S.reg r with
    | some e => ent H (eqMod32 e (e'.subst θ))
    | none => false) &&
  S'.slots4.all (fun (c, e') =>
    match S.getSlot4 c with
    | some e => ent H (eqMod32 e (e'.subst θ))
    | none => false) &&
  (match S'.flags with
   | none => true
   | some fl' =>
     match S.flags with
     | none => false
     | some fl =>
       fl.sub == fl'.sub &&
       ent H (eqMod32 fl.a (fl'.a.subst θ)) &&
       ent H (eqMod32 fl.b (fl'.b.subst θ))) &&
  S'.facts.all (fun p => ent H (p.subst θ)) &&
  S'.fld.all (fun g' => S.fld.any fun g =>
    g.cap == g'.cap && g.off == g'.off && g.byte == g'.byte &&
    ent H (if g.byte then .eq g.val (g'.val.subst θ) else eqMod32 g.val (g'.val.subst θ)))

/-- Check an edge from point `k` with state `S` to target point `k'`. -/
def edgeOk (f : Fn) (k k' : Nat) (S : Ty) : Bool :=
  if k' ≥ f.size then false
  else match f.tyAt k' with
  | none => false
  | some S' =>
    let θ := f.inferSubst S S'
    if !f.sub S S' θ then false
    -- `partial`: no measures, any checked edge (`MeetsFP` promises no termination)
    else if f.sig.isPartial then true
    else
      let H := f.hypsOf S
      if k < k' then
        -- Forward edge: must not change measure of any loop containing both `k` and `k'`
        f.loops.all fun L =>
          if L.head ≤ k && k ≤ L.last && L.head ≤ k' && k' ≤ L.last then
            ent H (.eq (L.meas.subst θ) L.meas)
          else true
      else
        -- Back edge: must target head of a loop containing `k`, measure ≥ 0 and strictly decreases,
        -- and preserves measures of strictly enclosing loops (`L'.head < L.head`)
        match f.loops.find? (fun L => L.head == k' && L.head ≤ k && k ≤ L.last) with
        | none => false
        | some L =>
          ent H (.le (.lit 0) L.meas) &&
          ent H (.lt (L.meas.subst θ) L.meas) &&
          f.loops.all fun L' =>
            if L'.head < L.head && L'.head ≤ k && k ≤ L'.last then
              ent H (.eq (L'.meas.subst θ) L'.meas)
            else true

/-! ## Memory access checking (stack slots and borrowed capabilities) -/

/-- Check if `ea` is a constant offset `c` from `sp₀` (`ea = sp₀ + c`) inside `[-stack, 0)` with
    `align ∣ c` and `c + width ≤ 0`. Returns `some c` if proved. -/
def stackOffset? (f : Fn) (S : Ty) (ea : IExpr) (width align : Nat) : Option Int :=
  match f.spExpr with
  | none => none
  | some sp =>
    let diff := (ea.sub sp).toLin
    if diff.t.isEmpty then
      let c := diff.c
      if -(Int.ofNat f.sig.stack) ≤ c && c + Int.ofNat width ≤ 0 && c % Int.ofNat align == 0 then
        some c
      else none
    else none

/-- A borrow is usable here: unguarded, or its guard is entailed. -/
def guardOk (H : List Constr) (b : NoCompiler.Typed.Borrow) : Bool :=
  b.cap.guard == .tt || ent H b.cap.guard

/-- Check if `[ea, ea + width)` is covered by some borrowed capability (writable if `needWrite`),
    and naturally aligned to `align`. -/
def capCovers (f : Fn) (S : Ty) (ea : IExpr) (width align : Nat) (needWrite : Bool) : Bool :=
  let H := f.hypsOf S
  if !NoCompiler.Typed.alignCheck (ent H) align ea then false
  else f.sig.borrow.any fun b =>
    match b.cap.kind with
    | .bytes bc =>
      guardOk H b && NoCompiler.Typed.byteAccessCheck (ent H) (!needWrite || bc.mode == .rw) bc ea (.lit (Int.ofNat width))
    | .token _ => false

/-- Check if `[ea, ea + width)` lies within the stack region `[sp₀ - stack, sp₀)` and is aligned. -/
def stackCovers (f : Fn) (S : Ty) (ea : IExpr) (width align : Nat) : Bool :=
  match f.spExpr with
  | none => false
  | some sp =>
    let H := f.hypsOf S
    NoCompiler.Typed.alignCheck (ent H) align ea &&
    ent H (.le (sp.sub (.lit (Int.ofNat f.sig.stack))) ea) &&
    ent H (.le (ea.add (.lit (Int.ofNat width))) sp)

/-- Check memory access permission + alignment for `[ea, ea + width)`. -/
def memAccessOk (f : Fn) (S : Ty) (ea : IExpr) (width align : Nat) (needWrite : Bool) : Bool :=
  f.stackCovers S ea width align || f.capCovers S ea width align needWrite

/-- `ea = base_i + c` for the borrow number `i` (an unguarded byte capability) and a constant `c`:
    syntactically, or under `H` after replacing the entry `sp` by its `in sp` value (`spAlias`). -/
def fieldAddr? (f : Fn) (H : List Constr) (ea : IExpr) : Option (Nat × Int) :=
  f.sig.borrow.zipIdx.findSome? fun (b, i) =>
    match b.cap.kind with
    | .bytes bc =>
      if b.cap.guard == .tt then
        let d := (ea.sub bc.base).toLin
        -- A constant offset names this borrow only if it lies inside it: fixed-address borrows
        -- all have constant bases, and an address in a later one must not resolve to an earlier.
        if d.t.isEmpty && decide (0 ≤ d.c) && ent H (.lt (.lit d.c) bc.len) then some (i, d.c)
        else
          (f.spAlias).bind fun (x, e) =>
            let d' := ((ea.sub bc.base).sub ((IExpr.var x).sub e)).toLin
            if d'.t.isEmpty && ent H (.eq (ea.sub bc.base) (.lit d'.c)) then some (i, d'.c) else none
      else none
    | .token _ => none

/-- The constant of an expression without variables. -/
def constOf (e : IExpr) : Option Int :=
  let d := e.toLin
  if d.t.isEmpty then some d.c else none

/-- Field facts after a store of `width` bytes at `base_i + c` into the writable borrow `i`:
    the facts it overlaps are dropped; a word store at a word-aligned offset sets that word
    field, and a store of a constant byte sets that byte field. -/
def fieldsAfter (S : Ty) (i : Nat) (c : Int) (width : Nat) (value : Option IExpr)
    (aligned4 : Bool) : List FieldFact :=
  let apart (g : FieldFact) : Bool :=
    g.cap != i || g.off + Int.ofNat g.width ≤ c || c + Int.ofNat width ≤ g.off
  let kept := S.fld.filter apart
  let new : List FieldFact :=
    match width, value with
    | 4, some e => if aligned4 then [⟨i, c, e, false⟩] else []
    | 1, some e =>
      match constOf e with
      | some b => [⟨i, c, .lit (b % 256), true⟩]
      | none => []
    | _, _ => []
  new ++ kept

/-- Field facts after a checked store into a capability. -/
def fieldsAfterStore (f : Fn) (S : Ty) (ea : IExpr) (width : Nat) (value : Option IExpr) :
    List FieldFact :=
  let H := f.hypsOf S
  match f.fieldAddr? H ea with
  | some (i, c) =>
    match f.sig.borrow[i]? with
    | some b =>
      match b.cap.kind with
      | .bytes bc =>
        if bc.mode == .rw &&
            NoCompiler.Typed.byteAccessCheck (ent H) true bc ea (.lit (Int.ofNat width)) then
          fieldsAfter S i c width value (ent H (.dvd 4 ea))
        else []
      | .token _ => []
    | none => []
  | none => []

/-- Update tracked stack slots and fields after a checked store. -/
def storeUpdate (f : Fn) (S : Ty) (ea : IExpr) (width align : Nat) (value : Option IExpr) : Ty :=
  if f.capCovers S ea width align true then { S with fld := f.fieldsAfterStore S ea width value }
  else
    let off := f.stackOffset? S ea width align
    let stored := off.bind fun c => if c % 4 == 0 then value else none
    -- a store outside every proved capability and outside the frame may hit a borrow
    { S with slots4 := NoCompiler.Typed.Slots.after S.slots4 4 off width stored,
             fld := if off.isSome then S.fld else [] }

/-- Check a symbolic store address and update the affected slot facts. -/
def storeAt (f : Fn) (S : Ty) (ea : IExpr) (width align : Nat) (value : Option IExpr) : Option Ty :=
  if !f.memAccessOk S ea width align true then none
  else some (f.storeUpdate S ea width align value)

/-- The typed store primitive consumes one access, then updates slot facts for that access. -/
def storeTransfer (f : Fn) (S : Ty) (pc : Addr32) (acc : Machine.Access)
    (addr value : Machine.VExp 32 Lowering.Reg) (scratch : Option IExpr := none) : Option Ty := do
  let ea ← NoCompiler.ISA.Armv7EM.Lowering.affine S pc addr scratch
  f.storeAt S ea acc.bytes acc.align (NoCompiler.ISA.Armv7EM.Lowering.affine S pc value scratch)

/-! ## Condition facts from `Flags32` -/

def isNonnegS32 (H : List Constr) (n : IExpr) : Bool :=
  ent H (.le (.lit 0) n) && ent H (.lt n (.lit (2 ^ 31)))

/-- Exact arithmetic fact implied when `cond` holds (or fails) on `Flags32`.
    Returns `some φ` only when `φ` is proved sound for 32-bit `AddWithCarry`. -/
def condFact (H : List Constr) (fl : Flags32) (cond : Cond) (taken : Bool) : Option Constr :=
  let c := if taken then cond else cond ^^^ 1#4
  if fl.sub then
    let u32a := ent H (.le (.lit 0) fl.a) && ent H (.lt fl.a (.lit (2 ^ 32)))
    let u32b := ent H (.le (.lit 0) fl.b) && ent H (.lt fl.b (.lit (2 ^ 32)))
    match c.toNat with
    | 0x0 => -- EQ: a ≡ b (mod 2^32)
      some (if u32a && u32b then .eq fl.a fl.b else eqMod32 fl.a fl.b)
    | 0x1 => -- NE: a ≠ b (mod 2^32)
      some (if u32a && u32b then .not (.eq fl.a fl.b) else .not (eqMod32 fl.a fl.b))
    | 0x2 => -- HS/CS: a ≥_u b
      if u32a && u32b then some (.le fl.b fl.a) else none
    | 0x3 => -- LO/CC: a <_u b
      if u32a && u32b then some (.lt fl.a fl.b) else none
    | 0x8 => -- HI: a >_u b
      if u32a && u32b then some (.lt fl.b fl.a) else none
    | 0x9 => -- LS: a ≤_u b
      if u32a && u32b then some (.le fl.a fl.b) else none
    | 0xa => -- GE: a ≥_s b
      if isNonnegS32 H fl.a && isNonnegS32 H fl.b then some (.le fl.b fl.a) else none
    | 0xb => -- LT: a <_s b
      if isNonnegS32 H fl.a && isNonnegS32 H fl.b then some (.lt fl.a fl.b) else none
    | _ => none
  else if fl.b == .lit 0 then
    let eq0 := if ent H (.le (.lit 0) fl.a) && ent H (.lt fl.a (.lit (2 ^ 32)))
      then Constr.eq fl.a (.lit 0) else eqMod32 fl.a (.lit 0)
    match c.toNat with
    | 0 => some eq0
    | 1 => some (.not eq0)
    | _ => none
  else none

/-! ## Return and call checking -/

/-- Check AAPCS32 return obligation from state `S` (after `pc` is confirmed to be `returnPc lr₀`
    and `it == 0`). -/
def retOk (f : Fn) (S : Ty) : Bool :=
  let H := f.hypsOf S
  let preservedOk := preservedRegs.all fun r =>
    match S.reg r, f.regVar.lookup r with
    | some e, some v => ent H (eqMod32 e (.var v))
    | _, _ => false
  if !preservedOk then false
  else
    -- Instantiate outVars from outRegs
    let θout : Subst :=
      f.sig.outRegs.filterMap fun (r, e') =>
        match e'.asVar, S.reg (regOfTyped r) with
        | some x, some e => if x ∈ f.sig.outVars then some (x, e) else none
        | _, _ => none
    let outRegsOk := f.sig.outRegs.all fun (r, e') =>
      match S.reg (regOfTyped r) with
      | some e => ent H (eqMod32 e (e'.subst θout))
      | none => false
    let outFieldsOk := f.sig.borrow.zipIdx.all fun (b, i) =>
      b.outFields.all fun g => !g.w4 && S.fld.any fun h =>
        h.cap == i && h.off == Int.ofNat g.off && h.byte == g.byte &&
        ent H (if g.byte then .eq h.val (g.ty.subst θout) else eqMod32 h.val (g.ty.subst θout))
    outRegsOk && ent H (f.sig.post.subst θout) && outFieldsOk

/-- A callee byte borrow `[baseG, baseG + lenG)` lies inside a borrow of the caller's signature,
    writable when the callee's is. -/
def callerCovers (f : Fn) (H : List Constr) (bcg : NoCompiler.Typed.BytesCap) (baseG lenG : IExpr) :
    Bool :=
  f.sig.borrow.any fun bf =>
    match bf.cap.kind with
    | .bytes bcf =>
      guardOk H bf &&
      NoCompiler.Typed.byteAccessCheck (ent H) (bcg.mode == .ro || bcf.mode == .rw) bcf baseG lenG
    | .token _ => false

/-- A callee byte borrow lies in the caller's own frame at or above the current `sp`
    (`curSp ≤ baseG`, `baseG + lenG ≤ sp₀`): a pointer to a local the caller lends, such as an
    `sret` result slot or the outgoing stack arguments. The callee's own stack is below `curSp`. -/
def frameCovers (H : List Constr) (curSp sp0 baseG lenG : IExpr) : Bool :=
  ent H (.le curSp baseG) && ent H (.le (baseG.add lenG) sp0)

/-- A stack slot at `sp₀ + c` survives a call: it is at or above the current `sp`, and every
    writable callee borrow either lies in a caller borrow (apart from the frame) or is proved apart
    from the slot. -/
def slotKept (f : Fn) (H : List Constr) (σg : NoCompiler.Typed.Sig) (θ : Subst)
    (curSp sp0 : IExpr) (c : Int) : Bool :=
  ent H (.le curSp (sp0.add (.lit c))) &&
  σg.borrow.all fun bg =>
    match bg.cap.kind with
    | .bytes bcg =>
      let baseG := bcg.base.subst θ
      let lenG := bcg.len.subst θ
      bcg.mode != .rw || f.callerCovers H bcg baseG lenG ||
        ent H (.le (baseG.add lenG) (sp0.add (.lit c))) ||
        ent H (.le ((sp0.add (.lit c)).add (.lit 4)) baseG)
    | .token _ => true

/-- A callee borrow's `i32` field `g` (the borrow at `baseG`, `lenG` bytes, after `θ`) holds at
    the call: a caller field fact is the same aligned word, with the same value modulo `2^32`,
    and the value is a signed 32-bit integer. -/
def calleeFieldOk (f : Fn) (S : Ty) (H : List Constr) (θ : Subst) (baseG lenG : IExpr)
    (g : NoCompiler.Typed.Field) : Bool :=
  let ty := g.ty.subst θ
  g.w4 && !g.byte &&
  ent H (.le (.lit (Int.ofNat g.off + 4)) lenG) &&
  ent H (.le (.lit (-2 ^ 31)) ty) && ent H (.lt ty (.lit (2 ^ 31))) &&
  ((S.fld.any fun h => !h.byte &&
    match f.sig.borrow[h.cap]? with
    | some bf =>
      match bf.cap.kind with
      | .bytes bcf =>
        ent H (.eq (bcf.base.add (.lit h.off)) (baseG.add (.lit (Int.ofNat g.off)))) &&
        ent H (eqMod32 h.val ty)
      | .token _ => false
    | none => false) ||
  -- or a stack slot of the caller (an argument it stored below its `sp` for the callee)
  (ent H (.dvd 4 (baseG.add (.lit (Int.ofNat g.off)))) &&
    match f.spExpr with
    | some sp0 => S.slots4.any fun p =>
        ent H (.eq (sp0.add (.lit p.1)) (baseG.add (.lit (Int.ofNat g.off)))) &&
        ent H (eqMod32 p.2 ty)
    | none => false))

/-- The caller's word at `addr`: a stack slot (an argument stored below its `sp`) or a 4-byte
    field fact of one of its borrows (a pointer-valued field: `p ↦ {20: i32(q)}`). -/
def wordAt (f : Fn) (S : Ty) (H : List Constr) (addr : IExpr) : Option IExpr :=
  (match f.spExpr with
    | some sp0 => (S.slots4.find? fun p => ent H (.eq (sp0.add (.lit p.1)) addr)).map (·.2)
    | none => none) <|>
  (S.fld.find? fun h => !h.byte &&
    match f.sig.borrow[h.cap]? with
    | some bf =>
      match bf.cap.kind with
      | .bytes bcf => ent H (.eq (bcf.base.add (.lit h.off)) addr)
      | .token _ => false
    | none => false).map (·.val)

/-- Callee parameters that only a field of a callee borrow names (a stack argument: `sp_args ↦
    {0: i32(x)}`; a pointer field: `p ↦ {20: i32(q)}, q ↦ bytes[16]`), bound to the caller's word
    at that address (`wordAt`). `θ0` binds the others. The binding only names the value;
    `calleeFieldOk` checks that the field holds. -/
def slotBinds (f : Fn) (S : Ty) (H : List Constr) (σg : NoCompiler.Typed.Sig) (θ0 : Subst) :
    Subst :=
  σg.borrow.flatMap fun bg =>
    match bg.cap.kind with
    | .bytes bcg => bcg.fields.filterMap fun g =>
        match g.ty.asVar with
        | some x =>
          if x ∈ σg.params && (θ0.lookup x).isNone then
            (f.wordAt S H ((bcg.base.subst θ0).add (.lit (Int.ofNat g.off)))).map fun e => (x, e)
          else none
        | none => none
    | .token _ => []

/-- A caller field fact survives a call: its bytes lie apart from every writable callee borrow.
    (The callee's stack lies in the caller's stack region, apart from the caller's borrows.) -/
def fldKept (f : Fn) (H : List Constr) (σg : NoCompiler.Typed.Sig) (θ : Subst) (g : FieldFact) :
    Bool :=
  match f.sig.borrow[g.cap]? with
  | some bf =>
    match bf.cap.kind with
    | .bytes bcf =>
      let a := bcf.base.add (.lit g.off)
      σg.borrow.all fun bg =>
        match bg.cap.kind with
        | .bytes bcg =>
          bcg.mode != .rw ||
            ent H (.le ((bcg.base.subst θ).add (bcg.len.subst θ)) a) ||
            ent H (.le (a.add (.lit (Int.ofNat g.width))) (bcg.base.subst θ)) ||
            ent H (.or (.le ((bcg.base.subst θ).add (bcg.len.subst θ)) a)
              (.le (a.add (.lit (Int.ofNat g.width))) (bcg.base.subst θ)))
        | .token _ => true
    | .token _ => false
  | none => false

/-- Compute post-call state when calling callee `σg` from state `S` (with next IT state `nextIt`). -/
def applyCall (f : Fn) (S : Ty) (σg : NoCompiler.Typed.Sig) (nextIt : BitVec 8) : Option Ty :=
  if nextIt != 0#8 then none
  else
  let H := f.hypsOf S
  -- 1. Check AAPCS32 8-byte SP alignment and that callee stack fits inside caller's stack budget
  let spOk := match S.reg NoCompiler.ISA.Armv7EM.Reg4.sp, f.spExpr with
    | some curSp, some sp0 =>
      ent H (.dvd 8 curSp) &&
      ent H (.le (sp0.sub (.lit (Int.ofNat f.sig.stack))) (curSp.sub (.lit (Int.ofNat σg.stack)))) &&
      ent H (.le curSp sp0)
    | _, _ => false
  if !spOk then none
  else
    -- 2. Infer instantiation θ for callee parameters from callee's `inRegs`
    let θ0 : Subst :=
      σg.inRegs.filterMap (fun (r, e') =>
        match e'.asVar, S.reg (regOfTyped r) with
        | some x, some e => if x ∈ σg.params then some (x, e) else none
        | _, _ => none)
      |>.foldl (fun acc p => if acc.any (fun q => q.1 == p.1) then acc else acc ++ [p]) []
    -- and the stack arguments (`slotBinds`)
    let θ : Subst := θ0 ++ f.slotBinds S H σg θ0
    let allParamsBound := σg.params.all fun x => (θ.lookup x).isSome
    let inRegsOk := σg.inRegs.all fun (r, e') =>
      match S.reg (regOfTyped r) with
      | some e => ent H (eqMod32 e (e'.subst θ))
      | none => false
    let preOk := ent H (σg.pre.subst θ)
    -- 3. Check every callee borrow capability is covered by a caller borrow capability (with
    -- matching mode) or lies in the caller's frame above the current sp
    let frameOk (baseG lenG : IExpr) : Bool :=
      match S.reg NoCompiler.ISA.Armv7EM.Reg4.sp, f.spExpr with
      | some curSp, some sp0 => frameCovers H curSp sp0 baseG lenG
      | _, _ => false
    let capsOk := σg.borrow.all fun bg =>
      match bg.cap.kind with
      | .bytes bcg =>
        let baseG := bcg.base.subst θ
        let lenG := bcg.len.subst θ
        ent H (.le (.lit 0) baseG) &&
        ent H (.le (.lit 0) lenG) &&
        ent H (.le (baseG.add lenG) (.lit (2 ^ 32))) &&
        (f.callerCovers H bcg baseG lenG || frameOk baseG lenG)
      | .token _ => false
    -- 3b. Pairwise separation for callee rw borrows (disjoint byte ranges when ≥ 2 borrows), or one
    -- in the caller's frame and the other in a caller borrow
    let sepOk := (σg.borrow.zipIdx).all fun (bi, i) =>
      match bi.cap.kind with
      | .bytes bci =>
        if bci.mode != .rw then true
        else (σg.borrow.zipIdx).all fun (bj, j) =>
          if i == j then true
          else match bj.cap.kind with
          | .bytes bcj =>
            let bi0 := bci.base.subst θ; let li0 := bci.len.subst θ
            let bj0 := bcj.base.subst θ; let lj0 := bcj.len.subst θ
            ent H (.le (bi0.add li0) bj0) || ent H (.le (bj0.add lj0) bi0) ||
              ent H (.or (.le (bi0.add li0) bj0) (.le (bj0.add lj0) bi0)) ||
              -- one lies in the caller's frame, the other in a caller borrow: the caller's
              -- borrows lie outside its stack region
              (frameOk bi0 li0 && f.callerCovers H bcj bj0 lj0) ||
              (frameOk bj0 lj0 && f.callerCovers H bci bi0 li0)
          | .token _ => false
      | .token _ => false
    -- 3c. Every `i32` field of a callee borrow holds by a caller field fact
    let fieldsOk := σg.borrow.all fun bg =>
      match bg.cap.kind with
      | .bytes bcg => bcg.fields.all (f.calleeFieldOk S H θ (bcg.base.subst θ) (bcg.len.subst θ))
      | .token _ => false
    if !(allParamsBound && inRegsOk && preOk && capsOk && sepOk && fieldsOk) then none
    else
      -- 4. Build post-call state: preservedRegs kept, caller-saved (r0..r3, r12, lr) clobbered,
      -- stack slots below current sp killed (callee stack lies in [curSp - σg.stack, curSp)),
      -- stack slots at or above curSp are preserved by callee's Frame!
      let x0 := max f.fresh (S.maxVar + 1)
      let θout : Subst :=
        σg.outVars.zipIdx.map fun (v, i) => (v, .var (x0 + i))
      let θfull := θout ++ θ
      let preservedOnly := S.regs.filter fun p => p.1 ∈ preservedRegs
      let outRegsNew : List (Reg4 × IExpr) :=
        σg.outRegs.map fun (r, e) => (regOfTyped r, e.subst θfull)
      let mergedRegs :=
        outRegsNew ++ preservedOnly.filter (fun p => outRegsNew.all (fun q => q.1 != p.1))
      -- Keep only stack slots proved ≥ curSp (strictly above callee's stack region) and apart
      -- from the writable part of the frame lent to the callee
      let keptSlots := match S.reg NoCompiler.ISA.Armv7EM.Reg4.sp, f.spExpr with
        | some curSp, some sp0 =>
          S.slots4.filter fun (c, _) => f.slotKept H σg θ curSp sp0 c
        | _, _ => []
      let outFacts := [σg.post.subst θfull]
      some {
        regs := mergedRegs
        facts := outFacts ++ S.facts
        flags := none
        it := nextIt
        slots4 := keptSlots
        fld := S.fld.filter (f.fldKept H σg θ)
      }

/-! ## Single-instruction abstract step -/

/-- Helper: write fresh unknown 32-bit value `[0, b)` to `rd`. -/
def writeFresh (S : Ty) (rd : Reg4) (x : Var) (b : Nat) : Ty :=
  (S.setReg rd (.var x)).addFacts [.le (.lit 0) (.var x), .lt (.var x) (.lit (Int.ofNat b))]

/-- Helper: shift expression by constant `lsl` if small, else fresh u32. -/
def evalShiftExpr (e : IExpr) (sh : ShiftType) (amt : Nat) : Option IExpr :=
  match sh with
  | .lsl => if amt < 32 then some (e.smul (Int.ofNat (2 ^ amt))) else some (.lit 0)
  | _ => if amt == 0 then some e else none

/-- Fresh values preserve the variables reserved by the active micro-op sequence. -/
def transferFresh (f : Fn) (S : Ty) (reserve : Nat) : Var :=
  max (max f.fresh (S.maxVar + 1)) (reserve + 1)

/-- Arithmetic views of word shifts and low-bit masks. -/
inductive UnsignedOp where
  | quotient (k : Nat)
  | signedQuotient (k : Nat)
  | remainder (k : Nat)
  | clearLow (k : Nat)
  | signedClearLow (k : Nat)
  deriving DecidableEq

def UnsignedOp.facts (op : UnsignedOp) (n q : IExpr) : List Constr :=
  match op with
  | .quotient k | .signedQuotient k =>
    let d : Int := Int.ofNat (2 ^ k)
    let base := q.smul d
    [.le base n, .lt n (base.add (.lit d))]
  | .remainder k =>
    [.lt q (.lit (Int.ofNat (2 ^ k))), .dvd (2 ^ k) (n.sub q)]
  | .clearLow k | .signedClearLow k =>
    [.dvd (2 ^ k) q, .le q n, .lt n (q.add (.lit (Int.ofNat (2 ^ k))))]

def lowMaskBits (m : Word32) : Option Nat :=
  let k := (m.toNat + 1).log2
  if m.toNat = 2 ^ k - 1 then some k else none

def unsignedShape : Machine.VExp 32 Lowering.Reg → Option (UnsignedOp × Machine.VExp 32 Lowering.Reg)
  | .bin .lshr n (.lit k) => if k.toNat ≤ 32 then some (.quotient k.toNat, n) else none
  | .bin .ashr n (.lit k) => if k.toNat ≤ 32 then some (.signedQuotient k.toNat, n) else none
  | .bin .and n (.lit m) =>
    if let some k := lowMaskBits m then some (.remainder k, n)
    else if m.msb then (lowMaskBits (~~~m)).map fun k => (.clearLow k, n)
    else (lowMaskBits (~~~(m ||| 0x80000000#32))).map fun k => (.signedClearLow k, n)
  | .bin .and n (.not (.lit m)) => (lowMaskBits m).map fun k => (.clearLow k, n)
  -- `uxtb`/`uxth`: the low `k` bits, as `and n, #(2^k - 1)`
  | .zext k n => if k ≤ 32 then some (.remainder k, n) else none
  | _ => none

def isU32 (H : List Constr) (n : IExpr) : Bool :=
  ent H (.le (.lit 0) n) && ent H (.lt n (.lit (2 ^ 32)))

def UnsignedOp.inputOk (op : UnsignedOp) (H : List Constr) (n : IExpr) : Bool :=
  match op with
  | .signedQuotient _ | .signedClearLow _ => isNonnegS32 H n
  | _ => isU32 H n

def UnsignedOp.isZero (op : UnsignedOp) : Bool :=
  match op with
  | .signedQuotient k => 31 ≤ k
  | _ => false

def unsignedInput (f : Fn) (S : Ty) (pc : Addr32) (value : Machine.VExp 32 Lowering.Reg)
    (scratch : Option IExpr) (reserve : Nat) : Option (UnsignedOp × IExpr) := do
  let folded := if (unsignedShape value).isSome then value else
    NoCompiler.ISA.Armv7EM.Lowering.foldOperands
      (NoCompiler.ISA.Armv7EM.Lowering.knownTypedReg S scratch) pc value
  let (op, input) ← unsignedShape folded
  let n ← NoCompiler.ISA.Armv7EM.Lowering.affine S pc input scratch
  if n.maxVar < f.transferFresh S reserve && op.inputOk (f.hypsOf S) n then some (op, n) else none

/-- Reuse a previously established result when its range and defining facts still hold. -/
def unsignedResult (f : Fn) (S : Ty) (op : UnsignedOp) (n : IExpr) : Option IExpr := do
  let fl ← S.flags
  let H := f.hypsOf S
  if !fl.sub && fl.b == .lit 0 && isU32 H fl.a && (op.facts n fl.a).all (ent H)
    then some fl.a else none

def assignUnsigned (f : Fn) (S : Ty) (pc : Addr32) (dest : Reg4)
    (value : Machine.VExp 32 Lowering.Reg) (scratch : Option IExpr) (reserve : Nat) : Ty :=
  let x := f.transferFresh S reserve
  let fresh := writeFresh S dest x (NoCompiler.Machine.wordBound value)
  match f.unsignedInput S pc value scratch reserve with
  | none => fresh
  | some (op, n) =>
    if op.isZero then S.setReg dest (.lit 0) else
    match f.unsignedResult S op n with
    | some q => S.setReg dest q
    | none => fresh.addFacts (op.facts n (.var x))

/-- Transfer a register write using an affine value when available and a fresh word otherwise. -/
def assignTransfer (f : Fn) (S : Ty) (pc : Addr32) (dest : Reg4)
    (value : Machine.VExp 32 Lowering.Reg) (scratch : Option IExpr := none) (reserve : Nat := 0) : Option Ty :=
  if dest = NoCompiler.ISA.Armv7EM.Reg4.pc then none
  else some (match NoCompiler.ISA.Armv7EM.Lowering.affine S pc value scratch with
    | some x => S.setReg dest x
    | none => f.assignUnsigned S pc dest value scratch reserve)

theorem assignTransfer_lit (f : Fn) (S : Ty) (pc : Addr32) (dest : Reg4) (word : Word32) :
    f.assignTransfer S pc dest (.lit word) =
      if dest = NoCompiler.ISA.Armv7EM.Reg4.pc then none else some (S.setReg dest (.lit (Int.ofNat word.toNat))) := rfl

theorem assignTransfer_literalAddress (f : Fn) (S : Ty) (pc : Addr32) (dest : Reg4) (imm : Int) :
    f.assignTransfer S pc dest (NoCompiler.ISA.Armv7EM.Lowering.literalAddress imm) =
      if dest = NoCompiler.ISA.Armv7EM.Reg4.pc then none else some (S.setReg dest (.lit
        (Int.ofNat ((alignDown4 (pc + 4#32) + BitVec.ofInt 32 imm).toNat)))) := rfl

/-- A full-word load can recover a symbolic value from a tracked stack slot. -/
def loadSlot (f : Fn) (S : Ty) (ea : IExpr) (bytes : Nat) : Option IExpr :=
  if bytes = 4 then (f.stackOffset? S ea 4 4).bind S.getSlot4 else none

/-- A load of a known field: `ldr` of a word field or `ldrb` of a byte field. -/
def loadField (f : Fn) (S : Ty) (ea : IExpr) (acc : Machine.Access) : Option IExpr :=
  if acc.bytes = 4 ∨ (acc.bytes = 1 ∧ acc.signed = false) then
    (f.fieldAddr? (f.hypsOf S) ea).bind fun (i, c) =>
      (S.fld.find? fun g => g.cap == i && g.off == c && g.byte == (acc.bytes == 1)).map (·.val)
  else none

/-- Check a typed read and recover a stack slot or a field when one is tracked. -/
def loadAt (f : Fn) (S : Ty) (dest : Reg4) (acc : Machine.Access) (ea : IExpr) (reserve : Nat := 0) : Option Ty :=
  if dest = NoCompiler.ISA.Armv7EM.Reg4.pc ∨ dest = NoCompiler.ISA.Armv7EM.Reg4.sp then none
  else if !f.memAccessOk S ea acc.bytes acc.align false then none
  else match f.loadSlot S ea acc.bytes with
    | some e => some (S.setReg dest e)
    | none =>
      match f.loadField S ea acc with
      | some e => some (S.setReg dest e)
      | none =>
        let bound := if acc.signed then 2 ^ 32 else 2 ^ (8 * acc.bytes)
        some (NoCompiler.ISA.Armv7EM.Typed.Fn.writeFresh S dest (f.transferFresh S reserve) bound)

/-- Consume one lowered load micro-op. -/
def loadTransfer (f : Fn) (S : Ty) (pc : Addr32) (dest : Reg4) (acc : Machine.Access)
    (addr : Machine.VExp 32 Lowering.Reg) (scratch : Option IExpr := none) (reserve : Nat := 0) : Option Ty := do
  let ea ← NoCompiler.ISA.Armv7EM.Lowering.affine S pc addr scratch
  f.loadAt S dest acc ea reserve

structure ValueFlow where
  ty : Ty
  pc : Addr32
  scratch : IExpr := .lit 0
  reserve : Nat := 0
  returning : Bool := false

namespace ValueFlow

def reg (q : ValueFlow) : Lowering.Reg → Option Word32
  | none => NoCompiler.ISA.Armv7EM.Lowering.constantWord q.scratch
  | some _ => none

def flag : Machine.FlagBit → Option Bool := fun _ => none

def test (q : ValueFlow) (c : Machine.CExp 32 Lowering.Reg) : Option Bool :=
  NoCompiler.Machine.Known.cond q.reg q.pc flag c

def writeUnknowns (f : Fn) (reserve : Nat) (S : Ty) : List Lowering.Reg → Option Ty
  | [] => some S
  | some rd :: ds =>
    if rd = NoCompiler.ISA.Armv7EM.Reg4.pc then none
    else writeUnknowns f reserve (NoCompiler.ISA.Armv7EM.Typed.Fn.writeFresh S rd (f.transferFresh S reserve) (2 ^ 32)) ds
  | none :: _ => none

def guardGoal (q : ValueFlow) : Machine.CExp 32 Lowering.Reg → Option Constr
  | .eq (.bin .and e (.lit mask)) (.lit zero) =>
    if mask = 3#32 ∧ zero = 0#32 then (NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc e (some q.scratch)).map (.dvd 4)
    else if mask = 1#32 ∧ zero = 0#32 then (NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc e (some q.scratch)).map (.dvd 2)
    else none
  | .not (.eq e (.lit zero)) =>
    if zero = 0#32 then (NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc e (some q.scratch)).map fun x => .not (eqMod32 x (.lit 0))
    else none
  | _ => none

def checkGuard (f : Fn) (q : ValueFlow) (c : Machine.CExp 32 Lowering.Reg) : Bool :=
  if q.test c = some true then true
  else (q.guardGoal c).any (fun p => ent (f.hypsOf q.ty) p)


def flagsTransfer (q : ValueFlow) : Machine.FlagExp 32 Lowering.Reg → Option Flags32
  | .awc a (.not b) .tt => do
    let x ← NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc a (some q.scratch)
    let y ← NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc b (some q.scratch)
    some ⟨true, x, y⟩
  | .awc (.not b) a .tt => do
    let x ← NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc a (some q.scratch)
    let y ← NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc b (some q.scratch)
    some ⟨true, x, y⟩
  | .awc a (.lit b) .tt => do
    let x ← NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc a (some q.scratch)
    some ⟨true, x, .lit (Int.ofNat (~~~b).toNat)⟩
  | .awc a b (.not .tt) => do
    let x ← NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc a (some q.scratch)
    let y ← NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc b (some q.scratch)
    some ⟨false, x, y⟩
  | .nzc a _ => do
    let x ← NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc a (some q.scratch)
    some ⟨false, x, .lit 0⟩
  | _ => none

def setFlagsTy (f : Fn) (q : ValueFlow) (fe : Machine.FlagExp 32 Lowering.Reg) : Ty :=
  match q.flagsTransfer fe, fe with
  | none, .nzc value _ =>
    match f.unsignedInput q.ty q.pc value (some q.scratch) q.reserve with
    | none => { q.ty with flags := none }
    | some (op, n) =>
      if op.isZero then { q.ty with flags := some ⟨false, .lit 0, .lit 0⟩ } else
      let x := IExpr.var (f.transferFresh q.ty q.reserve)
      { q.ty.addFacts ([.le (.lit 0) x, .lt x (.lit (2 ^ 32))] ++ op.facts n x) with
        flags := some ⟨false, x, .lit 0⟩ }
  -- `cmp rn, rm, lsr #k` (and the other unsigned shapes): the shifted operand is a fresh value
  -- with the quotient facts, compared with `rn`.
  | none, .awc a (.not value) .tt =>
    match NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc a (some q.scratch),
        f.unsignedInput q.ty q.pc value (some q.scratch) q.reserve with
    | some ea, some (op, n) =>
      if !op.isZero && ea.maxVar < f.transferFresh q.ty q.reserve then
        let x := IExpr.var (f.transferFresh q.ty q.reserve)
        { q.ty.addFacts ([.le (.lit 0) x, .lt x (.lit (2 ^ 32))] ++ op.facts n x) with
          flags := some ⟨true, ea, x⟩ }
      else { q.ty with flags := none }
    | _, _ => { q.ty with flags := none }
  | fl, _ => { q.ty with flags := fl }

def returnsToLink (f : Fn) (q : ValueFlow) (target : Machine.VExp 32 Lowering.Reg) : Bool :=
  (f.lrExpr.bind fun lr =>
    (NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc target (some q.scratch)).map (fun a => eqMod32 a lr)).any fun eq =>
    ent (f.hypsOf q.ty) eq

def returnGuard (f : Fn) (q : ValueFlow) : Machine.CExp 32 Lowering.Reg → Bool
  | .and (.ult a (.lit limit)) (.eq (.bin .and b (.lit mask)) (.lit bit)) =>
    limit == 0xf0000000#32 && mask == 1#32 && bit == 1#32 &&
      returnsToLink f q a && returnsToLink f q b
  | _ => false

def returnTarget (f : Fn) (q : ValueFlow) : Machine.VExp 32 Lowering.Reg → Bool
  | .bin .and target (.lit mask) => mask == 0xfffffffe#32 && returnsToLink f q target
  | _ => false

def loadScratch (f : Fn) (q : ValueFlow) (acc : Machine.Access) (addr : Machine.VExp 32 Lowering.Reg) :
    Option ValueFlow := do
  let ea ← NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc addr (some q.scratch)
  if 0 < acc.bytes && 0 < acc.align && f.memAccessOk q.ty ea acc.bytes acc.align false then
    let scratch ← f.loadSlot q.ty ea acc.bytes
    if scratch.maxVar ≤ q.reserve then some { q with scratch } else none
  else none

/-- Resolve an odd Thumb call pointer against declared callees. -/
def calleePointer (f : Fn) (q : ValueFlow) (e : Machine.VExp 32 Lowering.Reg) : Option Addr32 := do
  let target ← NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc e (some q.scratch)
  (f.callees.find? fun p =>
    ent (f.hypsOf q.ty) (eqMod32 target (.lit (Int.ofNat (p.1.toNat + 1))))).map Prod.fst

def calleeGuard (f : Fn) (q : ValueFlow) : Machine.CExp 32 Lowering.Reg → Bool
  | .eq (.bin .and target (.lit mask)) (.lit bit) =>
    mask == 1#32 && bit == 1#32 && (calleePointer f q target).isSome
  | _ => false

def calleeTarget (f : Fn) (q : ValueFlow) : Machine.VExp 32 Lowering.Reg → Option Addr32
  | .bin .and target (.lit mask) =>
    if mask == 0xfffffffe#32 then calleePointer f q target else none
  | _ => none

def knownTarget (f : Fn) (q : ValueFlow) (e : Machine.VExp 32 Lowering.Reg) : Option Addr32 :=
  match NoCompiler.Machine.Known.eval q.reg q.pc flag e with
  | some pc => some pc
  | none => calleeTarget f q e

def stepLocal (f : Fn) (q : ValueFlow) : Lowering.Op → Option ValueFlow
  | .setReg (some dest) e =>
    (f.assignTransfer q.ty q.pc dest e (some q.scratch) q.reserve).map fun ty => { q with ty }
  | .setReg none e =>
    (NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc e (some q.scratch)).bind fun scratch =>
      if scratch.maxVar ≤ q.reserve then some { q with scratch } else none
  | .setPc e =>
    if returnTarget f q e then some { q with returning := true }
    else (knownTarget f q e).map fun pc => { q with pc }
  | .setFlags fe => some { q with ty := setFlagsTy f q fe }
  | .guard c => if checkGuard f q c || returnGuard f q c || calleeGuard f q c then some q else none
  | .store acc addr value =>
    if 0 < acc.bytes && 0 < acc.align then
      (f.storeTransfer q.ty q.pc acc addr value (some q.scratch)).map fun ty => { q with ty }
    else none
  | .load none acc addr => loadScratch f q acc addr
  | .load (some dest) acc addr =>
    if 0 < acc.bytes && 0 < acc.align then
      (f.loadTransfer q.ty q.pc dest acc addr (some q.scratch) q.reserve).map fun ty => { q with ty }
    else none
  | .opaque .itActive [none] [] =>
    some { q with scratch := .lit (if q.ty.it.toNat &&& 15 = 0 then 0 else 1) }
  | .opaque (.boundedData bound _) [some dest] _ =>
    if dest = NoCompiler.ISA.Armv7EM.Reg4.pc then none
    else some { q with ty := writeFresh q.ty dest (f.transferFresh q.ty q.reserve) bound }
  | .opaque (.data _) dests _ | .opaque (.wideMultiply _ _) dests _
  | .opaque (.wideHalfMultiply _ _) dests _ | .opaque (.wideDualMultiply _) dests _ =>
    (writeUnknowns f q.reserve q.ty dests).map fun ty => { q with ty }
  | .opaque (.setExclusive _) [] [] | .opaque (.setPrimaskTo _) [] [] => some q
  | .opaque .setPrimask [] [_] => some q
  | .opaque .exclusiveStatus [some dest] [] | .opaque .readPrimask [some dest] [] =>
    if dest = NoCompiler.ISA.Armv7EM.Reg4.pc then none
    else some { q with ty := writeFresh q.ty dest (f.transferFresh q.ty q.reserve) 2 }
  | _ => none

def step (f : Fn) (q : ValueFlow) : Lowering.Op → Option ValueFlow
  | .opaque .advanceIT [] [] =>
    some { q with ty := { q.ty with it := NoCompiler.ISA.Armv7EM.Lowering.Flow.advance q.ty.it } }
  | op => if q.returning then none else stepLocal f q op

def transfer (f : Fn) : NoCompiler.Machine.Transfer 32 Lowering.Reg Lowering.Opaque ValueFlow where
  step := step f
  assume q c taken := if !q.returning && (q.test c == some (!taken)) then none else some q

def check (f : Fn) (S : Ty) (pc : Addr32) (ops : List Lowering.Op) (post : ValueFlow → Bool) : Bool :=
  (transfer f).check ops ⟨S, pc, .lit 0, S.maxVar, false⟩ post

end ValueFlow

def branchAllowed (S : Ty) : Bool :=
  let mask := S.it.toNat &&& 15
  mask == 0 || mask == 8

def checkLowered (f : Fn) (k : Nat) (S : Ty) (i : Instr) (post : ValueFlow → Bool) : Bool :=
  ((Lowering.lower i).bind (NoCompiler.ISA.Armv7EM.Lowering.takenBody i.width (branchAllowed S))).any fun body =>
    NoCompiler.ISA.Armv7EM.Typed.Fn.ValueFlow.check f S (f.pcOf k) body post

def checkLinear (f : Fn) (k : Nat) (S : Ty) (i : Instr) : Bool :=
  f.checkLowered k S i fun q => !q.returning && q.pc == f.pcOf (k + 1) && f.edgeOk k (k + 1) q.ty

def checkReturn (f : Fn) (k : Nat) (S : Ty) (i : Instr) : Bool :=
  f.checkLowered k S i fun q => q.returning && q.ty.it == 0#8 && f.retOk q.ty

/-- After a call: the edge to the next point, or for a callee that never returns
    (`post false`) only that the return address lies inside `f` (so outside the callee). -/
def callNext (f : Fn) (k : Nat) (sig : NoCompiler.Typed.Sig) (S' : Ty) : Bool :=
  if sig.noReturn then decide (k + 1 < f.size) else f.edgeOk k (k + 1) S'

def checkCall (f : Fn) (k : Nat) (S : Ty) (i : Instr) : Bool :=
  f.checkLowered k S i fun q =>
    !q.returning && (f.callees.lookup q.pc).any (fun sig =>
      (f.applyCall S sig q.ty.it).any (f.callNext k sig))

/-- Instructions whose lowered transfer must reach the next instruction. -/
def linearTransfer : Instr → Bool
  | .nop .. | .barrier .. | .it .. | .b .. | .bCond .. | .cbz .. | .bl .. | .blx .. | .bx ..
  | .fpUnsupported .. | .sysUnsupported .. => false
  | .pop rl _ | .ldm _ rl _ _ => !rl.getLsbD 15
  | _ => true

/-- Check that executing `i` (assumed NOT skipped by IT) from state `S` at index `k` satisfies all
    memory permissions, profile constraints, and target edge / return obligations. -/
def stepBody (f : Fn) (k : Nat) (S : Ty) (i : Instr) : Bool :=
  if linearTransfer i then f.checkLinear k S i
  else
    let inIT := (S.it.toNat &&& 0xF) != 0
    let H := f.hypsOf S
    match i with
    | .nop width =>
      NoCompiler.ISA.Armv7EM.Lowering.Flow.checkNop width (f.pcOf k) S.it fun q =>
        q.pc == f.pcOf (k + 1) && f.edgeOk k (k + 1) { S with it := q.it }
    | .barrier kind =>
      NoCompiler.ISA.Armv7EM.Lowering.checkTaken (.barrier kind) (f.pcOf k) S.it fun q =>
        q.pc == f.pcOf (k + 1) && f.edgeOk k (k + 1) { S with it := q.it }
    | .it firstCond mask =>
      NoCompiler.ISA.Armv7EM.Lowering.checkTaken (.it firstCond mask) (f.pcOf k) S.it fun q =>
        q.pc == f.pcOf (k + 1) && f.edgeOk k (k + 1) { S with it := q.it }
    | .pop .. | .ldm .. => f.checkReturn k S i
    | .b .. =>
      f.checkLowered k S i fun q =>
        !q.returning && (f.indexOfPc q.pc).any (fun j => f.edgeOk k j q.ty)
    | .bCond cond imm width =>
      if inIT then false
      else
        let takenFact := S.flags.bind fun fl => condFact H fl cond true
        let fallFact := S.flags.bind fun fl => condFact H fl cond false
        let St := match takenFact with | some p => S.addFacts [p] | none => S
        let Sf := match fallFact with | some p => S.addFacts [p] | none => S
        let takenOk :=
          if ent (f.hypsOf St) .ff then true
          else
            NoCompiler.ISA.Armv7EM.Lowering.checkConditional cond imm width (f.pcOf k) true fun q =>
              match f.indexOfPc q.pc with
              | some k' => f.edgeOk k k' { St with it := q.it }
              | none => false
        let fallOk :=
          if ent (f.hypsOf Sf) .ff then true
          else
            NoCompiler.ISA.Armv7EM.Lowering.checkConditional cond imm width (f.pcOf k) false fun q =>
              q.pc == f.pcOf (k + 1) && f.edgeOk k (k + 1) { Sf with it := q.it }
        takenOk && fallOk
    | .cbz nz rn imm =>
      if inIT then false
      else
        let (fT, fF) := match S.reg rn with
          | some e =>
            let u32 := ent H (.le (.lit 0) e) && ent H (.lt e (.lit (2 ^ 32)))
            let eq0 := if u32 then Constr.eq e (.lit 0) else eqMod32 e (.lit 0)
            if nz then (some (.not eq0), some eq0) else (some eq0, some (.not eq0))
          | none => (none, none)
        let St := match fT with | some p => S.addFacts [p] | none => S
        let Sf := match fF with | some p => S.addFacts [p] | none => S
        let takenOk :=
          if ent (f.hypsOf St) .ff then true
          else
            NoCompiler.ISA.Armv7EM.Lowering.checkCompareBranch nz rn imm (f.pcOf k) true fun q =>
              match f.indexOfPc q.pc with
              | some k' => f.edgeOk k k' { St with it := q.it }
              | none => false
        let fallOk :=
          if ent (f.hypsOf Sf) .ff then true
          else
            NoCompiler.ISA.Armv7EM.Lowering.checkCompareBranch nz rn imm (f.pcOf k) false fun q =>
              q.pc == f.pcOf (k + 1) && f.edgeOk k (k + 1) { Sf with it := q.it }
        takenOk && fallOk
    | .bl .. | .blx .. => f.checkCall k S i
    | .bx _ =>
      f.checkReturn k S i
    | _ => false

/-- The checker side of `spWriteGuard`: an instruction that writes SP must write a value the
    solver shows to be a multiple of 4 (SP bits [1:0] are always 0; the model has no step
    otherwise). A value loaded from memory is not known, so `LDR` to SP is refused. -/
def spGuard (f : Fn) (S : Ty) (i : Instr) : Bool :=
  let al (e : IExpr) : Bool := ent (f.hypsOf S) (.dvd 4 e)
  let wbAl (rn : Reg4) (mode : AddrMode) : Bool :=
    rn != NoCompiler.ISA.Armv7EM.Reg4.sp ||
      match S.reg rn, mode with
      | _, .off _ | _, .reg .. => true
      | some b, .pre imm | some b, .post imm => al (b.add (.lit imm))
      | none, _ => false
  match i with
  | .addImm rd rn imm .. =>
    rd != NoCompiler.ISA.Armv7EM.Reg4.sp || (S.reg rn).any fun a => al (a.add (.lit (Int.ofNat imm.toNat)))
  | .subImm rd rn imm .. =>
    rd != NoCompiler.ISA.Armv7EM.Reg4.sp || (S.reg rn).any fun a => al (a.sub (.lit (Int.ofNat imm.toNat)))
  | .addReg rd rn rm sh amt .. =>
    rd != NoCompiler.ISA.Armv7EM.Reg4.sp ||
      match S.reg rn, (S.reg rm).bind (fun e => evalShiftExpr e sh amt) with
      | some a, some b => al (a.add b)
      | _, _ => false
  | .movReg rd rm .. => rd != NoCompiler.ISA.Armv7EM.Reg4.sp || (S.reg rm).any al
  | .ldr _ _ rt rn mode _ => rt != NoCompiler.ISA.Armv7EM.Reg4.sp && wbAl rn mode
  | .str _ _ rn mode _ => wbAl rn mode
  | .ldrLit _ _ rt _ _ => rt != NoCompiler.ISA.Armv7EM.Reg4.sp
  | _ => true

/-- `stepBody` with the SP alignment check. -/
def stepExecuted (f : Fn) (k : Nat) (S : Ty) (i : Instr) : Bool :=
  f.spGuard S i && f.stepBody k S i

/-- Check instruction `k` of `f` against the decoded code image `c` under profile `prof`. -/
def instrOk (prof : Profile) (f : Fn) (c : Code) (k : Nat) : Bool :=
  match f.tyAt k, c.instr (f.pcOf k) with
  -- Entry and checked edges require a type at their target.
  -- An untyped instruction can therefore only be unreachable padding.
  | none, some i => f.offOf (k + 1) == f.offOf k + i.width
  | some S, some i =>
    if (NoCompiler.ISA.Armv7EM.Lowering.lowerFor prof i).isNone then false
    else if f.offOf (k + 1) != f.offOf k + i.width then false
    else
      let inIT := (S.it.toNat &&& 0xF) != 0
      let itIllegal :=
        match i with
        | .it .. => inIT
        | .cbz .. => inIT
        | .cps _ => inIT
        | .movReg _ _ true 2 => inIT
        | .bCond .. => inIT
        | _ => inIT && i.isBranch && ((S.it.toNat &&& 0xF) != 0b1000)
      if itIllegal then false
      else if !inIT then
        f.stepExecuted k S i
      else
        -- Inside an IT block: check both taken (executed) and not-taken (skipped) paths!
        let cond := BitVec.ofNat 4 (S.it.toNat >>> 4)
        let nextIt := NoCompiler.ISA.Armv7EM.State.itAdvance S.it
        let H := f.hypsOf S
        let takenFact := S.flags.bind fun fl => condFact H fl cond true
        let skipFact := S.flags.bind fun fl => condFact H fl cond false
        let St := match takenFact with | some p => S.addFacts [p] | none => S
        let Ss := match skipFact with | some p => S.addFacts [p] | none => S
        let takenOk := ent (f.hypsOf St) .ff || f.stepExecuted k St i
        let skipOk := ent (f.hypsOf Ss) .ff || f.edgeOk k (k + 1) { Ss with it := nextIt }
        takenOk && skipOk
  | _, _ => false

/-- Check the entire function `f` against decoded image `c` under profile `prof`. -/
def check (prof : Profile) (f : Fn) (c : Code) : Bool :=
  f.structOk &&
  (match f.tyAt 0 with
   | some S0 => f.sub (f.entryTy) S0 (f.inferSubst (f.entryTy) S0)
   | none => false) &&
  (List.range f.size).all (f.instrOk prof c)

end Fn

/-! ## Multi-function program checking (`Prog.check`) -/

abbrev Lib := List (Addr32 × NoCompiler.Typed.Sig × Dom32)

def Fn.domIn (f : Fn) (L : Lib) : Dom32 :=
  (f.entry, f.byteSize) :: f.callees.flatMap fun p =>
    match L.lookup p.1 with
    | some (_, Dg) => Dg
    | none => []

def Fn.apartFrom (f : Fn) (Dg : Dom32) : Bool :=
  Dg.all fun r =>
    decide (f.byteSize ≤ (r.1 - f.entry).toNat ∧ r.2 ≤ (f.entry - r.1).toNat)

def Fn.callsOk (f : Fn) (L : Lib) : Bool :=
  f.callees.all fun p =>
    match L.lookup p.1 with
    | some (σ, Dg) => decide (σ = p.2) && f.apartFrom Dg
    | none => false

namespace Prog
def lib (L : Lib) : List Fn → Lib
  | [] => L
  | f :: fs => lib ((f.entry, f.sig, f.domIn L) :: L) fs

def check (prof : Profile) (c : Code) (L : Lib) : List Fn → Bool
  | [] => true
  | f :: fs => f.check prof c && f.callsOk L && check prof c ((f.entry, f.sig, f.domIn L) :: L) fs
end Prog

end NoCompiler.ISA.Armv7EM.Typed
