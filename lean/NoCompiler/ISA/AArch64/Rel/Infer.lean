import NoCompiler.ISA.AArch64.Rel.SigPre
import NoCompiler.Rel.Checker.Gen.InferPoints
import NoCompiler.Rel.Checker.Gen.Reason
import NoCompiler.ISA.AArch64.Rel.Main
import NoCompiler.Rel.Certificate.InferBase

/-
Certificate inference for AArch64 pairs (untrusted: it only proposes; `NoCompiler.ISA.AArch64.Rel.check` decides).
The procedure is Rel/Infer.lean's (cut points at loop heads, symbolic samples, affine invariants
solved modulo 2^64, Houdini for the facts, a table of refutations for the kernel), run with the
AArch64 symbolic step through the generic checker. What differs is ISA data only: the branch
targets that make loop heads, the registers an invariant ranges over (x0 to x30 and sp: there is
no zero register), and which entry registers are not arguments (x30, sp).
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.ISA.AArch64.Typed
open NoCompiler.Rel Arm64

abbrev keep : List Reg := preservedRegs

/-- The check inference runs on its candidates (arithmetic by the SMT oracle). -/
def checkI (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert) : Bool :=
  NoCompiler.Rel.Gen.checkWith isa decInfer keep cL DL eL cR DR eR X

/-- The target of a direct branch at `pc`. -/
def target (c : Code) (pc : Word) : Option Word :=
  match instrAt c pc with
  | some (.b off) | some (.bCond _ off) | some (.cbz _ _ _ off) | some (.tbz _ _ _ _ off) =>
    some (pc + off)
  | _ => none

/-- `dst` is reachable from `src` in `D` by fall-through and branch edges (an acyclic backward
    branch closes no loop; a `ret` ends the path, so an exit block that the remainder loop
    branches back to is no loop head (CMSIS's `arm_mean_f32` at -O2 and -O3); an indirect branch
    is taken to fall through, which can only keep more candidates). -/
def reachesIn (c : Code) (D : Dom) (src dst : Word) : Bool :=
  let succs := fun (pc : Word) =>
    (match instrAt c pc with
     | some (.b _) | some (.ret _) => []
     | _ => [pc + 4]) ++ (target c pc).toList
  let rec go : Nat → List Word → List Word → Bool
    | 0, _, _ => false
    | _ + 1, [], _ => false
    | n + 1, p :: todo, seen =>
      if p == dst then true
      else if !D.mem p || seen.contains p then go n todo seen
      else go n (succs p ++ todo) (p :: seen)
  go (4 * (domPcs D).length + 4) [src] []

/-- `h ≤ p` as addresses. -/
def h0le (h p : Word) : Bool := decide (h.toNat ≤ p.toNat)

/-- The instruction writes the flags (NZCV). -/
def setsFlags : Arm64.Instr → Bool
  | .addSubImm _ op .. | .addSubShift _ op .. | .addSubExt _ op .. | .addSubCarry _ op .. => op.setsFlags
  | .logicalImm _ op .. | .logicalShift _ op .. => op == .ANDS || op == .BICS
  | .condCompareReg .. | .condCompareImm .. | .fpCompare .. | .fpCondCompare .. => true
  | _ => false

/-- Static reachability for cut discovery only. A register-indirect
    transfer may reach any instruction, so keep the full domain in that case. -/
def reachablePcs (c : Code) (D : Dom) (entry : Word) : List Word :=
  let all := domPcs D
  let rec visit : Nat → List Word → List Word → List Word
    | _, [], seen => all.filter seen.contains
    | 0, _, _ => all
    | n + 1, p :: todo, seen =>
      if !D.mem p || seen.contains p then visit n todo seen else
      let next := p + 4
      let seen := p :: seen
      match instrAt c p with
      | some (.br ..) | some (.blr ..) => all
      | some (.ret ..) => visit n todo seen
      | some (.b off) => visit n ((p + off) :: todo) seen
      | some (.bl off) => visit n ((p + off) :: next :: todo) seen
      | _ => visit n (next :: (target c p).toList ++ todo) seen
  -- Each reachable word adds at most two edges to the work list.
  visit (2 * all.length + 1) [entry] []

/-- Each loop (by back edge): the head, then the block leaders up to its last back edge. A
    backward branch counts only if its target reaches it (otherwise it closes no loop). -/
def loopCands (c : Code) (D : Dom) (entry : Option Word := none) : List (List Word) :=
  let pcs := match entry with
    | some e => reachablePcs c D e
    | none => domPcs D
  let leaders := (pcs.flatMap fun pc => match target c pc with
    | some t => [t, pc + 4]
    | none => []).eraseDups
  let backs := pcs.filterMap fun pc => match target c pc with
    | some t => if t.toNat ≤ pc.toNat ∧ D.mem t ∧ reachesIn c D t pc then some (t, pc) else none
    | none => none
  let heads := (backs.map (·.1)).eraseDups.toArray.qsort (fun a b => a.toNat < b.toNat) |>.toList
  -- a `b.cond` reads the flags, which a cut does not relate: its latch point is the last
  -- instruction before it that sets them (the comparison; other instructions, such as a
  -- floating-point accumulation, may sit between), else the instruction before it
  let latchPt := fun (b : Word × Word) => match instrAt c b.2 with
    | some (.bCond _ _) =>
      let setter := (List.range 16).find? fun k =>
        let p := b.2 - BitVec.ofNat 64 (4 * (k + 1))
        h0le b.1 p && pcs.contains p && ((instrAt c p).map setsFlags).getD false
      match setter with
      | some k => (b.1, b.2 - BitVec.ofNat 64 (4 * (k + 1)))
      | none => if h0le b.1 (b.2 - 4) && pcs.contains (b.2 - 4) then (b.1, b.2 - 4) else b
    | _ => b
  heads.map fun h => withLatches (backs.map latchPt) h <|
    let last := (backs.filter (·.1 == h)).foldl (fun m b => if m.toNat < b.2.toNat then b.2 else m) h
    h :: ((leaders.filter fun l => h.toNat < l.toNat ∧ l.toNat ≤ last.toNat ∧ pcs.contains l).toArray.qsort
      (fun a b => a.toNat < b.toNat)).toList

/-- The pairs of path ends of one segment (as the checker explores them). -/
def segEnds (X : Cert) (cL : Code) (DL : Dom) (cR : Code) (DR : Dom) (σL σR : Side) (P : Path)
    (stL stR : Bool := true) (entry : Bool := false) (st : Option Cut := none) :
    Option (List (Side × Side × Path)) := do
  let outsL ← NoCompiler.Rel.Gen.sideRun isa (NoCompiler.Rel.Gen.cfgL isa decInfer X cL DL entry st) X.fuel stL σL P
  let ps ← outsL.mapM fun oL => do
    let outsR ← NoCompiler.Rel.Gen.sideRun isa (NoCompiler.Rel.Gen.cfgR isa decInfer X cR DR entry st) X.fuel stR σR oL.2
    -- the ends as the checks see them (`Isa.atCut`)
    pure (outsR.map fun oR => (atCut oL.1, atCut oR.1, oR.2))
  pure ps.flatten

/-- Rel/Infer.lean's `endsAlign` with the AArch64 step. -/
def endsAlign (X : Cert) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) :
    Bool :=
  let ok := fun (e : Side × Side × Path) => match e.1.pc, e.2.1.pc with
    | none, none => true
    | some _, some _ => (cutIdx X e.1 e.2.1).isSome
    | _, _ => false
  match segEnds X cL DL cR DR (entrySide eL) (X.rightEntry eR) (factsPath X.pre) (entry := true) with
  | none => false
  | some es => es.all ok && es.all fun e =>
      match e.1.pc with
      | none => true
      | some _ => ((segEnds X cL DL cR DR e.1 e.2.1 e.2.2).map (·.all ok)).getD false

def samples (X : Cert) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (rounds cap : Nat) : List Sample := Id.run do
  let toS := fun (e : Side × Side × Path) => (cutIdx X e.1 e.2.1).map fun i => Sample.mk i e.1 e.2.1 e.2.2
  let first := ((segEnds X cL DL cR DR (entrySide eL) (X.rightEntry eR) (factsPath X.pre)
    (entry := true)).getD []).filterMap toS
  let mut all := first
  let mut front := first
  for _ in [0:rounds] do
    let next := front.flatMap fun s =>
      ((segEnds X cL DL cR DR s.L s.R s.P).getD []).filterMap toS
    all := all ++ next
    front := next
    if all.length ≥ cap then break
  return all.take cap

/-- An observable's value in a sample (AArch64 registers: no zero register). -/
def obsValue (P : Path) (σ : Side) : Obsv → Tm
  | .reg r => norm (simpP decInfer P (NoCompiler.Rel.Gen.get σ r.val))
  | .slot a w => norm (simpP decInfer P (nf (.ld (ldOfWidth w) σ.mem a)))

/-- The stack slots one side stores to (in the zone below the entry sp). -/
def slotsOf (zone : Nat) (ms : List Tm) : List (Tm × Nat) :=
  (ms.flatMap fun m => (stores m).filterMap fun (a, w) =>
    let a := norm a
    if zone > 0 && NoCompiler.Rel.Gen.inZone isa zone a w then some (a, w) else none).eraseDups

/-- The invariant at a cut from its samples (Rel/Infer.lean's `invOf`, AArch64 registers). -/
def invOf (zone : Nat) (ss : List Sample) :
    List (Reg × Tm) × List (Reg × Tm) × List (Tm × Nat × Tm) × List (Tm × Nat × Tm) × List Nat × Bool ×
      List Nat × List Tm :=
  Id.run do
  let regs : List Reg := List.finRange 32
  let stL := slotsOf zone (ss.map (·.L.mem))
  let stR := slotsOf zone (ss.map (·.R.mem))
  let baseR := stR.isEmpty && !stL.isEmpty
  let slots := (stL ++ stR).eraseDups
  let obs : List (Obsv × Nat × Nat) :=
    regs.map (fun r => (.reg r, 32 + r.val, 64 + r.val)) ++
      slots.zipIdx.map fun ((a, w), i) => (.slot a w, 96 + i, 160 + i)
  let valsL := fun (o : Obsv) => ss.map fun s => obsValue s.P s.L o
  let valsR := fun (o : Obsv) => ss.map fun s => obsValue s.P s.R o
  -- a constant must be a word: an unknown flag or a condition is not a register's value
  let constant := fun (vs : List Tm) => match vs with
    | [] => none
    | v :: rest => if rest.all (· == v) && noHv v && v.isW then some v else none
  let fresh := obs.filter fun o => (constant (valsL o.1)).isNone
  let linsL := fun (o : Obsv) => (valsL o).map lin
  let mut indep := fresh
  let mut deps : List (Nat × Tm) := []
  for o in fresh do
    let others := indep.erase o
    match affine (others.map (linsL ·.1)) (linsL o.1) (canon := true) with
    | some (cs, D) =>
      indep := others
      deps := deps ++ [(o.2.1, combo (others.map (·.2.1)) cs D)]
    | none => pure ()
  deps := deps.map fun (v, e) =>
    match (fresh.find? (·.2.1 == v)) with
    | some o => match affine (indep.map (linsL ·.1)) (linsL o.1) (canon := true) with
      | some (cs, D) => (v, combo (indep.map (·.2.1)) cs D)
      | none => (v, e)
    | none => (v, e)
  let exprL := fun (o : Obsv × Nat × Nat) =>
    match constant (valsL o.1) with
    | some v => v
    | none => match deps.find? (·.1 == o.2.1) with
      | some (_, e) => e
      | none => .var o.2.1
  let basis := indep.map (linsL ·.1)
  let mut vars := indep.map (·.2.1)
  let mut exprsR : List Tm := []
  let mut rels : List Tm := []
  let mut rints : List Nat := []
  for o in obs do
    let vs := valsR o.1
    match constant vs with
    | some v => exprsR := exprsR ++ [v]
    | none =>
      match affine basis (vs.map lin) (canon := true) with
      | some (cs, D) => exprsR := exprsR ++ [combo (indep.map (·.2.1)) cs D]
      | none =>
        exprsR := exprsR ++ [.var o.2.2]; vars := vars ++ [o.2.2]
        -- a scaled relation to the left variables (a counter of an unrolled loop)
        match scaledFact basis (indep.map (·.2.1)) (vs.map lin) o.2.2 with
        | some f => rels := rels ++ [f]; rints := rints ++ [o.2.2]
        | none =>
          -- a degree-2 relation to a left counter (a strength-reduced `t += k` on the right)
          let ctrs := indep.map fun o => (o.2.1, linsL o.1)
          match prodFact ctrs (List.range 8) (vs.map lin) o.2.2 with
          | some f => rels := rels ++ [f]
          | none => pure ()
  let both := obs.zip exprsR
  let rL := both.filterMap fun (o, _) => match o.1 with | .reg r => some (r, exprL o) | _ => none
  let rR := both.filterMap fun (o, e) => match o.1 with | .reg r => some (r, e) | _ => none
  let sL := if stL.isEmpty then [] else
    both.filterMap fun (o, _) => match o.1 with | .slot a w => some (a, w, exprL o) | _ => none
  let sR := if stR.isEmpty then [] else
    both.filterMap fun (o, e) => match o.1 with | .slot a w => some (a, w, e) | _ => none
  let counter := fun (vs : List Tm) => vs.all fun v => (lin v).ts.all fun (_, a) =>
    match a with | .var i => i < 32 | _ => false
  let ints := (indep.filter fun o => counter (valsL o.1)).map (·.2.1)
  -- degree-2 relations of the other variables (x0–x7 as the argument factor)
  let ctrs := (indep.filter fun o => counter (valsL o.1)).map fun o => (o.2.1, linsL o.1)
  -- (a strength-reduced `t = (i − 1)·k` is linear in the entry registers per sample, so it is a
  -- counter too: every variable is tried, against the other counters)
  let prods := indep.filterMap fun o =>
    prodFact ctrs (List.range 8) (linsL o.1) o.2.1
  return (rL, rR, sL, sR, vars, baseR, ints ++ rints, rels ++ prods)

/-- The entry registers (other than x30 and sp) a list of terms mentions. -/
def entryVars (ts : List Tm) : List Tm :=
  (ts.flatMap fun t => (lin t).ts.map (·.2) ++ [t]).filter (fun t =>
    match t with | .var i => i < 30 | _ => false) |>.eraseDups

def candFacts (vars : List Nat) (pre : List Tm) (inv : List Tm) : List Tm :=
  let args := entryVars (inv ++ pre.flatMap fun f => (opsOf (litOf (norm f))))
  let vs : List Tm := vars.map Tm.var
  let others := (vs ++ args).eraseDups
  pre ++ vs.map (fun x => .bnot (.br .beq x (.lit 0))) ++
    vs.flatMap (fun x => others.filterMap fun y => if x == y then none else
      some (.bnot (.br .bltu y x))) ++
    -- signed comparisons too (int loop counters, -O0's `cmp; cset ge`)
    vs.map (fun x => .bnot (.br .blt x (.lit 0))) ++
    vs.flatMap (fun x => others.filterMap fun y => if x == y then none else
      some (.br .blt x y))

/-- Every arrival at a cut, with the cut's valuation of the variables. -/
def arrivals (X : Cert) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) :
    List (Nat × Side × Side × Path × List (Nat × Tm)) :=
  let starts := (entrySide eL, X.rightEntry eR, factsPath X.pre, true, true, ([] : List (Nat × Tm)), true) ::
    X.cuts.map fun C => (cutSide false C.pcLo C.regsL C.slotsL C.mem C.xregsL,
      cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory C.xregsR, factsPath C.facts, C.stepL, C.stepR, C.carry,
      false)
  starts.flatMap fun (σL, σR, P, sl, sr, cr, en) =>
    ((segEnds X cL DL cR DR σL σR P sl sr en).getD []).filterMap fun (a, b, Q) =>
      (cutIdx X a b).map fun i => (i, a, b, Q, cr)

def pathCount (X : Cert) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) :
    Nat × Nat :=
  let starts := (entrySide eL, X.rightEntry eR, factsPath X.pre, true, true) ::
    X.cuts.map fun C => (cutSide false C.pcLo C.regsL C.slotsL C.mem C.xregsL,
      cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory C.xregsR, factsPath C.facts, C.stepL, C.stepR)
  let ns := starts.map fun (σL, σR, P, sl, sr) => ((segEnds X cL DL cR DR σL σR P sl sr).getD []).length
  (ns.foldl max 0, ns.foldl (· + ·) 0)

def houdini1 (X : Cert) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) : Cert :=
  let arr := arrivals X cL DL eL cR DR eR
  { X with cuts := X.cuts.zipIdx.map fun (C, i) =>
      let here := arr.filter (·.1 == i)
      { C with facts := C.facts.filter fun f => here.all fun (_, σL, σR, P, cr) =>
          decInfer P (norm (substUsing (NoCompiler.Rel.Gen.pin C cr σL σR) (C.memories σL σR) f)) == some true } }

def houdini (X : Cert) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) :
    Nat → Cert
  | 0 => X
  | n + 1 =>
    if X.cuts.all (·.facts.isEmpty) then X else
    let Y := houdini1 X cL DL eL cR DR eR
    if Y.cuts.map (·.facts.length) == X.cuts.map (·.facts.length) then Y
    else houdini Y cL DL eL cR DR eR n

def minimize (X : Cert) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) : Cert := Id.run do
  let ok := fun (Z : Cert) => checkI cL DL eL cR DR eR Z
  let prune := fun (C : Cut) =>
    { C with vars := C.vars.filter fun v => (C.regsL ++ C.regsR).any (·.2 == .var v) ||
        (C.slotsL ++ C.slotsR).any (·.2.2 == .var v) }
  let mut Y := X
  for i in [0:Y.cuts.length] do
    for q in (Y.cuts.getD i default).regsR.reverse do
      let Z := { Y with cuts := Y.cuts.modify i fun C => prune { C with regsR := C.regsR.erase q } }
      if ok Z then Y := Z
    for q in (Y.cuts.getD i default).slotsR.reverse do
      let Z := { Y with cuts := Y.cuts.modify i fun C => prune { C with slotsR := C.slotsR.erase q } }
      if ok Z then Y := Z
    for q in (Y.cuts.getD i default).slotsL.reverse do
      let Z := { Y with cuts := Y.cuts.modify i fun C => prune { C with slotsL := C.slotsL.erase q } }
      if ok Z then Y := Z
    for q in (Y.cuts.getD i default).regsL.reverse do
      let Z := { Y with cuts := Y.cuts.modify i fun C => prune { C with regsL := C.regsL.erase q } }
      if ok Z then Y := Z
    for f in (Y.cuts.getD i default).facts.reverse do
      let Z := { Y with cuts := Y.cuts.modify i fun C => { C with facts := C.facts.erase f } }
      if ok Z then Y := Z
  for f in Y.pre.reverse do
    let Z := { Y with pre := Y.pre.erase f }
    if ok Z then Y := Z
  return Y

/-! ## Refutation certificates for the kernel -/

unsafe def refutationsImpl (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) : Bool × List (List (Tm × Bool)) := unsafeBaseIO do
  let r ← IO.mkRef ([] : List (List (Tm × Bool)))
  let ok := NoCompiler.Rel.Gen.checkWith isa (decArithWith (recordRefutation r)) keep cL DL eL cR DR eR X
  -- branch on `ok` so that the check runs before the record is read
  if ok then
    let ls ← r.get
    pure (true, ls)
  else
    let ls ← r.get
    pure (false, ls)

@[implemented_by refutationsImpl]
opaque refutations (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) : Bool × List (List (Tm × Bool))

def withTable (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert) : Cert :=
  let ls := subsumeRefs ((refutations cL DL eL cR DR eR X).2.map shrinkRef)
  -- each certificate cut down to the steps its contradiction uses (`pruneCerts`, kept only if
  -- the query still checks): the kernel replays a step in time linear in the steps before it
  let tbl := ls.filterMap proveRef
  { X with table := orderByUse tbl
             (fun ref => NoCompiler.Rel.Gen.checkWith isa (decArithWith ref) keep cL DL eL cR DR eR X),
           search := false }

/-- The invariants of the cuts of `X0` (points and visits given) from samples, the facts that
    are not inductive dropped. -/
def propose (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X0 : Cert) : Cert :=
  let ss := samples X0 cL DL eL cR DR eR 3 24
  let cuts1 := X0.cuts.zipIdx.map fun (C, i) =>
    let (rL, rR, sL, sR, vars, bR, ints, rels) := invOf X0.zone (ss.filter (·.cut == i))
    { C with vars := vars, regsL := rL, regsR := rR, slotsL := sL, slotsR := sR, baseR := bR,
             facts := candFacts ints X0.pre
               (((rL ++ rR).filter fun (q : Reg × Tm) => q.2 != .var q.1.val).map (·.2) ++
                 (sL ++ sR).map (·.2.2)) ++ rels }
  houdini { X0 with cuts := cuts1 } cL DL eL cR DR eR 8

/-- Propose a certificate; `pre` is kept as given. -/
def infer (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (outs : List Reg)
    (zone : Nat) (pre : List Tm) (table : Bool := true) : Cert × Bool := Id.run do
  let withTable := fun cL DL eL cR DR eR (X : Cert) =>
    if table then withTable cL DL eL cR DR eR X else X
  let lL := loopCands cL DL (some eL)
  let lR := loopCands cR DR (some eR)
  let base : Cert := { outs := outs, zone := zone, pre := pre }
  if lL.isEmpty && lR.isEmpty then
    -- the memoised check (`checkI`); Stage 2 proves the result with `check`
    if checkI cL DL eL cR DR eR base then
      return (withTable cL DL eL cR DR eR base, true)
    return (base, false)
  let mut last := base
  -- as Rel/Infer.lean's `infer`: loop pairings, ratios, choices; unaligned ones skipped
  let tries := loopTries lL lR
  let mut solved := 0
  for (choice, (kL, kR)) in tries do
    if solved ≥ 24 then break
    let cuts0 : List Cut := choice.zipIdx.map fun ((pL, pR), i) =>
      { pcL := pL, pcR := pR, kL := kL, kR := kR, mem := i + 1 }
    if !endsAlign { base with cuts := cuts0 } cL DL eL cR DR eR then continue
    solved := solved + 1
    let X2 := propose cL DL eL cR DR eR { base with cuts := cuts0 }
    last := X2
    if checkI cL DL eL cR DR eR X2 then
      let X3 := if table then minimize X2 cL DL eL cR DR eR else X2
      if check cL DL eL cR DR eR X3 then return (withTable cL DL eL cR DR eR X3, true)
      if check cL DL eL cR DR eR X2 then return (withTable cL DL eL cR DR eR X2, true)
  return (last, false)

/-- `Gen.explore` saying where it fails: the pc and why. -/
partial def exploreWhy (I : NoCompiler.Rel.Gen.Isa) (K : NoCompiler.Rel.Gen.Cfg Code Dom) :
    Nat → List (Word × Nat) → Side → Path → Except String (List (Side × Path))
  | 0, _, σ, _ => .error s!"out of fuel at {showPc σ.pc}"
  | fuel + 1, cnt, σ, P =>
    match σ.pc with
    | none => .ok [(σ, P)]
    | some pc =>
      if !K.inDom K.D pc then .error s!"{showPc (some pc)} outside the domain" else
      let go := NoCompiler.Rel.Gen.arriveWith K (fun s path => .ok [(s, path)]) (exploreWhy I K fuel)
      let cap (r : Except String (List (Side × Path))) : Except String (List (Side × Path)) :=
        match r with
        | .ok a => if a.length ≤ NoCompiler.Rel.Gen.pathCap then .ok a else .error s!"more than pathCap ends (at {showPc (some pc)})"
        | e => e
      match NoCompiler.Rel.Gen.callAt I K fuel pc σ P with
      | some next => go cnt next P
      | none =>
      match I.sym K.c (NoCompiler.Rel.Gen.ldT K (I.memFacts σ.mem) P) pc σ with
      | .stuck =>
        let why := match instrAt K.c pc with
          | some (.bCond ..) => "conditional branch could not resolve NZCV"
          | some (.br ..) => "unresolved indirect branch"
          | some (.ret ..) => "unresolved return address"
          | _ => "symbolic step unsupported for this instruction or state"
        let word := match K.c.fetch pc with
          | some w => s!"0x{String.ofList (Nat.toDigits 16 w.toNat)}"
          | none => "missing"
        .error s!"{why} at {showPc σ.pc} (word {word}, {P.length} path facts)"
      | .dead => .ok []
      | .next σ' => go cnt σ' P
      | .fork cnd t f =>
        match K.dec P cnd with
        | some true => go cnt t P
        | some false => go cnt f P
        | none =>
          let l := litOf cnd
          match go cnt t ((l.1, l.2) :: P), go cnt f ((l.1, !l.2) :: P) with
          | .ok a, .ok b => cap (.ok (a ++ b))
          | .error e, _ => .error e
          | _, .error e => .error e
      | .cases bs =>
        let rs := bs.filterMap fun (c, σ') =>
          match K.dec P c with
          | some false => none
          | some true => some (go cnt σ' P)
          | none => let l := litOf c; some (go cnt σ' ((l.1, l.2) :: P))
        match rs.find? (fun r => match r with | .error _ => true | _ => false) with
        | some e => e
        | none => cap (.ok (rs.flatMap fun r => match r with | .ok a => a | _ => []))

/-- Replay only failed explorations. A diagnostic never changes checker acceptance. -/
def explorationFailure (I : NoCompiler.Rel.Gen.Isa) (K : NoCompiler.Rel.Gen.Cfg Code Dom)
    (fuel : Nat) (σ : Side) (P : Path) : String :=
  match exploreWhy I K fuel [] σ P with
  | .error e => e
  | .ok _ => s!"failure from {showPc σ.pc} not reproduced during diagnostic replay"

/-- Why the checker on the instruction set `I` rejects, with decider `dec`: the failing pairs of
    path ends, in words. -/
def explainI (I : NoCompiler.Rel.Gen.Isa) (dec : Path → Tm → Option Bool) (cL : Code) (DL : Dom)
    (eL : Word) (cR : Code)
    (DR : Dom) (eR : Word) (X : Cert) : List String := Id.run do
  let mut out : List String := []
  for C in X.cuts do
    if !C.wf then out := out ++ [s!"cut {showPc (some C.pcL)}~{showPc (some C.pcR)}: ill-formed (variables below 32 or hv terms)"]
  let starts := ("entry", entrySide eL, X.rightEntry eR, factsPath X.pre, true, true,
      ([] : List (Nat × Tm))) ::
    X.cuts.map fun C => (s!"cut {showPc (some C.pcL)}~{showPc (some C.pcR)}",
      cutSide false C.pcLo C.regsL C.slotsL C.mem C.xregsL, cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory C.xregsR,
      factsPath C.facts, C.stepL, C.stepR, C.carry)
  for (nm, σL, σR, P, sl, sr, cr) in starts do
    -- the first failing pair only: a failing pair costs the most (every split of `eqUnder`)
    if !out.isEmpty then return out
    let en := nm == "entry"
    match NoCompiler.Rel.Gen.sideRun I (NoCompiler.Rel.Gen.cfgL I dec X cL DL en) X.fuel sl σL P with
    | none =>
      let why := explorationFailure I (Gen.cfgL I dec X cL DL en) X.fuel σL P
      return [s!"{nm}: left exploration failed: {why}"]
    | some outsL =>
      for oL in outsL do
        if !out.isEmpty then return out
        match NoCompiler.Rel.Gen.sideRun I (NoCompiler.Rel.Gen.cfgR I dec X cR DR en) X.fuel sr σR oL.2 with
        | none =>
          let why := explorationFailure I (Gen.cfgR I dec X cR DR en) X.fuel σR oL.2
          return [s!"{nm}: right exploration failed after left end {showPc oL.1.pc}: {why}"]
        | some outsR =>
          for oR0 in outsR do
            if !out.isEmpty then return out
            let oL := (atCut oL.1, oL.2)
            let oR := (atCut oR0.1, oR0.2)
            if !NoCompiler.Rel.Gen.checkPair I dec keep X cr oL.1 oR.1 oR.2 then
              let what := match oL.1.pc, oR.1.pc with
                | none, none =>
                  let bad := (X.outs ++ keep).filter fun (r : Reg) =>
                    !eqUnder dec 4 oR.2 (NoCompiler.Rel.Gen.get oL.1 r) (NoCompiler.Rel.Gen.get oR.1 r)
                  let mem := NoCompiler.Rel.Gen.memEq I (eqUnder dec 4 oR.2) (some X.zone) oL.1.mem oR.1.mem
                  let terms := bad.map fun (r : Reg) =>
                    s!"x{r.val}: left {tmLean (norm (simpP dec oR.2 (NoCompiler.Rel.Gen.get oL.1 r)))} right {tmLean (norm (simpP dec oR.2 (NoCompiler.Rel.Gen.get oR.1 r)))}"
                  s!"both return; differing result registers {bad.map (fun (r : Reg) => r.val)}; memory equal: {mem}; {"; ".intercalate terms}; path {listLean (fun (q : Tm × Bool) => s!"{tmLean q.1}={q.2}") oR.2}"
                | some _, some _ =>
                  match X.cuts.find? (fun (C : Cut) => some C.pcL == oL.1.pc && some C.pcR == oR.1.pc) with
                  | none => "the two sides stop at points that are not a cut pair"
                  | some C =>
                    let θ := NoCompiler.Rel.Gen.pin C cr oL.1 oR.1
                    -- the first failing register (each costs every split of `eqUnder`)
                    let su := substUsing θ (C.memories oL.1 oR.1)
                    match C.regsL.find? (fun (q : Reg × Tm) => !eqUnder dec 4 oR.2 (su q.2) (NoCompiler.Rel.Gen.get oL.1 q.1)) with
                    | some q => s!"invariant fails: left reg {q.1.val}: cut {(tmLean (norm (simpP dec oR.2 (su q.2)))).take 4000} vs path {(tmLean (norm (simpP dec oR.2 (NoCompiler.Rel.Gen.get oL.1 q.1)))).take 4000}"
                    | none =>
                    match C.regsR.find? (fun (q : Reg × Tm) => !eqUnder dec 4 oR.2 (su q.2) (NoCompiler.Rel.Gen.get oR.1 q.1)) with
                    | some q => s!"invariant fails: right reg {q.1.val}: cut {(tmLean (norm (simpP dec oR.2 (su q.2)))).take 4000} vs path {(tmLean (norm (simpP dec oR.2 (NoCompiler.Rel.Gen.get oR.1 q.1)))).take 4000}"
                    | none =>
                    let bf := C.facts.filter fun (f : Tm) => dec oR.2 (norm (su f)) != some true
                    s!"invariant fails: registers agree; facts failing {bf.length} (or the memory)"
                | _, _ => "one side returns while the other reaches a cut"
              out := out ++ [s!"{nm}: left end {showPc oL.1.pc}, right end {showPc oR.1.pc}: {what}"]
  return out

/-- `explainI` on AArch64's own instruction set. -/
def explainWith (dec : Path → Tm → Option Bool) (cL : Code) (DL : Dom) (eL : Word) (cR : Code)
    (DR : Dom) (eR : Word) (X : Cert) : List String :=
  explainI isa dec cL DL eL cR DR eR X

/-- Why the checker rejects: the failing pairs of path ends, in words (the full decider). -/
def explain (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert) :
    List String :=
  explainWith decArith cL DL eL cR DR eR X

end NoCompiler.ISA.AArch64.Rel

namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.ISA.AArch64.Typed
open NoCompiler.Rel Arm64

/-- The candidate unary facts at `pc` of side `side`. -/
def uniForA (fL fR : Fn) (side : Bool) (pc : Word) : List Tm :=
  NoCompiler.Rel.Gen.pointCandidates (viewAt fL) (viewAt fR) side pc

/-- The check inference runs with the unary facts (arithmetic by the SMT oracle). -/
def checkIU (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Rel.Cert) :
    Bool :=
  NoCompiler.Rel.Gen.checkWithU isa decInfer keep cL DL eL cR DR eR X

/-- Drop unary facts in the order used by the shared inference driver. -/
def dropUnis (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) :
    Rel.Cert → Rel.Cert :=
  NoCompiler.Rel.Gen.dropUnis (checkIU cL DL eL cR DR eR)

/-- `infer`, then for a typed pair the cut choices again with the types' unary facts at the cuts.
    The result is to be checked with `checkU` (and `uniOkWith`). -/
def inferU (fL fR : Fn) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (outs : List Reg) (zone : Nat) (pre : List Tm) (table : Bool := true) : Rel.Cert × Bool := Id.run do
  let (X, ok) := infer cL DL eL cR DR eR outs zone pre table
  if ok then return (X, ok)
  let lL := loopCands cL DL (some eL)
  let lR := loopCands cR DR (some eR)
  if lL.isEmpty && lR.isEmpty then return (X, ok)
  let base : Rel.Cert := { outs := outs, zone := zone, pre := pre }
  -- the alignments `infer` tries (k:1 ratios, latches), those whose segment ends can align
  let tries := ((loopTries lL lR).filter fun (choice, (kL, kR)) =>
    endsAlign { base with cuts := choice.zipIdx.map fun ((pL, pR), i) =>
      { pcL := pL, pcR := pR, kL := kL, kR := kR, mem := i + 1 } } cL DL eL cR DR eR).take 24
  return NoCompiler.Rel.Gen.inferPoints base tries (propose cL DL eL cR DR eR) (uniForA fL fR)
    (checkIU cL DL eL cR DR eR)
    (fun Y => checkU cL DL eL cR DR eR Y && uniOkWith fL fR Y) (X, false)

/-! ## The kernel's refutation table for `checkUV` -/

unsafe def refutationsUImpl (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Rel.Cert) : Bool × List (List (Tm × Bool)) := unsafeBaseIO do
  let r ← IO.mkRef ([] : List (List (Tm × Bool)))
  let ok := NoCompiler.Rel.Gen.checkWithU isa (decArithWith (recordRefutation r)) keep cL DL eL cR DR eR X
  if ok then
    let ls ← r.get
    pure (true, ls)
  else
    let ls ← r.get
    pure (false, ls)

@[implemented_by refutationsUImpl]
opaque refutationsU (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Rel.Cert) : Bool × List (List (Tm × Bool))

/-- `withTable` for `checkUV`: the refutations the check with the unary facts asks for. -/
def withTableU (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Rel.Cert) :
    Rel.Cert :=
  let ls := subsumeRefs ((refutationsU cL DL eL cR DR eR X).2.map shrinkRef)
  let tbl := ls.filterMap proveRef
  { X with table := orderByUse tbl
             (fun ref => NoCompiler.Rel.Gen.checkWithU isa (decArithWith ref) keep cL DL eL cR DR eR X),
           search := false }

/-- The number of unary facts the certificate assumes at its cuts. -/
def uniCount (X : Rel.Cert) : Nat := X.cuts.foldl (fun n C => n + C.uniL.length + C.uniR.length) 0

/-- `pathCount` with the cuts' unary facts on the segments' paths (what `checkU` explores). -/
def pathCountU (X : Rel.Cert) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) :
    Nat × Nat :=
  let starts := (entrySide eL, X.rightEntry eR, factsPath X.pre, true, true) ::
    X.cuts.map fun C => (cutSide false C.pcLo C.regsL C.slotsL C.mem C.xregsL,
      cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory C.xregsR, factsPath (C.facts ++ C.uniFactsG),
      C.stepL, C.stepR)
  let ns := starts.map fun (σL, σR, P, sl, sr) => ((segEnds X cL DL cR DR σL σR P sl sr).getD []).length
  (ns.foldl max 0, ns.foldl (· + ·) 0)

/-- Inference for a typed pair: `inferU` when both functions are leaves (the unary facts are then
    discharged by `equiv_of_sigU`), else `infer`. With `table`, a certificate with unary facts
    gets `withTableU`'s table. -/
def inferT (fL fR : Fn) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (outs : List Reg) (zone : Nat) (pre : List Tm) (table : Bool := true) : Rel.Cert × Bool :=
  if fL.leaf cL && fR.leaf cR then
    let (X, ok) := inferU fL fR cL DL eL cR DR eR outs zone pre table
    if ok && table && uniCount X > 0 then (withTableU cL DL eL cR DR eR X, ok) else (X, ok)
  else infer cL DL eL cR DR eR outs zone pre table

end NoCompiler.ISA.AArch64.Rel

namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.Rel

/-- A rejection's reason (`Gen.checkWithR`) in words: the segment, the two path ends, what failed,
    the terms compared (each cut at 4000 characters) and the path's conditions. -/
def failLean (f : NoCompiler.Rel.Gen.Fail) : String :=
  let terms := f.terms.map fun t => s!"{(tmLean (norm t)).take 4000}"
  s!"{f.seg}: left end {showPc f.pcL}, right end {showPc f.pcR}: {f.what}" ++
    (if terms.isEmpty then "" else s!"; terms {" vs ".intercalate terms}") ++
    s!"; path ({f.path.length} conditions) {(listLean (fun (q : Tm × Bool) => s!"{tmLean q.1}={q.2}") f.path).take 8000}"

end NoCompiler.ISA.AArch64.Rel
