import NoCompiler.ISA.AArch64.Rel.SoundVecSat
import NoCompiler.ISA.AArch64.Rel.SoundVecPerm
import NoCompiler.ISA.AArch64.Rel.SoundVecMulElem
import NoCompiler.ISA.AArch64.Rel.SoundFp
import NoCompiler.ISA.AArch64.Rel.SoundVecFp
import NoCompiler.ISA.AArch64.Rel.VecMem
import NoCompiler.ISA.AArch64.Lowering.Extension
import NoCompiler.Rel.Checker.Gen.MicroOp
import NoCompiler.Rel.Symbolic.MicroOp.Expr
import NoCompiler.Rel.Symbolic.MicroOp.Memory

/-!
# Symbolic interpretation of AArch64 lowering

The shared relational interpreter runs the micro-ops of `NoCompiler.ISA.AArch64.Lowering.isaAll`. The AArch64
adapter supplies the representation of register slots, NZCV, vector registers and byte
memory. It uses the existing term constructors for opaque ISA operations. The resulting
side is interpreted by the same `NoCompiler.Rel.Gen.Rep` as the relational certificate checker.
-/

namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.Rel NoCompiler.Machine NoCompiler.ISA.Arm

/-- The lowering uses three register slots local to one instruction. -/
private structure FlowSide where
  side : Side
  temps : NoCompiler.ISA.AArch64.Lowering.Slot → Option Tm := fun _ => none
  /-- A lane-wise representation of an eight-byte store from this temporary. -/
  stores : NoCompiler.ISA.AArch64.Lowering.Slot → Option (Tm → Tm → Tm) := fun _ => none

private def isTemp : NoCompiler.ISA.AArch64.Lowering.Slot → Bool
  | .scratch | .pairSecond | .addressTemp => true
  | _ => false

private def flowReg (q : FlowSide) : NoCompiler.ISA.AArch64.Lowering.Slot → Option Tm
  | .gpr i => if i.toNat < 31 then some (q.side.regs i.toNat) else none
  | .sp => some (q.side.regs 31)
  | r => q.temps r

private def flowFlag (q : Side) : FlagBit → Option Tm
  | .n => flagT q slotN
  | .z => flagT q slotZ
  | .c => flagT q slotC
  | .v => flagT q slotV
  | .q => none

private def flagCondition (condition : NoCompiler.ISA.AArch64.Lowering.Cond) : Option Arm64.CondCode :=
  ([.EQ, .NE, .CS, .CC, .MI, .PL, .VS, .VC, .HI, .LS, .GE, .LT, .GT, .LE, .AL] :
    List Arm64.CondCode).find? fun c => decide (NoCompiler.ISA.AArch64.Lowering.condition c = condition)

private def flowCondition (q : FlowSide) (c : NoCompiler.ISA.AArch64.Lowering.Cond) : Option Tm :=
  match flagCondition c with
  | some condition => condT q.side condition
  | none => NoCompiler.Rel.Symbolic.MicroOp.condition (flowReg q) (q.side.pc.map Tm.lit) (flowFlag q.side) c

private def wordExpr (q : FlowSide) (e : NoCompiler.ISA.AArch64.Lowering.Exp) : Option Tm :=
  NoCompiler.Rel.Symbolic.MicroOp.wordUsing (flowReg q) (q.side.pc.map Tm.lit) (flowFlag q.side) e

private def lowWord (t : Tm) : Tm :=
  match t with
  | .ld op _ _ => if zxLd op && decide (op.width ≤ 4) then t else zx32T t
  | _ => zx32T t

private theorem lowWord_sound (ρ : Env) (t : Tm) :
    (lowWord t).W ρ = ((t.W ρ).setWidth 32).setWidth 64 := by
  cases t
  case ld op mem a =>
    simp only [lowWord]
    split
    · rename_i narrow
      obtain ⟨unsigned, width⟩ := Bool.and_eq_true_iff.mp narrow
      have limit : 256 ^ op.width ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide)
        (of_decide_eq_true width : op.width ≤ 4)
      rw [Tm.W_ld, loadVal_zx unsigned]
      apply BitVec.eq_of_toNat_eq
      have bound := Nat.lt_of_lt_of_le (Machine.readLE_lt (mem.M ρ) (a.W ρ) op.width) limit
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt bound, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
    · exact zx32T_W ρ _
  all_goals simp only [lowWord, zx32T_W]

private def longProduct (q : FlowSide) (op : ROp) (base left right : NoCompiler.ISA.AArch64.Lowering.Exp) : Option Tm :=
  (wordExpr q base).bind fun a =>
    (wordExpr q left).bind fun x =>
      (wordExpr q right).map fun y => nf (.rop op a (nf (.rop .mul (sx32T x) (sx32T y))))

/-- Normalize the masks and sign extensions used for AArch64 W32 data. -/
private def flowWord (q : FlowSide) : NoCompiler.ISA.AArch64.Lowering.Exp → Option Tm
  | .bin .and e (.lit k) =>
    if k = 0xffffffff#64 then (wordExpr q e).map lowWord else wordExpr q (.bin .and e (.lit k))
  | e@(.bin op base (.bin .mul (.sext a left) (.sext b right))) =>
    if a = 32 ∧ b = 32 then
      match op with
      | .add => longProduct q .add base left right
      | .sub => longProduct q .sub base left right
      | _ => wordExpr q e
    else wordExpr q e
  | e => wordExpr q e

private def putTemp (q : FlowSide) (r : NoCompiler.ISA.AArch64.Lowering.Slot) (t : Option Tm) : FlowSide :=
  { q with
    temps := fun d => if d = r then t else q.temps d
    stores := fun d => if d = r then none else q.stores d }

private def flowWrite (q : FlowSide) (destination : NoCompiler.ISA.AArch64.Lowering.Slot) (term : Tm) : Option FlowSide :=
  match destination with
  | .gpr i => if i = 31#5 then none else some { q with side := wr64 q.side (.gpr i) term }
  | .sp => some { q with side := wr64 q.side .sp term }
  | r => some (putTemp q r (some term))

private def explicitFlags (q : Side) (n z c v : Tm) : Side :=
  let lt := xorB n v
  setFl q n z c v lt (andB c (nfNot z)) (andB (nfNot z) (nfNot lt))

private def addSubPattern (y : NoCompiler.ISA.AArch64.Lowering.Exp) (cin : NoCompiler.ISA.AArch64.Lowering.Cond) : Option (Bool × NoCompiler.ISA.AArch64.Lowering.Exp) :=
  if cin = .not .tt then some (false, y)
  else match y, cin with
    | .not b, .tt => some (true, b)
    | _, _ => none

private def flowAddSubFlags (q : FlowSide) (width : Arm64.RegWidth) (x y : NoCompiler.ISA.AArch64.Lowering.Exp)
    (cin : NoCompiler.ISA.AArch64.Lowering.Cond) : Option FlowSide :=
  (addSubPattern y cin).bind fun (sub, rhs) =>
  (flowWord q x).bind fun a =>
  (flowWord q rhs).map fun b =>
    { q with side := if sub then subFlags q.side width a b else addFlags q.side width a b }

private def flowCarryFlags (q : FlowSide) (width : Arm64.RegWidth) (x y : NoCompiler.ISA.AArch64.Lowering.Exp)
    (cin : NoCompiler.ISA.AArch64.Lowering.Cond) : Option FlowSide :=
  (flowWord q x).bind fun a =>
  (flowWord q y).bind fun b =>
  (flowCondition q cin).map fun c =>
    { q with side := carryFlags q.side width a (carryT .ADDS a b c) c }

private def flowAwc (q : FlowSide) (width : Arm64.RegWidth) (x y : NoCompiler.ISA.AArch64.Lowering.Exp) (cin : NoCompiler.ISA.AArch64.Lowering.Cond) :
    Option FlowSide :=
  (flowAddSubFlags q width x y cin).orElse fun _ => flowCarryFlags q width x y cin

private def flowFlags (q : FlowSide) : FlagExp 64 NoCompiler.ISA.AArch64.Lowering.Slot → Option FlowSide
  | .set n z c v => (flowCondition q n).bind fun nt =>
    (flowCondition q z).bind fun zt =>
    (flowCondition q c).bind fun ct =>
    (flowCondition q v).map fun vt =>
      { q with side := explicitFlags q.side nt zt ct vt }
  | .awc x y cin => flowAwc q .W64 x y cin
  | .awcN bits x y cin => if bits = 32 then flowAwc q .W32 x y cin else none
  | _ => none

private def flowJump (q : FlowSide) : Tm → Option FlowSide
  | .lit p => some { q with side := { q.side with pc := some p } }
  | .var i => if i = 30 then some { q with side := { q.side with pc := none } } else none
  | _ => none

private def narrowWord (w : Arm64.RegWidth) (term : Tm) : Tm :=
  match w with
  | .W32 => zx32T term
  | .W64 => term

private def highProduct (signed : Bool) (a b : Tm) : Tm :=
  let inputs := order a b
  nf (.rop (if signed then .mulh else .mulhu) inputs.1 inputs.2)

private def valueTerm (q : FlowSide) (op : NoCompiler.ISA.AArch64.Lowering.ValueOp) (srcs : List NoCompiler.ISA.AArch64.Lowering.Slot) : Option Tm :=
  match op, srcs with
  | .binary w bin, [a, b] => (flowReg q a).bind fun x =>
    (flowReg q b).map fun y => narrowWord w (dp2T w bin x y)
  | .multiplyHigh w signed, [a, b] => (flowReg q a).bind fun x =>
    (flowReg q b).map fun y => narrowWord w (highProduct signed x y)
  | .bitfield w op r s, [dst, src] => (flowReg q dst).bind fun a =>
    (flowReg q src).bind fun b =>
    (bitfieldTerm w op (narrowWord w a) (narrowWord w b) r s).map (narrowWord w)
  | _, _ => none

private def flowValue (q : FlowSide) (op : NoCompiler.ISA.AArch64.Lowering.ValueOp) (dsts srcs : List NoCompiler.ISA.AArch64.Lowering.Slot) : Option FlowSide :=
  match dsts with
  | [] => some q
  | [dst] => (valueTerm q op srcs).bind (flowWrite q dst)
  | _ => none

def laneAddress (a : Tm) (offset : Nat) : Tm :=
  nf (.rop .add a (.lit (BitVec.ofNat 64 offset)))

def storeLanes (mem a : Tm) (e : Nat) (f : Nat → Tm) : Nat → Tm
  | 0 => mem
  | k + 1 => .st (e / 8) (storeLanes mem a e f k) (laneAddress a (k * (e / 8))) (f k)

private def storeHalf (q : Side) (vt : BitVec 5) (upper : Bool) (mem a : Tm) : Tm :=
  let e := esOf (q.regs (vL vt.toNat))
  let n := 64 / e
  storeLanes mem a e (fun k => rdL q vt.toNat e (k + if upper then n else 0)) n

private def readHalves (q : FlowSide) (vt : BitVec 5) : FlowSide :=
  let updated := putTemp (putTemp q .scratch (some (rdL q.side vt.toNat 64 0)))
    .pairSecond (some (rdL q.side vt.toNat 64 1))
  { updated with stores := fun
      | .scratch => some (storeHalf q.side vt false)
      | .pairSecond => some (storeHalf q.side vt true)
      | d => updated.stores d }

private def storeWord (q : FlowSide) (acc : Machine.Access) (value : NoCompiler.ISA.AArch64.Lowering.Exp) (a v : Tm) : Tm :=
  match value with
  | .reg r =>
    if isTemp r && decide (acc.bytes = 8) then
      match q.stores r with
      | some store => store q.side.mem a
      | none => NoCompiler.Rel.Symbolic.MicroOp.storeTerm acc q.side.mem a v
    else NoCompiler.Rel.Symbolic.MicroOp.storeTerm acc q.side.mem a v
  | _ => NoCompiler.Rel.Symbolic.MicroOp.storeTerm acc q.side.mem a v

private def writeHalves (q : FlowSide) (vt : BitVec 5) (lo hi : Tm) : FlowSide :=
  { q with side := wrV q.side vt.toNat 64 (fun i => if i = 0 then lo else hi) }

private def packHalves (q : FlowSide) (wide : Bool) (vt : BitVec 5) : Option FlowSide :=
  (flowReg q .scratch).bind fun lo =>
    if wide then (flowReg q .pairSecond).map (writeHalves q vt lo)
    else some (writeHalves q vt lo (.lit 0))

private def replicate (q : FlowSide) (wide : Bool) (sz : Arm64.MemWidth) (vt : BitVec 5)
    (src : NoCompiler.ISA.AArch64.Lowering.Slot) : Option FlowSide :=
  let e := sz.bytes * 8
  (flowReg q src).map fun t =>
    { q with side := wrV q.side vt.toNat e (lowQ wide e fun _ => mskT e t) }

/-- `ld1` of one lane: lane `idx` the loaded element, the others kept. -/
private def insertLane (q : FlowSide) (sz : Arm64.MemWidth) (idx : Nat) (vt : BitVec 5)
    (src : NoCompiler.ISA.AArch64.Lowering.Slot) : Option FlowSide :=
  let e := sz.bytes * 8
  if idx < 128 / e then
    (flowReg q src).map fun t =>
      let f : Nat → Tm := fun i => if i = idx then mskT e t else rdL q.side vt.toNat e i
      { q with side := wrV q.side vt.toNat e f }
  else none

private def clearsTemp : Lowering.Opaque → Bool
  | .running | .pairPerm .. | .checkSpan .. => true
  | _ => false

private def flowStep (ld : LdOp → Tm → Tm → Tm) (q : FlowSide) : Lowering.Op → Option FlowSide
  | .setPc e => (flowWord q e).bind (flowJump q)
  | .setFlags flags => flowFlags q flags
  | .setReg destination e => (flowWord q e).bind (flowWrite q destination)
  | .load destination access addr => (flowWord q addr).bind fun a =>
    (NoCompiler.Rel.Symbolic.MicroOp.loadTerm ld access q.side.mem a).bind (flowWrite q destination)
  | .store access addr value => (flowWord q addr).bind fun a =>
    (flowWord q value).map fun v => { q with side := { q.side with mem := storeWord q access value a v } }
  | .opaque (.dot d) [] _ => some { q with side := vDot q.side d }
  | .opaque (.mulElem d) [] _ =>
    if d.index.val < 128 / meEsz d then some { q with side := vMulElem q.side d } else none
  | .opaque (.value op) dsts srcs => flowValue q op dsts srcs
  | .opaque (.splitVector vt) ds _ =>
    if ds = [.scratch, .pairSecond] then some (readHalves q vt) else none
  | .opaque (.packVector wide vt) ds srcs =>
    if ds = [] ∧ srcs = (if wide then [.scratch, .pairSecond] else [.scratch]) then packHalves q wide vt else none
  | .opaque (.replicate wide sz vt) ds srcs =>
    if ds = [] then srcs.head?.bind (replicate q wide sz vt) else none
  | .opaque (.insertLane sz idx vt) ds srcs =>
    if ds = [] then srcs.head?.bind (insertLane q sz idx vt) else none
  | .opaque op ds _ =>
    if clearsTemp op && decide (ds = [.scratch]) then some (putTemp q .scratch none) else none
  | .guard _ => some q
  | _ => none

private def flow (ld : LdOp → Tm → Tm → Tm) : NoCompiler.Rel.Symbolic.MicroOp.Symbolic 64 NoCompiler.ISA.AArch64.Lowering.Slot Lowering.Opaque Tm FlowSide where
  step := flowStep ld
  cond q c := (flowCondition q c).map NoCompiler.Rel.Symbolic.MicroOp.Cond.term

/-- Gen's memory representation observes bytes only. Use exactly the bytes
of the micro-op state even during a store, when its metadata also changes. -/
private def byteView (m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State) : Arm64.State :=
  { Lowering.unview m with mem := ⟨fun a => some (none, m.mem a)⟩ }

private theorem atView (ρ : Env) (q : Side) (s : Arm64.State) :
    Rep ρ q (byteView (Lowering.view s)) ↔ Rep ρ q s := by
  unfold byteView
  rw [Lowering.unview_view]
  rfl

private def TempRep (ρ : Env) (q : FlowSide) (m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State) : Prop :=
  (∀ {r t}, isTemp r = true → q.temps r = some t → t.W ρ = m.reg r) ∧
  (∀ {r store}, isTemp r = true → q.stores r = some store → ∀ mem a,
    (store mem a).M ρ = Machine.writeLE (mem.M ρ) (a.W ρ) (m.reg r).toNat 8)

private abbrev FlowRep (ρ : Env) (q : FlowSide) (m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State) : Prop :=
  Rep ρ q.side (byteView m) ∧ TempRep ρ q m

private theorem flowReg_sound {ρ : Env} {q : FlowSide} {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State}
    (h : FlowRep ρ q m) {r : NoCompiler.ISA.AArch64.Lowering.Slot} {t : Tm} (ht : flowReg q r = some t) :
    (t.W ρ).setWidth 64 = m.reg r := by
  cases r with
  | gpr i =>
    simp only [flowReg] at ht
    split at ht
    · rename_i hi
      cases ht
      rw [BitVec.setWidth_eq]
      rw [Rep.reg h.1 (by omega), regN_lt _ hi]
      simp [byteView, Lowering.unview, Arm64.RegFile.read, BitVec.ofNat_toNat]
    · contradiction
  | sp =>
    simp only [flowReg, Option.some.injEq] at ht
    subst t
    rw [BitVec.setWidth_eq, Rep.reg h.1 (by decide), regN_31]
    rfl
  | scratch | pairSecond | addressTemp => simpa using h.2.1 rfl ht

private theorem flowPc_sound {ρ : Env} {q : FlowSide} {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State}
    (h : FlowRep ρ q m) {t : Tm} (ht : q.side.pc.map Tm.lit = some t) :
    (t.W ρ).setWidth 64 = m.pc := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp ht
  rw [BitVec.setWidth_eq, Tm.W_lit]
  exact (Rep.pcEq h.1 hp).symm

private theorem flowFlag_sound {ρ : Env} {q : FlowSide} {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State}
    (h : FlowRep ρ q m) {flag : FlagBit} {t : Tm} (ht : flowFlag q.side flag = some t) :
    t.B ρ = m.flags.get flag := by
  cases flag
  case n => exact flagT_sound h.1 (j := 0) (by decide) ht
  case z => exact flagT_sound h.1 (j := 1) (by decide) ht
  case c => exact flagT_sound h.1 (j := 2) (by decide) ht
  case v => exact flagT_sound h.1 (j := 3) (by decide) ht
  case q => cases ht

private theorem flowCondition_sound {ρ : Env} {q : FlowSide}
    {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State} (h : FlowRep ρ q m)
    {c : NoCompiler.ISA.AArch64.Lowering.Cond} {t : Tm} (ht : flowCondition q c = some t) :
    t.B ρ = c.eval m := by
  unfold flowCondition at ht
  split at ht
  · rename_i cc hcc
    unfold flagCondition at hcc
    have found := List.find?_some hcc
    have eq : NoCompiler.ISA.AArch64.Lowering.condition cc = c := of_decide_eq_true found
    rw [← eq, condT_sound h.1 ht, ← NoCompiler.ISA.AArch64.Lowering.eval_condition]
    cases cc <;> rfl
  · exact NoCompiler.Rel.Symbolic.MicroOp.condition_sound (by decide : 64 ≤ 64)
      (flowReg_sound h) (flowPc_sound h) (flowFlag_sound h) ht

private theorem wordExpr_sound {ρ : Env} {q : FlowSide} {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State}
    (h : FlowRep ρ q m) {e : NoCompiler.ISA.AArch64.Lowering.Exp} {t : Tm} (ht : wordExpr q e = some t) :
    t.W ρ = e.eval m := by
  simpa using NoCompiler.Rel.Symbolic.MicroOp.wordUsing_sound (by decide : 64 ≤ 64)
    (flowReg_sound h) (flowPc_sound h) (flowFlag_sound h) ht

private theorem flowWord_sound {ρ : Env} {q : FlowSide} {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State}
    (h : FlowRep ρ q m) {e : NoCompiler.ISA.AArch64.Lowering.Exp} {t : Tm} (ht : flowWord q e = some t) :
    t.W ρ = e.eval m := by
  unfold flowWord at ht
  split at ht
  · rename_i lhs k
    split at ht
    · rename_i mask
      subst k
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp ht
      rw [lowWord_sound, wordExpr_sound h hu]
      exact (NoCompiler.ISA.AArch64.Lowering.eval_width m .W32 lhs).symm
    · exact wordExpr_sound h ht
  · rename_i op base a left b right
    split at ht
    · rename_i widths
      obtain ⟨rfl, rfl⟩ := widths
      split at ht
      · simp only [longProduct, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
        obtain ⟨z, hz, x, hx, y, hy, rfl⟩ := ht
        simp only [nf_W, Tm.W_rop, sx32T_W, wordExpr_sound h hz, wordExpr_sound h hx,
          wordExpr_sound h hy, VExp.eval, BinOp.eval, evalR]
      · simp only [longProduct, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
        obtain ⟨z, hz, x, hx, y, hy, rfl⟩ := ht
        simp only [nf_W, Tm.W_rop, sx32T_W, wordExpr_sound h hz, wordExpr_sound h hx,
          wordExpr_sound h hy, VExp.eval, BinOp.eval, evalR]
      · exact wordExpr_sound h ht
    · exact wordExpr_sound h ht
  · exact wordExpr_sound h ht

private theorem storeWord_sound {ρ : Env} {q : FlowSide} {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State}
    (h : FlowRep ρ q m) (acc : Machine.Access) {e : NoCompiler.ISA.AArch64.Lowering.Exp} {v : Tm}
    (ha : flowWord q e = some v) (a : Tm) :
    (storeWord q acc e a v).M ρ =
      Machine.writeLE (q.side.mem.M ρ) (a.W ρ) (e.eval m).toNat acc.bytes := by
  cases e <;> try (simp only [storeWord, NoCompiler.Rel.Symbolic.MicroOp.storeTerm_sound, flowWord_sound h ha])
  case reg r =>
    split
    · rename_i test
      obtain ⟨localSlot, bytes⟩ := Bool.and_eq_true_iff.mp test
      have bytesEq : acc.bytes = 8 := of_decide_eq_true bytes
      cases hs : q.stores r with
      | none => rw [NoCompiler.Rel.Symbolic.MicroOp.storeTerm_sound, flowWord_sound h ha]
      | some store => exact bytesEq ▸ h.2.2 localSlot hs _ _
    · rw [NoCompiler.Rel.Symbolic.MicroOp.storeTerm_sound, flowWord_sound h ha]

private theorem tempRep_setReg {ρ : Env} {q : FlowSide} {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State}
    (h : TempRep ρ q m) {d : NoCompiler.ISA.AArch64.Lowering.Slot} (hd : isTemp d = false) (v : Word) :
    TempRep ρ q (m.setReg d v) := by
  have different {r} (hr : isTemp r = true) : r ≠ d := by
    rintro rfl
    rw [hd] at hr
    contradiction
  refine ⟨?_, ?_⟩
  · intro r term hr ht
    simpa only [MState.setReg, ite_eq_right (different hr)] using h.1 hr ht
  · intro r store hr ht mem a
    simpa only [MState.setReg, ite_eq_right (different hr)] using h.2 hr ht mem a

private theorem tempRep_put {ρ : Env} {q : FlowSide} {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State}
    (h : FlowRep ρ q m) {d : NoCompiler.ISA.AArch64.Lowering.Slot} (hd : isTemp d = true)
    {v : Word} {value : Option Tm} (hvalue : ∀ t, value = some t → t.W ρ = v) :
    FlowRep ρ (putTemp q d value) (m.setReg d v) := by
  refine ⟨?_, ?_, ?_⟩
  · have stateEq : byteView (m.setReg d v) = byteView m := by
      cases d <;> simp_all [isTemp, byteView, Lowering.unview, MState.setReg]
    simpa only [stateEq, putTemp] using h.1
  · intro r term hr ht
    by_cases same : r = d
    · subst r
      simp only [putTemp] at ht
      simpa only [MState.setReg, ite_true] using hvalue term ht
    · simp only [putTemp, ite_eq_right same] at ht
      simpa only [MState.setReg, ite_eq_right same] using h.2.1 hr ht
  · intro r store hr ht mem a
    by_cases same : r = d
    · subst r
      simp [putTemp] at ht
    · simp only [putTemp, ite_eq_right same] at ht
      simpa only [MState.setReg, ite_eq_right same] using h.2.2 hr ht mem a

private theorem flowWrite_sound {ρ : Env} {q q' : FlowSide}
    {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State} (h : FlowRep ρ q m) {d : NoCompiler.ISA.AArch64.Lowering.Slot} {term : Tm}
    (eq : flowWrite q d term = some q') : FlowRep ρ q' (m.setReg d (term.W ρ)) := by
  cases d with
  | gpr i =>
    simp only [flowWrite] at eq
    split at eq
    · contradiction
    · rename_i hi
      cases eq
      have hb : (i == 31#5) = false := by simpa
      have stateEq : byteView (m.setReg (.gpr i) (term.W ρ)) =
          (byteView m).writeReg64 (.gpr i) (term.W ρ) := by
        simp [byteView, Lowering.unview, MState.setReg, Arm64.State.writeReg64, hb, Arm64.RegFile.write]
      exact ⟨stateEq ▸ rep_wr64 h.1 _ rfl, tempRep_setReg h.2 rfl _⟩
  | sp =>
    cases eq
    exact ⟨rep_wr64 h.1 .sp rfl, tempRep_setReg h.2 rfl _⟩
  | scratch | pairSecond | addressTemp =>
    cases eq
    exact tempRep_put h rfl (by intro _ he; cases he; rfl)

private theorem addSubPattern_sound {y : NoCompiler.ISA.AArch64.Lowering.Exp} {cin : NoCompiler.ISA.AArch64.Lowering.Cond} {sub : Bool}
    {rhs : NoCompiler.ISA.AArch64.Lowering.Exp} (eq : addSubPattern y cin = some (sub, rhs))
    (m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State) :
    cin.eval m = sub ∧ y.eval m = (if sub then ~~~(rhs.eval m) else rhs.eval m) := by
  unfold addSubPattern at eq
  split at eq
  · rename_i hcin
    cases eq
    simp [hcin, CExp.eval]
  · cases y <;> cases cin <;> simp_all [CExp.eval, VExp.eval]

private theorem flowAddSubFlags_sound {ρ : Env} {q q' : FlowSide}
    {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State} (h : FlowRep ρ q m)
    {width : Arm64.RegWidth} {x y : NoCompiler.ISA.AArch64.Lowering.Exp} {cin : NoCompiler.ISA.AArch64.Lowering.Cond}
    (eq : flowAddSubFlags q width x y cin = some q') :
    FlowRep ρ q' { m with flags :=
      (match width with
       | .W64 => FlagExp.awc x y cin
       | .W32 => FlagExp.awcN 32 x y cin).eval m } := by
  simp only [flowAddSubFlags, Option.bind_eq_some_iff, Option.map_eq_some_iff] at eq
  obtain ⟨⟨sub, rhs⟩, hp, a, ha, b, hb, rfl⟩ := eq
  obtain ⟨hcin, hy⟩ := addSubPattern_sound hp m
  have hx := flowWord_sound h ha
  have hrhs := flowWord_sound h hb
  have ea : WEq width (a.W ρ) (x.eval m) := weq_of_eq hx
  have eb : WEq width (b.W ρ) (rhs.eval m) := weq_of_eq hrhs
  cases sub
  · obtain ⟨ps, hp, rep⟩ := rep_addFlags h.1 width ea eb
    cases width <;>
      simp only [Arm64.evalAddSub, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hp
    all_goals
      subst ps
      refine ⟨?_, h.2⟩
      simpa [byteView, Lowering.unview, FlagExp.eval, hcin, hy, awcFlags_eq,
        awc32, awc64, show 0 < 32 by decide, show 0 < 64 by decide,
        BitVec.truncate_eq_setWidth, Arm64.State.setPState] using rep
  · obtain ⟨ps, hp, rep⟩ := rep_subFlags h.1 width ea eb
    cases width <;> simp only [Arm64.evalAddSub, ite_true, Option.some.injEq] at hp
    all_goals
      subst ps
      refine ⟨?_, h.2⟩
      simpa [byteView, Lowering.unview, FlagExp.eval, hcin, hy, awcFlags_eq,
        awc32, awc64, show 0 < 32 by decide, show 0 < 64 by decide,
        BitVec.truncate_eq_setWidth, BitVec.setWidth_not, Arm64.State.setPState] using rep

private theorem flowCarryFlags_sound {ρ : Env} {q q' : FlowSide}
    {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State} (h : FlowRep ρ q m)
    {width : Arm64.RegWidth} {x y : NoCompiler.ISA.AArch64.Lowering.Exp} {cin : NoCompiler.ISA.AArch64.Lowering.Cond}
    (eq : flowCarryFlags q width x y cin = some q') :
    FlowRep ρ q' { m with flags :=
      (match width with
       | .W64 => FlagExp.awc x y cin
       | .W32 => FlagExp.awcN 32 x y cin).eval m } := by
  simp only [flowCarryFlags, Option.bind_eq_some_iff, Option.map_eq_some_iff] at eq
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := eq
  have hx := flowWord_sound h ha
  have hy := flowWord_sound h hb
  have hcin := flowCondition_sound h hc
  have result := carryT_W ρ .ADDS a b c
  simp only [carryY, hx, hy, hcin] at result
  cases width
  · have small := congrArg (BitVec.setWidth 32) result
    rw [setWidth32_carry] at small
    have rep := rep_carryFlags32 h.1 (congrArg (BitVec.setWidth 32) hx) small hcin
    refine ⟨?_, h.2⟩
    simpa [byteView, Lowering.unview, FlagExp.eval, awcFlags_eq, awc32,
      show 0 < 32 by decide, Arm64.State.setPState] using rep
  · have rep := rep_carryFlags64 h.1 hx result hcin
    refine ⟨?_, h.2⟩
    simpa [byteView, Lowering.unview, FlagExp.eval, awcFlags_eq, awc64,
      show 0 < 64 by decide, Arm64.State.setPState] using rep

private theorem flowAwc_sound {ρ : Env} {q q' : FlowSide}
    {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State} (h : FlowRep ρ q m)
    {width : Arm64.RegWidth} {x y : NoCompiler.ISA.AArch64.Lowering.Exp} {cin : NoCompiler.ISA.AArch64.Lowering.Cond}
    (eq : flowAwc q width x y cin = some q') :
    FlowRep ρ q' { m with flags :=
      (match width with
       | .W64 => FlagExp.awc x y cin
       | .W32 => FlagExp.awcN 32 x y cin).eval m } := by
  unfold flowAwc at eq
  cases hcase : flowAddSubFlags q width x y cin with
  | none => exact flowCarryFlags_sound h (by simpa [hcase] using eq)
  | some _ => exact flowAddSubFlags_sound h (by simpa [hcase] using eq)

private theorem flowFlags_sound {ρ : Env} {q q' : FlowSide}
    {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State} (h : FlowRep ρ q m)
    {flags : FlagExp 64 NoCompiler.ISA.AArch64.Lowering.Slot} (eq : flowFlags q flags = some q') :
    FlowRep ρ q' { m with flags := flags.eval m } := by
  cases flags with
  | awc x y cin => exact flowAwc_sound h (width := .W64) eq
  | awcN bits x y cin =>
    simp only [flowFlags] at eq
    split at eq
    · rename_i hbits
      subst bits
      exact flowAwc_sound h (width := .W32) eq
    · contradiction
  | nzc => cases eq
  | set n z c v =>
    simp only [flowFlags, Option.bind_eq_some_iff, Option.map_eq_some_iff] at eq
    obtain ⟨nt, hn, zt, hz, ct, hc, vt, hv, rfl⟩ := eq
    have nEq := flowCondition_sound h hn
    have zEq := flowCondition_sound h hz
    have cEq := flowCondition_sound h hc
    have vEq := flowCondition_sound h hv
    refine ⟨rep_setFl h.1 _ (fun _ => nEq) (fun _ => zEq) (fun _ => cEq) (fun _ => vEq)
      ?_ ?_ ?_, h.2⟩
    all_goals intro _; simp [nEq, zEq, cEq, vEq, Lowering.unview, FlagExp.eval]
    all_goals cases n.eval m <;> cases v.eval m <;> simp_all

private theorem dp2_value_sound (ρ : Env) (w : Arm64.RegWidth) (op : Arm64.DataProc2Op) (a b : Tm) :
    (narrowWord w (dp2T w op a b)).W ρ = NoCompiler.ISA.AArch64.Lowering.ValueOp.eval (.binary w op) [a.W ρ, b.W ρ] := by
  have eval (x y : Word) : NoCompiler.ISA.AArch64.Lowering.ValueOp.eval (.binary w op) [x, y] = dp2res w op x y := by
    cases w <;> cases op <;>
      simp [NoCompiler.ISA.AArch64.Lowering.ValueOp.eval, NoCompiler.ISA.AArch64.Lowering.scalarInputs, Arm64.execDataProc2, Arm64.State.readReg,
        Arm64.State.readReg32, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.State.writeReg,
        Arm64.State.writeReg64, Arm64.State.advancePC, dp2res, BitVec.truncate_eq_setWidth,
        BitVec.zeroExtend]
  rw [eval]
  have value := dp2T_weq ρ w op (WEq.rfl' _ (a.W ρ)) (WEq.rfl' _ (b.W ρ))
  cases w
  · change ((dp2T .W32 op a b).W ρ).setWidth 32 = _ at value
    rw [narrowWord, zx32T_W, value]
    cases op <;> simp [dp2res, BitVec.zeroExtend]
  · exact value

private theorem highProduct_sound (ρ : Env) (w : Arm64.RegWidth) (sgn : Bool) (a b : Tm) :
    (narrowWord w (highProduct sgn a b)).W ρ = NoCompiler.ISA.AArch64.Lowering.ValueOp.eval (.multiplyHigh w sgn) [a.W ρ, b.W ρ] := by
  have core : (highProduct sgn a b).W ρ =
      if sgn then mulhSS (a.W ρ) (b.W ρ) else mulhUU (a.W ρ) (b.W ρ) := by
    cases sgn <;> simp only [highProduct, Bool.false_eq_true, ↓reduceIte, nf_W, Tm.W_rop, evalR]
    all_goals
      unfold order
      split <;> simp [mulhSS, mulhUU, BitVec.mul_comm]
  cases w <;> cases sgn <;>
    simp [narrowWord, zx32T_W, core, NoCompiler.ISA.AArch64.Lowering.ValueOp.eval, NoCompiler.ISA.AArch64.Lowering.scalarInputs,
      Arm64.State.readReg64, Arm64.RegFile.read, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, mulhSS, mulhUU, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]

private theorem narrowWord_sound (ρ : Env) (w : Arm64.RegWidth) (v : Tm) :
    (narrowWord w v).W ρ = narrowValue w (v.W ρ) := by
  cases w
  · simp [narrowWord, narrowValue, zx32T_W, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
  · rfl

private theorem bitfieldValue_sound {ρ : Env} (w : Arm64.RegWidth) (op : Arm64.BitfieldOp)
    (a b : Tm) (r s : Nat) {t : Tm}
    (h : bitfieldTerm w op (narrowWord w a) (narrowWord w b) r s = some t) :
    (narrowWord w t).W ρ = NoCompiler.ISA.AArch64.Lowering.ValueOp.eval (.bitfield w op r s) [a.W ρ, b.W ρ] := by
  have eq := bitfieldTerm_weq w op (narrowWord_sound ρ w a) (narrowWord_sound ρ w b) r s h
  rw [narrowWord_sound]
  cases w
  · change (t.W ρ).setWidth 32 = _ at eq
    unfold narrowValue
    have eval : NoCompiler.ISA.AArch64.Lowering.ValueOp.eval (.bitfield .W32 op r s) [a.W ρ, b.W ρ] =
        ((Arm64.evalBitfield .W32 op (a.W ρ) (b.W ρ) r s).setWidth 32).setWidth 64 := by
      simp [NoCompiler.ISA.AArch64.Lowering.ValueOp.eval, NoCompiler.ISA.AArch64.Lowering.scalarInputs, Arm64.execBitfield, Arm64.State.readReg,
        Arm64.State.readReg32, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.State.writeReg,
        Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.evalBitfield,
        BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
    rw [eval]
    simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, eq]
  · exact eq

private theorem valueTerm_sound {ρ : Env} {q : FlowSide} {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State}
    (h : FlowRep ρ q m) {op : NoCompiler.ISA.AArch64.Lowering.ValueOp} {srcs : List NoCompiler.ISA.AArch64.Lowering.Slot} {term : Tm}
    (checked : valueTerm q op srcs = some term) :
    term.W ρ = op.eval (srcs.map m.reg) := by
  cases op <;> try contradiction
  case bitfield width opcode r s =>
    rcases srcs with _ | ⟨dst, _ | ⟨src, _ | ⟨extra, rest⟩⟩⟩ <;> try contradiction
    simp only [valueTerm, Option.bind_eq_some_iff, Option.map_eq_some_iff] at checked
    obtain ⟨d, hd, n, hn, t, ht, rfl⟩ := checked
    have hdEq := flowReg_sound h hd
    have hnEq := flowReg_sound h hn
    simp only [BitVec.setWidth_eq] at hdEq hnEq
    simpa [← hdEq, ← hnEq] using bitfieldValue_sound width opcode d n r s ht
  all_goals
    rcases srcs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> try contradiction
    simp only [valueTerm, Option.bind_eq_some_iff, Option.map_eq_some_iff] at checked
    obtain ⟨x, hx, y, hy, rfl⟩ := checked
    have ha := flowReg_sound h hx
    have hb := flowReg_sound h hy
    simp only [BitVec.setWidth_eq] at ha hb
    simp [← ha, ← hb, dp2_value_sound, highProduct_sound]

private theorem flowValue_sound {ρ : Env} {q q' : FlowSide} {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State}
    (h : FlowRep ρ q m) {op : NoCompiler.ISA.AArch64.Lowering.ValueOp} {ds srcs : List NoCompiler.ISA.AArch64.Lowering.Slot}
    (checked : flowValue q op ds srcs = some q') :
    FlowRep ρ q' (MState.setRegs m ds [op.eval (srcs.map m.reg)]) := by
  rcases ds with _ | ⟨d, _ | ⟨d', ds⟩⟩ <;> try contradiction
  · cases checked
    exact h
  · simp only [flowValue, Option.bind_eq_some_iff] at checked
    obtain ⟨term, ht, hw⟩ := checked
    have word := valueTerm_sound h ht
    rw [← word]
    exact flowWrite_sound h hw

private theorem dot_sound {ρ : Env} {q : FlowSide} {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State}
    (h : FlowRep ρ q m) (hu : ρ.u = fpU) (d : NoCompiler.ISA.AArch64.Ext.Dot.Instr) :
    FlowRep ρ { q with side := vDot q.side d }
      { m with aux := { m.aux with vregs := (NoCompiler.ISA.AArch64.Ext.Dot.exec d m.aux).vregs } } := by
  have covered : Rep ρ { vDot q.side d with pc := some (m.pc + 4) } (NoCompiler.ISA.AArch64.Ext.Dot.exec d (byteView m)) :=
    cov_dot (ld := Tm.ld) ⟨fun _ _ _ => rfl, h.1, rfl, hu⟩ d
  have restored := rep_pc covered q.side.pc m.pc h.1.1
  exact ⟨restored, h.2⟩

private theorem mulElem_sound {ρ : Env} {q : FlowSide} {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State}
    (h : FlowRep ρ q m) (hu : ρ.u = fpU) (d : NoCompiler.ISA.AArch64.Ext.MulElem.Instr)
    (hix : d.index.val < 128 / meEsz d) :
    FlowRep ρ { q with side := vMulElem q.side d }
      { m with aux := { m.aux with vregs := (NoCompiler.ISA.AArch64.Ext.MulElem.exec d m.aux).vregs } } := by
  have covered : Rep ρ { vMulElem q.side d with pc := some (m.pc + 4) } (NoCompiler.ISA.AArch64.Ext.MulElem.exec d (byteView m)) :=
    cov_mulElem (ld := Tm.ld) ⟨fun _ _ _ => rfl, h.1, rfl, hu⟩ d hix
  have restored := rep_pc covered q.side.pc m.pc h.1.1
  exact ⟨restored, h.2⟩

theorem laneAddress_W (ρ : Env) (ea : Tm) (k : Nat) : (laneAddress ea k).W ρ = ea.W ρ + BitVec.ofNat 64 k := by
  simp [laneAddress, nf_W, Tm.W_rop, evalR, Tm.W_lit]

/-- The memory after the stores of lanes `0 … K-1`. -/
theorem storeLanes_sound {ρ : Env} {M ea : Tm} {e : Nat} (he : okE e = true) {f : Nat → Tm}
    {V : BitVec 128} : ∀ K, K * (e / 8) ≤ 16 → (∀ j, j < K → (f j).W ρ = laneN V e j) →
    (storeLanes M ea e f K).M ρ = writeLE (M.M ρ) (ea.W ρ) V.toNat (K * (e / 8)) := by
  obtain ⟨he8, hb⟩ := okE_bytes he
  intro K
  induction K with
  | zero => intro _ _; simp [storeLanes, writeLE]
  | succ K ih =>
    intro hK hf
    have hK' : K * (e / 8) + e / 8 ≤ 16 := by rw [Nat.succ_mul] at hK; exact hK
    simp only [storeLanes, Tm.M_st]
    rw [ih (by omega) (fun j hj => hf j (by omega)), Nat.succ_mul,
      writeLE_add _ _ _ (by omega), laneAddress_W, hf K (by omega)]
    conv => rhs; rw [← writeLE_mod _ _ _ (n := e / 8) (by omega)]
    congr 1
    have hle : 2 ^ e ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (okE_le he)
    have hx : V.toNat / 2 ^ (e * K) % 2 ^ e < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos e)) hle
    simp only [laneN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
    generalize e / 8 = b at he8 hb
    subst he8
    rw [show 2 ^ (8 * b * K) = 256 ^ (K * b) by
        rw [show 8 * b * K = 8 * (K * b) by rw [Nat.mul_assoc, Nat.mul_comm b K], Nat.pow_mul],
      show 2 ^ (8 * b) = 256 ^ b by rw [Nat.pow_mul]]

private theorem stores_bytes {nb e : Nat} (he : okE e = true) (hnb : nb = 8 ∨ nb = 16) :
    nb * 8 / e * (e / 8) = nb := by
  rcases okE_cases he with rfl | rfl | rfl | rfl <;> rcases hnb with rfl | rfl <;> rfl
private theorem storeHalf_sound {ρ : Env} {q : FlowSide}
    {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State} (h : FlowRep ρ q m) (vt : BitVec 5) (upper : Bool)
    (mem a : Tm) :
    let V := m.aux.readVReg128 vt
    let half := if upper then (V >>> 64).truncate 64 else V.truncate 64
    (storeHalf q.side vt upper mem a).M ρ =
      Machine.writeLE (mem.M ρ) (a.W ρ) half.toNat 8 := by
  let V := m.aux.readVReg128 vt
  let W := if upper then V >>> 64 else V
  have he := esOf_ok (q.side.regs (vL vt.toNat))
  unfold storeHalf
  generalize esOf (q.side.regs (vL vt.toNat)) = e at he ⊢
  have length : 64 / e * (e / 8) = 8 := stores_bytes he (Or.inl rfl)
  have lanes (j : Nat) (hj : j < 64 / e) :
      (rdL q.side vt.toNat e (j + if upper then 64 / e else 0)).W ρ = laneN W e j := by
    have index : j + (if upper then 64 / e else 0) < 128 / e := by
      cases upper <;> rcases okE_cases he with rfl | rfl | rfl | rfl <;> simp_all <;> omega
    rw [rdL_W h.1.vrep vt.isLt he index, vreg_toNat]
    cases upper
    · rfl
    · exact (laneN_shr64 he V j).symm
  have half : (if upper then (V >>> 64).truncate 64 else V.truncate 64) = W.truncate 64 := by
    cases upper <;> rfl
  dsimp only
  rw [storeLanes_sound he _ (by rw [length]; decide) lanes, length, half]
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    writeLE_mod _ _ _ (n := 8) (by decide)]

private theorem readHalves_sound {ρ : Env} {q : FlowSide} {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State}
    (h : FlowRep ρ q m) (vt : BitVec 5) :
    FlowRep ρ (readHalves q vt)
      ((m.setReg .scratch ((m.aux.readVReg128 vt).truncate 64)).setReg .pairSecond
        (((m.aux.readVReg128 vt) >>> 64).truncate 64)) := by
  have lane (i : Nat) (hi : i < 2) :
      (rdL q.side vt.toNat 64 i).W ρ = laneN (m.aux.readVReg128 vt) 64 i := by
    rw [rdL_W h.1.vrep vt.isLt (by decide) hi, vreg_toNat]
    rfl
  have lo := tempRep_put (d := .scratch) h rfl (v := (m.aux.readVReg128 vt).truncate 64)
    (value := some (rdL q.side vt.toNat 64 0)) (by
      intro _ ht; cases ht
      rw [lane 0 (by decide), laneN_64_0])
  have both := tempRep_put (d := .pairSecond) lo rfl
    (v := ((m.aux.readVReg128 vt) >>> 64).truncate 64)
    (value := some (rdL q.side vt.toNat 64 1)) (by
      intro _ ht; cases ht
      rw [lane 1 (by decide), laneN_64_1]
      rfl)
  refine ⟨both.1, both.2.1, ?_⟩
  intro r store hr ht mem a
  cases r <;> simp only [isTemp] at hr <;> try contradiction
  case scratch =>
    have eq : some (storeHalf q.side vt false) = some store := ht
    cases eq
    simpa [MState.setReg] using storeHalf_sound h vt false mem a
  case pairSecond =>
    have eq : some (storeHalf q.side vt true) = some store := ht
    cases eq
    simpa [MState.setReg] using storeHalf_sound h vt true mem a
  case addressTemp =>
    exact both.2.2 (r := .addressTemp) (by rfl) (by simpa only [readHalves] using ht) mem a

private theorem pack_sound {ρ : Env} {q q' : FlowSide} {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State}
    (h : FlowRep ρ q m) (wide : Bool) (vt : BitVec 5) (checked : packHalves q wide vt = some q') :
    let bits := if wide then m.reg .pairSecond ++ m.reg .scratch else (m.reg .scratch).zeroExtend 128
    FlowRep ρ q' { m with aux := m.aux.writeVReg128 vt bits } := by
  simp only [packHalves, Option.bind_eq_some_iff] at checked
  obtain ⟨lo, hlo, checked⟩ := checked
  have low := flowReg_sound h hlo
  simp only [BitVec.setWidth_eq] at low
  cases wide
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at checked
    cases checked
    refine ⟨rep_wrV' h.1 vt (by decide) ?_, h.2⟩
    intro i hi
    simp only [Bool.false_eq_true, ↓reduceIte, laneN_zext64]
    by_cases hz : i = 0 <;> simp [hz, low, Tm.W_lit]
  · simp only [↓reduceIte, Option.map_eq_some_iff] at checked
    obtain ⟨high, hhigh, rfl⟩ := checked
    have highValue := flowReg_sound h hhigh
    simp only [BitVec.setWidth_eq] at highValue
    refine ⟨rep_wrV' h.1 vt (by decide) ?_, h.2⟩
    intro i hi
    simp only [ite_true, laneN_app64 _ _ _ hi]
    by_cases hz : i = 0 <;> simp [hz, low, highValue]

private theorem replicate_sound {ρ : Env} {q q' : FlowSide} {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State}
    (h : FlowRep ρ q m) (wide : Bool) (sz : Arm64.MemWidth) (vt : BitVec 5)
    (src : NoCompiler.ISA.AArch64.Lowering.Slot) (checked : replicate q wide sz vt src = some q') :
    FlowRep ρ q' { m with aux := m.aux.writeVReg128 vt (NoCompiler.ISA.AArch64.Lowering.replicated wide sz (m.reg src)) } := by
  simp only [replicate, Option.map_eq_some_iff] at checked
  obtain ⟨term, ht, rfl⟩ := checked
  have eok : okE (sz.bytes * 8) = true := by cases sz <;> decide
  have elem := flowReg_sound h ht
  simp only [BitVec.setWidth_eq] at elem
  refine ⟨rep_wrV' h.1 vt eok ?_, h.2⟩
  intro i hi
  rw [lowQ_W, NoCompiler.ISA.AArch64.Lowering.replicated]
  change _ = laneN (Arm64.mapSimdLanes wide (sz.bytes * 8) 0#128 fun _ =>
    (m.reg src).zeroExtend 128) (sz.bytes * 8) i
  rw [laneN_mapConst eok, mskT_W ρ (okE_le eok), elem]
  cases wide <;> simp [hi, BitVec.toNat_setWidth, Nat.mod_eq_of_lt
    (show (m.reg src).toNat < 2 ^ 128 from
      Nat.lt_of_lt_of_le (m.reg src).isLt (Nat.pow_le_pow_right (by decide) (by decide)))]

theorem laneN_setSimdLane {e : Nat} (he : okE e = true) (v elem : BitVec 128) {k i : Nat}
    (hk : k < 128 / e) (hi : i < 128 / e) :
    laneN (Arm64.setSimdLane v e k elem) e i =
      if i = k then BitVec.ofNat 64 (elem.toNat % 2 ^ e) else laneN v e i := by
  have hlt : e < 128 := by have := okE_le he; omega
  have hmask : (elem <<< (k * e)) &&& (lmask e <<< (k * e)) = (elem &&& lmask e) <<< (k * e) := by
    rw [BitVec.shiftLeft_and_distrib]
  have hfit : ∀ j, e ≤ j → (elem &&& lmask e).getLsbD j = false := by
    intro j hj; rw [BitVec.getLsbD_and, lmask_getLsbD hlt]; simp; omega
  unfold Arm64.setSimdLane
  simp only []
  rw [show ((1#128 <<< e) - 1#128) = lmask e from rfl, hmask, laneN_ins _ _ he hk hi hfit]
  split
  · apply BitVec.eq_of_toNat_eq
    simp only [laneN, Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat, BitVec.toNat_and,
      lmask_toNat hlt, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  · rfl

private theorem insertLane_sound {ρ : Env} {q q' : FlowSide} {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State}
    (h : FlowRep ρ q m) (sz : Arm64.MemWidth) (idx : Nat) (vt : BitVec 5)
    (src : NoCompiler.ISA.AArch64.Lowering.Slot) (checked : insertLane q sz idx vt src = some q') :
    FlowRep ρ q' { m with aux := m.aux.writeVReg128 vt (Arm64.setSimdLane (m.aux.readVReg128 vt)
      (sz.bytes * 8) idx ((m.reg src).zeroExtend 128)) } := by
  simp only [insertLane] at checked
  split at checked
  · rename_i hk
    simp only [Option.map_eq_some_iff] at checked
    obtain ⟨term, ht, rfl⟩ := checked
    have eok : okE (sz.bytes * 8) = true := by cases sz <;> decide
    have elem := flowReg_sound h ht
    simp only [BitVec.setWidth_eq] at elem
    refine ⟨rep_wrV' h.1 vt eok ?_, h.2⟩
    intro i hi
    rw [laneN_setSimdLane eok _ _ hk hi]
    split
    · rw [mskT_W ρ (okE_le eok), elem]
      simp only [BitVec.toNat_setWidth]
      rw [Nat.mod_eq_of_lt (show (m.reg src).toNat < 2 ^ 128 from
        Nat.lt_of_lt_of_le (m.reg src).isLt (Nat.pow_le_pow_right (by decide) (by decide)))]
    · rw [rdL_W h.1.vrep vt.isLt eok hi, vreg_toNat]; rfl
  · contradiction

private theorem flow_sound (ρ : Env) (ld : LdOp → Tm → Tm → Tm)
    (hld : ∀ op m a, (ld op m a).eval ρ = (Tm.ld op m a).eval ρ) (hu : ρ.u = fpU) :
    NoCompiler.Rel.Symbolic.MicroOp.Symbolic.Sound (flow ld) Lowering.sem (fun t => t.B ρ) (FlowRep ρ) where
  cond := by
    intro q c v m h hc
    change (flowCondition q c).map NoCompiler.Rel.Symbolic.MicroOp.Cond.term = some v at hc
    obtain ⟨term, he, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact flowCondition_sound h he
  step := by
    intro q q' op s t es h hflow hstep
    change flowStep ld q op = some q' at hflow
    cases op <;> try contradiction
    case setPc e =>
      simp only [flowStep, Option.bind_eq_some_iff] at hflow
      obtain ⟨term, termEq, result⟩ := hflow
      have wordEq := flowWord_sound h termEq
      simp only [MOp.step, Prod.mk.injEq, Out.ok.injEq] at hstep
      rcases hstep with ⟨rfl, _⟩
      cases term <;> simp only [flowJump] at result <;> try contradiction
      case lit p =>
        cases result
        exact ⟨rep_pc h.1 (some p) _ (wordEq.symm.trans (Tm.W_lit _ _)), h.2⟩
      case var i =>
        split at result
        · rename_i hi
          subst i
          cases result
          exact ⟨rep_pc h.1 none _ wordEq.symm, h.2⟩
        · contradiction
    case setFlags flags =>
      simp only [MOp.step, Prod.mk.injEq, Out.ok.injEq] at hstep
      rcases hstep with ⟨rfl, _⟩
      exact flowFlags_sound h hflow
    case setReg destination e =>
      simp only [flowStep, Option.bind_eq_some_iff] at hflow
      obtain ⟨term, ht, hwrite⟩ := hflow
      simp only [MOp.step, Prod.mk.injEq, Out.ok.injEq] at hstep
      rcases hstep with ⟨rfl, _⟩
      rw [← flowWord_sound h ht]
      exact flowWrite_sound h hwrite
    case load destination acc address =>
      simp only [flowStep, Option.bind_eq_some_iff] at hflow
      obtain ⟨a, ha, value, hv, hwrite⟩ := hflow
      simp only [MOp.step] at hstep
      split at hstep
      · simp only [Prod.mk.injEq, Out.ok.injEq] at hstep
        rcases hstep with ⟨rfl, _⟩
        have bytes : q.side.mem.M ρ = s.mem := h.1.memEq
        have valueEq := NoCompiler.Rel.Symbolic.MicroOp.loadTerm_sound hld hv
        rw [bytes, flowWord_sound h ha] at valueEq
        rw [← valueEq]
        exact flowWrite_sound h hwrite
      · cases hstep
    case store acc address value =>
      simp only [flowStep, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hflow
      obtain ⟨a, ha, v, hv, rfl⟩ := hflow
      simp only [MOp.step] at hstep
      split at hstep
      · simp only [Prod.mk.injEq, Out.ok.injEq] at hstep
        rcases hstep with ⟨rfl, _⟩
        have bytes : q.side.mem.M ρ = s.mem := h.1.memEq
        refine ⟨rep_setMem h.1 ?_, h.2⟩
        rw [storeWord_sound h acc hv, flowWord_sound h ha, bytes]
        rfl
      · cases hstep
    case guard test =>
      cases hflow
      simp only [MOp.step, Prod.mk.injEq] at hstep
      split at hstep
      · exact Out.ok.inj hstep.1 ▸ h
      · cases hstep.1
    case «opaque» op ds srcs =>
      cases op
      case splitVector vt =>
        simp only [flowStep] at hflow
        split at hflow
        · rename_i dsts
          subst ds
          cases hflow
          simp only [MOp.step, Lowering.sem, MState.setRegs, Prod.mk.injEq, Out.ok.injEq] at hstep
          rcases hstep with ⟨rfl, _⟩
          exact readHalves_sound h vt
        · contradiction
      case packVector wide vt =>
        let args : List NoCompiler.ISA.AArch64.Lowering.Slot := if wide then [.scratch, .pairSecond] else [.scratch]
        change (if ds = [] ∧ srcs = args then packHalves q wide vt else none) = some q' at hflow
        by_cases actual : ds = [] ∧ srcs = args
        · simp only [ite_eq_left actual] at hflow
          obtain ⟨rfl, rfl⟩ := actual
          have repr := pack_sound h wide vt hflow
          cases wide <;>
            simp only [MOp.step, Lowering.sem, args, MState.setRegs, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, List.map_nil, List.headD_cons, Prod.mk.injEq, Out.ok.injEq] at hstep
          all_goals
            rcases hstep with ⟨rfl, _⟩
            exact repr
        · simp [actual] at hflow
      case replicate wide sz vt =>
        change (if ds = [] then srcs.head?.bind (replicate q wide sz vt) else none) = some q' at hflow
        by_cases empty : ds = []
        · subst ds
          cases srcs with
          | nil => contradiction
          | cons src rest =>
            have repr := replicate_sound h wide sz vt src hflow
            simp only [MOp.step, Lowering.sem, MState.setRegs, List.map_cons, List.headD_cons,
              Prod.mk.injEq, Out.ok.injEq] at hstep
            rcases hstep with ⟨rfl, _⟩
            exact repr
        · simp [empty] at hflow
      case insertLane sz idx vt =>
        change (if ds = [] then srcs.head?.bind (insertLane q sz idx vt) else none) = some q' at hflow
        by_cases empty : ds = []
        · subst ds
          cases srcs with
          | nil => contradiction
          | cons src rest =>
            have repr := insertLane_sound h sz idx vt src hflow
            simp only [MOp.step, Lowering.sem, MState.setRegs, List.map_cons, List.headD_cons,
              Prod.mk.injEq, Out.ok.injEq] at hstep
            rcases hstep with ⟨rfl, _⟩
            exact repr
        · simp [empty] at hflow
      case value value =>
        simp only [MOp.step, Lowering.sem, Prod.mk.injEq, Out.ok.injEq] at hstep
        rcases hstep with ⟨rfl, _⟩
        have repr := flowValue_sound h hflow
        rcases ds with _ | ⟨d, _ | ⟨d', ds⟩⟩
        · exact repr
        · exact repr
        · contradiction
      case dot d =>
        cases ds <;> simp [flowStep, clearsTemp] at hflow
        cases hflow
        simp only [MOp.step, Lowering.sem, MState.setRegs, Prod.mk.injEq, Out.ok.injEq] at hstep
        rcases hstep with ⟨rfl, _⟩
        exact dot_sound h hu d
      case mulElem d =>
        cases ds <;> simp [flowStep, clearsTemp] at hflow
        obtain ⟨hix, rfl⟩ := hflow
        simp only [MOp.step, Lowering.sem, MState.setRegs, Prod.mk.injEq, Out.ok.injEq] at hstep
        rcases hstep with ⟨rfl, _⟩
        exact mulElem_sound h hu d hix
      all_goals
        simp only [flowStep] at hflow
        split at hflow
        · rename_i supported
          obtain ⟨hop, hds⟩ := Bool.and_eq_true_iff.mp supported
          cases hflow
          have dsEq : ds = [.scratch] := of_decide_eq_true hds
          subst ds
          simp only [clearsTemp] at hop <;> first
          | contradiction
          | (simp only [MOp.step, Lowering.sem, Prod.mk.injEq, Out.ok.injEq] at hstep
             rcases hstep with ⟨rfl, _⟩
             exact tempRep_put (d := .scratch) h rfl (by intros; contradiction))
        · contradiction

private def vectorStep (q : FlowSide) (i : Arm64.Instr) : Option FlowSide :=
  match step1 Tm.ld 0 i { q.side with pc := some 0 } with
  | .next result => some (putTemp { q with side := { result with pc := q.side.pc } } .scratch none)
  | _ => none

private def mixedStep (q : FlowSide) (op : NoCompiler.ISA.AArch64.Lowering.MixedOp) : Option FlowSide :=
  if flowReg q .scratch = some (rd64 q.side op.source) then vectorStep q op.val else none

private abbrev GuardedOp := NoCompiler.ISA.AArch64.Lowering.VectorOp ⊕ NoCompiler.ISA.AArch64.Lowering.MixedOp

private def guardedStep (q : FlowSide) : GuardedOp → Option FlowSide
  | .inl vec => vectorStep q vec.val
  | .inr mixed => mixedStep q mixed

private theorem vector_step_coverage {ld : LdOp → Tm → Tm → Tm} {ρ : Env}
    {σ : Side} {s : Arm64.State} {p : Word} (ctx : Ctx ld ρ σ s p)
    (op : NoCompiler.ISA.AArch64.Lowering.VectorOp) :
    Cov ρ (NoCompiler.ISA.AArch64.exec op.val s) (step1 ld p op.val σ) := by
  rcases op with ⟨i, hi⟩
  cases i <;> simp only [NoCompiler.ISA.AArch64.Lowering.vectorOnly] at hi <;> try contradiction
  case simdThreeSame => exact cov_simdThreeSame ctx _ _ _ _ _ _ _
  case simdFpElem => exact cov_simdFpElem ctx _ _ _ _ _ _ _
  case simdThreeDiff => exact cov_simdThreeDiff ctx _ _ _ _ _ _ _
  case simdAcrossLanes => exact cov_simdAcrossLanes ctx _ _ _ _ _ _
  case fpDataProc1 => exact cov_fpMatch ctx _ (fun _ h => cov_fp1 ctx _ _ _ _ h)
  case fpDataProc2 => exact cov_fpMatch ctx _ (fun _ h => cov_fp2 ctx _ _ _ _ _ h)
  case simdFaddpScalar => exact cov_fpMatch ctx _ (fun _ h => cov_faddp ctx _ _ _ h)
  case fpDataProc3 => exact cov_fpMatch ctx _ (fun _ h => cov_fp3 ctx _ _ _ _ _ _ _ h)
  case fpImm => exact cov_fpMatch ctx _ (fun _ h => cov_fpImm ctx _ _ _ h)
  case fpCompare => exact cov_fpMatch ctx _ (fun _ h => cov_fpCompare ctx _ _ _ _ _ h)
  case fpCondSelect => exact cov_fpMatch ctx _ (fun _ h => cov_fpCondSelect ctx _ _ _ _ _ h)
  case simdImmShift => exact cov_simdImmShift ctx _ _ _ _ _ _ _
  case simdTwoRegMisc => exact cov_simdTwoRegMisc ctx _ _ _ _ _ _
  case simdPermute => exact cov_simdPermute ctx _ _ _ _ _ _
  case simdExt => exact cov_simdExt ctx _ _ _ _ _
  case simdDupScalar => exact cov_simdDupScalar ctx _ _ _
  all_goals exact trivial

/-- A failed vector evaluation reports zero in the scratch slot. Until its
guard runs, the symbolic result only represents successful evaluations. -/
private structure VectorSide where
  flow : FlowSide
  awaitingGuard : Bool := false

private def VectorRep (ρ : Env) (q : VectorSide) (m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State) : Prop :=
  if q.awaitingGuard then FlowRep ρ q.flow m ∨ m.reg .scratch = 0 else FlowRep ρ q.flow m

private def guardedOpaque : GuardedOp → Lowering.Op
  | .inl v => .opaque (.vector v) [.scratch] []
  | .inr m => .opaque (.mixed m) (.scratch :: (NoCompiler.ISA.AArch64.Lowering.writeSlot m.destination).toList) [.scratch]

private def guardedOpOf (op : Lowering.Op) : Option GuardedOp :=
  match op with
  | .opaque (.vector v) ds srcs =>
    if ds = [.scratch] ∧ srcs = [] then some (.inl v) else none
  | .opaque (.mixed m) ds srcs =>
    if ds = .scratch :: (NoCompiler.ISA.AArch64.Lowering.writeSlot m.destination).toList ∧ srcs = [.scratch] then some (.inr m) else none
  | _ => none

private def vectorGuard : NoCompiler.ISA.AArch64.Lowering.Cond := .eq (.reg .scratch) (.lit 1)

private def pendingStep (q : VectorSide) : Lowering.Op → Option VectorSide
  | .guard test => if test = vectorGuard then some { flow := q.flow } else none
  | _ => none

private def vectorFlow (ld : LdOp → Tm → Tm → Tm) :
    NoCompiler.Rel.Symbolic.MicroOp.Symbolic 64 NoCompiler.ISA.AArch64.Lowering.Slot Lowering.Opaque Tm VectorSide where
  step q op :=
    if q.awaitingGuard then pendingStep q op
    else
      match guardedOpOf op with
      | some v => (guardedStep q.flow v).map fun flow => { flow, awaitingGuard := true }
      | none => (flowStep ld q.flow op).map fun flow => { flow }
  cond q c := if q.awaitingGuard then none else (flow ld).cond q.flow c

private theorem guardedOp_eq {op : Lowering.Op} {v : GuardedOp}
    (h : guardedOpOf op = some v) : op = guardedOpaque v := by
  cases op <;> try cases h
  case «opaque» o ds srcs =>
    cases o <;> try cases h
    all_goals
      simp only [guardedOpOf] at h
      split at h
      · rename_i args
        obtain ⟨rfl, rfl⟩ := args
        cases h
        rfl
      · contradiction

private theorem vectorResult_sound {ρ : Env} {q q' : FlowSide} {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State}
    (h : FlowRep ρ q m) (hu : ρ.u = fpU) {op : NoCompiler.ISA.AArch64.Lowering.VectorOp} (hstep : vectorStep q op.val = some q') :
    let result := op.eval { m.aux with pstate := ⟨m.flags.n, m.flags.z, m.flags.c, m.flags.v⟩ }
    VectorRep ρ { flow := q', awaitingGuard := true }
      { m.setReg .scratch (if result.status = .Running then 1 else 0) with
        flags := NoCompiler.ISA.AArch64.Lowering.nzcv result.pstate
        aux := { m.aux with vregs := result.vregs, fpsr := result.fpsr, status := result.status } } := by
  let s := (byteView m).setPC 0
  let σ := { q.side with pc := some 0 }
  let out := op.eval { m.aux with pstate := ⟨m.flags.n, m.flags.z, m.flags.c, m.flags.v⟩ }
  have outEq : op.eval s = out := rfl
  have repr : Rep ρ σ s := rep_pc h.1 (some 0) 0 rfl
  change VectorRep ρ { flow := q', awaitingGuard := true }
      { m.setReg .scratch (if out.status = .Running then 1 else 0) with
        flags := NoCompiler.ISA.AArch64.Lowering.nzcv out.pstate
        aux := { m.aux with vregs := out.vregs, fpsr := out.fpsr, status := out.status } }
  by_cases hr : out.status = .Running
  · have runEq := NoCompiler.ISA.AArch64.Lowering.vector_result op s repr.2.1
    rw [outEq, ite_eq_left hr] at runEq
    have covered := vector_step_coverage (p := 0) ⟨fun _ _ _ => rfl, repr, rfl, hu⟩ op
    change (match step1 Tm.ld 0 op.val σ with
      | .next side => some (putTemp { q with side := { side with pc := q.side.pc } } .scratch none)
      | _ => none) = some q' at hstep
    split at hstep
    · rename_i side hside
      cases hstep
      rw [hside] at covered
      change Rep ρ side (NoCompiler.ISA.AArch64.exec op.val s) at covered
      rw [runEq] at covered
      simp only [VectorRep, hr, ↓reduceIte]
      apply Or.inl
      refine ⟨?_, (tempRep_put (d := .scratch) h rfl (by intros; contradiction)).2⟩
      obtain ⟨_, _, regs, flags, bytes, vectors⟩ := covered
      refine ⟨h.1.1, ?_, ?_, ?_, ?_, ?_⟩
      · simp [mach, byteView, Lowering.unview]
      · intro r hr
        simpa [mach, regN, hr, NoCompiler.ISA.AArch64.reg, Gen.get, Arm64.RegFile.read, byteView, Lowering.unview,
          NoCompiler.ISA.AArch64.Lowering.vectorResult, Arm64.State.advancePC, Arm64.State.setPC, MState.setReg, s, putTemp]
          using regs r hr
      · intro k hk hbool
        exact flags k hk hbool
      · exact bytes
      · exact vectors
    · contradiction
  · apply Or.inr
    simp [MState.setReg, hr]

private theorem mixed_step_coverage {ld : LdOp → Tm → Tm → Tm} {ρ : Env}
    {σ : Side} {s : Arm64.State} {p : Word} (ctx : Ctx ld ρ σ s p)
    (op : NoCompiler.ISA.AArch64.Lowering.MixedOp) (running : (NoCompiler.ISA.AArch64.exec op.val s).status = .Running) :
    Cov ρ (NoCompiler.ISA.AArch64.exec op.val s) (step1 ld p op.val σ) := by
  rcases op with ⟨i, hi⟩
  cases i <;> simp only [NoCompiler.ISA.AArch64.Lowering.mixedVector] at hi <;> try contradiction
  case fmovGprVec => exact cov_fmovGprVec ctx _ _ _ _ _ _
  case simdInsDup => exact cov_simdInsDup ctx _ _ _ _ _ _ running
  all_goals exact trivial

private theorem writeSlot_isScalar {r : Arm64.Reg} {d : NoCompiler.ISA.AArch64.Lowering.Slot}
    (h : NoCompiler.ISA.AArch64.Lowering.writeSlot r = some d) : isTemp d = false := by
  cases r with
  | xzr => contradiction
  | sp => cases h; rfl
  | gpr i =>
    simp only [NoCompiler.ISA.AArch64.Lowering.writeSlot] at h
    split at h
    · contradiction
    · cases h; rfl

private theorem unviewScalarWrite (m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State) (r : Arm64.Reg) (v : Word) :
    byteView (NoCompiler.ISA.AArch64.Lowering.put m r v) = (byteView m).writeReg64 r v := by
  cases r with
  | xzr => rfl
  | sp => rfl
  | gpr i =>
    by_cases nz : i = 31#5
    · subst i
      rfl
    · have compare : (i == 31#5) = false := by simpa
      simp [NoCompiler.ISA.AArch64.Lowering.put, NoCompiler.ISA.AArch64.Lowering.writeSlot, nz, byteView, Lowering.unview, MState.setReg,
        Arm64.State.writeReg64, Arm64.RegFile.write, compare]

private theorem mixedResult_sound {ρ : Env} {q q' : FlowSide} {m : MState 64 NoCompiler.ISA.AArch64.Lowering.Slot Arm64.State}
    (h : FlowRep ρ q m) (hu : ρ.u = fpU) {op : NoCompiler.ISA.AArch64.Lowering.MixedOp} (hstep : mixedStep q op = some q') :
    let result := op.eval { m.aux with pstate := ⟨m.flags.n, m.flags.z, m.flags.c, m.flags.v⟩ } (m.reg .scratch)
    VectorRep ρ { flow := q', awaitingGuard := true }
      { MState.setRegs m (.scratch :: (NoCompiler.ISA.AArch64.Lowering.writeSlot op.destination).toList)
          [if result.status = .Running then 1 else 0, result.readReg64 op.destination] with
        flags := NoCompiler.ISA.AArch64.Lowering.nzcv result.pstate
        aux := { m.aux with vregs := result.vregs, fpsr := result.fpsr, status := result.status } } := by
  simp only [mixedStep] at hstep
  split at hstep
  case isFalse => contradiction
  case isTrue sourceEq =>
    let s := (byteView m).setPC 0
    let side := { q.side with pc := some 0 }
    let out := op.eval { m.aux with pstate := ⟨m.flags.n, m.flags.z, m.flags.c, m.flags.v⟩ } (m.reg .scratch)
    have readArg := flowReg_sound h sourceEq
    simp only [BitVec.setWidth_eq] at readArg
    rw [rd64_W h.1] at readArg
    have argEq : s.readReg64 op.source = m.reg .scratch := by
      cases hs : op.source <;> simpa [s, hs, Arm64.State.readReg64, Arm64.State.setPC] using readArg
    have outEq : op.eval s (s.readReg64 op.source) = out := by rw [argEq]; rfl
    have repr : Rep ρ side s := rep_pc h.1 (some 0) 0 rfl
    let update := m.setReg .scratch (if out.status = .Running then 1 else 0)
    have regsEq : MState.setRegs m (.scratch :: (NoCompiler.ISA.AArch64.Lowering.writeSlot op.destination).toList)
        [if out.status = .Running then 1 else 0, out.readReg64 op.destination] =
        NoCompiler.ISA.AArch64.Lowering.put update op.destination (out.readReg64 op.destination) := by
      simp only [NoCompiler.ISA.AArch64.Lowering.put, MState.setRegs, update]
      cases NoCompiler.ISA.AArch64.Lowering.writeSlot op.destination <;> rfl
    let aux := { m.aux with vregs := out.vregs, fpsr := out.fpsr, status := out.status }
    let projected := { update with flags := NoCompiler.ISA.AArch64.Lowering.nzcv out.pstate, aux }
    let after := { MState.setRegs m (.scratch :: (NoCompiler.ISA.AArch64.Lowering.writeSlot op.destination).toList)
        [if out.status = .Running then 1 else 0, out.readReg64 op.destination] with
      flags := NoCompiler.ISA.AArch64.Lowering.nzcv out.pstate
      aux }
    change VectorRep ρ { flow := q', awaitingGuard := true } after
    have afterEq : after = NoCompiler.ISA.AArch64.Lowering.put projected op.destination (out.readReg64 op.destination) := by
      unfold after
      rw [regsEq]
      simp only [NoCompiler.ISA.AArch64.Lowering.put, projected]
      cases NoCompiler.ISA.AArch64.Lowering.writeSlot op.destination <;> rfl
    rw [afterEq]
    by_cases hr : out.status = .Running
    · have runEq := NoCompiler.ISA.AArch64.Lowering.mixed_result op s repr.2.1
      dsimp only at runEq
      rw [outEq, ite_eq_left hr] at runEq
      have live : (NoCompiler.ISA.AArch64.exec op.val s).status = .Running := by
        rw [runEq]
        exact hr
      have covered := mixed_step_coverage (p := 0) ⟨fun _ _ _ => rfl, repr, rfl, hu⟩ op live
      change (match step1 Tm.ld 0 op.val side with
        | .next result => some (putTemp { q with side := { result with pc := q.side.pc } } .scratch none)
        | _ => none) = some q' at hstep
      split at hstep
      · rename_i result hresult
        cases hstep
        rw [hresult] at covered
        change Rep ρ result (NoCompiler.ISA.AArch64.exec op.val s) at covered
        rw [runEq] at covered
        simp only [VectorRep, ↓reduceIte]
        apply Or.inl
        constructor
        · obtain ⟨_, _, regs, flags, bytes, vectors⟩ := covered
          simp only [putTemp]
          rw [unviewScalarWrite]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · cases op.destination <;> exact h.1.1
          · cases op.destination <;> simp [mach, projected, aux, byteView, Lowering.unview, Arm64.State.writeReg64] <;> exact hr
          · intro r hreg
            have eq := regs r hreg
            cases destEq : op.destination <;>
              simpa [destEq, mach, regN, hreg, NoCompiler.ISA.AArch64.reg, Gen.get, Arm64.RegFile.read, byteView, Lowering.unview,
                NoCompiler.ISA.AArch64.Lowering.mixedResult, NoCompiler.ISA.AArch64.Lowering.vectorResult, Arm64.State.advancePC, Arm64.State.setPC,
                MState.setReg, s, projected, aux, update, hr, Arm64.State.writeReg64, Arm64.RegFile.write] using eq
          · cases op.destination <;> exact flags
          · cases op.destination <;> exact bytes
          · cases op.destination <;> exact vectors
        · have temps : TempRep ρ (putTemp q .scratch none) update :=
            (tempRep_put (d := .scratch) h rfl (by intros; contradiction)).2
          unfold NoCompiler.ISA.AArch64.Lowering.put
          cases dst : NoCompiler.ISA.AArch64.Lowering.writeSlot op.destination with
          | none => exact temps
          | some d =>
            exact tempRep_setReg temps (writeSlot_isScalar dst) (out.readReg64 op.destination)
      · contradiction
    · apply Or.inr
      unfold NoCompiler.ISA.AArch64.Lowering.put
      cases dst : NoCompiler.ISA.AArch64.Lowering.writeSlot op.destination with
      | none => simp [MState.setReg, projected, update, hr]
      | some d =>
        have distinct : NoCompiler.ISA.AArch64.Lowering.Slot.scratch ≠ d := by
          rintro rfl
          exact Bool.noConfusion (writeSlot_isScalar dst)
        simp [MState.setReg, projected, update, hr, distinct]

private theorem vectorFlow_sound (ρ : Env) (ld : LdOp → Tm → Tm → Tm)
    (hld : ∀ op m a, (ld op m a).eval ρ = (Tm.ld op m a).eval ρ) (hu : ρ.u = fpU) :
    NoCompiler.Rel.Symbolic.MicroOp.Symbolic.Sound (vectorFlow ld) Lowering.sem (fun t => t.B ρ) (VectorRep ρ) where
  cond := by
    intro q c v m h hc
    change (if q.awaitingGuard then none else (flow ld).cond q.flow c) = some v at hc
    split at hc
    · contradiction
    · rename_i waiting
      exact (flow_sound ρ ld hld hu).cond (by simpa [VectorRep, waiting] using h) hc
  step := by
    intro q q' op m t es h hs hrun
    simp only [vectorFlow] at hs
    split at hs
    · rename_i waiting
      cases op <;> try contradiction
      case guard test =>
        simp only [pendingStep] at hs
        split at hs
        · rename_i guardEq
          subst test
          cases hs
          have waitingRep : FlowRep ρ q.flow m ∨ m.reg .scratch = 0 := by
            simpa [VectorRep, waiting] using h
          simp only [MOp.step, Prod.mk.injEq] at hrun
          split at hrun
          · rename_i marked
            have eq := Out.ok.inj hrun.1
            subst t
            rcases waitingRep with normal | fault
            · exact normal
            · simp [vectorGuard, CExp.eval, VExp.eval, fault] at marked
          · cases hrun.1
        · contradiction
    · rename_i notWaiting
      have normal : FlowRep ρ q.flow m := by simpa [VectorRep, notWaiting] using h
      split at hs
      · rename_i v hvec
        obtain ⟨result, hresult, rfl⟩ := Option.map_eq_some_iff.mp hs
        have raw := guardedOp_eq hvec
        subst op
        cases v with
        | inl v =>
          simp only [guardedOpaque, MOp.step, Lowering.sem, List.map_nil, MState.setRegs,
            Prod.mk.injEq, Out.ok.injEq] at hrun
          obtain ⟨rfl, _⟩ := hrun
          exact vectorResult_sound normal hu hresult
        | inr v =>
          simp only [guardedOpaque, MOp.step, Lowering.sem, List.map_cons, List.map_nil, List.headD_cons,
            Prod.mk.injEq, Out.ok.injEq] at hrun
          obtain ⟨rfl, _⟩ := hrun
          exact mixedResult_sound normal hu hresult
      · obtain ⟨result, hresult, rfl⟩ := Option.map_eq_some_iff.mp hs
        exact (flow_sound ρ ld hld hu).step normal hresult hrun

private def finish (q : VectorSide) : Option Side :=
  if q.awaitingGuard then none else some q.flow.side

private def layoutSlot (r : Nat) : Prop := 64 ≤ r ∧ (r - 64) % 17 = 0
  deriving Decidable

private def joinSlot (test : Tm) (yes no : Side) (r : Nat) : Tm :=
  let a := yes.regs r
  let b := no.regs r
  if layoutSlot r then a
  else if 32 ≤ r ∧ r < 39 then
    if a.isB && b.isB then asB (nfIte test a b) else unk
  else nfSel test a b

/-- Join data paths at the same PC, with a common memory and vector layout. -/
private def joinData (test : Tm) (yes no : Side) : Option Side :=
  if yes.pc = no.pc ∧ yes.mem = no.mem ∧
      (∀ j : Fin 32, esOf (yes.regs (vL j)) = esOf (no.regs (vL j))) then
    some { yes with regs := joinSlot test yes no }
  else none

private theorem joinData_sound {ρ : Env} {test : Tm} {yes no merged : Side} {s : Arm64.State}
    (joined : joinData test yes no = some merged)
    (repr : if test.B ρ then Rep ρ yes s else Rep ρ no s) : Rep ρ merged s := by
  unfold joinData at joined
  split at joined
  · rename_i same
    cases joined
    let side := if test.B ρ then yes else no
    have h : Rep ρ side s := by
      cases ht : test.B ρ <;> simpa [side, ht] using repr
    have pc : side.pc = yes.pc := by
      cases ht : test.B ρ <;> simp [side, ht, same.1]
    have mem : side.mem = yes.mem := by
      cases ht : test.B ρ <;> simp [side, ht, same.2.1]
    have layout (j : Nat) (hj : j < 32) :
        esOf (joinSlot test yes no (vL j)) = esOf (side.regs (vL j)) := by
      have index : layoutSlot (vL j) := by simp [layoutSlot, vL, Nat.mul_comm]
      have eq := same.2.2 ⟨j, hj⟩
      cases ht : test.B ρ <;> simp [joinSlot, index, side, ht, eq]
    have value (r : Nat) :
        (nfSel test (yes.regs r) (no.regs r)).W ρ = (side.regs r).W ρ := by
      cases ht : test.B ρ <;> simp [side, ht, W_nfSel]
    refine ⟨pc ▸ h.1, h.2.1, ?_, ?_, mem ▸ h.2.2.2.2.1, ?_⟩
    · intro r hr
      have index : ¬layoutSlot r := fun eq => by have := eq.1; omega
      have flag : ¬(32 ≤ r ∧ r < 39) := by omega
      simpa [Gen.get, hr, joinSlot, index, flag, value] using h.2.2.1 r hr
    · intro k hk
      change k < 7 at hk
      have index : ¬layoutSlot (32 + k) := fun eq => by have := eq.1; omega
      have flag : 32 ≤ 32 + k ∧ 32 + k < 39 := by omega
      change (joinSlot test yes no (32 + k)).isB = true →
        (joinSlot test yes no (32 + k)).B ρ = _
      simp only [joinSlot, index, flag, ite_false, Bool.and_eq_true]
      by_cases known : (yes.regs (32 + k)).isB = true ∧ (no.regs (32 + k)).isB = true
      · rw [ite_eq_left known]
        intro _
        have hb := h.2.2.2.1 k hk
        change (side.regs (32 + k)).isB = true → (side.regs (32 + k)).B ρ = _ at hb
        cases ht : test.B ρ
        · simpa [side, ht] using hb (by simpa [side, ht] using known.2)
        · simpa [side, ht] using hb (by simpa [side, ht] using known.1)
      · rw [ite_eq_right known]
        intro impossible
        contradiction
    · change VRep ρ (joinSlot test yes no) s
      intro j hj i hi
      have size := layout j hj
      rw [size] at hi ⊢
      have ilt : i < 16 := by
        have he := esOf_ok (side.regs (vL j))
        rcases okE_cases he with he | he | he | he <;> rw [he] at hi <;> omega
      have index : ¬layoutSlot (vS j i) := by
        simp only [layoutSlot, vS]
        have mod : (64 + 17 * j + 1 + i - 64) % 17 = 1 + i := by omega
        rw [mod]
        omega
      have flag : ¬(32 ≤ vS j i ∧ vS j i < 39) := by unfold vS; omega
      simpa [joinSlot, index, flag, value] using h.vrep j hj i hi
  · contradiction

private def joinResult : Res → Res
  | .fork c yes no =>
    match joinData c yes no with
    | some next => .next next
    | none => .fork c yes no
  | result => result

private theorem joinResult_sound {ρ : Env} {s : Arm64.State} {result : Res}
    (h : Gen.Covers mach 30 ρ s result) : Gen.Covers mach 30 ρ s (joinResult result) := by
  cases result <;> try exact h
  case fork c yes no =>
    cases hj : joinData c yes no with
    | none => simpa only [joinResult, hj] using h
    | some merged =>
      simp only [joinResult, hj, Gen.Covers]
      apply joinData_sound hj
      rcases h with ⟨ht, hy⟩ | ⟨hf, hn⟩
      · simp [ht, hy]
      · simp [hf, hn]

private def joinConditional (i : Arm64.Instr ⊕ NoCompiler.ISA.AArch64.Ext.Instr) (result : Res) : Res :=
  match i with
  | .inl (.condSelect ..) | .inl (.condCompareReg ..) | .inl (.condCompareImm ..) =>
    joinResult result
  | _ => result

private theorem joinConditional_sound {ρ : Env} {s : Arm64.State}
    (i : Arm64.Instr ⊕ NoCompiler.ISA.AArch64.Ext.Instr) {result : Res}
    (h : Gen.Covers mach 30 ρ s result) : Gen.Covers mach 30 ρ s (joinConditional i result) := by
  cases i with
  | inr _ => exact h
  | inl i =>
    cases i
    case condSelect | condCompareReg | condCompareImm => exact joinResult_sound h
    all_goals exact h

/-- Symbolically run a lowered AArch64 instruction or extension. -/
def symViaLowering (ld : LdOp → Tm → Tm → Tm) (i : Arm64.Instr ⊕ NoCompiler.ISA.AArch64.Ext.Instr) (q : Side) : Res :=
  joinConditional i ((NoCompiler.Rel.Symbolic.MicroOp.sym NoCompiler.ISA.AArch64.Lowering.isaAll (vectorFlow ld) 32 i { flow := { side := q } }).finish finish)

theorem symViaLowering_sound {ρ : Env} {q : Side} {i : Arm64.Instr ⊕ NoCompiler.ISA.AArch64.Ext.Instr} {s t : Arm64.State}
    {ld : LdOp → Tm → Tm → Tm}
    (hld : ∀ op m a, (ld op m a).eval ρ = (Tm.ld op m a).eval ρ)
    (hu : ρ.u = fpU) (h : Rep ρ q s) (hex : NoCompiler.ISA.AArch64.Lowering.isaAll.exec i s = some t) :
    NoCompiler.Rel.Gen.Covers mach 30 ρ t (symViaLowering ld i q) := by
  have initial : VectorRep ρ { flow := { side := q } } (Lowering.view s) :=
    ⟨(atView ρ q s).2 h, by
      constructor <;> intro _ _ _ absent <;> cases absent⟩
  have result := NoCompiler.Rel.Symbolic.MicroOp.sym_sound NoCompiler.ISA.AArch64.Lowering.isaAll (vectorFlow ld) (vectorFlow_sound ρ ld hld hu) 32 initial hex
  apply joinConditional_sound
  apply NoCompiler.Rel.Symbolic.MicroOp.Result.covers_finish mach (finish := finish) _ result
  intro q side hq hfinish
  unfold finish at hfinish
  split at hfinish
  · contradiction
  · rename_i good
    cases hfinish
    change VectorRep ρ q (Lowering.view t) at hq
    have normal : FlowRep ρ q.flow (Lowering.view t) := by simpa [VectorRep, good] using hq
    exact (atView ρ q.flow.side t).1 normal.1

end NoCompiler.ISA.AArch64.Rel
