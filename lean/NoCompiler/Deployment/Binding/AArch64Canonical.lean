import NoCompiler.Deployment.Binding.ObjectCode
import NoCompiler.ISA.AArch64.Rel.Leaf

/-! Place a canonical AArch64 relational proof of a register and branch region. -/
namespace NoCompiler.Deployment.Binding.AArch64Canonical
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

open NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel

inductive Safe : Arm64.Instr → Type
  | imm : Safe (.addSubImm w op rd rn imm shift)
  | shift : Safe (.logicalShift w op rd rn rm kind amount)
  | wide : Safe (.moveWide w op rd imm hw)
  | branch : Safe (.b off)
  | cond : Safe (.bCond cc off)
  | compare : Safe (.cbz w nonzero r off)
  | nop : Safe .nop

def safe : (i : Arm64.Instr) → Option (Safe i)
  | .addSubImm .. => some .imm
  | .logicalShift .. => some .shift
  | .moveWide .. => some .wide
  | .b .. => some .branch
  | .bCond .. => some .cond
  | .cbz .. => some .compare
  | .nop => some .nop
  | _ => none

def checkedWords (ws : Array (BitVec 32)) : Bool :=
  ws.all fun w => (Arm64.decode w).any fun i => (safe i).isSome

def shiftPc (d : Word) (s : Arm64.State) : Arm64.State :=
  s.setPC (s.pc + d)

private theorem readShift (d : Word) (s : Arm64.State) (w : Arm64.Width) (r : Arm64.Reg) :
    (shiftPc d s).readReg w r = s.readReg w r := by cases w <;> cases r <;> rfl

private theorem writeShift (d : Word) (s : Arm64.State) (w : Arm64.Width) (r : Arm64.Reg) (v : Word) :
    (shiftPc d s).writeReg w r v = shiftPc d (s.writeReg w r v) := by
  cases w <;> cases r <;> rfl

private theorem pstateShift (d : Word) (s : Arm64.State) :
    (shiftPc d s).pstate = s.pstate := rfl

private theorem flagShift (d : Word) (s : Arm64.State) (ps : Arm64.PState) :
    (shiftPc d s).setPState ps = shiftPc d (s.setPState ps) := rfl

private theorem advanceShift (d : Word) (s : Arm64.State) :
    (shiftPc d s).advancePC = shiftPc d s.advancePC := by
  unfold shiftPc Arm64.State.advancePC Arm64.State.setPC
  congr 1
  bv_omega

private theorem branchShift (d : Word) (s : Arm64.State) (off : Word) :
    (shiftPc d s).setPC ((shiftPc d s).pc + off) = shiftPc d (s.setPC (s.pc + off)) := by
  unfold shiftPc Arm64.State.setPC
  congr 1
  bv_omega

private theorem execShift (d : Word) (s : Arm64.State) {i : Arm64.Instr}
    (ok : Safe i) : exec i (shiftPc d s) = shiftPc d (exec i s) := by
  cases ok
  all_goals
    simp only [exec, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execMoveWide,
      Arm64.execLogicalShift, readShift, writeShift, pstateShift, flagShift,
      advanceShift, branchShift, apply_ite]
  all_goals split <;> first | rfl | simp_all only [advanceShift, ite_eq_left]
  all_goals split <;> first | rfl | trivial

private theorem allowed {P : Perm} {i : Arm64.Instr} (ok : Safe i) (s : Arm64.State) :
    InstrOk P i s := by
  cases ok <;> exact True.intro

private theorem wordSafe {base : Word} {ws : Array (BitVec 32)} {p : Word} {w : BitVec 32}
    (ok : checkedWords ws = true) (fetched : (⟨base, ws⟩ : Code).fetch p = some w) :
    ∃ i, Arm64.decode w = some i ∧ Nonempty (Safe i) := by
  unfold Code.fetch at fetched
  dsimp only at fetched
  split at fetched
  · have bounded : (p-base).toNat / 4 < ws.size := by
      by_cases h : (p-base).toNat / 4 < ws.size
      · exact h
      · rw [Array.getElem?_eq_none (Nat.le_of_not_gt h)] at fetched
        contradiction
    have wit := Array.all_eq_true.mp ok _ bounded
    rw [Array.getElem?_eq_getElem bounded] at fetched
    rw [Option.some.inj fetched] at wit
    cases h : Arm64.decode w with
    | none => rw [h] at wit; contradiction
    | some i =>
      rw [h] at wit
      change (safe i).isSome = true at wit
      cases known : safe i with
      | none => rw [known] at wit; contradiction
      | some ok => exact ⟨i, rfl, ⟨ok⟩⟩
  · contradiction

private theorem fetchShift (base d : Word) (ws : Array (BitVec 32)) (p : Word) :
    (⟨base + d, ws⟩ : Code).fetch (p + d) = (⟨base, ws⟩ : Code).fetch p := by
  have diff : p + d - (base + d) = p - base := by bv_omega
  simp [Code.fetch, diff, -BitVec.toNat_sub]

private theorem stepShift {base d : Word} {ws : Array (BitVec 32)} {s t : Arm64.State}
    (ok : checkedWords ws = true) (step : Step ⟨base, ws⟩ .top s t) :
    Step ⟨base+d, ws⟩ .top (shiftPc d s) (shiftPc d t) := by
  have checkedAt (p : Word) :
      ∀ w, (⟨base,ws⟩ : Code).fetch p = some w →
        ∃ j, Arm64.decode w = some j ∧ Nonempty (Safe j) :=
    fun _ hf => wordSafe ok hf
  cases step with
  | @exec i live hdec perm running =>
    have valid : Nonempty (Safe i) := by
      unfold instrAt at hdec
      cases h : (⟨base, ws⟩ : Code).fetch s.pc with
      | none => simp [h] at hdec
      | some w =>
        obtain ⟨_, decoded, good⟩ := checkedAt s.pc w h
        rw [h] at hdec
        change Arm64.decode w = some i at hdec
        cases Option.some.inj (hdec.symm.trans decoded)
        exact good
    obtain ⟨valid⟩ := valid
    have rewritten := execShift d s valid
    have next : Step ⟨base+d, ws⟩ .top (shiftPc d s) (exec i (shiftPc d s)) := by
      refine .exec live ?_ (allowed valid _) ?_
      · change ((⟨base+d, ws⟩ : Code).fetch (s.pc+d)).bind Arm64.decode = some i
        rw [fetchShift]
        exact hdec
      · rw [rewritten]
        exact running
    exact rewritten ▸ next
  | @ext i live hdec perm running =>
    unfold extAt at hdec
    cases h : (⟨base, ws⟩ : Code).fetch s.pc with
    | none => simp [h] at hdec
    | some w =>
      obtain ⟨j, decoded, _⟩ := checkedAt s.pc w h
      simp [h, decodeAll, decoded] at hdec
  | svc live hdec perm returned =>
    unfold instrAt at hdec
    cases h : (⟨base, ws⟩ : Code).fetch s.pc with
    | none => simp [h] at hdec
    | some w =>
      obtain ⟨j, decoded, good⟩ := checkedAt s.pc w h
      rw [h] at hdec
      change Arm64.decode w = some (.system false 0#16) at hdec
      cases Option.some.inj (hdec.symm.trans decoded)
      obtain ⟨bad⟩ := good
      cases bad

def dom (base : Word) (ws : Array (BitVec 32)) : Dom := [(base, ws.size * 4)]

private theorem domShift (base d : Word) (ws : Array (BitVec 32)) (q : Arm64.State) :
    InD (dom (base+d) ws) (shiftPc d q) ↔ InD (dom base ws) q := by
  have diff : q.pc+d-(base+d) = q.pc-base := by bv_omega
  simp [InD, dom, shiftPc, Arm64.State.setPC, NoCompiler.Machine.Dom.mem, diff, -BitVec.toNat_sub]

theorem runShift {base d : Word} {ws : Array (BitVec 32)} {s t : Arm64.State}
    (ok : checkedWords ws = true) (run : Run ⟨base, ws⟩ (dom base ws) s t) :
    Run ⟨base+d, ws⟩ (dom (base+d) ws) (shiftPc d s) (shiftPc d t) := by
  induction run with
  | done done => exact .done fun inside => done ((domShift base d ws _).mp inside)
  | step active step _ tail =>
    exact .step ((domShift base d ws _).mpr active) (stepShift ok step) tail

private theorem execPreservesVector {i : Arm64.Instr} (ok : Safe i) (s : Arm64.State) :
    (exec i s).vregs = s.vregs ∧ (exec i s).fpsr = s.fpsr := by
  cases ok
  all_goals
    simp only [exec, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execMoveWide,
      Arm64.execLogicalShift]
    repeat' (first | rfl | exact ⟨rfl, rfl⟩ | split)

private theorem stepPreservesVector {base : Word} {ws : Array (BitVec 32)} {s t : Arm64.State}
    (ok : checkedWords ws = true) (step : Step ⟨base, ws⟩ .top s t) :
    t.vregs = s.vregs ∧ t.fpsr = s.fpsr := by
  have checkedAt : ∀ w, (⟨base, ws⟩ : Code).fetch s.pc = some w →
      ∃ i, Arm64.decode w = some i ∧ Nonempty (Safe i) := fun _ h => wordSafe ok h
  cases step with
  | @exec i _ atPc _ _ =>
    unfold instrAt at atPc
    cases fetched : (⟨base, ws⟩ : Code).fetch s.pc with
    | none => simp [fetched] at atPc
    | some w =>
      obtain ⟨j, decoded, ⟨safe⟩⟩ := checkedAt w fetched
      simp only [fetched, Option.bind_some, decoded, Option.some.injEq] at atPc
      cases atPc
      exact execPreservesVector safe s
  | ext _ atPc _ _ =>
    unfold extAt at atPc
    cases fetched : (⟨base, ws⟩ : Code).fetch s.pc with
    | none => simp [fetched] at atPc
    | some w =>
      obtain ⟨_, decoded, _⟩ := checkedAt w fetched
      simp [fetched, decodeAll, decoded] at atPc
  | svc _ atPc _ _ =>
    unfold instrAt at atPc
    cases fetched : (⟨base, ws⟩ : Code).fetch s.pc with
    | none => simp [fetched] at atPc
    | some w =>
      obtain ⟨_, decoded, ⟨safe⟩⟩ := checkedAt w fetched
      simp only [fetched, Option.bind_some, decoded, Option.some.injEq] at atPc
      cases atPc
      cases safe

/-- A checked canonical region uses only instructions that preserve all SIMD registers and FPSR. -/
theorem runPreservesVector {base : Word} {ws : Array (BitVec 32)} {s t : Arm64.State}
    (ok : checkedWords ws = true) (run : Run ⟨base, ws⟩ (dom base ws) s t) :
    t.vregs = s.vregs ∧ t.fpsr = s.fpsr := by
  induction run with
  | done => exact ⟨rfl, rfl⟩
  | step _ step _ ih =>
    obtain ⟨v, f⟩ := stepPreservesVector ok step
    exact ⟨ih.1.trans v, ih.2.trans f⟩

/-- Transport the canonical checker result together with its entry and observation. -/
theorem placed {wl wr : Array (BitVec 32)} {pre : Arm64.State → Prop} {obs : Obs}
    (base : Word) (okL : checkedWords wl = true) (okR : checkedWords wr = true)
    (canonical : PartialEquiv ⟨0, wl⟩ (dom 0 wl) 0 ⟨0, wr⟩ (dom 0 wr) 0 pre obs)
    (s l r : Arm64.State) (entry : s.pc = base)
    (relEntry : RelEntry (dom 0 wl) (dom 0 wr) (shiftPc (-base) s))
    (hp : pre (shiftPc (-base) s))
    (left : Run ⟨base, wl⟩ (dom base wl) s l)
    (right : Run ⟨base, wr⟩ (dom base wr) s r) :
    obs.Eq s l r := by
  have zero : base + -base = 0 := by bv_omega
  have pc0 : (shiftPc (-base) s).pc = 0 := by simp [shiftPc, Arm64.State.setPC, entry, zero]
  have rightEntry : (shiftPc (-base) s).setPC 0 = shiftPc (-base) s := by
    simp [shiftPc, Arm64.State.setPC, entry, zero]
  have l0 := runShift (d := -base) okL left
  have r0 := runShift (d := -base) okR right
  rw [zero] at l0 r0
  have result := canonical _ _ _ ⟨pc0, relEntry, hp⟩ l0 (rightEntry.symm ▸ r0)
  obtain ⟨pc, status, regs, mem⟩ := result
  refine ⟨?_, status, regs, mem⟩
  change l.pc + -base = r.pc + -base at pc
  bv_omega

def returnInstr : Arm64.Instr := .ret Arm64.Reg.lr

private def returnWitness : (i : Arm64.Instr) → Option (PLift (i = returnInstr))
  | .ret rn => if h : rn = Arm64.Reg.lr then some ⟨congrArg Arm64.Instr.ret h⟩ else none
  | _ => none

private def keepsLink : Arm64.Instr → Bool
  | .addSubImm _ _ rd .. | .logicalShift _ _ rd .. | .moveWide _ _ rd .. => decide (rd ≠ Arm64.Reg.lr)
  | _ => true

private def stays (length : Nat) (offset : Word) (i : Arm64.Instr) : Bool :=
  let inside (q : Word) := decide (q.toNat < length)
  match i with
  | .b off => inside (offset + off)
  | .bCond _ off | .cbz _ _ _ off => inside (offset + off) && inside (offset + 4#64)
  | _ => inside (offset + 4#64)

private def nonSystem : Arm64.Instr → Bool
  | .system .. => false
  | _ => true

private def returningCheck (length index : Nat) (i : Arm64.Instr) : Bool :=
  nonSystem i && ((returnWitness i).isSome || ((safe i).isSome && keepsLink i &&
    stays length (BitVec.ofNat 64 (index * 4)) i))

/-- Discharge the static local-edge and link-register checks for an AArch64 leaf. -/
def checkedReturns (ws : Array (BitVec 32)) : Bool :=
  (List.range ws.size).all fun k => (ws[k]?.bind Arm64.decode).any (returningCheck (ws.size * 4) k)

private theorem checkedReturnWord {base : Word} {ws : Array (BitVec 32)} {p : Word} {w : BitVec 32}
    (ok : checkedReturns ws = true) (fetched : (⟨base, ws⟩ : Code).fetch p = some w) :
    ∃ i, Arm64.decode w = some i ∧ nonSystem i = true ∧
      ((returnWitness i).isSome || ((safe i).isSome && keepsLink i &&
        stays (ws.size * 4) (p-base) i)) = true := by
  unfold Code.fetch at fetched
  dsimp only at fetched
  split at fetched
  · rename_i alignedPc
    have bounded : (p-base).toNat / 4 < ws.size := by
      by_cases h : (p-base).toNat / 4 < ws.size
      · exact h
      · rw [Array.getElem?_eq_none (Nat.le_of_not_gt h)] at fetched
        contradiction
    have wit := List.all_eq_true.mp ok _ (List.mem_range.mpr bounded)
    change (ws[(p-base).toNat / 4]?.bind Arm64.decode).any _ = true at wit
    rw [fetched] at wit
    have off : BitVec.ofNat 64 ((p-base).toNat / 4 * 4) = p-base := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      have info : (p-base).toNat < 2^64 := BitVec.isLt _
      omega
    cases h : Arm64.decode w with
    | none =>
      change (Arm64.decode w).any _ = true at wit
      rw [h] at wit
      contradiction
    | some i =>
      change (Arm64.decode w).any _ = true at wit
      rw [h] at wit
      exact ⟨i, rfl, by simpa only [Option.any_some, returningCheck, off, Bool.and_eq_true] using wit⟩
  · contradiction

private theorem relativePc {base : Word} {ws : Array (BitVec 32)} {s : Arm64.State}
    {i : Arm64.Instr} (valid : Safe i) (inside : stays (ws.size * 4) (s.pc - base) i = true) :
    (dom base ws).mem (exec i s).pc := by
  have rel (x : Word) : s.pc+x-base = s.pc-base+x := by bv_omega
  have pcWrite (w : Arm64.Width) (r : Arm64.Reg) (v : Word) :
      (s.writeReg w r v).pc = s.pc := by cases w <;> cases r <;> rfl
  have goal : ((exec i s).pc - base).toNat < ws.size * 4 := by
    cases valid <;>
      simp only [exec, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLogicalShift,
        Arm64.execMoveWide] <;>
      simp only [stays, Bool.and_eq_true, decide_eq_true_eq] at inside
    case cond cc off =>
      by_cases h : Arm64.ConditionHolds cc s.pstate = true <;>
        simp only [h, ite_eq_left, ite_eq_right, Bool.false_eq_true, if_false,
          Arm64.State.setPC, Arm64.State.advancePC, rel] <;>
        first | exact inside.1 | exact inside.2
    case compare w nz r off =>
      cases nz <;> by_cases h : s.readReg w r = 0#64 <;>
        simp [h, Arm64.State.setPC, Arm64.State.advancePC, rel, -BitVec.toNat_sub] <;>
        first | exact inside.1 | exact inside.2
    all_goals first
      | simpa only [Arm64.State.advancePC, pcWrite, rel] using inside
      | simpa only [Arm64.State.setPC, rel] using inside
      | split <;> simpa only [Arm64.State.setPState, Arm64.State.advancePC, pcWrite, rel] using inside
  simpa only [dom, NoCompiler.Machine.Dom.mem, List.any_cons, List.any_nil,
    Bool.or_false, decide_eq_true_eq] using goal

private theorem keepReturnRegister {i : Arm64.Instr} (s : Arm64.State)
    (valid : Safe i) (kept : keepsLink i = true) :
    NoCompiler.ISA.AArch64.reg (exec i s) Reg.x30 = NoCompiler.ISA.AArch64.reg s Reg.x30 := by
  have write (w : Arm64.Width) (r : Arm64.Reg) (v : Word) (h : r ≠ Arm64.Reg.lr) :
      NoCompiler.ISA.AArch64.reg (s.writeReg w r v) Reg.x30 = NoCompiler.ISA.AArch64.reg s Reg.x30 := by
    cases r with
    | gpr idx =>
      have index : 30#5 ≠ idx := fun equal => h (congrArg Arm64.Reg.gpr equal.symm)
      cases w <;> by_cases h31 : idx = 31#5 <;>
        simp [Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.RegFile.write,
          NoCompiler.ISA.AArch64.reg, Reg.x30, Arm64.RegFile.read, index, h31]
    | sp => cases w <;> rfl
    | xzr => cases w <;> rfl
  cases valid <;>
    simp only [exec, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLogicalShift,
      Arm64.execMoveWide] <;> simp only [keepsLink, decide_eq_true_eq] at kept
  case cond cc off =>
    by_cases h : Arm64.ConditionHolds cc s.pstate = true <;>
      simp only [h, ite_eq_left, ite_eq_right] <;> rfl
  case compare w nz r off =>
    cases nz <;> by_cases h : s.readReg w r = 0#64 <;> simp [h] <;> rfl
  all_goals first | rfl | exact write _ _ _ kept | split <;> exact write _ _ _ kept

private theorem returnExec (s : Arm64.State) :
    exec returnInstr s = s.setPC (NoCompiler.ISA.AArch64.reg s Reg.x30) := by rfl

private theorem classify {base : Word} {ws : Array (BitVec 32)} {s : Arm64.State}
    (checked : checkedReturns ws = true) {i : Arm64.Instr} (h : instrAt ⟨base, ws⟩ s.pc = some i) :
      nonSystem i = true ∧
      ((returnWitness i).isSome || ((safe i).isSome && keepsLink i &&
        stays (ws.size * 4) (s.pc-base) i)) = true := by
    unfold instrAt at h
    cases wfound : (⟨base, ws⟩ : Code).fetch s.pc with
    | none => simp [wfound] at h
    | some w =>
      obtain ⟨j, jfound, valid⟩ := checkedReturnWord checked wfound
      rw [wfound] at h
      change Arm64.decode w = some i at h
      cases Option.some.inj (jfound.symm.trans h)
      exact valid

set_option maxHeartbeats 350000 in
private theorem returningStep {P : Perm} (dest : Word) {base : Word} {ws : Array (BitVec 32)} {s t : Arm64.State}
    (checked : checkedReturns ws = true) (one : Step ⟨base, ws⟩ .top s t) :
    (t.pc = NoCompiler.ISA.AArch64.reg s Reg.x30 ∧
      Step ⟨dest, ws⟩ P (shiftPc (dest - base) s) t) ∨
    (InD (dom base ws) t ∧ NoCompiler.ISA.AArch64.reg t Reg.x30 = NoCompiler.ISA.AArch64.reg s Reg.x30 ∧
      Step ⟨dest, ws⟩ P (shiftPc (dest - base) s) (shiftPc (dest - base) t)) := by
  have zero : base + (dest - base) = dest := by bv_omega
  have fetch {i : Arm64.Instr} (h : instrAt ⟨base, ws⟩ s.pc = some i) :
      instrAt ⟨dest, ws⟩ (shiftPc (dest - base) s).pc = some i := by
    unfold instrAt at h ⊢
    change ((⟨dest, ws⟩ : Code).fetch (s.pc + (dest - base))).bind Arm64.decode = some i
    have bound := fetchShift base (dest - base) ws s.pc
    rw [zero] at bound
    rw [bound]
    exact h
  cases one with
  | @exec i alive decoded permitted ran =>
    have verified := (classify (s := s) checked decoded).2
    rcases Bool.or_eq_true_iff.mp verified with hret | hregular
    · obtain ⟨⟨h⟩, _⟩ := Option.isSome_iff_exists.mp hret
      rw [h] at ran decoded ⊢
      refine .inl ⟨?_, ?_⟩
      · rw [returnExec]
        rfl
      · have same : exec returnInstr (shiftPc (dest - base) s) = exec returnInstr s := by
          rw [returnExec, returnExec]
          rfl
        let shifted := shiftPc (dest - base) s
        have next : Step ⟨dest, ws⟩ P shifted (exec returnInstr shifted) :=
          .exec (i := returnInstr) alive (fetch decoded) trivial (same.symm ▸ ran)
        exact same ▸ next
    · have both := Bool.and_eq_true_iff.mp hregular
      obtain ⟨safeI, noLink⟩ := Bool.and_eq_true_iff.mp both.1
      cases h : safe i with
      | none => rw [h] at safeI; contradiction
      | some valid =>
        have nextInside : InD (dom base ws) (exec i s) :=
          ⟨relativePc valid both.2, ran⟩
        have same := execShift (dest - base) s valid
        have next : Step ⟨dest, ws⟩ P (shiftPc (dest - base) s) (exec i (shiftPc (dest - base) s)) :=
          .exec (i := i) alive (fetch decoded) (allowed valid _) (same.symm ▸ ran)
        exact .inr ⟨nextInside, keepReturnRegister s valid noLink, same ▸ next⟩
  | @ext i alive decoded permitted ran =>
    unfold extAt at decoded
    cases wfound : (⟨base, ws⟩ : Code).fetch s.pc with
    | none => simp [wfound] at decoded
    | some w =>
      obtain ⟨j, known, _⟩ := checkedReturnWord checked wfound
      rw [wfound] at decoded
      change (match decodeAll w with | some (.inr i) => some i | _ => none) = _ at decoded
      simp only [decodeAll, known] at decoded
      contradiction
  | svc alive decoded permitted returned =>
    have invalid := (classify (s := s) (i := .system false 0#16) checked decoded).1
    change false = true at invalid
    contradiction

theorem returningRunPerm (P : Perm) (dest : Word) {base : Word} {ws : Array (BitVec 32)} {s t : Arm64.State}
    (checked : checkedReturns ws = true) (inside : InD (dom base ws) s)
    (outside : ¬ (dom base ws).mem (NoCompiler.ISA.AArch64.reg s Reg.x30))
    (outsideDest : ¬ (dom dest ws).mem (NoCompiler.ISA.AArch64.reg s Reg.x30))
    (run : Run ⟨base, ws⟩ (dom base ws) s t) :
    Core.Run (Step ⟨dest, ws⟩ P) (InD (dom dest ws)) (shiftPc (dest - base) s) t := by
  have zero : base + (dest - base) = dest := by bv_omega
  induction run with
  | done done => exact False.elim (done inside)
  | @step s u t active one tail transfer =>
    have activeDest : InD (dom dest ws) (shiftPc (dest - base) s) :=
      by simpa only [zero] using (domShift base (dest - base) ws _).mpr active
    rcases returningStep (P := P) dest checked one with ⟨pc, step⟩ | ⟨next, link, step⟩
    · cases tail with
      | done _ =>
        exact .step activeDest step (.done fun active' => outsideDest (pc ▸ active'.1))
      | step active' _ _ => exact False.elim (outside (pc ▸ active'.1))
    · exact .step activeDest step (transfer next (link ▸ outside) (link ▸ outsideDest))

theorem returningRun (dest : Word) {base : Word} {ws : Array (BitVec 32)} {s t : Arm64.State}
    (checked : checkedReturns ws = true) (inside : InD (dom base ws) s)
    (outside : ¬ (dom base ws).mem (NoCompiler.ISA.AArch64.reg s Reg.x30))
    (outsideDest : ¬ (dom dest ws).mem (NoCompiler.ISA.AArch64.reg s Reg.x30))
    (run : Run ⟨base, ws⟩ (dom base ws) s t) :
    Run ⟨dest, ws⟩ (dom dest ws) (shiftPc (dest - base) s) t :=
  returningRunPerm .top dest checked inside outside outsideDest run

theorem placedReturns {wl wr : Array (BitVec 32)} {pre : Arm64.State → Prop} {obs : Obs}
    (base : Word) (okL : checkedReturns wl = true) (okR : checkedReturns wr = true)
    (nonemptyL : 0 < wl.size) (nonemptyR : 0 < wr.size)
    (canonical : PartialEquiv ⟨0, wl⟩ (dom 0 wl) 0 ⟨0, wr⟩ (dom 0 wr) 0 pre obs)
    (s l r : Arm64.State) (entry : s.pc = base)
    (relEntry : RelEntry (dom 0 wl) (dom 0 wr) (shiftPc (-base) s))
    (retL : ¬ (dom base wl).mem (NoCompiler.ISA.AArch64.reg s Reg.x30))
    (retR : ¬ (dom base wr).mem (NoCompiler.ISA.AArch64.reg s Reg.x30))
    (hp : pre (shiftPc (-base) s))
    (left : Run ⟨base, wl⟩ (dom base wl) s l)
    (right : Run ⟨base, wr⟩ (dom base wr) s r) : obs.Eq s l r := by
  have zero : base + -base = 0 := by bv_omega
  have pc0 : (shiftPc (-base) s).pc = 0 := by simp [shiftPc, Arm64.State.setPC, entry, zero]
  have rightEntry : (shiftPc (-base) s).setPC 0 = shiftPc (-base) s := by
    simp [shiftPc, Arm64.State.setPC, entry, zero]
  have insideL : (dom base wl).mem s.pc := by
    simp [entry, dom, NoCompiler.Machine.Dom.mem, nonemptyL, -BitVec.toNat_sub]
  have insideR : (dom base wr).mem s.pc := by
    simp [entry, dom, NoCompiler.Machine.Dom.mem, nonemptyR, -BitVec.toNat_sub]
  have l0 := returningRun 0 okL ⟨insideL, relEntry.live⟩ retL relEntry.retL left
  have r0 := returningRun 0 okR ⟨insideR, relEntry.live⟩ retR relEntry.retR right
  rw [show (0 : Word) - base = -base by bv_omega] at l0 r0
  exact canonical (shiftPc (-base) s) l r ⟨pc0, relEntry, hp⟩ l0 (rightEntry.symm ▸ r0)


private theorem toCanonical {w : Array (BitVec 32)} {a src : Word} {s t : Arm64.State}
    (ok : checkedReturns w = true) (nonempty : 0 < w.size)
    (pc : s.pc = a) (live : s.status = .Running)
    (ret : ¬ (dom a w).mem (NoCompiler.ISA.AArch64.reg s Reg.x30))
    (retSource : ¬ (dom src w).mem (NoCompiler.ISA.AArch64.reg s Reg.x30))
    (run : Run ⟨a, w⟩ (dom a w) s t) : Run ⟨src, w⟩ (dom src w) (s.setPC src) t := by
  have inside : (dom a w).mem s.pc := by
    simp [pc, dom, NoCompiler.Machine.Dom.mem, nonempty, -BitVec.toNat_sub]
  have left := returningRun src ok ⟨inside, live⟩ ret retSource run
  have shift : shiftPc (src - a) s = s.setPC src := by
    simp [shiftPc, Arm64.State.setPC, pc]; bv_omega
  exact shift ▸ left

def PlacedEquivalence (wl wr : Array (BitVec 32)) (a b : Word) (srcL srcR : Word := 0) : Prop :=
  ∀ s l r : Arm64.State, s.pc = a → RelEntry (dom a wl) (dom b wr) s →
    RelEntry (dom srcL wl) (dom srcR wr) (s.setPC srcL) →
    Run ⟨a, wl⟩ (dom a wl) s l → Run ⟨b, wr⟩ (dom b wr) (s.setPC b) r →
    ExactVec.ObsEq ExactVec.fixedObs ExactVec.allHalves (s.setPC srcL) l r

theorem placeEquivalence {wl wr : Array (BitVec 32)} {srcL srcR : Word}
    (okL : checkedReturns wl = true) (okR : checkedReturns wr = true)
    (hl : 0 < wl.size) (hr : 0 < wr.size)
    (canonical : ExactVec.FixedEquivalence ⟨srcL, wl⟩ (dom srcL wl) srcL ⟨srcR, wr⟩ (dom srcR wr) srcR)
    (a b : Word) : PlacedEquivalence wl wr a b srcL srcR := by
  intro s l r pc entry source left right
  exact canonical (s.setPC srcL) l r ⟨rfl, source⟩
    (toCanonical okL hl pc entry.live entry.retL source.retL left)
    (toCanonical (s := s.setPC b) okR hr rfl entry.live entry.retR source.retR right)

theorem checkedDet {P : Perm} {w : Array (BitVec 32)} {a : Word}
    (ok : checkedReturns w = true) : Core.Det (Step ⟨a, w⟩ P) (InD (dom a w)) := by
  intro s l r _ left right
  cases left with
  | exec _ hi perm _ => exact (Step.upstream hi perm right).1.symm
  | ext _ hi _ _ =>
    unfold extAt at hi
    cases h : (⟨a, w⟩ : Code).fetch s.pc with
    | none => simp [h] at hi
    | some b =>
      obtain ⟨i, dec, _⟩ := checkedReturnWord ok h
      simp [h, decodeAll, dec] at hi
  | svc _ hi _ _ =>
    unfold instrAt at hi
    cases h : (⟨a, w⟩ : Code).fetch s.pc with
    | none => simp [h] at hi
    | some b =>
      obtain ⟨i, dec, good, _⟩ := checkedReturnWord ok h
      rw [h] at hi
      change Arm64.decode b = some _ at hi
      cases Option.some.inj (dec.symm.trans hi)
      contradiction

private theorem memExec (s : Arm64.State) (m : Arm64.Memory) {i : Arm64.Instr}
    (good : Safe i) :
    exec i (s.setMem m) = (exec i s).setMem m ∧ (exec i s).mem = s.mem := by
  have read (w : Arm64.Width) (r : Arm64.Reg) :
      (s.setMem m).readReg w r = s.readReg w r := by cases w <;> cases r <;> rfl
  have write (w : Arm64.Width) (r : Arm64.Reg) (v : Word) :
      (s.setMem m).writeReg w r v = (s.writeReg w r v).setMem m := by
    cases w <;> cases r <;> rfl
  have keep (w : Arm64.Width) (r : Arm64.Reg) (v : Word) :
      (s.writeReg w r v).mem = s.mem := by cases w <;> cases r <;> rfl
  have ps : (s.setMem m).pstate = s.pstate := rfl
  cases good <;>
    simp only [exec, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execMoveWide,
      Arm64.execLogicalShift, read, write, ps, Arm64.State.advancePC,
      Arm64.State.setPC, Arm64.State.setPState, true_and, and_true] <;>
    repeat' first | rfl | exact ⟨rfl, rfl⟩ | split | (constructor <;> first | rfl | exact keep _ _ _)

private theorem memStep {w : Array (BitVec 32)} {a : Word} {s t : Arm64.State}
    (ok : checkedReturns w = true) (m : Arm64.Memory) (one : Step ⟨a, w⟩ .top s t) :
    Step ⟨a, w⟩ .top (s.setMem m) (t.setMem m) ∧ t.mem = s.mem := by
  cases one with
  | @exec i alive decoded perm ran =>
    have verified := (classify (s := s) ok decoded).2
    rcases Bool.or_eq_true_iff.mp verified with hret | hregular
    · obtain ⟨⟨h⟩, _⟩ := Option.isSome_iff_exists.mp hret
      subst i
      exact ⟨.exec (i := returnInstr) alive decoded trivial ran, rfl⟩
    · obtain ⟨safeI, _⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hregular).1
      obtain ⟨valid, _⟩ := Option.isSome_iff_exists.mp safeI
      obtain ⟨same, keep⟩ := memExec s m valid
      refine ⟨?_, keep⟩
      rw [← same]
      exact .exec alive decoded (allowed valid _) (by rw [same]; exact ran)
  | ext _ hi _ _ =>
    unfold extAt at hi
    cases h : (⟨a, w⟩ : Code).fetch s.pc with
    | none => simp [h] at hi
    | some b =>
      obtain ⟨i, dec, _⟩ := checkedReturnWord ok h
      simp [h, decodeAll, dec] at hi
  | svc _ hi _ _ =>
    unfold instrAt at hi
    cases h : (⟨a, w⟩ : Code).fetch s.pc with
    | none => simp [h] at hi
    | some b =>
      obtain ⟨i, dec, good, _⟩ := checkedReturnWord ok h
      rw [h] at hi
      change Arm64.decode b = some _ at hi
      cases Option.some.inj (dec.symm.trans hi)
      contradiction

private theorem memRun {w : Array (BitVec 32)} {a : Word} {s t : Arm64.State}
    (ok : checkedReturns w = true) (m : Arm64.Memory)
    (run : Run ⟨a, w⟩ (dom a w) s t) :
    Run ⟨a, w⟩ (dom a w) (s.setMem m) (t.setMem m) ∧ t.mem = s.mem := by
  induction run with
  | done h => exact ⟨.done h, rfl⟩
  | step h st _ ih =>
    obtain ⟨next, keep⟩ := memStep ok m st
    exact ⟨.step h next ih.1, ih.2.trans keep⟩

private theorem placeLeaf {w : Array (BitVec 32)} {a src : Word} (ok : checkedReturns w = true)
    (ne : 0 < w.size) (leaf : ExactVec.Leaf ⟨src, w⟩ (dom src w) src)
    (s : Arm64.State) (live : s.status = .Running)
    (ret : ¬ (dom a w).mem (NoCompiler.ISA.AArch64.reg s Reg.x30))
    (source : ¬ (dom src w).mem (NoCompiler.ISA.AArch64.reg s Reg.x30)) :
    ∃ t, Run ⟨a, w⟩ (dom a w) (s.setPC a) t ∧ t.fpsr = s.fpsr ∧
      t.pc = NoCompiler.ISA.AArch64.reg s Reg.x30 ∧ t.status = .Running := by
  obtain ⟨t, run, fpsr, pc, status, _⟩ := leaf (s.setPC src) rfl live source
  have inside : (dom src w).mem src := by
    simp [dom, NoCompiler.Machine.Dom.mem, ne, -BitVec.toNat_sub]
  have placed := returningRun (s := s.setPC src) a ok ⟨inside, live⟩ source ret run
  have shift : shiftPc (a - src) (s.setPC src) = s.setPC a := by
    simp [shiftPc, Arm64.State.setPC]; bv_omega
  rw [shift] at placed
  exact ⟨t, placed, fpsr rfl, pc, status⟩

def PlacedRefinement (wl wr : Array (BitVec 32)) (a b : Word) (srcL srcR : Word := 0) : Prop :=
  ∀ s : Arm64.State, s.pc = a → RelEntry (dom a wl) (dom b wr) s →
    RelEntry (dom srcL wl) (dom srcR wr) (s.setPC srcL) →
    Core.TotalRefine (Step ⟨a, wl⟩ Perm.top) (Step ⟨b, wr⟩ Perm.top)
      (InD (dom a wl)) (InD (dom b wr))
      (fun l r => ExactVec.ObsEq ExactVec.fixedObs ExactVec.allHalves (s.setPC srcL) l r ∧
        l.fpsr = r.fpsr ∧ r.pc = NoCompiler.ISA.AArch64.reg s Reg.x30 ∧ r.status = .Running)
      s (s.setPC b)

theorem placeRefinement {wl wr : Array (BitVec 32)} {srcL srcR : Word}
    (okL : checkedReturns wl = true) (okR : checkedReturns wr = true)
    (hl : 0 < wl.size) (hr : 0 < wr.size)
    (canonical : ExactVec.FixedRefinement ⟨srcL, wl⟩ (dom srcL wl) srcL ⟨srcR, wr⟩ (dom srcR wr) srcR)
    (a b : Word) : PlacedRefinement wl wr a b srcL srcR := by
  intro s pc entry source
  obtain ⟨l, left, fl, _⟩ := placeLeaf okL hl canonical.1 s entry.live entry.retL source.retL
  obtain ⟨r, right, fr, ret, live⟩ := placeLeaf okR hr canonical.2.1 s entry.live entry.retR source.retR
  have eq : s.setPC a = s := by rw [← pc]; rfl
  rw [eq] at left
  refine ⟨?_, fun _ => Core.Run.exec (checkedDet okR) right trivial⟩
  intro u ru
  have same := Core.Run.det (checkedDet okR) ru right
  subst u
  exact ⟨l, left, placeEquivalence okL okR hl hr canonical.2.2.1 a b s l r pc entry source left right,
    fl.trans fr.symm, ret, live⟩

/-- Compare the executions in their own loaded memories. The checked register-only
profile leaves each memory unchanged. Normalize only that preserved component
when applying the common observation relation. -/
def LoadedRefinement (wl wr : Array (BitVec 32)) (a b : Word) (mL mR : Arm64.Memory) (srcL srcR : Word := 0) : Prop :=
  ∀ s : Arm64.State, s.mem = mL → s.pc = a → RelEntry (dom a wl) (dom b wr) s →
    RelEntry (dom srcL wl) (dom srcR wr) (s.setPC srcL) →
    Core.TotalRefine (Step ⟨a, wl⟩ Perm.top) (Step ⟨b, wr⟩ Perm.top)
      (InD (dom a wl)) (InD (dom b wr))
      (fun l r => l.mem = mL ∧ r.mem = mR ∧
        ExactVec.ObsEq ExactVec.fixedObs ExactVec.allHalves (s.setPC srcL) l (r.setMem mL) ∧
        l.fpsr = r.fpsr ∧ r.pc = NoCompiler.ISA.AArch64.reg s Reg.x30 ∧ r.status = .Running)
      s ((s.setPC b).setMem mR)

/-- Reuse a canonical proof on two linked images. The executable bytes at
the selected virtual addresses must still match. Load biases may differ.
This makes no assertion about the rest of the link or symbol resolution. -/
theorem linkRefinement {wl wr : Array (BitVec 32)} {srcL srcR : Word}
    (okL : checkedReturns wl = true) (okR : checkedReturns wr = true)
    (hl : 0 < wl.size) (hr : 0 < wr.size)
    (canonical : ExactVec.FixedRefinement ⟨srcL, wl⟩ (dom srcL wl) srcL ⟨srcR, wr⟩ (dom srcR wr) srcR)
    {imgL imgR : ELF.Image.Image} {vaL vaR : Nat}
    (bytesL : bindCheck imgL (rvBytes vaL ⟨srcL, wl⟩) = true)
    (bytesR : bindCheck imgR (rvBytes vaR ⟨srcR, wr⟩) = true)
    {lbL lbR : Nat} {mL mR : Arm64.Memory}
    (loadedL : Holds imgL lbL (NoCompiler.ISA.AArch64.Rel.view mL))
    (execL : HoldsExec imgL lbL mL)
    (loadedR : Holds imgR lbR (NoCompiler.ISA.AArch64.Rel.view mR))
    (execR : HoldsExec imgR lbR mR)
    (alignL : aligned (BitVec.ofNat 64 (lbL + vaL)) 4)
    (alignR : aligned (BitVec.ofNat 64 (lbR + vaR)) 4) :
    Code.LoadedA ⟨BitVec.ofNat 64 (lbL + vaL), wl⟩ mL ∧
    Code.LoadedA ⟨BitVec.ofNat 64 (lbR + vaR), wr⟩ mR ∧
    LoadedRefinement wl wr (BitVec.ofNat 64 (lbL + vaL)) (BitVec.ofNat 64 (lbR + vaR)) mL mR srcL srcR := by
  refine ⟨a64Bind_loaded (L := vaL) (Bool.and_eq_true_iff.mpr ⟨decide_eq_true alignL, bytesL⟩)
      loadedL execL rfl,
    a64Bind_loaded (L := vaR) (Bool.and_eq_true_iff.mpr ⟨decide_eq_true alignR, bytesR⟩)
      loadedR execR rfl,
    ?_⟩
  intro s mem pc entry source
  have placed := placeRefinement okL okR hl hr canonical _ _ s pc entry source
  constructor
  · intro r run
    obtain ⟨back, keep⟩ := memRun okR mL run
    have init : (((s.setPC (BitVec.ofNat 64 (lbR + vaR))).setMem mR).setMem mL) = s.setPC (BitVec.ofNat 64 (lbR + vaR)) := by
      rw [← mem]; rfl
    rw [init] at back
    obtain ⟨l, left, obs⟩ := placed.1 _ back
    exact ⟨l, left, ((memRun okL mR left).2.trans mem), keep, obs⟩
  · intro term
    obtain ⟨r, run, _⟩ := Core.Exec.run (placed.2 term)
    exact Core.Run.exec (checkedDet okR) (memRun okR mR run).1 trivial

end NoCompiler.Deployment.Binding.AArch64Canonical
