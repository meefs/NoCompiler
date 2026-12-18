import NoCompiler.Deployment.Binding.ThumbCanonical
import NoCompiler.ISA.Armv7EM.Rel.Frame
import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness

namespace NoCompiler.Deployment.Binding.ThumbCanonical
open NoCompiler.ISA.Armv7EM NoCompiler.ISA.Armv7EM.Rel

private theorem saveShift (d : Addr32) (s : State) (rs : List Reg4)
    (ok : Reg4.pc ∉ rs) (m : Addr32 → Machine.Byte) (p : Addr32) :
    storeRegs m p (shiftPc d s) rs = storeRegs m p s rs := by
  induction rs generalizing m p with
  | nil => rfl
  | cons r rs ih =>
    have h : r ≠ Reg4.pc := fun e => ok (by simp [e])
    simp only [storeRegs, ih (fun e => ok (List.mem_cons_of_mem _ e))]
    simp [shiftPc, State.setPc, State.reg, h]

private theorem restoreShift (d : Addr32) (s : State) (rs : List Reg4)
    (m : Addr32 → Machine.Byte) (p : Addr32) :
    loadRegs (shiftPc d s) m p rs =
      (shiftPc d (loadRegs s m p rs).1, (loadRegs s m p rs).2) := by
  induction rs generalizing s p with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r = Reg4.pc
    · simp [loadRegs, h, ih]
    · have comm (v : Word32) : (shiftPc d s).setReg r v = shiftPc d (s.setReg r v) := by
        simp [State.setReg, h, shiftPc, State.setPc]
      simp [loadRegs, h, comm, ih]

inductive Movable : Instr → Type
  | link : Movable (.bx Reg4.lr)
  | regular : Safe i → Movable i
  | push : Reg4.pc ∉ regListIndices rl → Movable (.push rl w)
  | pop : Movable (.pop rl w)
  | trap : Movable (.sysUnsupported name width)
  | it : Movable (.it cc mask)
  | mac : a ≠ Reg4.pc → b ≠ Reg4.pc → n ≠ Reg4.pc → m ≠ Reg4.pc →
      Movable (.smlalxy a b n m u v)

def movable : (i : Instr) → Option (Movable i)
  | .bx r => if h : r = Reg4.lr then some (h.symm ▸ Movable.link) else none
  | .push rl _ => if h : Reg4.pc ∉ regListIndices rl then some (.push h) else none
  | .pop .. => some .pop
  | .sysUnsupported .. => some .trap
  | .it .. => some .it
  | .smlalxy a b n m _ _ =>
    if h : a ≠ Reg4.pc ∧ b ≠ Reg4.pc ∧ n ≠ Reg4.pc ∧ m ≠ Reg4.pc then
      some (.mac h.1 h.2.1 h.2.2.1 h.2.2.2) else none
  | i => (safe i).map .regular

def returns (s : State) : Instr → Bool
  | .bx _ => !(s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV)
  | .pop rl _ =>
    !(s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) &&
      (loadRegs s s.mem (s.reg Reg4.sp) (regListIndices rl)).2.isSome
  | _ => false

set_option maxHeartbeats 4000000 in
private theorem moveExec (prof : Profile) (d : Addr32) (s : State) {i : Instr}
    (even : d.getLsbD 0 = false) (ok : Movable i) :
    exec prof i (shiftPc d s) =
      (exec prof i s).map (if returns s i then id else shiftPc d) := by
  have swap (a b : Addr32) : a + d + b = a + b + d := by bv_omega
  cases ok
  case regular h =>
    rw [execShift prof d s even h]
    have : returns s i = false := by cases h <;> rfl
    rw [this]; rfl
  case' link =>
    simp [exec, returns, shiftPc, State.setPc, State.advanceIT, State.inITBlock, State.currentCond,
      State.lastInITBlock, State.reg, spWriteGuard, itIllegal, Instr.isBranch, swap]
  case' push h =>
    simp only [exec, saveShift d s _ h, returns, show (shiftPc d s).mem = s.mem from rfl, show (shiftPc d s).reg Reg4.sp = s.reg Reg4.sp from rfl]
    simp [shiftPc, State.setPc, State.setMem, State.setReg, State.reg, State.advanceIT,
      State.inITBlock, State.currentCond, spWriteGuard, itIllegal, Instr.isBranch, swap]
  case' pop =>
    simp only [exec, returns, show (shiftPc d s).mem = s.mem from rfl,
      show (shiftPc d s).reg Reg4.sp = s.reg Reg4.sp from rfl, restoreShift]
    simp [shiftPc, State.setPc, State.setReg, State.advanceIT, State.inITBlock,
      State.currentCond, spWriteGuard, itIllegal, Instr.isBranch, State.lastInITBlock, swap]
  case' it =>
    simp [exec, returns, shiftPc, State.setPc, State.advanceIT, State.inITBlock,
      State.currentCond, spWriteGuard, itIllegal]
  case' trap =>
    simp [exec, returns, shiftPc, State.setPc, State.advanceIT, State.inITBlock, State.currentCond, spWriteGuard, itIllegal, Instr.isBranch, swap]
  case' mac =>
    simp [exec, returns, shiftPc, State.setPc, State.advanceIT, State.inITBlock,
      State.currentCond, spWriteGuard, itIllegal, Instr.isBranch, State.setReg, State.reg, *]

  all_goals repeat' (split <;> try simp_all [State.setPc, shiftPc])

private theorem moveOk {P : Perm32} (prof : Profile) (d : Addr32) (s : State) {i : Instr}
    (ok : Movable i) (h : InstrOk prof P i s) : InstrOk prof P i (shiftPc d s) := by
  cases ok with
  | regular a => exact allowed prof d s a h
  | _ => simpa [InstrOk, access, shiftPc, State.setPc, State.inITBlock,
      State.lastInITBlock, State.currentCond, State.reg] using h

def checkedMovable (hs : Array Halfword) : Bool :=
  (instructionStarts hs).all fun p =>
    ((⟨0, hs⟩ : ISA.Armv7EM.Code).instr p).any fun i => (movable i).isSome

/-- A framed trace following decoded boundaries until its first taken POP return.
    This does not assert that every execution has this control flow. -/
def callStep (prof : Profile) (F : Nat) (c : ISA.Armv7EM.Code) (link : Addr32) (s t : State) : Prop :=
  StepF prof F c s t ∧ s.pc - c.base ∈ instructionStarts c.halfwords ∧
    ∀ i, c.instr s.pc = some i →
      if returns s i then t.pc = link else InD (dom c.base c.halfwords) t

private theorem moveFrame {base d : Addr32} {hs : Array Halfword} (s : State)
    (even : d.getLsbD 0 = false) {i : Instr} (di : (⟨base,hs⟩ : ISA.Armv7EM.Code).instr s.pc = some i)
    (ok : Movable i) :
    frameWr ⟨base+d, hs⟩ (shiftPc d s) = frameWr ⟨base, hs⟩ s := by
  unfold frameWr
  rw [show (shiftPc d s).pc = s.pc+d from rfl, instrShift _ _ _ _ even, di]
  cases ok <;> try rfl
  rename_i h
  cases h <;> try rfl
  all_goals simp [shiftPc, State.setPc, evalAddrMode, evalDualMode, State.reg, *]

theorem moveCall {prof : Profile} {F : Nat} {base d link : Addr32} {hs : Array Halfword}
    (aligned : (-base).getLsbD 0 = false) (even : d.getLsbD 0 = false)
    (checked : checkedMovable hs = true)
    (exitSrc : ¬ (dom base hs).mem link) (exitDst : ¬ (dom (base+d) hs).mem link)
    {s t : State} (active : InD (dom base hs) s)
    (run : Core.Run (callStep prof F ⟨base,hs⟩ link) (InD (dom base hs)) s t) :
    Core.Run (StepF prof F ⟨base+d,hs⟩) (InD (dom (base+d) hs)) (shiftPc d s) t := by
  induction run with
  | done done => exact (done active).elim
  | @step s u t inside one rest tail =>
    obtain ⟨⟨step, frame⟩, start, flow⟩ := one
    cases step with
    | @exec i live di permitted acted =>
      have normalized := instrShift base (-base) hs s.pc aligned
      rw [show base + -base = 0 by bv_omega, di, ← BitVec.sub_eq_add_neg] at normalized
      have verdict := List.all_eq_true.mp checked _ start
      rw [normalized] at verdict
      obtain ⟨valid, _⟩ := Option.isSome_iff_exists.mp (show (movable i).isSome = true from verdict)
      have shifted := instrShift base d hs s.pc even
      rw [di] at shifted
      have hx := moveExec prof d s even valid
      rw [acted] at hx
      have sep : ∀ a w, frameWr ⟨base+d, hs⟩ (shiftPc d s) = some (a,w) →
          NoCompiler.Rel.Gen.Disj a w ((shiftPc d s).reg Reg4.sp |>.zeroExtend 64) F := by
        rw [moveFrame s even di valid]
        exact frame
      have inside' := (domShift base d hs s).mpr inside
      specialize flow i di
      split at flow
      · rename_i taken
        rw [ite_eq_left taken] at hx
        have out : ¬ InD (dom base hs) u := fun h => exitSrc (flow ▸ h.1)
        cases rest with
        | step h => exact (out h).elim
        | done =>
          exact .step inside' ⟨.exec live shifted (moveOk prof d s valid permitted) hx, sep⟩
            (.done fun h => exitDst (flow ▸ h.1))
      · rename_i skipped
        rw [ite_eq_right skipped] at hx
        exact .step inside' ⟨.exec live shifted (moveOk prof d s valid permitted) hx, sep⟩ (tail flow)

/-- Reuse a framed proof on a pair of completed calls at independent addresses.
    The source entry restrictions still apply. No termination claim is made. -/
theorem placedCalls {prof : Profile} {F : Nat} {l r : Addr32} {wl wr : Array Halfword}
    {pre : State → Prop} {obs : Obs}
    (pair : PartialEquivF prof F ⟨l,wl⟩ (dom l wl) l ⟨r,wr⟩ (dom r wr) r pre obs)
    (cl : checkedMovable wl = true) (cr : checkedMovable wr = true)
    (x y : Addr32) (al : (-x).getLsbD 0 = false) (ar : (-y).getLsbD 0 = false)
    (el : (l-x).getLsbD 0 = false) (er : (r-y).getLsbD 0 = false)
    (s a b : State) (hp : pre (s.setPc l))
    (src : RelEntry (dom l wl) (dom r wr) obs.zone (s.setPc l))
    (dst : RelEntry (dom x wl) (dom y wr) obs.zone s)
    (il : (dom x wl).mem x) (ir : (dom y wr).mem y)
    (left : Core.Run (callStep prof F ⟨x,wl⟩ (returnPc (s.reg Reg4.lr))) (InD (dom x wl)) (s.setPc x) a)
    (right : Core.Run (callStep prof F ⟨y,wr⟩ (returnPc (s.reg Reg4.lr))) (InD (dom y wr)) (s.setPc y) b) :
    obs.Eq s a b := by
  have xl : x+(l-x) = l := by bv_omega
  have yr : y+(r-y) = r := by bv_omega
  have ll := moveCall (s := s.setPc x) al el cl dst.retL (xl.symm ▸ src.retL) ⟨il,dst.live⟩ left
  have rr := moveCall (s := s.setPc y) ar er cr dst.retR (yr.symm ▸ src.retR) ⟨ir,dst.live⟩ right
  rw [xl, show shiftPc (l-x) (s.setPc x) = s.setPc l by simp [shiftPc, State.setPc, xl]] at ll
  rw [yr, show shiftPc (r-y) (s.setPc y) = s.setPc r by simp [shiftPc, State.setPc, yr]] at rr
  exact pair (s.setPc l) a b ⟨rfl,src,hp⟩ ll rr


open NoCompiler.ISA.Armv7EM.Typed

private theorem loadTarget (s : State) (m : Addr32 → Machine.Byte) (p : Addr32)
    (rs : List Reg4) :
    (loadRegs s m p rs).2.isSome = true ↔ Reg4.pc ∈ rs := by
  induction rs generalizing s p with
  | nil => simp [loadRegs]
  | cons r rs ih =>
    by_cases h : r = Reg4.pc
    · simp [loadRegs,h]
    · simp [loadRegs,h,Ne.symm h,ih]

private theorem returnFlag {c : ISA.Armv7EM.Code} {i : Instr} {s : State}
    (di : c.instr s.pc = some i) (valid : Movable i) : exitsAt c s = returns s i := by
  unfold exitsAt
  rw [di]
  cases valid with
  | regular h => cases h <;> simp [returnOp, returns]
  | pop =>
    simp only [Option.any_some, returnOp, returns]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [loadTarget, Lowering.regListIndices_mem]
  | _ => simp [returnOp, returns]

/-- Check exactly the points of the typed CFG. This permits unreachable padding
    without treating a reachable trap as a successful execution. -/
def movablePoints (f : Fn) (c : ISA.Armv7EM.Code) : Bool :=
  (List.range f.size).all fun k =>
    (f.tyAt k).isNone || (c.instr (f.pcOf k)).any fun i => (movable i).isSome

/-- Transport the permitted execution itself. The typed progress proof fixes
    whether each step stays inside the function or restores the entry link. -/
theorem moveTypedRun {prof : Profile} {f : Fn} {hs : Array Halfword} {d : Addr32}
    (ok : f.check prof ⟨f.entry,hs⟩ = true) (leaf : f.callees = [])
    (size : f.byteSize = hs.size * 2) (checked : movablePoints f ⟨f.entry,hs⟩ = true)
    (even : d.getLsbD 0 = false)
    {T : TokEnv32} {a : NoCompiler.Logic.Val × TokFp32} {s t : State}
    (entry : Entry [(f.entry,f.byteSize)] f.entry s)
    (pre : (Sig32.spec f.sig T).pre a s)
    (prot : NoCompiler.ISA.Armv7EM.Protected ⟨f.entry,hs⟩ ((Sig32.spec f.sig T).perm a s))
    (out : ¬ (dom (f.entry+d) hs).mem (returnPc (s.reg Reg4.lr)))
    (trace : Core.Run (Step prof ⟨f.entry,hs⟩ ((Sig32.spec f.sig T).perm a s))
      (InD [(f.entry,f.byteSize)]) s t) :
    Core.Run (Step prof ⟨f.entry+d,hs⟩ ((Sig32.spec f.sig T).perm a s))
      (InD (dom (f.entry+d) hs)) (shiftPc d s) t := by
  have facts := ok
  unfold Fn.check at facts
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at facts
  have sf := structOk_spec facts.1.1
  let c : ISA.Armv7EM.Code := ⟨f.entry,hs⟩
  let D : Dom32 := [(f.entry,f.byteSize)]
  have domEq : D = dom f.entry hs := by simp [D,dom,size]
  have inside : InD D s := by
    refine ⟨?_,entry.live⟩
    rw [entry.pc]
    have start := sf.offsetsHead
    have hk : 0 < f.size := by have := sf.offsetsLen; unfold Fn.size; omega
    have he : f.pcOf 0 = f.entry := by
      unfold Fn.pcOf Fn.offOf
      cases h : f.offsets with
      | nil => rw [h] at start; cases start
      | cons x xs => rw [h] at start; cases start; simp
    exact he ▸ pcOf_mem sf hk
  suffices ∀ u, Core.Steps (Step prof c Perm32.top) (InD D) s u → InD D u →
      Core.Run (Step prof c ((Sig32.spec f.sig T).perm a s)) (InD D) u t →
      Core.Run (Step prof ⟨f.entry+d,hs⟩ ((Sig32.spec f.sig T).perm a s))
        (InD (dom (f.entry+d) hs)) (shiftPc d u) t from this s (.refl _) inside trace
  intro u steps active run
  clear trace
  induction run with
  | done h => exact (h active).elim
  | @step u v t _ one rest ih =>
    obtain ⟨⟨k,ι⟩, point⟩ :=
      Fn.reach_inv ok leaf (Machine.Dom.sub_refl _) entry pre prot steps active
    have top := Step.mono (perm32_le_top _) one
    have flow := (point_step_flow sf facts.2 leaf (Machine.Dom.sub_refl _) entry pre prot point top).2
    obtain ⟨hk,pc,S,ty,_⟩ := point
    have check := List.all_eq_true.mp checked _ (List.mem_range.mpr hk)
    change u.pc = f.pcOf k at pc
    change f.tyAt k = some S at ty
    rw [ty, ← pc] at check
    have active' := (domShift f.entry d hs u).mpr (domEq ▸ active)
    have next := steps.trans (.step active top (.refl _))
    cases one with
    | @exec i live di permitted acted =>
      rw [di] at check
      obtain ⟨valid,_⟩ := Option.isSome_iff_exists.mp (show (movable i).isSome = true from check)
      have shifted := instrShift f.entry d hs u.pc even
      rw [di] at shifted
      have hx := moveExec prof d u even valid
      rw [acted] at hx
      unfold CheckedFlow at flow
      rw [returnFlag di valid] at flow
      split at flow
      · rename_i taken
        rw [ite_eq_left taken] at hx
        have outside : ¬ InD D v := fun h => entry.retOutside (flow ▸ h.1)
        cases rest with
        | step h => exact (outside h).elim
        | done =>
          exact .step active' (.exec live shifted (moveOk prof d u valid permitted) hx)
            (.done fun h => out (flow ▸ h.1))
      · rename_i skipped
        rw [ite_eq_right skipped] at hx
        exact .step active' (.exec live shifted (moveOk prof d u valid permitted) hx) (ih next flow)

end NoCompiler.Deployment.Binding.ThumbCanonical
