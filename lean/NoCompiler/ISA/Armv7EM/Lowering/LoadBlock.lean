import NoCompiler.ISA.Armv7EM.Lowering.Block

namespace NoCompiler.ISA.Armv7EM.Lowering
open NoCompiler.Machine

def pcLast : List Reg4 → Prop
  | [] => True
  | r :: rs => if r = NoCompiler.ISA.Armv7EM.Reg4.pc then rs = [] else pcLast rs

private theorem pcLast_append (xs : List Reg4) (hn : NoCompiler.ISA.Armv7EM.Reg4.pc ∉ xs) (tail : List Reg4)
    (ht : pcLast tail) : pcLast (xs ++ tail) := by
  induction xs with
  | nil => exact ht
  | cons r rs ih =>
    simp only [List.mem_cons, not_or] at hn
    simp [pcLast, Ne.symm hn.1, ih hn.2]

theorem regListIndices_pcLast (rl : BitVec 16) : pcLast (regListIndices rl) := by
  unfold regListIndices
  rw [List.range_succ, List.filterMap_append]
  apply pcLast_append
  · intro h
    obtain ⟨n, hn, he⟩ := List.mem_filterMap.mp h
    have hlen : n < 15 := List.mem_range.mp hn
    simp [show n < 16 from by omega] at he
    omega
  · by_cases h : rl[15] = true <;> simp [h, pcLast]

def readWords (a : Addr32) : Nat → List (Ev 32)
  | 0 => []
  | n + 1 => .rd a 4 :: readWords (a + 4#32) n

theorem readWords_allowed (P : Perm32) (a : Addr32) (n : Nat) :
    (∀ e ∈ readWords a n, e.allowedBy P) ↔ (Ev.rd a (4 * n)).allowedBy P := by
  induction n generalizing a with
  | zero => simp [readWords, Ev.allowedBy, Perm.canRead]
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 + 4 * n from by omega, Ev.read_append]
    simp [readWords, ih]

def loadMany : List Reg4 → List Op
  | [] => []
  | r :: rs =>
    if r = NoCompiler.ISA.Armv7EM.Reg4.pc then [.load none ⟨4, 1, false⟩ (.reg none)]
    else .load (some r) ⟨4, 1, false⟩ (.reg none) ::
      .setReg none (.bin .add (.reg none) (.lit 4#32)) :: loadMany rs

theorem loadMany_run (s : State) (a : Addr32) (rs : List Reg4) (hlast : pcLast rs) :
    let (s', target) := loadRegs s s.mem a rs
    MOp.run sem (loadMany rs) ((view s).setReg none a) =
      (.ok ((view s').setReg none (target.getD (a + BitVec.ofNat 32 (4 * rs.length)))),
        readWords a rs.length) := by
  induction rs generalizing s a with
  | nil => simp [loadMany, loadRegs, readWords]
  | cons r rs ih =>
    by_cases hr : r = NoCompiler.ISA.Armv7EM.Reg4.pc
    · have hrs : rs = [] := by simpa [pcLast, hr] using hlast
      subst rs
      simp [loadMany, hr, loadRegs, readWords, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval,
        seqR, Nat.mod_one, MState.setReg, view, loadVal, read32]
      funext r
      by_cases h : r = none <;> simp [h]
    · have htail : pcLast rs := by simpa [pcLast, hr] using hlast
      let v := read32 s.mem a
      let s' := s.setReg r v
      have hload : MOp.exec1 sem ((view s).setReg none a) (.load (some r) ⟨4, 1, false⟩ (.reg none)) =
          (.ok ((view s').setReg none a), [.rd a 4]) := by
        simp [MOp.exec1, MOp.step, VExp.eval, Nat.mod_one, view, MState.setReg, State.setReg, hr,
          loadVal, read32, s', v]
        funext r'
        cases r' <;> simp
      have hnext : MOp.exec1 sem ((view s').setReg none a)
          (.setReg none (.bin .add (.reg none) (.lit 4#32))) =
            (.ok ((view s').setReg none (a + 4#32)), []) := by
        simp [MOp.exec1, MOp.step, VExp.eval, BinOp.eval, MState.setReg]
        funext r'
        by_cases hx : r' = none <;> simp [hx]
      simp only [loadMany, hr, ↓reduceIte, MOp.run_cons, hload, hnext, seqR]
      have hmem : s'.mem = s.mem := by simp [s', State.setReg, hr]
      rw [ih s' (a + 4#32) htail, hmem]
      simp only [loadRegs, hr, ↓reduceIte, v, s', readWords, List.length_cons,
        List.nil_append, List.cons_append]
      rw [show 4 * (rs.length + 1) = 4 + 4 * rs.length from by omega,
        ← Machine.add_ofNat_add a 4 (4 * rs.length)]

theorem loadRegs_target_iff (s : State) (mem : Addr32 → Byte) (a : Addr32) (rs : List Reg4) :
    (loadRegs s mem a rs).2.isSome = rs.contains NoCompiler.ISA.Armv7EM.Reg4.pc := by
  induction rs generalizing s a with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r = NoCompiler.ISA.Armv7EM.Reg4.pc
    · subst r
      cases hrun : loadRegs s mem (a + 4#32) rs
      simp [loadRegs, hrun]
    · simp [loadRegs, h, ih, Ne.symm h]

theorem regListIndices_pc (rl : BitVec 16) :
    (regListIndices rl).contains NoCompiler.ISA.Armv7EM.Reg4.pc = rl.getLsbD 15 := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, regListIndices, List.mem_filterMap]
  constructor
  · rintro ⟨n, hn, he⟩
    have hn := List.mem_range.mp hn
    simp [hn] at he
    obtain ⟨hbit, rfl⟩ := he
    simpa using hbit
  · intro h
    exact ⟨15, List.mem_range.mpr (by decide), by simp [h, NoCompiler.ISA.Armv7EM.Reg4.pc]⟩

def loadExit (writesPc : Bool) (width : Nat) : List Op :=
  if writesPc then
    let target : VExp 32 Reg := .reg none
    [.guard (.and (.ult target (.lit 0xf0000000#32)) (thumbBit target)),
     .setPc (maskThumb target), .opaque .advanceIT [] []]
  else fallthrough width

def loadResult (s : State) (target : Option Word32) (width : Nat) : Option State :=
  match target with
  | none => some ((s.setPc (s.pc + BitVec.ofNat 32 width)).advanceIT)
  | some addr => (bxWritePC addr).map fun pc => (s.setPc pc).advanceIT

private theorem loadTargetThumbBit (a : Word32) :
    ((a &&& 1#32) == 1#32) = a.getLsbD 0 := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases a.getLsbD 0 <;> rfl

private theorem loadExit_run (s : State) (target : Option Word32) (width : Nat) (dummy : Word32) :
    seqR (MOp.run sem (loadExit target.isSome width) ((view s).setReg none (target.getD dummy)))
      (fun m => (.ok (m.setReg none 0), [])) =
      ((loadResult s target width).elim .fault (fun s' => .ok (view s')), []) := by
  cases target with
  | none =>
    by_cases hz : s.itState.toNat &&& 15 = 0 <;>
    simp [hz, loadExit, loadResult, fallthrough, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, CExp.eval,
      BinOp.eval, sem, view, MState.setReg, MState.setRegs, seqR, State.setPc, NoCompiler.ISA.Armv7EM.State.advanceIT, NoCompiler.ISA.Armv7EM.State.inITBlock] <;>
    funext r <;> cases r <;> simp
  | some a =>
    by_cases ho : a[0] = true <;>
    by_cases hh : a.toNat < 0xf0000000 <;>
    by_cases hz : s.itState.toNat &&& 15 = 0 <;>
    have hother : (0xf0000000 ≤ a.toNat) ↔ ¬a.toNat < 0xf0000000 := by omega
    all_goals simp [loadExit, loadResult, thumbBit, maskThumb, loadTargetThumbBit, bxWritePC, ho, hh, hz, hother,
      MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, CExp.eval, BinOp.eval, BitVec.ult, sem, view,
      MState.setReg, MState.setRegs, seqR, State.setPc, NoCompiler.ISA.Armv7EM.State.advanceIT, NoCompiler.ISA.Armv7EM.State.inITBlock]
    all_goals funext r <;> cases r <;> simp

def loadBody (bad : Bool) (rn : Reg4) (rl : BitVec 16) (wb : Bool) (width : Nat) : List Op :=
  [.guard (if bad then .not .tt else .tt), .setReg none (readReg rn), .guard (alignedWord scratchAddress)] ++
    (loadMany (regListIndices rl) ++ (blockWriteback rn rl wb ++ loadExit (rl.getLsbD 15) width))

private theorem blockWriteback_load_run (s : State) (x : Word32) (rn : Reg4) (rl : BitVec 16)
    (wb : Bool) (tail : List Op) (hrn : wb = true → rn ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) :
    MOp.run sem (blockWriteback rn rl wb ++ tail) ((view s).setReg none x) =
      MOp.run sem tail ((view (if wb then s.setReg rn
        (s.reg rn + BitVec.ofNat 32 (4 * popcount16 rl)) else s)).setReg none x) := by
  cases wb
  · rfl
  · have hn := hrn rfl
    simp only [blockWriteback, ↓reduceIte, List.cons_append, List.nil_append, MOp.run_cons, MOp.exec1, MOp.step]
    have heval : (VExp.bin .add (readReg rn) (.lit (BitVec.ofNat 32 (4 * popcount16 rl)))).eval
        ((view s).setReg none x) = s.reg rn + BitVec.ofNat 32 (4 * popcount16 rl) := by
      simp [VExp.eval, BinOp.eval, effectiveRead]
    rw [heval]
    have hstate (v : Word32) : ((view s).setReg none x).setReg (some rn) v =
        (view (s.setReg rn v)).setReg none x := by
      simp [view, MState.setReg, State.setReg, hn]
      funext r
      cases r <;> simp
    simp [hstate, seqR]

private theorem loadBody_run (s : State) (bad : Bool) (rn : Reg4) (rl : BitVec 16)
    (wb : Bool) (width : Nat) (hrn : bad = false → wb = true → rn ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) :
    let a := s.reg rn
    seqR (MOp.run sem (loadBody bad rn rl wb width) (view s))
      (fun m => (.ok (m.setReg none 0), [])) =
      if bad ∨ ¬aligned32 a 4 then (.fault, [])
      else
        let (t, target) := loadRegs s s.mem a (regListIndices rl)
        let t' := if wb then t.setReg rn (t.reg rn + BitVec.ofNat 32 (4 * popcount16 rl)) else t
        ((loadResult t' target width).elim .fault (fun u => .ok (view u)),
          readWords a (regListIndices rl).length) := by
  let a := s.reg rn
  have hbase : scratchAddress.eval ((view s).setReg none a) = a := by
    simp [scratchAddress, VExp.eval, MState.setReg]
  let tail := blockWriteback rn rl wb ++ loadExit (rl.getLsbD 15) width
  let count := (regListIndices rl).length
  by_cases h : bad ∨ ¬aligned32 a 4
  · rcases h with hbad | hal
    · simp [hbad, loadBody, MOp.run_cons, MOp.exec1, MOp.step, CExp.eval, seqR]
    · cases bad <;> simp [loadBody, MOp.run_cons, MOp.exec1, MOp.step, CExp.eval, seqR,
        alignedWord_sound, evalReadReg, hbase, hal, a]
  have ha : aligned32 a 4 := by
    by_cases ha : aligned32 a 4
    · exact ha
    · exact False.elim (h (.inr ha))
  have hb : bad = false := by
    cases he : bad
    · rfl
    · exact False.elim (h (.inl he))
  have hbody : MOp.run sem (loadBody bad rn rl wb width) (view s) =
      MOp.run sem (loadMany (regListIndices rl) ++ tail) ((view s).setReg none a) := by
    simp [loadBody, MOp.run_cons, MOp.exec1, MOp.step, CExp.eval, seqR, alignedWord_sound,
      evalReadReg, hbase, ha, hb, a, tail]
  rw [hbody, MOp.run_append, loadMany_run _ _ _ (regListIndices_pcLast rl)]
  simp only [h, ↓reduceIte]
  cases hload : loadRegs s s.mem a (regListIndices rl) with
  | mk t target =>
    have htarget := loadRegs_target_iff s s.mem a (regListIndices rl)
    rw [regListIndices_pc, hload] at htarget
    simp only [a] at hload htarget
    simp only [hload, Prod.fst, Prod.snd]
    rw [seqR_assoc]
    let m := (view t).setReg none (target.getD (a + BitVec.ofNat 32 (4 * count)))
    let reset : MState 32 Reg Aux → Out 32 Reg Aux × List (Ev 32) :=
      fun m => (.ok (m.setReg none 0), [])
    change ((seqR (MOp.run sem tail m) reset).1,
      readWords a count ++ (seqR (MOp.run sem tail m) reset).2) = _
    unfold tail m
    rw [blockWriteback_load_run _ _ _ _ wb _ (hrn hb), ← htarget]
    have hex := loadExit_run
      (if wb then t.setReg rn (t.reg rn + BitVec.ofNat 32 (4 * popcount16 rl)) else t)
      target width (s.reg rn + BitVec.ofNat 32 (4 * (regListIndices rl).length))
    -- The exit only contributes a register or PC update, so the access trace is the block trace.
    change seqR _ reset = _ at hex
    rw [hex]
    simp [hb, ha, a, count]

theorem regListIndices_mem (rl : BitVec 16) (r : Reg4) :
    r ∈ regListIndices rl ↔ rl.getLsbD r.val = true := by
  unfold regListIndices
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨n, hn, he⟩
    have hn := List.mem_range.mp hn
    have hv := r.isLt
    simp [hn, Fin.ext_iff] at he
    obtain ⟨hbit, hn'⟩ := he
    subst n
    simpa using hbit
  · intro h
    exact ⟨r.val, List.mem_range.mpr r.isLt, by simp [r.isLt, h, Fin.ext_iff]⟩

private theorem loadRegs_reg (s : State) (r : Reg4) (mem : Addr32 → Byte) (a : Addr32)
    (rs : List Reg4) (hn : r ∉ rs) (hpc : r ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) :
    (loadRegs s mem a rs).1.reg r = s.reg r := by
  induction rs generalizing s a with
  | nil => rfl
  | cons d rs ih =>
    obtain ⟨hne, hn⟩ : r ≠ d ∧ r ∉ rs := by simpa using hn
    by_cases hd : d = NoCompiler.ISA.Armv7EM.Reg4.pc
    · simp only [loadRegs, hd, ↓reduceIte]
      cases he : loadRegs s mem (a + 4#32) rs
      exact he ▸ ih _ _ hn
    · simp [loadRegs, hd, ih _ _ hn, NoCompiler.ISA.Armv7EM.State.reg_setReg_ne _ hpc hne]

private theorem loadRegs_pc (s : State) (mem : Addr32 → Byte) (a : Addr32) (rs : List Reg4) :
    (loadRegs s mem a rs).1.pc = s.pc := by
  induction rs generalizing s a with
  | nil => rfl
  | cons r rs ih =>
    by_cases hr : r = NoCompiler.ISA.Armv7EM.Reg4.pc
    · simp only [loadRegs, hr, ↓reduceIte]
      cases he : loadRegs s mem (a + 4#32) rs
      exact he ▸ ih _ _
    · simp [loadRegs, hr, ih, State.setReg]

private def loadMasked (bad : Bool) (rn : Reg4) (rl : BitVec 16) (wb : Bool) (width : Nat) : List Op :=
  withIT (rl.getLsbD 15) width (loadBody bad rn rl wb width)

private def loadMaskedResult (s : State) (bad : Bool) (rn : Reg4) (rl : BitVec 16)
    (wb : Bool) (width : Nat) : Option State :=
  if s.inITBlock && rl.getLsbD 15 && !s.lastInITBlock then none
  else if s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV then
    some ((s.setPc (s.pc + BitVec.ofNat 32 width)).advanceIT)
  else if bad ∨ ¬aligned32 (s.reg rn) 4 then none
  else
    let (t, target) := loadRegs s s.mem (s.reg rn) (regListIndices rl)
    let t' := if wb then t.setReg rn (s.reg rn + BitVec.ofNat 32 (4 * popcount16 rl)) else t
    loadResult t' target width

def loadMaskedTrace (s : State) (bad : Bool) (rn : Reg4) (rl : BitVec 16) : List (Ev 32) :=
  if (s.inITBlock && rl.getLsbD 15 && !s.lastInITBlock) ||
      (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) ||
      bad || !decide (aligned32 (s.reg rn) 4) then []
  else readWords (s.reg rn) (regListIndices rl).length

private theorem loadMasked_run (s : State) (bad : Bool) (rn : Reg4) (rl : BitVec 16)
    (wb : Bool) (width : Nat)
    (hrn : bad = false → wb = true → rn ≠ NoCompiler.ISA.Armv7EM.Reg4.pc)
    (hnot : bad = false → wb = true → rn ∉ regListIndices rl) :
    MOp.run sem (loadMasked bad rn rl wb width) (view s) =
      ((loadMaskedResult s bad rn rl wb width).elim .fault (fun t => .ok (view t)),
        loadMaskedTrace s bad rn rl) := by
  rw [loadMasked, withIT_branch_run]
  by_cases hi : (s.inITBlock && rl.getLsbD 15 && !s.lastInITBlock) = true
  · have hbad : (s.inITBlock = true ∧ rl[15] = true) ∧ s.lastInITBlock = false := by
      simpa using hi
    simp [loadMaskedResult, loadMaskedTrace, hbad]
  have hil : ¬((s.inITBlock = true ∧ rl[15] = true) ∧ s.lastInITBlock = false) := by
    intro hbad
    apply hi
    simpa using hbad
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true
  · simp [loadMaskedResult, loadMaskedTrace, hil, hs]
  simp only [hi, hs, ↓reduceIte, loadMaskedResult]
  rw [loadBody_run _ _ _ _ _ _ hrn]
  by_cases hb : bad = true <;> by_cases ha : aligned32 (s.reg rn) 4 <;>
    simp [hil, hs, hb, ha, loadMaskedTrace]
  cases wb
  · rfl
  · have hbf := Bool.eq_false_iff.2 hb
    have hreg := loadRegs_reg s rn s.mem (s.reg rn) _ (hnot hbf rfl) (hrn hbf rfl)
    cases hload : loadRegs s s.mem (s.reg rn) (regListIndices rl) with
    | mk t target =>
      rw [hload] at hreg
      simpa [hreg]

def pop (rl : BitVec 16) (width : Nat) : List Op :=
  loadMasked (rl.getLsbD 13) NoCompiler.ISA.Armv7EM.Reg4.sp rl true width

def ldm (rn : Reg4) (rl : BitVec 16) (wb : Bool) (width : Nat) : List Op :=
  loadMasked (rn == NoCompiler.ISA.Armv7EM.Reg4.pc) rn rl (wb && !rl.getLsbD rn.val) width

private theorem loadMaskedResult_pop (prof : Profile) (rl : BitVec 16) (width : Nat) (s : State) :
    loadMaskedResult s (rl.getLsbD 13) NoCompiler.ISA.Armv7EM.Reg4.sp rl true width = exec prof (.pop rl width) s := by
  have hsp : NoCompiler.ISA.Armv7EM.Reg4.sp ≠ NoCompiler.ISA.Armv7EM.Reg4.pc := by decide
  have hpc := loadRegs_pc s s.mem (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp) (regListIndices rl)
  cases hload : loadRegs s s.mem (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp) (regListIndices rl) with
  | mk t target =>
    rw [hload] at hpc
    change t.pc = s.pc at hpc
    by_cases ha : aligned32 (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp) 4 <;>
    cases target <;>
    simp [loadMaskedResult, loadResult, ha, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal,
      Instr.isBranch, spWriteGuard, Instr.width, hload, State.setReg, hsp, hpc]

private theorem loadMaskedResult_ldm (prof : Profile) (rn : Reg4) (rl : BitVec 16) (wb : Bool)
    (width : Nat) (s : State) :
    loadMaskedResult s (rn == NoCompiler.ISA.Armv7EM.Reg4.pc) rn rl (wb && !rl.getLsbD rn.val) width =
      exec prof (.ldm rn rl wb width) s := by
  have hpc := loadRegs_pc s s.mem (s.reg rn) (regListIndices rl)
  cases hload : loadRegs s s.mem (s.reg rn) (regListIndices rl) with
  | mk t target =>
    rw [hload] at hpc
    change t.pc = s.pc at hpc
    by_cases hr : rn = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
    by_cases ha : aligned32 (s.reg rn) 4 <;>
    cases target <;>
    simp [loadMaskedResult, loadResult, ha, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal,
      Instr.isBranch, spWriteGuard, Instr.width, hload, State.setReg, hr, hpc]
    by_cases hw : wb = true ∧ rl[rn.val] = false <;> simp [hw, hpc]

theorem pop_run (prof : Profile) (rl : BitVec 16) (width : Nat) (s : State) :
    MOp.run sem (pop rl width) (view s) =
      ((exec prof (.pop rl width) s).elim .fault (fun t => .ok (view t)),
        loadMaskedTrace s (rl.getLsbD 13) NoCompiler.ISA.Armv7EM.Reg4.sp rl) := by
  unfold pop
  rw [loadMasked_run]
  · rw [loadMaskedResult_pop prof]
  · intro _ _
    decide
  · intro h _
    have hval : NoCompiler.ISA.Armv7EM.Reg4.sp.val = 13 := rfl
    rw [regListIndices_mem, hval, h]
    decide

theorem ldm_run (prof : Profile) (rn : Reg4) (rl : BitVec 16) (wb : Bool) (width : Nat) (s : State) :
    MOp.run sem (ldm rn rl wb width) (view s) =
      ((exec prof (.ldm rn rl wb width) s).elim .fault (fun t => .ok (view t)),
        loadMaskedTrace s (rn == NoCompiler.ISA.Armv7EM.Reg4.pc) rn rl) := by
  unfold ldm
  rw [loadMasked_run]
  · rw [loadMaskedResult_ldm prof]
  · intro h _
    intro he
    simp [he] at h
  · intro _ h
    rw [regListIndices_mem]
    intro ht
    simp at ht
    simp [ht] at h

private theorem loadMasked_permissions (s : State) (bad : Bool) (rn : Reg4) (rl : BitVec 16)
    (wb : Bool) (width : Nat) (P : Perm32)
    (h : loadMaskedResult s bad rn rl wb width ≠ none) :
    let skip := s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV
    let illegal := s.inITBlock && rl.getLsbD 15 && !s.lastInITBlock
    illegal = false ∧
      ((if skip then True else P.canRead (s.reg rn) (4 * popcount16 rl)) ↔
        ∀ e ∈ loadMaskedTrace s bad rn rl, e.allowedBy P) := by
  by_cases hil : (s.inITBlock && rl[15] && !s.lastInITBlock) = true
  · simp [loadMaskedResult, hil] at h
  have hbad : ¬((s.inITBlock = true ∧ rl[15] = true) ∧ s.lastInITBlock = false) := by
    intro hh
    exact hil (by simpa using hh)
  have hf : (s.inITBlock && rl.getLsbD 15 && !s.lastInITBlock) = false := Bool.eq_false_iff.2 hil
  refine ⟨hf, ?_⟩
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true
  · simp [loadMaskedTrace, hbad, hs]
  by_cases hb : bad = true <;> by_cases ha : aligned32 (s.reg rn) 4 <;>
    simp [loadMaskedResult, hbad, hs, hb, ha] at h
  simpa [hs, hb, ha, hbad, loadMaskedTrace, Ev.allowedBy, ← popcount16_eq_length rl] using
    (readWords_allowed P (s.reg rn) (regListIndices rl).length).symm

theorem pop_access (prof : Profile) (P : Perm32) (rl : BitVec 16) (width : Nat) (s : State)
    (hnf : exec prof (.pop rl width) s ≠ none) :
    InstrOk prof P (.pop rl width) s ↔ ∀ e ∈ loadMaskedTrace s (rl.getLsbD 13) NoCompiler.ISA.Armv7EM.Reg4.sp rl, e.allowedBy P := by
  rw [← loadMaskedResult_pop] at hnf
  obtain ⟨hil, hp⟩ := loadMasked_permissions s _ _ _ _ _ P hnf
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true
  · have hi : s.inITBlock = true := (Bool.and_eq_true_iff.mp hs).1
    have hl : ¬(rl[15] = true ∧ s.lastInITBlock = false) := by simpa [hi] using hil
    simpa [InstrOk, access, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, Instr.isBranch, hs, hl] using hp
  · simpa [InstrOk, access, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, hs] using hp

theorem ldm_access (prof : Profile) (P : Perm32) (rn : Reg4) (rl : BitVec 16)
    (wb : Bool) (width : Nat) (s : State) (hnf : exec prof (.ldm rn rl wb width) s ≠ none) :
    InstrOk prof P (.ldm rn rl wb width) s ↔ ∀ e ∈ loadMaskedTrace s (rn == NoCompiler.ISA.Armv7EM.Reg4.pc) rn rl, e.allowedBy P := by
  rw [← loadMaskedResult_ldm] at hnf
  obtain ⟨hil, hp⟩ := loadMasked_permissions s _ _ _ _ _ P hnf
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true
  · have hi : s.inITBlock = true := (Bool.and_eq_true_iff.mp hs).1
    have hl : ¬(rl[15] = true ∧ s.lastInITBlock = false) := by simpa [hi] using hil
    simpa [InstrOk, access, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, Instr.isBranch, hs, hl] using hp
  · simpa [InstrOk, access, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, hs] using hp

end NoCompiler.ISA.Armv7EM.Lowering
