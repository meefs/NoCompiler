import NoCompiler.ISA.AArch64.Model.Adequacy
open NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Typed

/-!
# W^X: an instruction keeps the executable bytes

Upstream's memory model makes executable bytes unwritable (`canWrite` asks for `w ∧ ¬x`) and every
store checks `canWrite` before it writes, so no instruction of the profile changes an executable
byte or any permission (`exec_keepX`). The whole process (`Proc.lean`) uses it to keep `.text`
loaded in both processes while they run it.
-/
namespace NoCompiler.Unzip.Prog
open NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Typed NoCompiler.ISA.AArch64.Adequacy Arm64

/-- `m'` keeps every executable byte of `m`, and every permission. -/
def KeepX (m m' : Memory) : Prop :=
  (∀ x, m.canExec x 1 = true → m'.read8 x = m.read8 x) ∧ ∀ x, m'.perm x = m.perm x

theorem KeepX.refl (m : Memory) : KeepX m m := ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem KeepX.trans {m m' m'' : Memory} (h : KeepX m m') (h' : KeepX m' m'') : KeepX m m'' :=
  ⟨fun x hx => by rw [h'.1 x (by rw [canExec_congr h.2]; exact hx), h.1 x hx],
   fun x => (h'.2 x).trans (h.2 x)⟩

theorem allPerm_at {m : Memory} {p : Option Arm64.Perm → Bool} :
    ∀ {n : Nat} {a : Word}, m.allPerm p a n = true → ∀ j < n, p (m.perm (a + BitVec.ofNat 64 j)) = true
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, a, h, j, hj => by
    simp only [Memory.allPerm, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := allPerm_at h.2 j (by omega)
      rwa [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_comm] at this

/-- A writable range holds no executable byte. -/
theorem ne_of_canWrite {m : Memory} {a : Word} {n : Nat} (h : m.canWrite a n = true) {x : Word}
    (hx : m.canExec x 1 = true) : ∀ j < n, x ≠ a + BitVec.ofNat 64 j := by
  intro j hj e
  have h1 := allPerm_at h j hj
  have h2 : (m.perm x).x = true := by simpa [Memory.canExec, Memory.allPerm] using hx
  rw [← e] at h1
  simp [h2] at h1

theorem keepX_writeSized {m : Memory} {sz : MemWidth} {a v : Word} (hw : m.canWrite a sz.bytes = true) :
    KeepX m (m.writeSized sz a v) :=
  ⟨fun x hx => NoCompiler.ISA.AArch64.Adequacy.read8_writeSized _ _ _ _ _ (ne_of_canWrite hw hx), fun x => perm_writeSized _ _ _ _ _⟩

set_option maxHeartbeats 4000000 in
/-- A store keeps the executable bytes: it writes only where `canWrite` allows. -/
theorem exec_keepX_wr {i : Arm64.Instr} {s : Arm64.State} {a : Word} {n : Nat}
    (h : access i s = .wr a n) : KeepX s.mem (NoCompiler.ISA.AArch64.exec i s).mem := by
  cases i
  all_goals first | (cases h; done) | (rw [access_immShift] at h; split at h <;> cases h) | skip
  case simdLdSt1Single isLoad q post rm opcode sBit size rn vt =>
    rw [access_lane] at h; split at h <;> cases h
  case simdLdStMulti isLoad q size n rn post rm vt =>
    rw [access_interleaved] at h
    split at h
    · cases h
    · rename_i valid
      cases isLoad
      · simp only [Bool.false_eq_true, ↓reduceIte, Access.wr.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [NoCompiler.ISA.AArch64.exec, execInstWithSvc, if_neg valid]
        by_cases ha : checkRegSPAligned s rn = true
        · by_cases hw : s.mem.canWrite (s.readReg64 rn) (n * (SimdMemSize.ofQ q).bytes) = true
          · refine ⟨fun x hx => ?_, fun x => ?_⟩
            · cases post <;> simpa [ha, hw] using
                (simdStoreRegs_out (SimdMemSize.ofQ q)
                  (simdInterleaveChunk q size n vt s.readVReg128) n vt (s.readReg64 rn) s.mem x
                  (ne_of_canWrite hw hx))
            · cases post <;> simpa [ha, hw] using
                (simdStoreRegs_mono (SimdMemSize.ofQ q)
                  (simdInterleaveChunk q size n vt s.readVReg128) n vt (s.readReg64 rn) s.mem).1 x
          · simp [ha, hw]; exact KeepX.refl _
        · simp [ha]; exact KeepX.refl _
      · simp at h
  case simdLdSt1Multi isLoad q size n rn post rm vt =>
    rw [access_ld1] at h
    cases isLoad
    rotate_left; · simp at h
    by_cases hb : checkRegSPAligned s rn = true
    · by_cases hw : s.mem.canWrite (s.readReg64 rn) (n * (SimdMemSize.ofQ q).bytes) = true
      · rw [exec_st1_eq hb hw]
        refine ⟨fun x hx => ?_, fun x => ?_⟩
        · unfold ld1Fin
          split <;> simp only [mem_advancePC, mem_writeReg64, mem_setMem] <;>
            exact simdStoreRegs_out _ _ _ _ _ _ x (ne_of_canWrite hw hx)
        · unfold ld1Fin
          split <;> simp only [mem_advancePC, mem_writeReg64, mem_setMem] <;>
            exact (simdStoreRegs_mono _ _ _ _ _ _).1 x
      · have e : (NoCompiler.ISA.AArch64.exec (.simdLdSt1Multi false q size n rn post rm vt) s).mem = s.mem := by
          simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, hb, hw]
        rw [e]; exact KeepX.refl _
    · have e : (NoCompiler.ISA.AArch64.exec (.simdLdSt1Multi false q size n rn post rm vt) s).mem = s.mem := by
        simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, hb]
      rw [e]; exact KeepX.refl _
  case strSimd sz vt addr =>
    by_cases hb : checkAddrSPAligned s addr = true
    · by_cases hw : s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true
      · rw [exec_strSimd_eq hb hw]
        refine ⟨fun x hx => ?_, fun x => ?_⟩
        · simp only [State.advancePC, wbState_mem, State.setMem]
          exact writeSimd_out _ _ _ _ x (ne_of_canWrite hw hx)
        · simp only [State.advancePC, wbState_mem, State.setMem]
          exact (writeSimd_mono _ _ _ _).1 x
      · have e : (NoCompiler.ISA.AArch64.exec (.strSimd sz vt addr) s).mem = s.mem := by
          simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, hb, hw]
        rw [e]; exact KeepX.refl _
    · have e : (NoCompiler.ISA.AArch64.exec (.strSimd sz vt addr) s).mem = s.mem := by
        simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, hb]
      rw [e]; exact KeepX.refl _
  case stpSimd sz vt1 vt2 addr =>
    by_cases hb : checkAddrSPAligned s addr = true
    · by_cases hw : s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true ∧
          s.mem.canWrite ((evalAddrMode s addr).1 + simdStep sz) sz.bytes = true
      · rw [exec_stpSimd_eq hb hw.1 hw.2]
        refine ⟨fun x hx => ?_, fun x => ?_⟩
        · simp only [State.advancePC, wbState_mem, mem_setMem]
          rw [writeSimd_out _ _ _ _ x (ne_of_canWrite hw.2 hx),
            writeSimd_out _ _ _ _ x (ne_of_canWrite hw.1 hx)]
        · simp only [State.advancePC, wbState_mem, State.setMem]
          exact ((writeSimd_mono _ _ _ _).trans (writeSimd_mono _ _ _ _)).1 x
      · have hf : s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = false ∨
            s.mem.canWrite ((evalAddrMode s addr).1 + simdStep sz) sz.bytes = false := by
          cases h1 : s.mem.canWrite (evalAddrMode s addr).1 sz.bytes <;>
            cases h2 : s.mem.canWrite ((evalAddrMode s addr).1 + simdStep sz) sz.bytes <;> simp_all
        have e : (NoCompiler.ISA.AArch64.exec (.stpSimd sz vt1 vt2 addr) s).mem = s.mem := by
          cases sz <;> simp only [simdStep, SimdMemSize.bytes] at hf <;>
            simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, hb, hf]
        rw [e]; exact KeepX.refl _
    · have e : (NoCompiler.ISA.AArch64.exec (.stpSimd sz vt1 vt2 addr) s).mem = s.mem := by
        simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, hb]
      rw [e]; exact KeepX.refl _
  · -- str
    rename_i sz rt addr
    simp only [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execStr]
    split
    · exact KeepX.refl _
    · split
      · exact KeepX.refl _
      · rename_i hw
        have hw' : s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true := by simpa using hw
        suffices H : ∀ m', m' = s.mem.writeSized sz (evalAddrMode s addr).1 (s.readReg64 rt) →
            KeepX s.mem m' from H _ (by split <;> rfl)
        rintro m' rfl
        exact keepX_writeSized hw'
  · -- stp
    rename_i w rt1 rt2 addr
    cases w
    all_goals simp only [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execStp]
    all_goals
      split
      · exact KeepX.refl _
      · split
        · exact KeepX.refl _
        · rename_i hw
          simp only [Bool.not_and, Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false]
            at hw
          first
            | suffices H : ∀ m', m' = (s.mem.writeSized .W32 (evalAddrMode s addr).1
                  (s.readReg64 rt1)).writeSized .W32 ((evalAddrMode s addr).1 + 4#64) (s.readReg64 rt2) →
                KeepX s.mem m' from H _ (by split <;> rfl)
              rintro m' rfl
              exact ⟨fun x hx => by
                rw [NoCompiler.ISA.AArch64.Adequacy.read8_writeSized _ _ _ _ _ (ne_of_canWrite hw.2 hx),
                  NoCompiler.ISA.AArch64.Adequacy.read8_writeSized _ _ _ _ _ (ne_of_canWrite hw.1 hx)],
                fun x => by rw [perm_writeSized, perm_writeSized]⟩
            | suffices H : ∀ m', m' = (s.mem.writeSized .X64 (evalAddrMode s addr).1
                  (s.readReg64 rt1)).writeSized .X64 ((evalAddrMode s addr).1 + 8#64) (s.readReg64 rt2) →
                KeepX s.mem m' from H _ (by split <;> rfl)
              rintro m' rfl
              exact ⟨fun x hx => by
                rw [NoCompiler.ISA.AArch64.Adequacy.read8_writeSized _ _ _ _ _ (ne_of_canWrite hw.2 hx),
                  NoCompiler.ISA.AArch64.Adequacy.read8_writeSized _ _ _ _ _ (ne_of_canWrite hw.1 hx)],
                fun x => by rw [perm_writeSized, perm_writeSized]⟩

/-- **W^X**: an instruction of the profile keeps the executable bytes and the permissions. -/
theorem exec_keepX {i : Arm64.Instr} {s : Arm64.State} (h : access i s ≠ .none) :
    KeepX s.mem (NoCompiler.ISA.AArch64.exec i s).mem := by
  cases ha : access i s with
  | none => exact absurd ha h
  | pure => rw [exec_mem_pure ha]; exact KeepX.refl _
  | rd a n => rw [exec_mem_rd ha]; exact KeepX.refl _
  | wr a n => exact exec_keepX_wr ha

end NoCompiler.Unzip.Prog
