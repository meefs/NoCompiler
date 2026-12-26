import NoCompiler.ISA.Armv7EM.Lowering.Memory

/-! Lowerings of the exclusives (`LDREX`, `STREX`, `CLREX`), proved against `exec`. -/

namespace NoCompiler.ISA.Armv7EM

open Machine

namespace Lowering

def exclusiveAddress (rn : Reg4) (imm : Nat) : VExp 32 Reg :=
  .bin .add (readReg rn) (.lit (BitVec.ofNat 32 imm))

/-- The address is aligned to `w` (always for a byte). -/
def exclusiveAligned (w : MemWidth) (a : VExp 32 Reg) : CExp 32 Reg :=
  match w with
  | .b => .tt
  | .h => .eq (.bin .and a (.lit 1#32)) (.lit 0#32)
  | .w => .eq (.bin .and a (.lit 3#32)) (.lit 0#32)

/-- `LDREX`: the load, then the monitor set. -/
def loadExclusive (w : MemWidth) (rt rn : Reg4) (imm : Nat) : List Op :=
  withIT false 4
    ([.guard (if ldrexBad rt rn then .not .tt else .tt),
      .load (some rt) ⟨w.bytes, w.bytes, false⟩ (exclusiveAddress rn imm),
      .opaque (.setExclusive true) [] []] ++ fallthrough 4)

/-- `STREX`: the alignment (a fault either way), the status in `rd`, the store when it is 0, then
    the monitor cleared. -/
def storeExclusive (w : MemWidth) (rd rt rn : Reg4) (imm : Nat) : List Op :=
  withIT false 4
    ([.guard (if strexBad rd rt rn then .not .tt else .tt),
      .guard (exclusiveAligned w (exclusiveAddress rn imm)),
      .opaque .exclusiveStatus [some rd] [],
      .ite (.eq (.reg (some rd)) (.lit 0#32))
        [.store ⟨w.bytes, w.bytes, false⟩ (exclusiveAddress rn imm) (readReg rt)] [],
      .opaque (.setExclusive false) [] []] ++ fallthrough 4)

/-- `CLREX`. -/
def clearExclusive : List Op :=
  withIT false 4 (.opaque (.setExclusive false) [] [] :: fallthrough 4)

private theorem and_mask_eq_zero (a : Word32) (k : Nat) (hk : k < 32) :
    (a &&& BitVec.ofNat 32 (2 ^ k - 1) = 0#32) ↔ a.toNat % 2 ^ k = 0 := by
  have hlt : 2 ^ k - 1 < 2 ^ 32 := by
    have : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.and_two_pow_sub_one_eq_mod]
  simp

theorem and3_eq_zero (a : Word32) : (a &&& 3#32 = 0#32) ↔ a.toNat % 4 = 0 :=
  and_mask_eq_zero a 2 (by omega)

theorem and1_eq_zero (a : Word32) : (a &&& 1#32 = 0#32) ↔ a.toNat % 2 = 0 :=
  and_mask_eq_zero a 1 (by omega)

def exclusiveReadTrace (w : MemWidth) (rn : Reg4) (imm : Nat) (s : State) : List (Ev 32) :=
  if s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV then []
  else [.rd (s.reg rn + BitVec.ofNat 32 imm) w.bytes]

def exclusiveWriteTrace (w : MemWidth) (rn : Reg4) (imm : Nat) (s : State) : List (Ev 32) :=
  if s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV then []
  else if s.excl then [.wr (s.reg rn + BitVec.ofNat 32 imm) w.bytes] else []

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1600000 in
theorem loadExclusive_run (prof : Profile) (w : MemWidth) (rt rn : Reg4) (imm : Nat) (s : State) :
    MOp.run sem (loadExclusive w rt rn imm) (view s) =
      ((exec prof (.ldrex w rt rn imm) s).elim .fault (fun s' => .ok (view s')),
       if (exec prof (.ldrex w rt rn imm) s).isSome then exclusiveReadTrace w rn imm s
       else if ldrexBad rt rn then [] else exclusiveReadTrace w rn imm s) := by
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  by_cases hcond : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
    s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hbad : ldrexBad rt rn = true <;>
  by_cases hal : (s.reg rn + BitVec.ofNat 32 imm).toNat % w.bytes = 0 <;>
  (try (have hb := hbad
        simp only [Bool.not_eq_true, ldrexBad, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hb
        obtain ⟨⟨h1, h2⟩, h3⟩ := hb
        have h1' := Ne.symm h1
        simp only [State.reg, h3, if_false] at hal)) <;>
  (try (exfalso; omega)) <;>
  simp [loadExclusive, exclusiveAddress, withIT, fallthrough, MOp.run_cons, MOp.exec1, MOp.step,
    VExp.eval, CExp.eval, BinOp.eval, seqR, MState.setReg, MState.setRegs, sem, view, readReg,
    exclusiveReadTrace, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal,
    Instr.isBranch, NoCompiler.ISA.Armv7EM.State.currentCond, NoCompiler.ISA.Armv7EM.State.inITBlock,
    State.reg, State.setPc, State.setReg, State.setExcl, NoCompiler.ISA.Armv7EM.State.advanceIT,
    spWriteGuard, Instr.width, aligned32, loadVal_eq, hzero, hcond, hbad, hal, *] <;>
  (try simp_all) <;>
  try (funext r; cases r <;> simp_all [Option.elim])

theorem loadExclusive_ok (prof : Profile) (P : Perm32) (w : MemWidth) (rt rn : Reg4) (imm : Nat)
    (s : State) :
    InstrOk prof P (.ldrex w rt rn imm) s ↔ ∀ e ∈ exclusiveReadTrace w rn imm s, e.allowedBy P := by
  by_cases hskip : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [InstrOk, access, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, Instr.isBranch,
    exclusiveReadTrace, hskip, Ev.allowedBy]

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 3200000 in
theorem storeExclusive_run (prof : Profile) (w : MemWidth) (rd rt rn : Reg4) (imm : Nat) (s : State) :
    MOp.run sem (storeExclusive w rd rt rn imm) (view s) =
      ((exec prof (.strex w rd rt rn imm) s).elim .fault (fun s' => .ok (view s')),
       if (exec prof (.strex w rd rt rn imm) s).isSome then exclusiveWriteTrace w rn imm s
       else []) := by
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  by_cases hcond : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
    s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hbad : strexBad rd rt rn = true <;>
  by_cases hex : s.excl = true <;>
  by_cases hal : (s.reg rn + BitVec.ofNat 32 imm).toNat % w.bytes = 0 <;>
  cases w <;>
  (try simp [MemWidth.bytes] at hal) <;>
  (try (have hb := hbad
        simp only [Bool.not_eq_true, strexBad, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hb
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hb
        have h4' := Ne.symm h4
        have h5' := Ne.symm h5
        simp only [State.reg, h3, if_false] at hal)) <;>
  (try (exfalso; omega)) <;>
  simp [storeExclusive, exclusiveAddress, exclusiveAligned, withIT, fallthrough, MOp.run_cons,
    MOp.exec1, MOp.step, VExp.eval, CExp.eval, BinOp.eval, seqR, MState.setReg, MState.setRegs, sem,
    view, readReg, exclusiveWriteTrace, exec, Instr.feature,
    NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch,
    NoCompiler.ISA.Armv7EM.State.currentCond, NoCompiler.ISA.Armv7EM.State.inITBlock, State.reg,
    State.setPc, State.setReg, State.setMem, State.setExcl, NoCompiler.ISA.Armv7EM.State.advanceIT,
    spWriteGuard, Instr.width, aligned32, MemWidth.bytes, and3_eq_zero, and1_eq_zero, hzero, hcond,
    hex, hal, hbad, *] <;>
  simp_all <;>
  try (funext r; cases r <;> simp_all [Option.elim])

set_option linter.constructorNameAsVariable false in
theorem storeExclusive_ok (prof : Profile) (P : Perm32) (w : MemWidth) (rd rt rn : Reg4) (imm : Nat)
    (s : State) :
    InstrOk prof P (.strex w rd rt rn imm) s ↔ ∀ e ∈ exclusiveWriteTrace w rn imm s, e.allowedBy P := by
  by_cases hskip : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  by_cases hex : s.excl = true <;>
  simp [InstrOk, access, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, Instr.isBranch,
    exclusiveWriteTrace, hskip, hex, Ev.allowedBy]

theorem clearExclusive_run (prof : Profile) (s : State) :
    MOp.run sem clearExclusive (view s) =
      ((exec prof .clrex s).elim .fault (fun s' => .ok (view s')), []) := by
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  by_cases hcond : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
    s.flagN s.flagZ s.flagC s.flagV = true <;>
  simp [clearExclusive, withIT, fallthrough, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval,
    CExp.eval, BinOp.eval, seqR, MState.setReg, MState.setRegs, sem, view, exec, Instr.feature,
    NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch,
    NoCompiler.ISA.Armv7EM.State.currentCond, NoCompiler.ISA.Armv7EM.State.inITBlock, State.setPc,
    State.setExcl, NoCompiler.ISA.Armv7EM.State.advanceIT, spWriteGuard, Instr.width, hzero, hcond] <;>
  try (funext r; cases r <;> simp [Option.elim])

end Lowering
end NoCompiler.ISA.Armv7EM
