import QuantLib.Steps
import QuantLib.InstrLemmas
import QuantLib.Stencils

/-!
# Additional Reusable AArch64 1-Step & Macro Lemmas for QuantLib Kernels

Kept in a separate module importing `QuantLib.Steps` and `QuantLib.InstrLemmas` so
already-verified kernel proofs (`TbMultEquiv`, `CacheEquiv`) stay cached while
`TbApplyEquiv`, `NpApplyEquiv`, `ThomasDirectEquiv`, and `ThomasIndirectEquiv` share
fast, uniform step lemmas.
-/
namespace QuantLib.Steps

open NoCompiler NoCompiler.Core NoCompiler.ISA.AArch64 Arm64
open QuantLib.IEEE QuantLib.Guards QuantLib.Stencils

/-! ## 1. Fast Branch Step Wrappers (Avoids Kernel Recursion on Backward Branches) -/

theorem add_sub_cancel_bv (a b : Word) : a + (b - a) = b := by bv_decide

theorem hwStep_b_to {s : State} {target : Word} (hrun : s.status = .Running)
    (hf : NoCompiler.ISA.AArch64.fetchMem s.mem s.pc = some (.b (target - s.pc))) :
    HwS s { s with pc := target } := by
  have := hwStep_of_fetch (s := s) hrun hf (by intro h; cases h)
  rw [exec_b] at this
  simpa only [State.setPC, add_sub_cancel_bv] using this

theorem hwStep_bCond_to {s : State} {cond : CondCode} {off target : Word}
    (hrun : s.status = .Running)
    (hf : NoCompiler.ISA.AArch64.fetchMem s.mem s.pc = some (.bCond cond off))
    (hc : ConditionHolds cond s.pstate = true) (ht : s.pc + off = target) :
    HwS s { s with pc := target } := by
  have := hwStep_of_fetch (s := s) hrun hf (by intro h; cases h)
  rw [exec_bCond] at this
  simpa only [hc, ↓reduceIte, State.setPC, ht] using this

theorem hwStep_bCond_fall {s : State} {cond : CondCode} {off next : Word}
    (hrun : s.status = .Running)
    (hf : NoCompiler.ISA.AArch64.fetchMem s.mem s.pc = some (.bCond cond off))
    (hc : ConditionHolds cond s.pstate = false) (hn : s.pc + 4#64 = next) :
    HwS s { s with pc := next } := by
  have := hwStep_of_fetch (s := s) hrun hf (by intro h; cases h)
  rw [exec_bCond] at this
  simpa only [hc, Bool.false_eq_true, ↓reduceIte, State.advancePC, hn] using this

theorem hwStep_cbz64_to {s : State} {isNZ : Bool} {r : BitVec 5} {off target : Word}
    (hr : r ≠ 31#5) (hrun : s.status = .Running)
    (hf : NoCompiler.ISA.AArch64.fetchMem s.mem s.pc = some (.cbz .W64 isNZ (.gpr r) off))
    (hc : (if isNZ then s.regs.read r != 0#64 else s.regs.read r == 0#64) = true)
    (ht : s.pc + off = target) :
    HwS s { s with pc := target } := by
  have := hwStep_of_fetch (s := s) hrun hf (by intro h; cases h)
  rw [exec_cbz64 s isNZ hr] at this
  simpa only [hc, ↓reduceIte, State.setPC, ht] using this

theorem hwStep_cbz64_fall {s : State} {isNZ : Bool} {r : BitVec 5} {off next : Word}
    (hr : r ≠ 31#5) (hrun : s.status = .Running)
    (hf : NoCompiler.ISA.AArch64.fetchMem s.mem s.pc = some (.cbz .W64 isNZ (.gpr r) off))
    (hc : (if isNZ then s.regs.read r != 0#64 else s.regs.read r == 0#64) = false)
    (hn : s.pc + 4#64 = next) :
    HwS s { s with pc := next } := by
  have := hwStep_of_fetch (s := s) hrun hf (by intro h; cases h)
  rw [exec_cbz64 s isNZ hr] at this
  simpa only [hc, Bool.false_eq_true, ↓reduceIte, State.advancePC, hn] using this

/-! ## 2. Additional GPR & Arithmetic 1-Step Lemmas -/

theorem exec_mov32 (s : State) {d m : BitVec 5} (hd : d ≠ 31#5) (hm : m ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s =
      (setR s d (((s.regs.read m).truncate 32).zeroExtend 64)).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    execLogicalShift, evalLogical, shiftVal, shift32, State.readReg, State.readReg32,
    State.readReg64, State.writeReg, State.writeReg64, State.advancePC, hd, hm]

theorem exec_movz_imm64 (s : State) {d : BitVec 5} (hd : d ≠ 31#5) (imm : BitVec 16) :
    NoCompiler.ISA.AArch64.exec (.moveWide .W64 .MOVZ (.gpr d) imm 0) s =
      (setR s d (imm.zeroExtend 64)).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    execMoveWide, State.writeReg, State.writeReg64, State.advancePC, hd]

theorem exec_movz_imm32 (s : State) {d : BitVec 5} (hd : d ≠ 31#5) (imm : BitVec 16) :
    NoCompiler.ISA.AArch64.exec (.moveWide .W32 .MOVZ (.gpr d) imm 0) s =
      (setR s d ((imm.zeroExtend 32).zeroExtend 64)).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    execMoveWide, State.writeReg, State.writeReg64, State.advancePC, hd]

theorem exec_add_reg0 (s : State) {d n m : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) s =
      (setR s d (s.regs.read n + s.regs.read m)).advancePC := by
  simpa using exec_add_shift s hd hn hm 0

theorem exec_sub_imm64_s (s : State) {d n : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    NoCompiler.ISA.AArch64.exec (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) s =
      let res := AddWithCarry64 (s.regs.read n) (~~~(imm.zeroExtend 64)) true
      ((setR s d (s.regs.read n - imm.zeroExtend 64)).setPState res.2).advancePC := by
  have hsub : (AddWithCarry64 (s.regs.read n) (~~~(imm.zeroExtend 64)) true).1 =
      s.regs.read n - imm.zeroExtend 64 := by
    unfold AddWithCarry64; dsimp only; bv_decide
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.setPState,
    State.advancePC, hd, hn, hsub]

theorem exec_tst_imm64 (s : State) {n : BitVec 5} (hn : n ≠ 31#5) (imm : Word) :
    NoCompiler.ISA.AArch64.exec (.logicalImm .W64 .ANDS .xzr (.gpr n) imm) s =
      let v := s.regs.read n &&& imm
      (s.setPState { n := v.msb, z := v == 0#64, c := false, v := false }).advancePC := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execLogicalImm, evalLogical,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.setPState,
    State.advancePC, hn]

theorem exec_ccmp_reg_lo (s : State) {n m : BitVec 5} (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.condCompareReg .W64 true (.gpr n) (.gpr m) 2#4 .CC) s =
      let ps' := if ConditionHolds .CC s.pstate
        then (AddWithCarry64 (s.regs.read n) (~~~(s.regs.read m)) true).2
        else PState.ofBits4 2#4
      (s.setPState ps').advancePC := by
  cases h : ConditionHolds .CC s.pstate <;>
    simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execCondCompare, evalAddSub,
      State.readReg, State.readReg64, State.setPState, State.advancePC, hn, hm, h]

theorem exec_lsr2_64 (s : State) {d n : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 2 63) s =
      (setR s d (s.regs.read n >>> 2)).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    execBitfield, evalBitfield, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, hd, hn]

theorem exec_lsl4_64 (s : State) {d n : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 60 59) s =
      (setR s d (s.regs.read n <<< 4)).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    execBitfield, evalBitfield, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, hd, hn]

theorem exec_udiv64 (s : State) {d n m : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.dataProc2 .W64 .UDIV (.gpr d) (.gpr n) (.gpr m)) s =
      (setR s d (if s.regs.read m == 0#64 then 0#64
                 else s.regs.read n / s.regs.read m)).advancePC := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execDataProc2,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, hd, hn, hm]

theorem exec_mul64 (s : State) {d n m : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.dataProc3 .W64 .MADD (.gpr d) (.gpr n) (.gpr m) .xzr) s =
      (setR s d (s.regs.read n * s.regs.read m)).advancePC := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execDataProc3,
    State.readReg64, State.writeReg, State.writeReg64, hd, hn, hm]

/-! ## 3. Additional FP & SIMD 1-Step Lemmas -/

private theorem zip1_2d_bits (vn vm : BitVec 128) :
    ((0#128 ||| (getSimdLane vn 64 0 <<< 0)) ||| (getSimdLane vm 64 0 <<< 64)) =
      pack2d (vn.truncate 64) (vm.truncate 64) := by
  unfold getSimdLane pack2d
  bv_decide

theorem exec_zip1_2d (s : State) (d n m : BitVec 5) :
    NoCompiler.ISA.AArch64.exec (.simdPermute true 3#2 m 3#3 n d) s =
      (setV s d (pack2d (s.readVReg64 n) (s.readVReg64 m))).advancePC := by
  have hloop :
      (Id.run do
        let mut acc : BitVec 128 := 0#128
        for i in [0:1] do
          let e0 := getSimdLane (s.readVReg128 n) 64 i
          let e1 := getSimdLane (s.readVReg128 m) 64 i
          acc := acc ||| (e0 <<< ((2 * i) * 64))
          acc := acc ||| (e1 <<< ((2 * i + 1) * 64))
        return acc) = pack2d (s.readVReg64 n) (s.readVReg64 m) := by
    simpa [State.readVReg64] using zip1_2d_bits (s.readVReg128 n) (s.readVReg128 m)
  unfold NoCompiler.ISA.AArch64.exec execInstWithSvc
  simp only [show (3#3 == 1#3 || 3#3 == 5#3 || 3#3 == 3#3 || 3#3 == 7#3) = true by decide,
    show (!(3#2 == 3#2 && !true)) = true by decide,
    show (3#3 == 1#3) = false by decide, show (3#3 == 5#3) = false by decide,
    show (3#3 == 3#3) = true by decide,
    ↓reduceIte, Bool.false_eq_true,
    show 8 <<< (3#2 : BitVec 2).toNat = 64 by decide,
    show 128 / 64 = 2 by decide,
    show 2 / 2 = 1 by decide]
  rw [hloop]
  rfl

theorem exec_fmov_one64 (s : State) (d : BitVec 5) :
    NoCompiler.ISA.AArch64.exec (.fpImm 1#2 0x70#8 d) s =
      (setD s d 0x3ff0000000000000#64).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    vfpExpandImm64, State.writeVReg64, State.writeVReg128, setD]

theorem exec_fmov_d_d (s : State) (d n : BitVec 5) :
    NoCompiler.ISA.AArch64.exec (.fpDataProc1 1#2 0#6 n d) s =
      (setD s d (s.readVReg64 n)).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    State.writeVReg64, State.writeVReg128, setD]

theorem exec_fmov_d_xzr (s : State) (d : BitVec 5) :
    NoCompiler.ISA.AArch64.exec (.fmovGprVec true 1#2 0#2 7#3 31#5 d) s =
      (setD s d 0#64).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    Reg.fromZRBits, State.readReg64, State.writeVReg64, State.writeVReg128, setD]

theorem exec_ldr_d_off (s : State) (t : BitVec 5) {n : BitVec 5} (hn : n ≠ 31#5) (off : Word)
    (hr : s.mem.canRead (s.regs.read n + off) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.ldrSimd .D64 t (.Offset (.gpr n) off)) s =
      (setD s t (s.mem.read64 (s.regs.read n + off))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    State.readReg64, Memory.readSimdSized, SimdMemSize.bytes, State.writeVReg128, setD, hn, hr]

theorem exec_ldr_d_pre (s : State) (t : BitVec 5) {n : BitVec 5} (hn : n ≠ 31#5) (off : Word)
    (hr : s.mem.canRead (s.regs.read n + off) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.ldrSimd .D64 t (.PreIndex (.gpr n) off)) s =
      (setD (setR s n (s.regs.read n + off)) t (s.mem.read64 (s.regs.read n + off))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    State.readReg64, State.writeReg64, Memory.readSimdSized, SimdMemSize.bytes, State.writeVReg128,
    setD, hn, hr]

theorem exec_str_d_off (s : State) (t : BitVec 5) {n : BitVec 5} (hn : n ≠ 31#5) (off : Word)
    (hw : s.mem.canWrite (s.regs.read n + off) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.strSimd .D64 t (.Offset (.gpr n) off)) s =
      (s.setMem (s.mem.write64 (s.regs.read n + off) (s.readVReg64 t))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    State.readReg64, State.readVReg64, Memory.writeSimdSized, SimdMemSize.bytes, hn, hw]

theorem exec_str_d_post (s : State) (t : BitVec 5) {n : BitVec 5} (hn : n ≠ 31#5) (off : Word)
    (hw : s.mem.canWrite (s.regs.read n) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.strSimd .D64 t (.PostIndex (.gpr n) off)) s =
      (setR (s.setMem (s.mem.write64 (s.regs.read n) (s.readVReg64 t))) n (s.regs.read n + off)).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    State.readReg64, State.writeReg64, State.readVReg64, Memory.writeSimdSized, SimdMemSize.bytes,
    setR, hn, hw]

theorem exec_ldp_d_off (s : State) (t1 t2 : BitVec 5) {n : BitVec 5} (hn : n ≠ 31#5) (off : Word)
    (hr1 : s.mem.canRead (s.regs.read n + off) 8 = true)
    (hr2 : s.mem.canRead (s.regs.read n + off + 8#64) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.ldpSimd .D64 t1 t2 (.Offset (.gpr n) off)) s =
      (setD (setD s t1 (s.mem.read64 (s.regs.read n + off))) t2
        (s.mem.read64 (s.regs.read n + off + 8#64))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    State.readReg64, Memory.readSimdSized, SimdMemSize.bytes, State.writeVReg128, setD, hn, hr1, hr2]

theorem exec_stp_d_off (s : State) (t1 t2 : BitVec 5) {n : BitVec 5} (hn : n ≠ 31#5) (off : Word)
    (hw1 : s.mem.canWrite (s.regs.read n + off) 8 = true)
    (hw2 : s.mem.canWrite (s.regs.read n + off + 8#64) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.stpSimd .D64 t1 t2 (.Offset (.gpr n) off)) s =
      (s.setMem ((s.mem.write64 (s.regs.read n + off) (s.readVReg64 t1)).write64
        (s.regs.read n + off + 8#64) (s.readVReg64 t2))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    State.readReg64, State.readVReg64, Memory.writeSimdSized, SimdMemSize.bytes, hn, hw1, hw2]

/-! ## 4. Reusable Bounds-Check Macro Lemmas (`cmp/ccmp #2, lo; b.hs`) -/

/-- Executes `cmp r1, rN; ccmp r2, rN, #2, lo; b.hs failPc` in 3 `HwS` steps. -/
theorem steps_bounds_pair {D : Dom} {c : Code} {s : State}
    {pc failPc : Word} {r1 r2 rN : BitVec 5}
    (h1 : r1 ≠ 31#5) (h2 : r2 ≠ 31#5) (hN : rN ≠ 31#5)
    (hpc : s.pc = pc) (hrun : s.status = .Running) (hl : c.LoadedA s.mem)
    (hD : ∀ k < 3, D.mem (pc + BitVec.ofNat 64 (4 * k)))
    (hi0 : (c.fetch pc).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr r1) (.gpr rN) .LSL 0))
    (hi1 : (c.fetch (pc + 4#64)).bind Arm64.decode = some (.condCompareReg .W64 true (.gpr r2) (.gpr rN) 2#4 .CC))
    (hi2 : (c.fetch (pc + 8#64)).bind Arm64.decode = some (.bCond .CS (failPc - (pc + 8#64)))) :
    let v1 := s.regs.read r1
    let v2 := s.regs.read r2
    let vN := s.regs.read rN
    let ps1 := (AddWithCarry64 v1 (~~~vN) true).2
    let ps2 := if ConditionHolds .CC ps1 then (AddWithCarry64 v2 (~~~vN) true).2 else PState.ofBits4 2#4
    if !ConditionHolds .CS ps2 then
      Core.Steps HwS (InD D) s { s with pc := pc + 12#64, pstate := ps2 }
    else
      Core.Steps HwS (InD D) s { s with pc := failPc, pstate := ps2 } := by
  obtain ⟨_, hf0, hd0⟩ := Option.bind_eq_some_iff.mp hi0
  obtain ⟨_, hf1, hd1⟩ := Option.bind_eq_some_iff.mp hi1
  obtain ⟨_, hf2, hd2⟩ := Option.bind_eq_some_iff.mp hi2
  let ps1 := (AddWithCarry64 (s.regs.read r1) (~~~(s.regs.read rN)) true).2
  let ps2 := if ConditionHolds .CC ps1 then (AddWithCarry64 (s.regs.read r2) (~~~(s.regs.read rN)) true).2 else PState.ofBits4 2#4
  let s1 : State := { s with pc := pc + 4#64, pstate := ps1 }
  let s2 : State := { s with pc := pc + 8#64, pstate := ps2 }
  have h8 : pc + 4#64 + 4#64 = pc + 8#64 := by bv_decide
  have h12 : pc + 8#64 + 4#64 = pc + 12#64 := by bv_decide
  have hD0 : D.mem s.pc := by rw [hpc]; simpa using hD 0 (by omega)
  have st0 : HwS s s1 := by
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hl (hpc ▸ hf0) hd0) (by intro h; cases h)
    rw [exec_cmp_reg s h1 hN] at this
    simpa [s1, ps1, hpc, State.advancePC, State.setPState] using this
  have st1 : HwS s1 s2 := by
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hl hf1 hd1) (by intro h; cases h)
    rw [exec_ccmp_reg_lo s1 h2 hN] at this
    simpa [s1, s2, ps2, h8, State.advancePC, State.setPState] using this
  dsimp only
  change if !ConditionHolds .CS ps2 then _ else _
  cases hcs : ConditionHolds .CS ps2
  · simp only [Bool.not_false, ↓reduceIte]
    have st2 : HwS s2 { s with pc := pc + 12#64, pstate := ps2 } :=
      hwStep_bCond_fall (s := s2) hrun (fetchMem_of_loaded hl hf2 hd2) hcs h12
    exact .step ⟨hD0, hrun⟩ st0 (.step ⟨hD 1 (by omega), hrun⟩ st1 (.step ⟨hD 2 (by omega), hrun⟩ st2 (.refl _)))
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have st2 : HwS s2 { s with pc := failPc, pstate := ps2 } :=
      hwStep_bCond_to (s := s2) hrun (fetchMem_of_loaded hl hf2 hd2) hcs (add_sub_cancel_bv _ _)
    exact .step ⟨hD0, hrun⟩ st0 (.step ⟨hD 1 (by omega), hrun⟩ st1 (.step ⟨hD 2 (by omega), hrun⟩ st2 (.refl _)))

/-- Executes `cmp r1, rN; ccmp r2, rN, #2, lo; ccmp r3, rN, #2, lo; ccmp r4, rN, #2, lo; b.hs failPc`
    in 5 `HwS` steps. -/
theorem steps_bounds_quad {D : Dom} {c : Code} {s : State}
    {pc failPc : Word} {r1 r2 r3 r4 rN : BitVec 5}
    (h1 : r1 ≠ 31#5) (h2 : r2 ≠ 31#5) (h3 : r3 ≠ 31#5) (h4 : r4 ≠ 31#5) (hN : rN ≠ 31#5)
    (hpc : s.pc = pc) (hrun : s.status = .Running) (hl : c.LoadedA s.mem)
    (hD : ∀ k < 5, D.mem (pc + BitVec.ofNat 64 (4 * k)))
    (hi0 : (c.fetch pc).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr r1) (.gpr rN) .LSL 0))
    (hi1 : (c.fetch (pc + 4#64)).bind Arm64.decode = some (.condCompareReg .W64 true (.gpr r2) (.gpr rN) 2#4 .CC))
    (hi2 : (c.fetch (pc + 8#64)).bind Arm64.decode = some (.condCompareReg .W64 true (.gpr r3) (.gpr rN) 2#4 .CC))
    (hi3 : (c.fetch (pc + 12#64)).bind Arm64.decode = some (.condCompareReg .W64 true (.gpr r4) (.gpr rN) 2#4 .CC))
    (hi4 : (c.fetch (pc + 16#64)).bind Arm64.decode = some (.bCond .CS (failPc - (pc + 16#64)))) :
    let vN := s.regs.read rN
    let ps1 := (AddWithCarry64 (s.regs.read r1) (~~~vN) true).2
    let ps2 := if ConditionHolds .CC ps1 then (AddWithCarry64 (s.regs.read r2) (~~~vN) true).2 else PState.ofBits4 2#4
    let ps3 := if ConditionHolds .CC ps2 then (AddWithCarry64 (s.regs.read r3) (~~~vN) true).2 else PState.ofBits4 2#4
    let ps4 := if ConditionHolds .CC ps3 then (AddWithCarry64 (s.regs.read r4) (~~~vN) true).2 else PState.ofBits4 2#4
    if !ConditionHolds .CS ps4 then
      Core.Steps HwS (InD D) s { s with pc := pc + 20#64, pstate := ps4 }
    else
      Core.Steps HwS (InD D) s { s with pc := failPc, pstate := ps4 } := by
  obtain ⟨_, hf0, hd0⟩ := Option.bind_eq_some_iff.mp hi0
  obtain ⟨_, hf1, hd1⟩ := Option.bind_eq_some_iff.mp hi1
  obtain ⟨_, hf2, hd2⟩ := Option.bind_eq_some_iff.mp hi2
  obtain ⟨_, hf3, hd3⟩ := Option.bind_eq_some_iff.mp hi3
  obtain ⟨_, hf4, hd4⟩ := Option.bind_eq_some_iff.mp hi4
  let vN := s.regs.read rN
  let ps1 := (AddWithCarry64 (s.regs.read r1) (~~~vN) true).2
  let ps2 := if ConditionHolds .CC ps1 then (AddWithCarry64 (s.regs.read r2) (~~~vN) true).2 else PState.ofBits4 2#4
  let ps3 := if ConditionHolds .CC ps2 then (AddWithCarry64 (s.regs.read r3) (~~~vN) true).2 else PState.ofBits4 2#4
  let ps4 := if ConditionHolds .CC ps3 then (AddWithCarry64 (s.regs.read r4) (~~~vN) true).2 else PState.ofBits4 2#4
  let s1 : State := { s with pc := pc + 4#64, pstate := ps1 }
  let s2 : State := { s with pc := pc + 8#64, pstate := ps2 }
  let s3 : State := { s with pc := pc + 12#64, pstate := ps3 }
  let s4 : State := { s with pc := pc + 16#64, pstate := ps4 }
  have h8 : pc + 4#64 + 4#64 = pc + 8#64 := by bv_decide
  have h12 : pc + 8#64 + 4#64 = pc + 12#64 := by bv_decide
  have h16 : pc + 12#64 + 4#64 = pc + 16#64 := by bv_decide
  have h20 : pc + 16#64 + 4#64 = pc + 20#64 := by bv_decide
  have hD0 : D.mem s.pc := by rw [hpc]; simpa using hD 0 (by omega)
  have st0 : HwS s s1 := by
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hl (hpc ▸ hf0) hd0) (by intro h; cases h)
    rw [exec_cmp_reg s h1 hN] at this
    simpa [s1, ps1, vN, hpc, State.advancePC, State.setPState] using this
  have st1 : HwS s1 s2 := by
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hl hf1 hd1) (by intro h; cases h)
    rw [exec_ccmp_reg_lo s1 h2 hN] at this
    simpa [s1, s2, ps2, vN, h8, State.advancePC, State.setPState] using this
  have st2 : HwS s2 s3 := by
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hl hf2 hd2) (by intro h; cases h)
    rw [exec_ccmp_reg_lo s2 h3 hN] at this
    simpa [s2, s3, ps3, vN, h12, State.advancePC, State.setPState] using this
  have st3 : HwS s3 s4 := by
    have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hl hf3 hd3) (by intro h; cases h)
    rw [exec_ccmp_reg_lo s3 h4 hN] at this
    simpa [s3, s4, ps4, vN, h16, State.advancePC, State.setPState] using this
  dsimp only
  change if !ConditionHolds .CS ps4 then _ else _
  cases hcs : ConditionHolds .CS ps4
  · simp only [Bool.not_false, ↓reduceIte]
    have st4 : HwS s4 { s with pc := pc + 20#64, pstate := ps4 } :=
      hwStep_bCond_fall (s := s4) hrun (fetchMem_of_loaded hl hf4 hd4) hcs h20
    exact .step ⟨hD0, hrun⟩ st0 (.step ⟨hD 1 (by omega), hrun⟩ st1 (.step ⟨hD 2 (by omega), hrun⟩ st2
      (.step ⟨hD 3 (by omega), hrun⟩ st3 (.step ⟨hD 4 (by omega), hrun⟩ st4 (.refl _)))))
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have st4 : HwS s4 { s with pc := failPc, pstate := ps4 } :=
      hwStep_bCond_to (s := s4) hrun (fetchMem_of_loaded hl hf4 hd4) hcs (add_sub_cancel_bv _ _)
    exact .step ⟨hD0, hrun⟩ st0 (.step ⟨hD 1 (by omega), hrun⟩ st1 (.step ⟨hD 2 (by omega), hrun⟩ st2
      (.step ⟨hD 3 (by omega), hrun⟩ st3 (.step ⟨hD 4 (by omega), hrun⟩ st4 (.refl _)))))

end QuantLib.Steps
