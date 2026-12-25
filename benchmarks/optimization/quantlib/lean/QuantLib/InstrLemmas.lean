import QuantLib.Steps

/-!
# General-Purpose, Memory, and FP/SIMD 1-Step Lemmas on `NoCompiler.ISA.AArch64.exec`

Extends `QuantLib.Steps` with reusable 1-step state equations for every remaining AArch64
instruction form executed across the 6 out-of-place QuantLib kernels (`nc_cache_get`,
`nc_tb_mult`, `nc_tb_apply`, `nc_np_apply`, `nc_solve_direct`, `nc_solve_indirect`).
-/
namespace QuantLib.Steps

open NoCompiler NoCompiler.Core NoCompiler.ISA.AArch64 Arm64
open QuantLib.IEEE QuantLib.Guards

/-- Helper: `RegFile.write` overwrite. -/
@[simp] theorem reg_write_same (rf : RegFile) (r : BitVec 5) (v1 v2 : Word) :
    (rf.write r v1).write r v2 = rf.write r v2 := by
  apply RegFile.ext; funext i; by_cases h : i = r <;> simp [RegFile.write, h]

/-- Helper: `VRegFile.write` overwrite. -/
@[simp] theorem vreg_write_same (vf : VRegFile) (r : BitVec 5) (v1 v2 : BitVec 128) :
    (vf.write r v1).write r v2 = vf.write r v2 := by
  apply VRegFile.ext; funext i; by_cases h : i = r <;> simp [VRegFile.write, h]

/-! ## GPR Loads and Stores -/

theorem exec_ldrb_off (s : State) {t n : BitVec 5} (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : Word)
    (hr : s.mem.canRead (s.regs.read n + off) 1 = true) :
    NoCompiler.ISA.AArch64.exec (.ldr .W32 .B8 false (.gpr t) (.Offset (.gpr n) off)) s =
      (setR s t ((s.mem.read8 (s.regs.read n + off)).zeroExtend 64)).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    State.readReg64, State.writeReg, State.writeReg64,
    Memory.readSized, MemWidth.bytes, ht, hn, hr]

theorem exec_ldr64_off (s : State) {t n : BitVec 5} (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : Word)
    (hr : s.mem.canRead (s.regs.read n + off) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.ldr .W64 .X64 false (.gpr t) (.Offset (.gpr n) off)) s =
      (setR s t (s.mem.read64 (s.regs.read n + off))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    State.readReg64, State.writeReg, State.writeReg64, Memory.readSized, MemWidth.bytes,
    ht, hn, hr]

theorem exec_ldr64_sp (s : State) {t : BitVec 5} (ht : t ≠ 31#5) (off : Word)
    (hal : s.spAligned = true) (hr : s.mem.canRead (s.sp + off) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.ldr .W64 .X64 false (.gpr t) (.Offset .sp off)) s =
      (setR s t (s.mem.read64 (s.sp + off))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    State.readReg64, State.writeReg, State.writeReg64, Memory.readSized, MemWidth.bytes,
    ht, hal, hr]

theorem exec_ldr64_reg (s : State) {t n m : BitVec 5} (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5)
    (hr : s.mem.canRead (s.regs.read n + s.regs.read m) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.ldr .W64 .X64 false (.gpr t) (.RegOffset (.gpr n) (.gpr m) .UXTX 0)) s =
      (setR s t (s.mem.read64 (s.regs.read n + s.regs.read m))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
    State.readReg64, State.writeReg, State.writeReg64, Memory.readSized, MemWidth.bytes,
    ht, hn, hm, hr]

theorem exec_ldr64_post (s : State) {t n : BitVec 5} (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : Word)
    (hr : s.mem.canRead (s.regs.read n) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.ldr .W64 .X64 false (.gpr t) (.PostIndex (.gpr n) off)) s =
      (setR (setR s n (s.regs.read n + off)) t (s.mem.read64 (s.regs.read n))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    State.readReg64, State.writeReg, State.writeReg64, Memory.readSized, MemWidth.bytes,
    ht, hn, hr]

theorem exec_str64_off (s : State) {t n : BitVec 5} (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : Word)
    (hw : s.mem.canWrite (s.regs.read n + off) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.str .X64 (.gpr t) (.Offset (.gpr n) off)) s =
      (s.setMem (s.mem.write64 (s.regs.read n + off) (s.regs.read t))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    State.readReg64, Memory.writeSized, MemWidth.bytes, ht, hn, hw]

theorem exec_str64_xzr_off (s : State) {n : BitVec 5} (hn : n ≠ 31#5) (off : Word)
    (hw : s.mem.canWrite (s.regs.read n + off) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.str .X64 .xzr (.Offset (.gpr n) off)) s =
      (s.setMem (s.mem.write64 (s.regs.read n + off) 0#64)).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    State.readReg64, Memory.writeSized, MemWidth.bytes, hn, hw]

theorem exec_str64_sp (s : State) {t : BitVec 5} (ht : t ≠ 31#5) (off : Word)
    (hal : s.spAligned = true) (hw : s.mem.canWrite (s.sp + off) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.str .X64 (.gpr t) (.Offset .sp off)) s =
      (s.setMem (s.mem.write64 (s.sp + off) (s.regs.read t))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    State.readReg64, Memory.writeSized, MemWidth.bytes, ht, hal, hw]

theorem exec_ldp64_off (s : State) {t1 t2 n : BitVec 5} (ht1 : t1 ≠ 31#5) (ht2 : t2 ≠ 31#5)
    (hn : n ≠ 31#5) (off : Word)
    (hr1 : s.mem.canRead (s.regs.read n + off) 8 = true)
    (hr2 : s.mem.canRead (s.regs.read n + off + 8#64) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.ldp .W64 false (.gpr t1) (.gpr t2) (.Offset (.gpr n) off)) s =
      (setR (setR s t1 (s.mem.read64 (s.regs.read n + off))) t2
        (s.mem.read64 (s.regs.read n + off + 8#64))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    State.readReg64, State.writeReg, State.writeReg64, Memory.readSized, MemWidth.bytes,
    ht1, ht2, hn, hr1, hr2]

theorem exec_ldp64_sp (s : State) {t1 t2 : BitVec 5} (ht1 : t1 ≠ 31#5) (ht2 : t2 ≠ 31#5) (off : Word)
    (hal : s.spAligned = true)
    (hr1 : s.mem.canRead (s.sp + off) 8 = true)
    (hr2 : s.mem.canRead (s.sp + off + 8#64) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.ldp .W64 false (.gpr t1) (.gpr t2) (.Offset .sp off)) s =
      (setR (setR s t1 (s.mem.read64 (s.sp + off))) t2
        (s.mem.read64 (s.sp + off + 8#64))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    State.readReg64, State.writeReg, State.writeReg64, Memory.readSized, MemWidth.bytes,
    ht1, ht2, hal, hr1, hr2]

theorem exec_ldp64_sp_post (s : State) {t1 t2 : BitVec 5} (ht1 : t1 ≠ 31#5) (ht2 : t2 ≠ 31#5) (off : Word)
    (hal : s.spAligned = true)
    (hr1 : s.mem.canRead s.sp 8 = true)
    (hr2 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.ldp .W64 false (.gpr t1) (.gpr t2) (.PostIndex .sp off)) s =
      ({ setR (setR s t1 (s.mem.read64 s.sp)) t2 (s.mem.read64 (s.sp + 8#64)) with
         sp := s.sp + off }).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    State.readReg64, State.writeReg, State.writeReg64, Memory.readSized, MemWidth.bytes,
    ht1, ht2, hal, hr1, hr2]

theorem exec_stp64_sp_pre (s : State) {t1 t2 : BitVec 5} (ht1 : t1 ≠ 31#5) (ht2 : t2 ≠ 31#5) (off : Word)
    (hal : s.spAligned = true)
    (hw1 : s.mem.canWrite (s.sp + off) 8 = true)
    (hw2 : s.mem.canWrite (s.sp + off + 8#64) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.stp .W64 (.gpr t1) (.gpr t2) (.PreIndex .sp off)) s =
      ({ s with
         sp := s.sp + off
         mem := (s.mem.write64 (s.sp + off) (s.regs.read t1)).write64 (s.sp + off + 8#64) (s.regs.read t2) }).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    State.readReg64, State.writeReg64, State.setMem, Memory.writeSized, MemWidth.bytes,
    ht1, ht2, hal, hw1, hw2]

theorem exec_stp64_sp_off (s : State) {t1 t2 : BitVec 5} (ht1 : t1 ≠ 31#5) (ht2 : t2 ≠ 31#5) (off : Word)
    (hal : s.spAligned = true)
    (hw1 : s.mem.canWrite (s.sp + off) 8 = true)
    (hw2 : s.mem.canWrite (s.sp + off + 8#64) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.stp .W64 (.gpr t1) (.gpr t2) (.Offset .sp off)) s =
      (s.setMem ((s.mem.write64 (s.sp + off) (s.regs.read t1)).write64 (s.sp + off + 8#64) (s.regs.read t2))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    State.readReg64, State.setMem, Memory.writeSized, MemWidth.bytes,
    ht1, ht2, hal, hw1, hw2]

/-! ## Arithmetic, Shifts, Moves, and Conditional Comparisons -/

private theorem awc64_add (x y : Word) : (AddWithCarry64 x y false).1 = x + y := by
  unfold AddWithCarry64; dsimp only; bv_decide

private theorem awc64_sub (x y : Word) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64; dsimp only; bv_decide

theorem exec_add_imm64 (s : State) {d n : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    NoCompiler.ISA.AArch64.exec (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) s =
      (setR s d (s.regs.read n + imm.zeroExtend 64)).advancePC := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
    awc64_add, hd, hn]

theorem exec_add_imm32 (s : State) {d n : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    NoCompiler.ISA.AArch64.exec (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false) s =
      (setR s d (((s.regs.read n).truncate 32 + imm.zeroExtend 32).zeroExtend 64)).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    execAddSubImm, evalAddSub, AddWithCarry32, State.readReg, State.readReg32, State.readReg64,
    State.writeReg, State.writeReg64, State.advancePC, hd, hn]
  congr 1
  bv_decide

theorem exec_sub_imm64 (s : State) {d n : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    NoCompiler.ISA.AArch64.exec (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) s =
      (setR s d (s.regs.read n - imm.zeroExtend 64)).advancePC := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
    awc64_sub, hd, hn]

theorem exec_mov_to_sp_reg (s : State) {d : BitVec 5} (hd : d ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.addSubImm .W64 .ADD (.gpr d) .sp 0#12 false) s =
      (setR s d s.sp).advancePC := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
    awc64_add, hd]

theorem exec_sub_sp_imm (s : State) (imm : BitVec 12) :
    NoCompiler.ISA.AArch64.exec (.addSubImm .W64 .SUB .sp .sp imm false) s =
      ({ s with sp := s.sp - imm.zeroExtend 64 }).advancePC := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, awc64_sub]

theorem exec_add_sp_imm (s : State) (imm : BitVec 12) :
    NoCompiler.ISA.AArch64.exec (.addSubImm .W64 .ADD .sp .sp imm false) s =
      ({ s with sp := s.sp + imm.zeroExtend 64 }).advancePC := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, awc64_add]

theorem exec_add_shift (s : State) {d n m : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5)
    (sh : Nat) :
    NoCompiler.ISA.AArch64.exec (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL sh) s =
      (setR s d (s.regs.read n + (s.regs.read m <<< (sh % 64)))).advancePC := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execAddSubShift, evalAddSub,
    shiftVal, shift64, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
    State.advancePC, awc64_add, hd, hn, hm]

theorem exec_sub_shift0 (s : State) {d n m : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) s =
      (setR s d (s.regs.read n - s.regs.read m)).advancePC := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execAddSubShift, evalAddSub,
    shiftVal, shift64, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
    State.advancePC, awc64_sub, hd, hn, hm]

theorem exec_mov64 (s : State) {d m : BitVec 5} (hd : d ≠ 31#5) (hm : m ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s =
      (setR s d (s.regs.read m)).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    execLogicalShift, evalLogical, shiftVal, shift64, State.readReg, State.readReg64,
    State.writeReg, State.writeReg64, State.advancePC, hd, hm]

theorem exec_movz64_reg (s : State) {d : BitVec 5} (hd : d ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0) s =
      (setR s d 0#64).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    execLogicalShift, evalLogical, shiftVal, shift64, State.readReg, State.readReg64,
    State.writeReg, State.writeReg64, State.advancePC, hd]

theorem exec_and_imm64 (s : State) {d n : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : Word) :
    NoCompiler.ISA.AArch64.exec (.logicalImm .W64 .AND (.gpr d) (.gpr n) imm) s =
      (setR s d (s.regs.read n &&& imm)).advancePC := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execLogicalImm, evalLogical,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, hd, hn]

theorem exec_lsl3_64 (s : State) {d n : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 61 60) s =
      (setR s d (s.regs.read n <<< 3)).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    execBitfield, evalBitfield, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, hd, hn]

theorem exec_lsr3_64 (s : State) {d n : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 3 63) s =
      (setR s d (s.regs.read n >>> 3)).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    execBitfield, evalBitfield, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, hd, hn]

theorem exec_lsr32_64 (s : State) {d n : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 32 63) s =
      (setR s d (s.regs.read n >>> 32)).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    execBitfield, evalBitfield, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, hd, hn]

theorem exec_asr3_64 (s : State) {d n : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.bitfield .W64 .SBFM (.gpr d) (.gpr n) 3 63) s =
      (setR s d (BitVec.sshiftRight (s.regs.read n) 3)).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    execBitfield, evalBitfield, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, hd, hn]

end QuantLib.Steps
