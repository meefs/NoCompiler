import NoCompiler.ISA.AArch64.Model.HardwareSteps
import NoCompiler.ISA.AArch64.Rel.Spec
import QuantLib.IEEE
import QuantLib.Guards
import Std.Tactic.BVDecide

/-! AArch64 instruction effects used by the QuantLib kernels. -/
namespace QuantLib.Steps

open NoCompiler NoCompiler.Core NoCompiler.ISA.AArch64 Arm64
open QuantLib.IEEE QuantLib.Guards

/-! ## 1. Reusable State Mutators & 1-Step `Arm64.exec` Lemmas -/

abbrev setR (s : State) (r : BitVec 5) (v : Word) : State := { s with regs := s.regs.write r v }
abbrev setV (s : State) (r : BitVec 5) (v : BitVec 128) : State := { s with vregs := s.vregs.write r v }
abbrev setD (s : State) (r : BitVec 5) (v : Word) : State := { s with vregs := s.vregs.write r (v.zeroExtend 128) }
abbrev setFl (s : State) (p : PState) : State := { s with pstate := p }

@[simp] theorem readVReg64_setD_eq (s : State) (r : BitVec 5) (v : Word) :
    (setD s r v).readVReg64 r = v := by
  simp only [State.readVReg64, State.readVReg128, VRegFile.read, VRegFile.write, ↓reduceIte]
  bv_decide

@[simp] theorem readVReg64_setD_ne (s : State) {r1 r2 : BitVec 5} (h : r2 ≠ r1) (v : Word) :
    (setD s r1 v).readVReg64 r2 = s.readVReg64 r2 := by
  simp [State.readVReg64, State.readVReg128, VRegFile.read, VRegFile.write, h]

@[simp] theorem readVReg128_setV_eq (s : State) (r : BitVec 5) (v : BitVec 128) :
    (setV s r v).readVReg128 r = v := by
  simp [State.readVReg128, VRegFile.read, VRegFile.write]

@[simp] theorem readVReg128_setV_ne (s : State) {r1 r2 : BitVec 5} (h : r2 ≠ r1) (v : BitVec 128) :
    (setV s r1 v).readVReg128 r2 = s.readVReg128 r2 := by
  simp [State.readVReg128, VRegFile.read, VRegFile.write, h]

@[simp] theorem read_write_eq (rf : RegFile) (r : BitVec 5) (v : Word) :
    (rf.write r v).read r = v := by simp [RegFile.read, RegFile.write]

@[simp] theorem read_write_ne (rf : RegFile) {r1 r2 : BitVec 5} (h : r2 ≠ r1) (v : Word) :
    (rf.write r1 v).read r2 = rf.read r2 := by simp [RegFile.read, RegFile.write, h]

theorem exec_b (s : State) (off : Word) :
    NoCompiler.ISA.AArch64.exec (.b off) s = s.setPC (s.pc + off) := rfl

theorem exec_bCond (s : State) (cond : CondCode) (off : Word) :
    NoCompiler.ISA.AArch64.exec (.bCond cond off) s =
      if ConditionHolds cond s.pstate then s.setPC (s.pc + off) else s.advancePC := rfl

theorem exec_cbz64 (s : State) (isNZ : Bool) {r : BitVec 5} (hr : r ≠ 31#5) (off : Word) :
    NoCompiler.ISA.AArch64.exec (.cbz .W64 isNZ (.gpr r) off) s =
      if (if isNZ then s.regs.read r != 0#64 else s.regs.read r == 0#64) then
        s.setPC (s.pc + off)
      else s.advancePC := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, State.readReg, State.readReg64, hr]

theorem exec_cbz32 (s : State) (isNZ : Bool) {r : BitVec 5} (hr : r ≠ 31#5) (off : Word) :
    NoCompiler.ISA.AArch64.exec (.cbz .W32 isNZ (.gpr r) off) s =
      let v := (s.regs.read r).truncate 32
      if (if isNZ then v != 0#32 else v == 0#32) then
        s.setPC (s.pc + off)
      else s.advancePC := by
  have hz : (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.read r)) = 0#64) ↔
      (BitVec.setWidth 32 (s.regs.read r) = 0#32) := by
    constructor <;> intro h <;> bv_decide
  cases isNZ <;> simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, State.readReg,
    State.readReg32, State.readReg64, hr, BitVec.zeroExtend, BitVec.truncate, hz]

theorem exec_ret (s : State) :
    NoCompiler.ISA.AArch64.exec (.ret (.gpr 30#5)) s = s.setPC (s.regs.read 30#5) := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, State.readReg64]

theorem exec_adds_shift0 (s : State) {d n m : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.addSubShift .W64 .ADDS (.gpr d) (.gpr n) (.gpr m) .LSL 0) s =
      let res := AddWithCarry64 (s.regs.read n) (s.regs.read m) false
      ((setR s d res.1).setPState res.2).advancePC := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execAddSubShift, evalAddSub,
    shiftVal, shift64, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
    State.setPState, State.advancePC, hd, hn, hm]

theorem exec_cmp_reg (s : State) {n m : BitVec 5} (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) s =
      (s.setPState (AddWithCarry64 (s.regs.read n) (~~~(s.regs.read m)) true).2).advancePC := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execAddSubShift, evalAddSub,
    shiftVal, shift64, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
    State.setPState, State.advancePC, hn, hm]

theorem exec_fmov_x_d (s : State) {d n : BitVec 5} (hd : d ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.fmovGprVec true 1#2 0#2 6#3 n d) s =
      (setR s d (s.readVReg64 n)).advancePC := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, Reg.fromZRBits, hd,
    State.writeReg64, State.advancePC]

theorem exec_ubfx_exp64 (s : State) {d n : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 52 62) s =
      (setR s d ((s.regs.read n >>> 52) &&& 0x7ff#64)).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    execBitfield, evalBitfield, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, hd, hn]

theorem exec_cmp_imm64 (s : State) {n : BitVec 5} (hn : n ≠ 31#5) (imm : BitVec 12) :
    NoCompiler.ISA.AArch64.exec (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) s =
      (s.setPState (AddWithCarry64 (s.regs.read n) (~~~(imm.zeroExtend 64)) true).2).advancePC := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.setPState,
    State.advancePC, hn]

theorem exec_eor_imm64 (s : State) {d n : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : Word) :
    NoCompiler.ISA.AArch64.exec (.logicalImm .W64 .EOR (.gpr d) (.gpr n) imm) s =
      (setR s d (s.regs.read n ^^^ imm)).advancePC := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execLogicalImm, evalLogical,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, hd, hn]

theorem exec_fcmp_zero64 (s : State) (n : BitVec 5) :
    NoCompiler.ISA.AArch64.exec (.fpCompare 1#2 0#5 0#2 n 8#5) s =
      ((s.setPState (evalFpCmp64 false (s.readVReg64 n) 0#64)).orFpsr
        (evalFpCmpFlags64 false (s.readVReg64 n) 0#64)).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc]

theorem exec_fcmp_reg64 (s : State) (n m : BitVec 5) :
    NoCompiler.ISA.AArch64.exec (.fpCompare 1#2 m 0#2 n 0#5) s =
      ((s.setPState (evalFpCmp64 false (s.readVReg64 n) (s.readVReg64 m))).orFpsr
        (evalFpCmpFlags64 false (s.readVReg64 n) (s.readVReg64 m))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc]

theorem exec_fmul64 (s : State) (d n m : BitVec 5) :
    NoCompiler.ISA.AArch64.exec (.fpDataProc2 1#2 m 0#4 n d) s =
      ((setD s d (fpMul64 (s.readVReg64 n) (s.readVReg64 m))).orFpsr
        (evalFp2OpFlags64 0#4 (s.readVReg64 n) (s.readVReg64 m))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc, evalFp2Op64,
    fp2Op, fpMul64, State.writeVReg64, State.writeVReg128, setD]

theorem exec_fdiv64 (s : State) (d n m : BitVec 5) :
    NoCompiler.ISA.AArch64.exec (.fpDataProc2 1#2 m 1#4 n d) s =
      ((setD s d (fpDiv64 (s.readVReg64 n) (s.readVReg64 m))).orFpsr
        (evalFp2OpFlags64 1#4 (s.readVReg64 n) (s.readVReg64 m))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc, evalFp2Op64,
    fp2Op, fpDiv64, State.writeVReg64, State.writeVReg128, setD]

theorem exec_fmadd64 (s : State) (d n m a : BitVec 5) :
    NoCompiler.ISA.AArch64.exec (.fpDataProc3 1#2 false m false a n d) s =
      ((setD s d (fpFma64 (s.readVReg64 a) (s.readVReg64 n) (s.readVReg64 m))).orFpsr
        (evalFp3OpFlags64 false false (s.readVReg64 n) (s.readVReg64 m) (s.readVReg64 a))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc, evalFp3Op64,
    fpFma64, fp3Op, State.writeVReg64, State.writeVReg128, setD]

theorem exec_fmsub64 (s : State) (d n m a : BitVec 5) :
    NoCompiler.ISA.AArch64.exec (.fpDataProc3 1#2 false m true a n d) s =
      ((setD s d ((fp3Op fpFormat64 false true (s.readVReg64 n) (s.readVReg64 m) (s.readVReg64 a)).1)).orFpsr
        (evalFp3OpFlags64 false true (s.readVReg64 n) (s.readVReg64 m) (s.readVReg64 a))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc, evalFp3Op64,
    State.writeVReg64, State.writeVReg128, setD]

theorem exec_fneg64 (s : State) (d n : BitVec 5) :
    NoCompiler.ISA.AArch64.exec (.fpDataProc1 1#2 2#6 n d) s =
      (setD s d (fpNeg fpFormat64 (s.readVReg64 n))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc, evalFp1Op64,
    fp1Op, State.writeVReg64, State.writeVReg128, setD]

theorem exec_fmul_2d (s : State) (d n m : BitVec 5) :
    NoCompiler.ISA.AArch64.exec (.simdThreeSame true true 1#2 m 0b11011#5 n d) s =
      let res := simdFpThreeSame true true 1#2 0b11011#5 (s.readVReg128 d) (s.readVReg128 n) (s.readVReg128 m)
      ((setV s d res.1).orFpsr res.2).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags, State.writeVReg128, setV]

theorem exec_fmla_2d (s : State) (d n m : BitVec 5) :
    NoCompiler.ISA.AArch64.exec (.simdThreeSame true false 1#2 m 0b11001#5 n d) s =
      let res := simdFpThreeSame true false 1#2 0b11001#5 (s.readVReg128 d) (s.readVReg128 n) (s.readVReg128 m)
      ((setV s d res.1).orFpsr res.2).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags, State.writeVReg128, setV]

theorem exec_ldr_q_reg (s : State) (t : BitVec 5) {n m : BitVec 5} (hn : n ≠ 31#5) (hm : m ≠ 31#5)
    (hr : s.mem.canRead (s.regs.read n + s.regs.read m) 16 = true) :
    NoCompiler.ISA.AArch64.exec (.ldrSimd .Q128 t (.RegOffset (.gpr n) (.gpr m) .UXTX 0)) s =
      (setV s t (s.mem.read128 (s.regs.read n + s.regs.read m))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
    State.readReg64, Memory.readSimdSized, SimdMemSize.bytes, State.writeVReg128, setV, hn, hm, hr]

theorem exec_str_q_reg (s : State) (t : BitVec 5) {n m : BitVec 5} (hn : n ≠ 31#5) (hm : m ≠ 31#5)
    (hw : s.mem.canWrite (s.regs.read n + s.regs.read m) 16 = true) :
    NoCompiler.ISA.AArch64.exec (.strSimd .Q128 t (.RegOffset (.gpr n) (.gpr m) .UXTX 0)) s =
      (s.setMem (s.mem.write128 (s.regs.read n + s.regs.read m) (s.readVReg128 t))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
    State.readReg64, Memory.writeSimdSized, SimdMemSize.bytes, hn, hm, hw]

theorem exec_ldr_d_reg (s : State) (t : BitVec 5) {n m : BitVec 5} (hn : n ≠ 31#5) (hm : m ≠ 31#5)
    (hr : s.mem.canRead (s.regs.read n + s.regs.read m) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.ldrSimd .D64 t (.RegOffset (.gpr n) (.gpr m) .UXTX 0)) s =
      (setD s t (s.mem.read64 (s.regs.read n + s.regs.read m))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
    State.readReg64, Memory.readSimdSized, SimdMemSize.bytes, State.writeVReg128, setD, hn, hm, hr]

theorem exec_ldr_d_reg_lsl3 (s : State) (t : BitVec 5) {n m : BitVec 5} (hn : n ≠ 31#5) (hm : m ≠ 31#5)
    (hr : s.mem.canRead (s.regs.read n + (s.regs.read m <<< 3)) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.ldrSimd .D64 t (.RegOffset (.gpr n) (.gpr m) .UXTX 3)) s =
      (setD s t (s.mem.read64 (s.regs.read n + (s.regs.read m <<< 3)))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
    State.readReg64, Memory.readSimdSized, SimdMemSize.bytes, State.writeVReg128, setD, hn, hm, hr]

theorem exec_str_d_reg (s : State) (t : BitVec 5) {n m : BitVec 5} (hn : n ≠ 31#5) (hm : m ≠ 31#5)
    (hw : s.mem.canWrite (s.regs.read n + s.regs.read m) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.strSimd .D64 t (.RegOffset (.gpr n) (.gpr m) .UXTX 0)) s =
      (s.setMem (s.mem.write64 (s.regs.read n + s.regs.read m) (s.readVReg64 t))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
    State.readReg64, State.readVReg64, Memory.writeSimdSized, SimdMemSize.bytes, hn, hm, hw]

/-! ## 2. Reusable Multi-Step Macro Lemmas on `Core.Steps HwS` -/

theorem steps_check_disjoint {D : Dom} {c : Code} {s : State}
    {pc failPc : Word} {a alen b blen t1 t2 : BitVec 5}
    (ha : a ≠ 31#5) (halen : alen ≠ 31#5) (hb : b ≠ 31#5) (hblen : blen ≠ 31#5)
    (ht1 : t1 ≠ 31#5) (ht2 : t2 ≠ 31#5)
    (hdisjRegs : t1 ≠ a ∧ t1 ≠ alen ∧ t1 ≠ b ∧ t1 ≠ blen ∧ t2 ≠ a ∧ t2 ≠ alen ∧ t2 ≠ b ∧ t2 ≠ blen ∧ t1 ≠ t2)
    (hpc : s.pc = pc) (hrun : s.status = .Running) (hl : c.LoadedA s.mem)
    (hD : ∀ k < 8, D.mem (pc + BitVec.ofNat 64 (4 * k)))
    (hi0 : (c.fetch pc).bind Arm64.decode = some (.addSubShift .W64 .ADDS (.gpr t1) (.gpr a) (.gpr alen) .LSL 0))
    (hi1 : (c.fetch (pc + 4#64)).bind Arm64.decode = some (.bCond .CS (failPc - (pc + 4#64))))
    (hi2 : (c.fetch (pc + 8#64)).bind Arm64.decode = some (.addSubShift .W64 .ADDS (.gpr t2) (.gpr b) (.gpr blen) .LSL 0))
    (hi3 : (c.fetch (pc + 12#64)).bind Arm64.decode = some (.bCond .CS (failPc - (pc + 12#64))))
    (hi4 : (c.fetch (pc + 16#64)).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr t1) (.gpr b) .LSL 0))
    (hi5 : (c.fetch (pc + 20#64)).bind Arm64.decode = some (.bCond .LS 12#64))
    (hi6 : (c.fetch (pc + 24#64)).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr t2) (.gpr a) .LSL 0))
    (hi7 : (c.fetch (pc + 28#64)).bind Arm64.decode = some (.bCond .HI (failPc - (pc + 28#64)))) :
    let va := s.regs.read a
    let valen := s.regs.read alen
    let vb := s.regs.read b
    let vblen := s.regs.read blen
    ∃ v1 v2 ps,
      if checkDisjointPasses va valen vb vblen then
        DisjointRanges va valen vb vblen ∧
        Core.Steps HwS (InD D) s
          { s with pc := pc + 32#64, pstate := ps, regs := (s.regs.write t1 v1).write t2 v2 }
      else
        Core.Steps HwS (InD D) s
          { s with pc := failPc, pstate := ps, regs := (s.regs.write t1 v1).write t2 v2 } := by
  obtain ⟨h1a, h1al, h1b, h1bl, h2a, h2al, h2b, h2bl, h12⟩ := hdisjRegs
  obtain ⟨w0, hf0, hd0⟩ := Option.bind_eq_some_iff.mp hi0
  obtain ⟨w1, hf1, hd1⟩ := Option.bind_eq_some_iff.mp hi1
  obtain ⟨w2, hf2, hd2⟩ := Option.bind_eq_some_iff.mp hi2
  obtain ⟨w3, hf3, hd3⟩ := Option.bind_eq_some_iff.mp hi3
  obtain ⟨w4, hf4, hd4⟩ := Option.bind_eq_some_iff.mp hi4
  obtain ⟨w5, hf5, hd5⟩ := Option.bind_eq_some_iff.mp hi5
  obtain ⟨w6, hf6, hd6⟩ := Option.bind_eq_some_iff.mp hi6
  obtain ⟨w7, hf7, hd7⟩ := Option.bind_eq_some_iff.mp hi7
  have hD0 : D.mem pc := by simpa using hD 0 (by omega)
  have hD1 : D.mem (pc + 4#64) := hD 1 (by omega)
  have hD2 : D.mem (pc + 8#64) := hD 2 (by omega)
  have hD3 : D.mem (pc + 12#64) := hD 3 (by omega)
  have hD4 : D.mem (pc + 16#64) := hD 4 (by omega)
  have hD5 : D.mem (pc + 20#64) := hD 5 (by omega)
  have hD6 : D.mem (pc + 24#64) := hD 6 (by omega)
  have hD7 : D.mem (pc + 28#64) := hD 7 (by omega)
  have hpc4 : pc + 4#64 + (failPc - (pc + 4#64)) = failPc := by bv_decide
  have hpc12 : pc + 12#64 + (failPc - (pc + 12#64)) = failPc := by bv_decide
  have hpc28 : pc + 28#64 + (failPc - (pc + 28#64)) = failPc := by bv_decide
  have hpc20 : pc + 20#64 + 12#64 = pc + 32#64 := by bv_decide
  let r1 := AddWithCarry64 (s.regs.read a) (s.regs.read alen) false
  let s1 : State := { s with pc := pc + 4#64, pstate := r1.2, regs := s.regs.write t1 r1.1 }
  have st0 : HwS s s1 := by
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hl (hpc ▸ hf0) hd0) (by intro h; cases h)
    rw [exec_adds_shift0 s ht1 ha halen] at this
    simpa [s1, State.advancePC, State.setPState, setR, hpc] using this
  by_cases hc1 : ConditionHolds .CS r1.2 = true
  · have hchk : checkDisjointPasses (s.regs.read a) (s.regs.read alen) (s.regs.read b) (s.regs.read blen) = false := by
      simp [checkDisjointPasses, r1, hc1]
    refine ⟨r1.1, s.regs.read t2, r1.2, ?_⟩
    simp only [hchk, Bool.false_eq_true, ↓reduceIte]
    have st1 : HwS s1 { s with pc := failPc, pstate := r1.2, regs := (s.regs.write t1 r1.1).write t2 (s.regs.read t2) } := by
      have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hl hf1 hd1) (by intro h; cases h)
      rw [exec_bCond] at this
      have hrw : (s.regs.write t1 r1.1).write t2 (s.regs.read t2) = s.regs.write t1 r1.1 := by
        apply RegFile.ext; funext x
        by_cases hx : x = t2
        · subst hx; simp [RegFile.write, RegFile.read, h12.symm]
        · simp [RegFile.write, hx]
      simpa [s1, State.setPC, hc1, hpc4, hrw] using this
    exact .step ⟨hpc ▸ hD0, hrun⟩ st0 (.step ⟨hD1, hrun⟩ st1 (.refl _))
  · have hc1f : ConditionHolds .CS r1.2 = false := by cases h : ConditionHolds .CS r1.2 <;> simp_all
    let s2 : State := { s with pc := pc + 8#64, pstate := r1.2, regs := s.regs.write t1 r1.1 }
    have st1 : HwS s1 s2 := by
      have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hl hf1 hd1) (by intro h; cases h)
      rw [exec_bCond] at this
      have h8 : pc + 4#64 + 4#64 = pc + 8#64 := by bv_decide
      simpa [s1, s2, State.advancePC, hc1f, h8] using this
    let r2 := AddWithCarry64 (s.regs.read b) (s.regs.read blen) false
    let s3 : State := { s with pc := pc + 12#64, pstate := r2.2, regs := (s.regs.write t1 r1.1).write t2 r2.1 }
    have st2 : HwS s2 s3 := by
      have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hl hf2 hd2) (by intro h; cases h)
      rw [exec_adds_shift0 s2 ht2 hb hblen] at this
      have h12 : pc + 8#64 + 4#64 = pc + 12#64 := by bv_decide
      simpa [s2, s3, State.advancePC, State.setPState, setR, read_write_ne _ h1b.symm,
        read_write_ne _ h1bl.symm, h12] using this
    by_cases hc2 : ConditionHolds .CS r2.2 = true
    · have hchk : checkDisjointPasses (s.regs.read a) (s.regs.read alen) (s.regs.read b) (s.regs.read blen) = false := by
        simp [checkDisjointPasses, r1, r2, hc1f, hc2]
      refine ⟨r1.1, r2.1, r2.2, ?_⟩
      simp only [hchk, Bool.false_eq_true, ↓reduceIte]
      have st3 : HwS s3 { s with pc := failPc, pstate := r2.2, regs := (s.regs.write t1 r1.1).write t2 r2.1 } := by
        have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hl hf3 hd3) (by intro h; cases h)
        rw [exec_bCond] at this
        simpa [s3, State.setPC, hc2, hpc12] using this
      exact .step ⟨hpc ▸ hD0, hrun⟩ st0
        (.step ⟨hD1, hrun⟩ st1
        (.step ⟨hD2, hrun⟩ st2
        (.step ⟨hD3, hrun⟩ st3 (.refl _))))
    · have hc2f : ConditionHolds .CS r2.2 = false := by cases h : ConditionHolds .CS r2.2 <;> simp_all
      let s4 : State := { s with pc := pc + 16#64, pstate := r2.2, regs := (s.regs.write t1 r1.1).write t2 r2.1 }
      have st3 : HwS s3 s4 := by
        have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hl hf3 hd3) (by intro h; cases h)
        rw [exec_bCond] at this
        have h16 : pc + 12#64 + 4#64 = pc + 16#64 := by bv_decide
        simpa [s3, s4, State.advancePC, hc2f, h16] using this
      let ps3 := (AddWithCarry64 r1.1 (~~~(s.regs.read b)) true).2
      let s5 : State := { s with pc := pc + 20#64, pstate := ps3, regs := (s.regs.write t1 r1.1).write t2 r2.1 }
      have st4 : HwS s4 s5 := by
        have := hwStep_of_fetch (s := s4) hrun (fetchMem_of_loaded hl hf4 hd4) (by intro h; cases h)
        rw [exec_cmp_reg s4 ht1 hb] at this
        have h20 : pc + 16#64 + 4#64 = pc + 20#64 := by bv_decide
        simpa [s4, s5, State.advancePC, State.setPState, read_write_ne _ h12,
          read_write_eq, read_write_ne _ h2b.symm, read_write_ne _ h1b.symm, h20] using this
      by_cases hc3 : ConditionHolds .LS ps3 = true
      · have hchk : checkDisjointPasses (s.regs.read a) (s.regs.read alen) (s.regs.read b) (s.regs.read blen) = true := by
          simp [checkDisjointPasses, r1, r2, ps3, hc1f, hc2f, hc3]
        refine ⟨r1.1, r2.1, ps3, ?_⟩
        simp only [hchk, ↓reduceIte]
        have st5 : HwS s5 { s with pc := pc + 32#64, pstate := ps3, regs := (s.regs.write t1 r1.1).write t2 r2.1 } := by
          have := hwStep_of_fetch (s := s5) hrun (fetchMem_of_loaded hl hf5 hd5) (by intro h; cases h)
          rw [exec_bCond] at this
          simpa [s5, State.setPC, hc3, hpc20] using this
        refine ⟨checkDisjoint_sound _ _ _ _ hchk,
          .step ⟨hpc ▸ hD0, hrun⟩ st0
          (.step ⟨hD1, hrun⟩ st1
          (.step ⟨hD2, hrun⟩ st2
          (.step ⟨hD3, hrun⟩ st3
          (.step ⟨hD4, hrun⟩ st4
          (.step ⟨hD5, hrun⟩ st5 (.refl _))))))⟩
      · have hc3f : ConditionHolds .LS ps3 = false := by cases h : ConditionHolds .LS ps3 <;> simp_all
        let s6 : State := { s with pc := pc + 24#64, pstate := ps3, regs := (s.regs.write t1 r1.1).write t2 r2.1 }
        have st5 : HwS s5 s6 := by
          have := hwStep_of_fetch (s := s5) hrun (fetchMem_of_loaded hl hf5 hd5) (by intro h; cases h)
          rw [exec_bCond] at this
          have h24 : pc + 20#64 + 4#64 = pc + 24#64 := by bv_decide
          simpa [s5, s6, State.advancePC, hc3f, h24] using this
        let ps4 := (AddWithCarry64 r2.1 (~~~(s.regs.read a)) true).2
        let s7 : State := { s with pc := pc + 28#64, pstate := ps4, regs := (s.regs.write t1 r1.1).write t2 r2.1 }
        have st6 : HwS s6 s7 := by
          have := hwStep_of_fetch (s := s6) hrun (fetchMem_of_loaded hl hf6 hd6) (by intro h; cases h)
          rw [exec_cmp_reg s6 ht2 ha] at this
          have h28 : pc + 24#64 + 4#64 = pc + 28#64 := by bv_decide
          simpa [s6, s7, State.advancePC, State.setPState, read_write_eq,
            read_write_ne _ h2a.symm, read_write_ne _ h1a.symm, h28] using this
        by_cases hc4 : ConditionHolds .HI ps4 = true
        · have hchk : checkDisjointPasses (s.regs.read a) (s.regs.read alen) (s.regs.read b) (s.regs.read blen) = false := by
            simp [checkDisjointPasses, r1, r2, ps3, ps4, hc1f, hc2f, hc3f, hc4]
          refine ⟨r1.1, r2.1, ps4, ?_⟩
          simp only [hchk, Bool.false_eq_true, ↓reduceIte]
          have st7 : HwS s7 { s with pc := failPc, pstate := ps4, regs := (s.regs.write t1 r1.1).write t2 r2.1 } := by
            have := hwStep_of_fetch (s := s7) hrun (fetchMem_of_loaded hl hf7 hd7) (by intro h; cases h)
            rw [exec_bCond] at this
            simpa [s7, State.setPC, hc4, hpc28] using this
          exact .step ⟨hpc ▸ hD0, hrun⟩ st0
            (.step ⟨hD1, hrun⟩ st1
            (.step ⟨hD2, hrun⟩ st2
            (.step ⟨hD3, hrun⟩ st3
            (.step ⟨hD4, hrun⟩ st4
            (.step ⟨hD5, hrun⟩ st5
            (.step ⟨hD6, hrun⟩ st6
            (.step ⟨hD7, hrun⟩ st7 (.refl _))))))))
        · have hc4f : ConditionHolds .HI ps4 = false := by cases h : ConditionHolds .HI ps4 <;> simp_all
          have hchk : checkDisjointPasses (s.regs.read a) (s.regs.read alen) (s.regs.read b) (s.regs.read blen) = true := by
            simp [checkDisjointPasses, r1, r2, ps3, ps4, hc1f, hc2f, hc3f, hc4f]
          refine ⟨r1.1, r2.1, ps4, ?_⟩
          simp only [hchk, ↓reduceIte]
          have st7 : HwS s7 { s with pc := pc + 32#64, pstate := ps4, regs := (s.regs.write t1 r1.1).write t2 r2.1 } := by
            have := hwStep_of_fetch (s := s7) hrun (fetchMem_of_loaded hl hf7 hd7) (by intro h; cases h)
            rw [exec_bCond] at this
            have h32 : pc + 28#64 + 4#64 = pc + 32#64 := by bv_decide
            simpa [s7, State.advancePC, hc4f, h32] using this
          exact ⟨checkDisjoint_sound _ _ _ _ hchk,
            .step ⟨hpc ▸ hD0, hrun⟩ st0
            (.step ⟨hD1, hrun⟩ st1
            (.step ⟨hD2, hrun⟩ st2
            (.step ⟨hD3, hrun⟩ st3
            (.step ⟨hD4, hrun⟩ st4
            (.step ⟨hD5, hrun⟩ st5
            (.step ⟨hD6, hrun⟩ st6
            (.step ⟨hD7, hrun⟩ st7 (.refl _))))))))⟩

private theorem finite_cmp_z (x : Word) :
    (AddWithCarry64 ((x >>> 52) &&& 0x7ff#64) (~~~(BitVec.zeroExtend 64 0x7ff#12)) true).2.z =
      !isFinite64 x := by
  unfold isFinite64 AddWithCarry64
  dsimp only
  bv_decide

theorem steps_check_finite {D : Dom} {c : Code} {s : State}
    {pc failPc : Word} {dreg tmp : BitVec 5} (ht : tmp ≠ 31#5)
    (hpc : s.pc = pc) (hrun : s.status = .Running) (hl : c.LoadedA s.mem)
    (hD : ∀ k < 4, D.mem (pc + BitVec.ofNat 64 (4 * k)))
    (hi0 : (c.fetch pc).bind Arm64.decode = some (.fmovGprVec true 1#2 0#2 6#3 dreg tmp))
    (hi1 : (c.fetch (pc + 4#64)).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr tmp) (.gpr tmp) 52 62))
    (hi2 : (c.fetch (pc + 8#64)).bind Arm64.decode = some (.addSubImm .W64 .SUBS .xzr (.gpr tmp) 0x7ff#12 false))
    (hi3 : (c.fetch (pc + 12#64)).bind Arm64.decode = some (.bCond .EQ (failPc - (pc + 12#64)))) :
    let v := s.readVReg64 dreg
    ∃ vt ps,
      if isFinite64 v then
        Core.Steps HwS (InD D) s { s with pc := pc + 16#64, pstate := ps, regs := s.regs.write tmp vt }
      else
        Core.Steps HwS (InD D) s { s with pc := failPc, pstate := ps, regs := s.regs.write tmp vt } := by
  obtain ⟨w0, hf0, hd0⟩ := Option.bind_eq_some_iff.mp hi0
  obtain ⟨w1, hf1, hd1⟩ := Option.bind_eq_some_iff.mp hi1
  obtain ⟨w2, hf2, hd2⟩ := Option.bind_eq_some_iff.mp hi2
  obtain ⟨w3, hf3, hd3⟩ := Option.bind_eq_some_iff.mp hi3
  have hD0 : D.mem pc := by simpa using hD 0 (by omega)
  let v := s.readVReg64 dreg
  let e := (v >>> 52) &&& 0x7ff#64
  let ps := (AddWithCarry64 e (~~~(BitVec.zeroExtend 64 0x7ff#12)) true).2
  let s1 : State := { s with pc := pc + 4#64, regs := s.regs.write tmp v }
  let s2 : State := { s with pc := pc + 8#64, regs := s.regs.write tmp e }
  let s3 : State := { s with pc := pc + 12#64, pstate := ps, regs := s.regs.write tmp e }
  have st0 : HwS s s1 := by
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hl (hpc ▸ hf0) hd0) (by intro h; cases h)
    rw [exec_fmov_x_d s ht] at this
    simpa [s1, State.advancePC, setR, hpc] using this
  have st1 : HwS s1 s2 := by
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hl hf1 hd1) (by intro h; cases h)
    rw [exec_ubfx_exp64 s1 ht ht] at this
    have h8 : pc + 4#64 + 4#64 = pc + 8#64 := by bv_decide
    have hw : (s.regs.write tmp v).write tmp e = s.regs.write tmp e := by
      apply RegFile.ext; funext x; by_cases h : x = tmp <;> simp [RegFile.write, h]
    simp only [s1, State.advancePC, read_write_eq, h8] at this
    change HwS s1 { s with pc := pc + 8#64, regs := (s.regs.write tmp v).write tmp e } at this
    rwa [hw] at this
  have st2 : HwS s2 s3 := by
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hl hf2 hd2) (by intro h; cases h)
    rw [exec_cmp_imm64 s2 ht 0x7ff#12] at this
    have h12 : pc + 8#64 + 4#64 = pc + 12#64 := by bv_decide
    simp only [s2, State.advancePC, State.setPState, read_write_eq, h12] at this
    exact this
  refine ⟨e, ps, ?_⟩
  have hz : ps.z = !isFinite64 v := finite_cmp_z v
  have h12f : pc + 12#64 + (failPc - (pc + 12#64)) = failPc := by bv_decide
  have h16 : pc + 12#64 + 4#64 = pc + 16#64 := by bv_decide
  cases hf : isFinite64 v
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have st3 : HwS s3 { s with pc := failPc, pstate := ps, regs := s.regs.write tmp e } := by
      have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hl hf3 hd3) (by intro h; cases h)
      rw [exec_bCond] at this
      simpa [s3, ConditionHolds, hz, hf, State.setPC, h12f] using this
    exact .step ⟨hpc ▸ hD0, hrun⟩ st0
      (.step ⟨hD 1 (by omega), hrun⟩ st1
      (.step ⟨hD 2 (by omega), hrun⟩ st2
      (.step ⟨hD 3 (by omega), hrun⟩ st3 (.refl _))))
  · simp only [↓reduceIte]
    have st3 : HwS s3 { s with pc := pc + 16#64, pstate := ps, regs := s.regs.write tmp e } := by
      have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hl hf3 hd3) (by intro h; cases h)
      rw [exec_bCond] at this
      simpa [s3, ConditionHolds, hz, hf, State.advancePC, h16] using this
    exact .step ⟨hpc ▸ hD0, hrun⟩ st0
      (.step ⟨hD 1 (by omega), hrun⟩ st1
      (.step ⟨hD 2 (by omega), hrun⟩ st2
      (.step ⟨hD 3 (by omega), hrun⟩ st3 (.refl _))))

private theorem notNegZero_xor_zero (x : Word) :
    ((x ^^^ 0x8000000000000000#64) == 0#64) = !notNegZero64 x := by
  unfold notNegZero64
  bv_decide

theorem steps_check_not_negzero {D : Dom} {c : Code} {s : State}
    {pc failPc : Word} {dreg tmp : BitVec 5} (ht : tmp ≠ 31#5)
    (hpc : s.pc = pc) (hrun : s.status = .Running) (hl : c.LoadedA s.mem)
    (hD : ∀ k < 3, D.mem (pc + BitVec.ofNat 64 (4 * k)))
    (hi0 : (c.fetch pc).bind Arm64.decode = some (.fmovGprVec true 1#2 0#2 6#3 dreg tmp))
    (hi1 : (c.fetch (pc + 4#64)).bind Arm64.decode = some (.logicalImm .W64 .EOR (.gpr tmp) (.gpr tmp) 0x8000000000000000#64))
    (hi2 : (c.fetch (pc + 8#64)).bind Arm64.decode = some (.cbz .W64 false (.gpr tmp) (failPc - (pc + 8#64)))) :
    let v := s.readVReg64 dreg
    ∃ vt,
      if notNegZero64 v then
        Core.Steps HwS (InD D) s { s with pc := pc + 12#64, regs := s.regs.write tmp vt }
      else
        Core.Steps HwS (InD D) s { s with pc := failPc, regs := s.regs.write tmp vt } := by
  obtain ⟨w0, hf0, hd0⟩ := Option.bind_eq_some_iff.mp hi0
  obtain ⟨w1, hf1, hd1⟩ := Option.bind_eq_some_iff.mp hi1
  obtain ⟨w2, hf2, hd2⟩ := Option.bind_eq_some_iff.mp hi2
  have hD0 : D.mem pc := by simpa using hD 0 (by omega)
  let v := s.readVReg64 dreg
  let e := v ^^^ 0x8000000000000000#64
  let s1 : State := { s with pc := pc + 4#64, regs := s.regs.write tmp v }
  let s2 : State := { s with pc := pc + 8#64, regs := s.regs.write tmp e }
  have st0 : HwS s s1 := by
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hl (hpc ▸ hf0) hd0) (by intro h; cases h)
    rw [exec_fmov_x_d s ht] at this
    simpa [s1, State.advancePC, setR, hpc] using this
  have st1 : HwS s1 s2 := by
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hl hf1 hd1) (by intro h; cases h)
    rw [exec_eor_imm64 s1 ht ht 0x8000000000000000#64] at this
    have h8 : pc + 4#64 + 4#64 = pc + 8#64 := by bv_decide
    have hw : (s.regs.write tmp v).write tmp e = s.regs.write tmp e := by
      apply RegFile.ext; funext x; by_cases h : x = tmp <;> simp [RegFile.write, h]
    simp only [s1, State.advancePC, read_write_eq, h8] at this
    change HwS s1 { s with pc := pc + 8#64, regs := (s.regs.write tmp v).write tmp e } at this
    rwa [hw] at this
  refine ⟨e, ?_⟩
  have hz : (e == 0#64) = !notNegZero64 v := notNegZero_xor_zero v
  have h8f : pc + 8#64 + (failPc - (pc + 8#64)) = failPc := by bv_decide
  have h12 : pc + 8#64 + 4#64 = pc + 12#64 := by bv_decide
  cases hnz : notNegZero64 v
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have st2 : HwS s2 { s with pc := failPc, regs := s.regs.write tmp e } := by
      have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hl hf2 hd2) (by intro h; cases h)
      rw [exec_cbz64 s2 false ht] at this
      simpa [s2, read_write_eq, hz, hnz, State.setPC, h8f] using this
    exact .step ⟨hpc ▸ hD0, hrun⟩ st0
      (.step ⟨hD 1 (by omega), hrun⟩ st1
      (.step ⟨hD 2 (by omega), hrun⟩ st2 (.refl _)))
  · simp only [↓reduceIte]
    have st2 : HwS s2 { s with pc := pc + 12#64, regs := s.regs.write tmp e } := by
      have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hl hf2 hd2) (by intro h; cases h)
      rw [exec_cbz64 s2 false ht] at this
      simpa [s2, read_write_eq, hz, hnz, State.advancePC, h12] using this
    exact .step ⟨hpc ▸ hD0, hrun⟩ st0
      (.step ⟨hD 1 (by omega), hrun⟩ st1
      (.step ⟨hD 2 (by omega), hrun⟩ st2 (.refl _)))

end QuantLib.Steps
