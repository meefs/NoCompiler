import NoCompiler.Deployment.Binding.ThumbObject
import NoCompiler.ISA.Armv7EM.Rel.Spec

/-! PC transport for Thumb instructions whose addresses and operands do not
    expose the code placement. -/
namespace NoCompiler.Deployment.Binding.ThumbCanonical

open NoCompiler.ISA.Armv7EM

def shiftPc (d : Addr32) (s : State) : State := s.setPc (s.pc + d)

inductive Safe : Instr → Type
  | nop : Safe (.nop width)
  | branch : Safe (.b off width)
  | cond : Safe (.bCond cc off width)
  | immediate : Safe (.movImm rd imm flags it carry width)
  | moveTop : rd ≠ Reg4.pc → rd ≠ Reg4.sp → Safe (.movt rd imm)
  | compareNegative : rn ≠ Reg4.pc → rm ≠ Reg4.pc → Safe (.cmnReg rn rm sh amt width)
  | compareNegativeImmediate : rn ≠ Reg4.pc → Safe (.cmnImm rn imm)
  | movRegister : rd ≠ Reg4.pc → rd ≠ Reg4.sp → rm ≠ Reg4.pc → Safe (.movReg rd rm flags width)
  | extendRegister : rd ≠ Reg4.pc → rd ≠ Reg4.sp → rm ≠ Reg4.pc →
      Safe (.extend signed half rd rm rot width)
  | addConst : rd ≠ Reg4.pc → rd ≠ Reg4.sp → rn ≠ Reg4.pc → Safe (.addImm rd rn imm flags it width)
  | subConst : rd ≠ Reg4.pc → rd ≠ Reg4.sp → rn ≠ Reg4.pc → Safe (.subImm rd rn imm flags it width)
  | dualAccumulate : rdLo ≠ Reg4.pc → rdHi ≠ Reg4.pc → rn ≠ Reg4.pc → rm ≠ Reg4.pc →
      Safe (.smlald rdLo rdHi rn rm swap)
  | addShifted : rd ≠ Reg4.pc → rd ≠ Reg4.sp → rn ≠ Reg4.pc → rm ≠ Reg4.pc →
      Safe (.addReg rd rn rm shift amt flags it width)
  | shiftByReg : rd ≠ Reg4.pc → rd ≠ Reg4.sp → rn ≠ Reg4.pc → rm ≠ Reg4.pc →
      Safe (.shiftReg op rd rn rm flags it width)
  | shiftByImm : rd ≠ Reg4.pc → rd ≠ Reg4.sp → rm ≠ Reg4.pc →
      Safe (.shiftImm op rd rm amt flags it width)
  | compareImmediate : rn ≠ Reg4.pc → Safe (.cmpImm rn imm width)
  | compareRegister : rn ≠ Reg4.pc → rm ≠ Reg4.pc → Safe (.cmpReg rn rm sh amt width)
  | longAccumulate : rdLo ≠ Reg4.pc → rdHi ≠ Reg4.pc → rn ≠ Reg4.pc → rm ≠ Reg4.pc →
      Safe (.smlal rdLo rdHi rn rm)
  | extendLanes : rd ≠ Reg4.pc → rd ≠ Reg4.sp → rm ≠ Reg4.pc →
      Safe (.extend16 signed rd rn rm rot)
  | accumulateLanes : rd ≠ Reg4.pc → rd ≠ Reg4.sp → rn ≠ Reg4.pc → rm ≠ Reg4.pc → ra ≠ Reg4.pc →
      Safe (.smlad rd rn rm ra swap)
  | logicImmediate : rd ≠ Reg4.pc → rd ≠ Reg4.sp → rn ≠ Reg4.pc →
      Safe (.logImm op rd rn imm flags carry)
  | logicRegister : rd ≠ Reg4.pc → rd ≠ Reg4.sp → rn ≠ Reg4.pc → rm ≠ Reg4.pc →
      Safe (.logReg op rd rn rm shift amt flags it width)
  | multiply : rd ≠ Reg4.pc → rd ≠ Reg4.sp → rn ≠ Reg4.pc → rm ≠ Reg4.pc →
      Safe (.mul rd rn rm flags it width)
  | multiplySubtract : rd ≠ Reg4.pc → rd ≠ Reg4.sp → rn ≠ Reg4.pc → rm ≠ Reg4.pc → ra ≠ Reg4.pc →
      Safe (.mls rd rn rm ra)
  | clearBits : rd ≠ Reg4.pc → rd ≠ Reg4.sp → Safe (.bfc rd lsb msb)
  | storeRegister : rt ≠ Reg4.pc → rn ≠ Reg4.pc → rm ≠ Reg4.pc →
      Safe (.str w rt rn (.reg rm sh) width)
  | saturate : rd ≠ Reg4.pc → rd ≠ Reg4.sp → rn ≠ Reg4.pc →
      Safe (.sat signed rd rn satBits sh amt)
  | loadRegister : rt ≠ Reg4.pc → rt ≠ Reg4.sp → rn ≠ Reg4.pc → rm ≠ Reg4.pc →
      Safe (.ldr w signed rt rn (.reg rm sh) width)
  | loadPre : rt ≠ Reg4.pc → rt ≠ Reg4.sp → rn ≠ Reg4.pc → rn ≠ Reg4.sp →
      Safe (.ldr w signed rt rn (.pre imm) width)
  | loadPost : rt ≠ Reg4.pc → rt ≠ Reg4.sp → rn ≠ Reg4.pc → rn ≠ Reg4.sp →
      Safe (.ldr w signed rt rn (.post imm) width)
  | loadOffset : rt ≠ Reg4.pc → rt ≠ Reg4.sp → rn ≠ Reg4.pc →
      Safe (.ldr w signed rt rn (.off imm) width)
  | packHalfwords : rd ≠ Reg4.pc → rd ≠ Reg4.sp → rn ≠ Reg4.pc → rm ≠ Reg4.pc →
      Safe (.pkh top rd rn rm amt)
  | multiplyLanes : rd ≠ Reg4.pc → rd ≠ Reg4.sp → rn ≠ Reg4.pc → rm ≠ Reg4.pc →
      Safe (.smuad rd rn rm swap)
  | storePost : rt ≠ Reg4.pc → rn ≠ Reg4.pc → rn ≠ Reg4.sp →
      Safe (.str w rt rn (.post imm) width)
  | multiplyLong : rdLo ≠ Reg4.pc → rdHi ≠ Reg4.pc → rn ≠ Reg4.pc → rm ≠ Reg4.pc →
      Safe (.smull rdLo rdHi rn rm)
  | storePre : rt ≠ Reg4.pc → rn ≠ Reg4.pc → rn ≠ Reg4.sp →
      Safe (.str w rt rn (.pre imm) width)
  | accumulateHalfwords : rd ≠ Reg4.pc → rd ≠ Reg4.sp → rn ≠ Reg4.pc → rm ≠ Reg4.pc → ra ≠ Reg4.pc →
      Safe (.smlaxy rd rn rm ra nTop mTop)
  | storeDouble : rt ≠ Reg4.pc → rt2 ≠ Reg4.pc → rn ≠ Reg4.pc →
      Safe (.strd rt rt2 rn (.off imm))
  | unsignedLong : rdLo ≠ Reg4.pc → rdHi ≠ Reg4.pc → rn ≠ Reg4.pc → rm ≠ Reg4.pc →
      Safe (.umull rdLo rdHi rn rm)
  | unsignedAccumulate : rdLo ≠ Reg4.pc → rdHi ≠ Reg4.pc → rn ≠ Reg4.pc → rm ≠ Reg4.pc →
      Safe (.umlal rdLo rdHi rn rm)
  | subtractShifted : rd ≠ Reg4.pc → rn ≠ Reg4.pc → rm ≠ Reg4.pc → rd ≠ Reg4.sp →
      Safe (.subReg rd rn rm shift amt flags it width)
  | addCarryImmediate : rd ≠ Reg4.pc → rn ≠ Reg4.pc → rd ≠ Reg4.sp → Safe (.adcImm rd rn imm flags)
  | addCarryShifted : rd ≠ Reg4.pc → rn ≠ Reg4.pc → rm ≠ Reg4.pc → rd ≠ Reg4.sp →
      Safe (.adcReg rd rn rm shift amt flags it width)
  | reverseSubtract : rd ≠ Reg4.pc → rn ≠ Reg4.pc → rd ≠ Reg4.sp →
      Safe (.rsbImm rd rn imm flags it width)
  | multiplyAdd : rd ≠ Reg4.pc → rn ≠ Reg4.pc → rm ≠ Reg4.pc → ra ≠ Reg4.pc → rd ≠ Reg4.sp →
      Safe (.mla rd rn rm ra)
  | extractBits : rd ≠ Reg4.pc → rn ≠ Reg4.pc → rd ≠ Reg4.sp →
      Safe (.bfx signed rd rn lsb widthMinus1)
  | multiplyHalfwords : rd ≠ Reg4.pc → rn ≠ Reg4.pc → rm ≠ Reg4.pc → rd ≠ Reg4.sp →
      Safe (.smulxy rd rn rm nTop mTop)
  | loadDouble : rt ≠ Reg4.pc → rt2 ≠ Reg4.pc → rn ≠ Reg4.pc → rt ≠ Reg4.sp → rt2 ≠ Reg4.sp →
      Safe (.ldrd rt rt2 rn (.off imm))
  | loadDoublePre : rt ≠ Reg4.pc → rt2 ≠ Reg4.pc → rn ≠ Reg4.pc → rt ≠ Reg4.sp → rt2 ≠ Reg4.sp →
      Safe (.ldrd rt rt2 rn (.pre imm))
  | storeOffset : rt ≠ Reg4.pc → rn ≠ Reg4.pc → Safe (.str w rt rn (.off imm) width)

def safe : (i : Instr) → Option (Safe i)
  | .nop .. => some .nop
  | .b .. => some .branch
  | .bCond .. => some .cond
  | .movImm .. => some .immediate
  | .movReg rd rm .. => if h : rd ≠ Reg4.pc ∧ rd ≠ Reg4.sp ∧ rm ≠ Reg4.pc then
      some (.movRegister h.1 h.2.1 h.2.2) else none
  | .extend _ _ rd rm .. => if h : rd ≠ Reg4.pc ∧ rd ≠ Reg4.sp ∧ rm ≠ Reg4.pc then
      some (.extendRegister h.1 h.2.1 h.2.2) else none
  | .addImm rd rn .. => if h : rd ≠ Reg4.pc ∧ rd ≠ Reg4.sp ∧ rn ≠ Reg4.pc then
      some (.addConst h.1 h.2.1 h.2.2) else none
  | .subImm rd rn .. => if h : rd ≠ Reg4.pc ∧ rd ≠ Reg4.sp ∧ rn ≠ Reg4.pc then
      some (.subConst h.1 h.2.1 h.2.2) else none
  | .smlald rdLo rdHi rn rm _ => if h : rdLo ≠ Reg4.pc ∧ rdHi ≠ Reg4.pc ∧ rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc then
      some (.dualAccumulate h.1 h.2.1 h.2.2.1 h.2.2.2) else none
  | .addReg rd rn rm .. => if h : rd ≠ Reg4.pc ∧ rd ≠ Reg4.sp ∧ rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc then
      some (.addShifted h.1 h.2.1 h.2.2.1 h.2.2.2) else none
  | .shiftReg _ rd rn rm .. => if h : rd ≠ Reg4.pc ∧ rd ≠ Reg4.sp ∧ rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc then
      some (.shiftByReg h.1 h.2.1 h.2.2.1 h.2.2.2) else none
  | .shiftImm _ rd rm .. => if h : rd ≠ Reg4.pc ∧ rd ≠ Reg4.sp ∧ rm ≠ Reg4.pc then
      some (.shiftByImm h.1 h.2.1 h.2.2) else none
  | .movt rd .. => if h : rd ≠ Reg4.pc ∧ rd ≠ Reg4.sp then some (.moveTop h.1 h.2) else none
  | .cmnImm rn .. => if h : rn ≠ Reg4.pc then some (.compareNegativeImmediate h) else none
  | .cmnReg rn rm .. => if h : rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc then some (.compareNegative h.1 h.2) else none
  | .cmpImm rn .. => if h : rn ≠ Reg4.pc then some (.compareImmediate h) else none
  | .cmpReg rn rm .. => if h : rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc then
      some (.compareRegister h.1 h.2) else none
  | .smlal rdLo rdHi rn rm => if h : rdLo ≠ Reg4.pc ∧ rdHi ≠ Reg4.pc ∧ rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc then
      some (.longAccumulate h.1 h.2.1 h.2.2.1 h.2.2.2) else none
  | .extend16 _ rd _ rm _ => if h : rd ≠ Reg4.pc ∧ rd ≠ Reg4.sp ∧ rm ≠ Reg4.pc then
      some (.extendLanes h.1 h.2.1 h.2.2) else none
  | .smlad rd rn rm ra _ => if h : rd ≠ Reg4.pc ∧ rd ≠ Reg4.sp ∧ rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc ∧ ra ≠ Reg4.pc then
      some (.accumulateLanes h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) else none
  | .logImm _ rd rn .. => if h : rd ≠ Reg4.pc ∧ rd ≠ Reg4.sp ∧ rn ≠ Reg4.pc then
      some (.logicImmediate h.1 h.2.1 h.2.2) else none
  | .logReg _ rd rn rm .. => if h : rd ≠ Reg4.pc ∧ rd ≠ Reg4.sp ∧ rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc then
      some (.logicRegister h.1 h.2.1 h.2.2.1 h.2.2.2) else none
  | .mul rd rn rm .. => if h : rd ≠ Reg4.pc ∧ rd ≠ Reg4.sp ∧ rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc then
      some (.multiply h.1 h.2.1 h.2.2.1 h.2.2.2) else none
  | .mls rd rn rm ra => if h : rd ≠ Reg4.pc ∧ rd ≠ Reg4.sp ∧ rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc ∧ ra ≠ Reg4.pc then
      some (.multiplySubtract h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) else none
  | .bfc rd .. => if h : rd ≠ Reg4.pc ∧ rd ≠ Reg4.sp then some (.clearBits h.1 h.2) else none
  | .str _ rt rn (.reg rm _) _ => if h : rt ≠ Reg4.pc ∧ rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc then
      some (.storeRegister h.1 h.2.1 h.2.2) else none
  | .sat _ rd rn .. => if h : rd ≠ Reg4.pc ∧ rd ≠ Reg4.sp ∧ rn ≠ Reg4.pc then
      some (.saturate h.1 h.2.1 h.2.2) else none
  | .ldr _ _ rt rn (.reg rm _) _ => if h : rt ≠ Reg4.pc ∧ rt ≠ Reg4.sp ∧ rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc then
      some (.loadRegister h.1 h.2.1 h.2.2.1 h.2.2.2) else none
  | .ldr _ _ rt rn (.pre _) _ => if h : rt ≠ Reg4.pc ∧ rt ≠ Reg4.sp ∧ rn ≠ Reg4.pc ∧ rn ≠ Reg4.sp then
      some (.loadPre h.1 h.2.1 h.2.2.1 h.2.2.2) else none
  | .ldr _ _ rt rn (.post _) _ => if h : rt ≠ Reg4.pc ∧ rt ≠ Reg4.sp ∧ rn ≠ Reg4.pc ∧ rn ≠ Reg4.sp then
      some (.loadPost h.1 h.2.1 h.2.2.1 h.2.2.2) else none
  | .ldr _ _ rt rn (.off _) _ => if h : rt ≠ Reg4.pc ∧ rt ≠ Reg4.sp ∧ rn ≠ Reg4.pc then
      some (.loadOffset h.1 h.2.1 h.2.2) else none
  | .pkh _ rd rn rm _ => if h : rd ≠ Reg4.pc ∧ rd ≠ Reg4.sp ∧ rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc then
      some (.packHalfwords h.1 h.2.1 h.2.2.1 h.2.2.2) else none
  | .smuad rd rn rm _ => if h : rd ≠ Reg4.pc ∧ rd ≠ Reg4.sp ∧ rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc then
      some (.multiplyLanes h.1 h.2.1 h.2.2.1 h.2.2.2) else none
  | .str _ rt rn (.post _) _ => if h : rt ≠ Reg4.pc ∧ rn ≠ Reg4.pc ∧ rn ≠ Reg4.sp then
      some (.storePost h.1 h.2.1 h.2.2) else none
  | .smull rdLo rdHi rn rm => if h : rdLo ≠ Reg4.pc ∧ rdHi ≠ Reg4.pc ∧ rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc then
      some (.multiplyLong h.1 h.2.1 h.2.2.1 h.2.2.2) else none
  | .str _ rt rn (.pre _) _ => if h : rt ≠ Reg4.pc ∧ rn ≠ Reg4.pc ∧ rn ≠ Reg4.sp then
      some (.storePre h.1 h.2.1 h.2.2) else none
  | .smlaxy rd rn rm ra .. => if h : rd ≠ Reg4.pc ∧ rd ≠ Reg4.sp ∧ rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc ∧ ra ≠ Reg4.pc then
      some (.accumulateHalfwords h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) else none
  | .strd rt rt2 rn (.off _) => if h : rt ≠ Reg4.pc ∧ rt2 ≠ Reg4.pc ∧ rn ≠ Reg4.pc then
      some (.storeDouble h.1 h.2.1 h.2.2) else none
  | .umull rdLo rdHi rn rm => if h : rdLo ≠ Reg4.pc ∧ rdHi ≠ Reg4.pc ∧ rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc then
      some (.unsignedLong h.1 h.2.1 h.2.2.1 h.2.2.2) else none
  | .umlal rdLo rdHi rn rm => if h : rdLo ≠ Reg4.pc ∧ rdHi ≠ Reg4.pc ∧ rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc then
      some (.unsignedAccumulate h.1 h.2.1 h.2.2.1 h.2.2.2) else none
  | .subReg rd rn rm .. => if h : rd ≠ Reg4.pc ∧ rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc ∧ rd ≠ Reg4.sp then
      some (.subtractShifted h.1 h.2.1 h.2.2.1 h.2.2.2) else none
  | .adcImm rd rn .. => if h : rd ≠ Reg4.pc ∧ rn ≠ Reg4.pc ∧ rd ≠ Reg4.sp then
      some (.addCarryImmediate h.1 h.2.1 h.2.2) else none
  | .adcReg rd rn rm .. => if h : rd ≠ Reg4.pc ∧ rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc ∧ rd ≠ Reg4.sp then
      some (.addCarryShifted h.1 h.2.1 h.2.2.1 h.2.2.2) else none
  | .rsbImm rd rn .. => if h : rd ≠ Reg4.pc ∧ rn ≠ Reg4.pc ∧ rd ≠ Reg4.sp then
      some (.reverseSubtract h.1 h.2.1 h.2.2) else none
  | .mla rd rn rm ra => if h : rd ≠ Reg4.pc ∧ rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc ∧ ra ≠ Reg4.pc ∧ rd ≠ Reg4.sp then
      some (.multiplyAdd h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) else none
  | .bfx _ rd rn .. => if h : rd ≠ Reg4.pc ∧ rn ≠ Reg4.pc ∧ rd ≠ Reg4.sp then
      some (.extractBits h.1 h.2.1 h.2.2) else none
  | .smulxy rd rn rm .. => if h : rd ≠ Reg4.pc ∧ rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc ∧ rd ≠ Reg4.sp then
      some (.multiplyHalfwords h.1 h.2.1 h.2.2.1 h.2.2.2) else none
  | .ldrd rt rt2 rn (.off _) => if h : rt ≠ Reg4.pc ∧ rt2 ≠ Reg4.pc ∧ rn ≠ Reg4.pc ∧ rt ≠ Reg4.sp ∧ rt2 ≠ Reg4.sp then
      some (.loadDouble h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) else none
  | .ldrd rt rt2 rn (.pre _) => if h : rt ≠ Reg4.pc ∧ rt2 ≠ Reg4.pc ∧ rn ≠ Reg4.pc ∧ rt ≠ Reg4.sp ∧ rt2 ≠ Reg4.sp then
      some (.loadDoublePre h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) else none
  -- APSR.GE is not represented by the current machine state.
  | .padd16 .. => none
  | .str _ rt rn (.off _) _ => if h : rt ≠ Reg4.pc ∧ rn ≠ Reg4.pc then
      some (.storeOffset h.1 h.2) else none
  | _ => none

theorem parityShift (a d : Addr32) (even : d.getLsbD 0 = false) :
    (a+d).getLsbD 0 = a.getLsbD 0 := by
  rw [BitVec.getLsbD_add (by decide)]
  simp [show d[0] = false from even]

set_option maxHeartbeats 2800000 in
theorem execShift (prof : Profile) (d : Addr32) (s : State) {i : Instr}
    (even : d.getLsbD 0 = false) (ok : Safe i) :
    exec prof i (shiftPc d s) = (exec prof i s).map (shiftPc d) := by
  have low (q : Addr32) : (q+d)[0] = q[0] := parityShift q d even
  have swap (a b : Addr32) : a + d + b = a + b + d := by bv_omega
  cases ok <;>
    simp [exec, shiftPc, itIllegal, Instr.isBranch, spWriteGuard, Instr.width,
      State.setPc, State.advanceIT, State.inITBlock, State.lastInITBlock, State.currentCond, swap, low]
  all_goals try simp_all [State.reg, State.setPc, spWriteOk, evalAddrMode, evalDualMode]
  all_goals
    repeat' (split <;> simp_all [State.setReg, State.setNZC, State.setNZCV, State.setQ, State.setMem,
      State.setPc, shiftPc, low, State.reg, spWriteOk, evalAddrMode, evalDualMode])
  case cond.isFalse =>
    rename_i cc off width _
    by_cases it : s.itState.toNat &&& 15 = 0 <;>
      by_cases taken : condHolds cc s.flagN s.flagZ s.flagC s.flagV = true <;>
      by_cases odd : (s.pc + 4#32 + BitVec.ofInt 32 off)[0] = true <;>
      simp only [it, taken, odd, ite_eq_left, ite_eq_right, Option.map_some,
        Option.map_none, Bool.false_eq_true, if_false, shiftPc, State.setPc]

open NoCompiler.ISA.Armv7EM.Rel

def dom (base : Addr32) (hs : Array Halfword) : Dom32 := [(base, hs.size * 2)]

private inductive OffsetSafe : Instr → Type
  | ordinary : Safe i → OffsetSafe i
  | it : OffsetSafe (.it condition mask)

private def offsetSafe : (i : Instr) → Option (OffsetSafe i)
  | .it .. => some .it
  | i => (safe i).map .ordinary

private theorem offsetExecShift {i : Instr} (prof : Profile) (d : Addr32) (s : State)
    (even : d.getLsbD 0 = false) (ok : OffsetSafe i) :
    exec prof i (shiftPc d s) = (exec prof i s).map (shiftPc d) := by
  cases ok with
  | ordinary safeInstr => exact execShift prof d s even safeInstr
  | @it condition mask =>
    have swap : s.pc + d + 2#32 = s.pc + 2#32 + d := by bv_omega
    by_cases active : s.itState.toNat &&& 15 = 0 <;>
      by_cases invalid : condition = 15#4 ∨ mask = 0#4 <;>
      simp [exec, shiftPc, itIllegal, State.inITBlock, State.currentCond, spWriteGuard, Instr.width,
        State.setPc, active, invalid, swap]
    split <;> rfl

private def checkedEveryOffset (hs : Array Halfword) : Bool :=
  (List.range (hs.size * 2)).all fun off =>
    ((⟨0, hs⟩ : Code).instr (BitVec.ofNat 32 off)).all fun i => (offsetSafe i).isSome

theorem instrShift (base d : Addr32) (hs : Array Halfword) (p : Addr32)
    (even : d.getLsbD 0 = false) :
    (⟨base+d, hs⟩ : Code).instr (p+d) = (⟨base, hs⟩ : Code).instr p := by
  have fetch (q : Addr32) :
      (⟨base+d, hs⟩ : Code).fetch16 (q+d) = (⟨base, hs⟩ : Code).fetch16 q := by
    have diff : q+d-(base+d) = q-base := by bv_omega
    have low : (q+d)[0] = q[0] := parityShift q d even
    simp [Code.fetch16, low, diff, -BitVec.toNat_sub]
  have next : p+d+2#32 = p+2#32+d := by bv_omega
  unfold Code.instr Code.fetchRaw
  rw [fetch, next, fetch]

theorem allowed {P : Perm32} {i : Instr} (prof : Profile) (d : Addr32) (s : State)
    (ok : Safe i) (prior : InstrOk prof P i s) :
    InstrOk prof P i (shiftPc d s) := by
  cases ok <;> simpa [InstrOk, access, shiftPc, State.setPc, State.inITBlock,
    State.lastInITBlock, State.currentCond, evalAddrMode, evalDualMode, State.reg, *] using prior

private theorem offsetAllowed {i : Instr} (prof : Profile) (d : Addr32) (s : State)
    (ok : OffsetSafe i) (prior : InstrOk prof Perm32.top i s) :
    InstrOk prof Perm32.top i (shiftPc d s) := by
  cases ok with
  | ordinary safeInstr => exact allowed prof d s safeInstr prior
  | it => simpa [InstrOk, access, shiftPc, State.setPc, State.inITBlock,
      State.lastInITBlock, State.currentCond] using prior

theorem domShift (base d : Addr32) (hs : Array Halfword) (s : State) :
    InD (dom (base+d) hs) (shiftPc d s) ↔ InD (dom base hs) s := by
  have diff : s.pc+d-(base+d) = s.pc-base := by bv_omega
  simp [InD, dom, NoCompiler.Machine.Dom.mem, shiftPc, State.setPc, diff, -BitVec.toNat_sub]

private theorem runEveryOffset {base : Addr32} {hs : Array Halfword} {s t : State}
    (prof : Profile) (even : (-base).getLsbD 0 = false) (ok : checkedEveryOffset hs = true)
    (run : Run prof ⟨base, hs⟩ (dom base hs) s t) :
    Run prof ⟨0, hs⟩ (dom 0 hs) (shiftPc (-base) s) (shiftPc (-base) t) := by
  have zero : base + -base = 0 := by bv_omega
  have toOffset (q : Addr32) : q + -base = q-base := by bv_omega
  induction run with
  | done done =>
    exact .done fun inside => done ((domShift base (-base) hs _).mp (zero.symm ▸ inside))
  | @step s u t inside one _ tail =>
    have active : InD (dom 0 hs) (shiftPc (-base) s) :=
      zero ▸ (domShift base (-base) hs _).mpr inside
    refine .step active ?_ tail
    cases one with
    | @exec i live di permitted acted =>
      have normalized := instrShift base (-base) hs s.pc even
      rw [zero, di] at normalized
      have qOffset : (s.pc-base).toNat < hs.size * 2 := by
        simpa [dom, NoCompiler.Machine.Dom.mem, -BitVec.toNat_sub] using inside.1
      have index : BitVec.ofNat 32 (s.pc-base).toNat = s.pc-base := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have verdict := List.all_eq_true.mp ok _ (List.mem_range.mpr qOffset)
      change ((⟨0,hs⟩ : Code).instr (BitVec.ofNat 32 (s.pc-base).toNat)).all
        (fun i => (offsetSafe i).isSome) = true at verdict
      rw [index, ← toOffset, normalized] at verdict
      change (offsetSafe i).isSome = true at verdict
      cases h : offsetSafe i with
      | none => rw [h] at verdict; contradiction
      | some witness =>
        refine .exec live normalized (offsetAllowed prof (-base) s witness permitted) ?_
        rw [offsetExecShift prof _ s even witness, acted]
        rfl

def returnInstr : Instr := .bx Reg4.lr

private def returnWitness : (i : Instr) → Option (PLift (i = returnInstr))
  | .bx r => if h : r = Reg4.lr then some ⟨congrArg Instr.bx h⟩ else none
  | _ => none

private def keepsLink : Instr → Bool
  | .str _ _ rn (.pre _) _ | .str _ _ rn (.post _) _ => decide (rn ≠ Reg4.lr)
  | .ldrd rt rt2 rn (.pre _) => decide (rt ≠ Reg4.lr ∧ rt2 ≠ Reg4.lr ∧ rn ≠ Reg4.lr)
  | .ldrd rt rt2 .. => decide (rt ≠ Reg4.lr ∧ rt2 ≠ Reg4.lr)
  | .padd16 _ _ rd .. | .mla rd .. | .bfx _ rd .. | .smulxy rd .. | .subReg rd .. | .adcImm rd .. | .adcReg rd .. | .rsbImm rd ..
  | .pkh _ rd .. | .smuad rd .. | .smlaxy rd .. => decide (rd ≠ Reg4.lr)
  | .smlald rdLo rdHi .. | .smlal rdLo rdHi .. | .smull rdLo rdHi .. | .umull rdLo rdHi .. | .umlal rdLo rdHi .. => decide (rdLo ≠ Reg4.lr ∧ rdHi ≠ Reg4.lr)
  | .ldr _ _ rt rn (.pre _) _ | .ldr _ _ rt rn (.post _) _ => decide (rt ≠ Reg4.lr ∧ rn ≠ Reg4.lr)
  | .movt rd .. | .movImm rd .. | .movReg rd .. | .extend _ _ rd .. | .addImm rd .. | .subImm rd .. | .addReg rd .. | .shiftReg _ rd .. | .shiftImm _ rd .. | .sat _ rd .. | .mul rd .. | .mls rd .. | .bfc rd .. | .logImm _ rd .. | .logReg _ rd .. | .extend16 _ rd .. | .smlad rd .. | .ldr _ _ rd .. => decide (rd ≠ Reg4.lr)
  | _ => true

private def stays (length : Nat) (offset : Addr32) (i : Instr) : Bool :=
  let inside (q : Addr32) := decide (q.toNat < length)
  match i with
  | .b off _ => inside (offset + 4#32 + BitVec.ofInt 32 off)
  | .bCond _ off _ => inside (offset + 4#32 + BitVec.ofInt 32 off) &&
      inside (offset + BitVec.ofNat 32 i.width)
  | _ => inside (offset + BitVec.ofNat 32 i.width)

private def returningCheck (length : Nat) (offset : Addr32) (i : Instr) : Bool :=
  (returnWitness i).isSome || ((safe i).isSome && keepsLink i && stays length offset i)

def checkedReturns (hs : Array Halfword) : Bool :=
  (List.range (hs.size * 2)).all fun off =>
    let addr := BitVec.ofNat 32 off
    ((⟨0,hs⟩ : Code).instr addr).all (returningCheck (hs.size * 2) addr)

private def nextPc (i : Instr) (s : State) : Addr32 :=
  match i with
  | .b off _ => s.pc + 4#32 + BitVec.ofInt 32 off
  | .bCond cc off _ =>
    if condHolds cc s.flagN s.flagZ s.flagC s.flagV then s.pc + 4#32 + BitVec.ofInt 32 off
    else s.pc + BitVec.ofNat 32 i.width
  | _ => s.pc + BitVec.ofNat 32 i.width

set_option maxHeartbeats 2800000 in
private theorem execLocalFacts {prof : Profile} {s t : State} {i : Instr}
    (valid : Safe i) (it : s.itState = 0)
    (acted : exec prof i s = some t) :
    t.pc = nextPc i s ∧ (keepsLink i = true → t.reg Reg4.lr = s.reg Reg4.lr) ∧
      t.itState = 0 ∧ t.halted = s.halted := by
  have clear : s.inITBlock = false := by simp [State.inITBlock, it]
  have finish (u : State) (pc : Addr32) (h : u.itState = 0) :
      (u.setPc pc).advanceIT = u.setPc pc := by simp [State.advanceIT, State.setPc, State.inITBlock, h]
  by_cases enabled : prof.allowsFeature i.feature = true
  · cases valid
    case nop width =>
      have result : s.setPc (s.pc + BitVec.ofNat 32 width) = t := by
        simpa [exec, enabled, clear, itIllegal, spWriteGuard, Instr.width, finish _ _ it] using acted
      subst t
      exact ⟨rfl, fun _ => rfl, it, rfl⟩
    case branch off width =>
      by_cases odd : (s.pc + 4#32 + BitVec.ofInt 32 off)[0] = true
      · simp [exec, enabled, clear, itIllegal, spWriteGuard, odd] at acted
      · have result : s.setPc (s.pc + 4#32 + BitVec.ofInt 32 off) = t := by
          simpa [exec, enabled, clear, itIllegal, spWriteGuard, odd, finish _ _ it] using acted
        subst t
        exact ⟨rfl, fun _ => rfl, it, rfl⟩
    case cond cc off width =>
      by_cases taken : condHolds cc s.flagN s.flagZ s.flagC s.flagV = true
      · by_cases odd : (s.pc + 4#32 + BitVec.ofInt 32 off)[0] = true
        · simp [exec, enabled, clear, itIllegal, spWriteGuard, taken, odd] at acted
        · have result : s.setPc (s.pc + 4#32 + BitVec.ofInt 32 off) = t := by
            simpa [exec, enabled, clear, itIllegal, spWriteGuard, taken, odd] using acted
          subst t
          simp [nextPc, State.setPc, State.reg, taken, it]
      · have result : s.setPc (s.pc + BitVec.ofNat 32 width) = t := by
          simpa [exec, enabled, clear, itIllegal, spWriteGuard, Instr.width, taken] using acted
        subst t
        simp [nextPc, State.setPc, State.reg, Instr.width, taken, it]
    case immediate rd imm flags sup carry width =>
      by_cases pc : rd = Reg4.pc
      · simp [exec, enabled, clear, itIllegal, spWriteGuard, pc] at acted
      · have writtenIt : (s.setReg rd imm).itState = 0 := by simp [State.setReg, pc, it]
        cases flags with
        | true =>
          let u := (s.setReg rd imm).setNZC imm.msb (imm == 0#32) (carry.getD s.flagC)
          have result : u.setPc (s.pc + BitVec.ofNat 32 width) = t := by
            simpa [exec, enabled, clear, itIllegal, spWriteGuard, Instr.width, pc, u,
              finish u _ writtenIt] using acted
          subst t
          simp [nextPc, State.setPc, State.setNZC, State.setReg, State.reg, Instr.width, it, u,
            pc, keepsLink, Ne.symm]
          intro ne eq
          exact (ne eq.symm).elim
        | false =>
          have result : (s.setReg rd imm).setPc (s.pc + BitVec.ofNat 32 width) = t := by
            simpa [exec, enabled, clear, itIllegal, spWriteGuard, Instr.width, pc,
              finish _ _ writtenIt] using acted
          subst t
          simp [nextPc, State.setPc, State.setReg, State.reg, Instr.width, it, pc, keepsLink, Ne.symm]
          intro ne eq
          exact (ne eq.symm).elim
    all_goals
      simp_all [exec, enabled, clear, itIllegal, spWriteGuard, spWriteOk, Instr.width, evalAddrMode, evalDualMode,
        State.reg, State.setReg, State.setMem, State.setNZC, State.setNZCV, State.setPc, State.advanceIT,
        State.inITBlock, nextPc, keepsLink, Ne.symm]
    all_goals
      repeat' (split at acted <;> simp_all [Instr.width, nextPc, State.setPc, State.setReg,
        State.reg, State.setMem, State.setNZC, State.setNZCV, State.setQ, State.advanceIT, State.inITBlock, Ne.symm])
    all_goals try
      first | subst t; exact ⟨rfl, fun _ => rfl, rfl, rfl⟩
            | subst t; simp_all [keepsLink, Ne.symm]
            | obtain ⟨_, eq⟩ := acted; subst t; simp_all [keepsLink, Ne.symm]
            | obtain ⟨_, eq⟩ := acted; subst t; simp
    all_goals first | rfl | exact it | simp_all [keepsLink, Ne.symm] | skip
  · simp [exec, enabled] at acted

/-- Candidate starts obtained by walking decoded instruction widths. The check
    below independently verifies closure at every in-region branch destination. -/
def instructionStarts (hs : Array Halfword) : List Addr32 :=
  ((List.range hs.size).foldl (fun (offset, starts) _ =>
    if offset.toNat < hs.size * 2 then
      match (⟨0, hs⟩ : Code).instr offset with
      | some i => (offset + BitVec.ofNat 32 i.width, offset :: starts)
      | none => (offset, starts)
    else (offset, starts)) (0, [])).2

private def nextTargets (offset : Addr32) (i : Instr) : List Addr32 :=
  match i with
  | .b off _ => [offset + 4#32 + BitVec.ofInt 32 off]
  | .bCond _ off width =>
    [offset + 4#32 + BitVec.ofInt 32 off, offset + BitVec.ofNat 32 width]
  | _ => [offset + BitVec.ofNat 32 i.width]

private theorem nextPc_mem {i : Instr} (valid : Safe i) (s : State) (base : Addr32) :
    nextPc i s - base ∈ nextTargets (s.pc - base) i := by
  have next (x : Addr32) : s.pc + x - base = s.pc - base + x := by bv_omega
  have far (x : Addr32) : s.pc + 4#32 + x - base = s.pc - base + 4#32 + x := by bv_omega
  cases valid with
  | cond =>
    simp only [nextPc, nextTargets]
    split <;> simp [next, far, Instr.width]
  | branch => simp [nextPc, nextTargets, far]
  | nop | immediate | moveTop | compareNegative | compareNegativeImmediate | movRegister | extendRegister | addConst | subConst | dualAccumulate | addShifted | shiftByReg |
    shiftByImm | saturate | multiply | multiplySubtract | clearBits | storeRegister | logicImmediate | logicRegister | extendLanes | accumulateLanes | compareImmediate | compareRegister | longAccumulate | loadRegister | loadPre | loadPost | loadOffset | packHalfwords | multiplyLanes | storePost | multiplyLong | storePre | accumulateHalfwords | storeDouble | unsignedLong | unsignedAccumulate | subtractShifted | addCarryImmediate | addCarryShifted | reverseSubtract | multiplyAdd | extractBits | multiplyHalfwords | loadDouble | loadDoublePre | storeOffset =>
      simp [nextPc, nextTargets, next]

/-- Exclude one offset from all possible prefix successors, keeping IT clear. -/
def checkedAvoid (hs : Array Halfword) (forbidden : Addr32) : Bool :=
  (List.range (hs.size * 2)).all fun n =>
    let offset := BitVec.ofNat 32 n
    ((⟨0, hs⟩ : Code).instr offset).all fun i =>
      (safe i).isSome && keepsLink i && !(nextTargets offset i).contains forbidden

theorem stepAvoid {prof : Profile} {base forbidden : Addr32} {hs : Array Halfword} {s t : State}
    (even : (-base).getLsbD 0 = false) (checked : checkedAvoid hs forbidden = true)
    (inside : (dom base hs).mem s.pc) (clear : s.itState = 0)
    (step : Step prof ⟨base, hs⟩ .top s t) :
    t.itState = 0 ∧ t.pc ≠ base + forbidden := by
  have atOffset : s.pc + -base = s.pc - base := by bv_omega
  have bound : (s.pc - base).toNat < hs.size * 2 := by
    simpa [dom, NoCompiler.Machine.Dom.mem, -BitVec.toNat_sub] using inside
  cases step with
  | @exec i _ decoded _ acted =>
    have normalized := instrShift base (-base) hs s.pc even
    rw [show base + -base = 0 by bv_omega, decoded, atOffset] at normalized
    have verdict := List.all_eq_true.mp checked _ (List.mem_range.mpr bound)
    change ((⟨0, hs⟩ : Code).instr (BitVec.ofNat 32 (s.pc - base).toNat)).all _ = true at verdict
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, normalized] at verdict
    obtain ⟨witness, avoids⟩ := Bool.and_eq_true_iff.mp verdict
    obtain ⟨safeInstr, _keeps⟩ := Bool.and_eq_true_iff.mp witness
    obtain ⟨valid, _⟩ := Option.isSome_iff_exists.mp safeInstr
    have facts := execLocalFacts valid clear acted
    have edge : t.pc - base ∈ nextTargets (s.pc - base) i := facts.1 ▸ nextPc_mem valid s base
    refine ⟨facts.2.2.1, fun hit => ?_⟩
    have bad : t.pc - base = forbidden := by rw [hit]; bv_omega
    rw [bad] at edge
    simp at avoids
    exact avoids edge

/-- Check a slice whose successors may leave the region directly. -/
def checkedStarts (hs : Array Halfword) : Bool :=
  let starts := instructionStarts hs
  decide (0 ∈ starts) && starts.all fun offset =>
    match (⟨0, hs⟩ : Code).instr offset with
    | none => false
    | some i => (safe i).isSome &&
      (nextTargets offset i).all fun to => decide (to ∈ starts ∨ ¬ (dom 0 hs).mem to)

/-- Check all halfword offsets, or check instruction starts and prove that
    execution from entry reaches only checked starts while inside the region. -/
def checkedWords (hs : Array Halfword) : Bool := checkedEveryOffset hs || checkedStarts hs

private theorem runFromStarts {prof : Profile} {base : Addr32} {hs : Array Halfword} {s t : State}
    (even : (-base).getLsbD 0 = false) (checked : checkedStarts hs = true)
    (start : s.pc - base ∈ instructionStarts hs) (it : s.itState = 0)
    (run : Run prof ⟨base, hs⟩ (dom base hs) s t) :
    Run prof ⟨0, hs⟩ (dom 0 hs) (shiftPc (-base) s) (shiftPc (-base) t) ∧ t.itState = 0 := by
  have zero : base + -base = 0 := by bv_omega
  induction run with
  | done done =>
    exact ⟨.done (fun inside => done ((domShift base (-base) hs _).mp (zero.symm ▸ inside))), it⟩
  | @step s u t inside one rest tail =>
    have active : InD (dom 0 hs) (shiftPc (-base) s) :=
      zero ▸ (domShift base (-base) hs _).mpr inside
    cases one with
    | @exec i live di permitted acted =>
      have normalized := instrShift base (-base) hs s.pc even
      rw [zero, di] at normalized
      have toOffset : s.pc + -base = s.pc - base := by bv_omega
      have verdict := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 _ start
      rw [← toOffset, normalized] at verdict
      have good := (Bool.and_eq_true_iff.mp verdict).1
      obtain ⟨valid, _⟩ := Option.isSome_iff_exists.mp good
      have stepZero : Step prof ⟨0, hs⟩ .top (shiftPc (-base) s) (shiftPc (-base) u) := by
        refine .exec live normalized (allowed prof (-base) s valid permitted) ?_
        rw [execShift prof _ s even valid, acted]
        rfl
      have facts := execLocalFacts valid it acted
      have edge : u.pc - base ∈ nextTargets (s.pc - base) i := facts.1 ▸ nextPc_mem valid s base
      rw [← toOffset] at edge
      have dest := decide_eq_true_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp verdict).2 _ edge)
      rcases dest with member | outside
      · obtain ⟨remaining, clear⟩ := tail member facts.2.2.1
        exact ⟨.step active stepZero remaining, clear⟩
      · have noActive : ¬ InD (dom 0 hs) (shiftPc (-base) u) := by
          intro h
          apply outside
          simpa only [shiftPc, State.setPc, BitVec.sub_eq_add_neg] using h.1
        cases rest with
        | done => exact ⟨.step active stepZero (.done noActive), facts.2.2.1⟩
        | step insideU => exact (noActive (zero ▸ (domShift base (-base) hs _).mpr insideU)).elim

private theorem runCanonical {prof : Profile} {base : Addr32} {hs : Array Halfword} {s t : State}
    (even : (-base).getLsbD 0 = false) (checked : checkedWords hs = true)
    (entry : s.pc = base) (it : s.itState = 0)
    (run : Run prof ⟨base, hs⟩ (dom base hs) s t) :
    Run prof ⟨0, hs⟩ (dom 0 hs) (shiftPc (-base) s) (shiftPc (-base) t) := by
  rcases Bool.or_eq_true_iff.mp checked with every | starts
  · exact runEveryOffset prof even every run
  · have start := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp starts).1
    exact (runFromStarts even starts (by simpa [entry] using start) it run).1

/-- A checked prefix keeps the IT state clear from the region entry to its exit. -/
theorem keepsClearIT {prof : Profile} {base : Addr32} {hs : Array Halfword} {s t : State}
    (even : (-base).getLsbD 0 = false) (checked : checkedStarts hs = true)
    (entry : s.pc = base) (it : s.itState = 0)
    (run : Run prof ⟨base, hs⟩ (dom base hs) s t) : t.itState = 0 := by
  have start := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp checked).1
  exact (runFromStarts even checked (by simpa [entry] using start) it run).2

/-- Transport the existing Thumb-2 relational checker result to an even placement. -/
theorem placed {wl wr : Array Halfword} {pre : State → Prop} {obs : Obs}
    (prof : Profile) (base : Addr32) (even : (-base).getLsbD 0 = false)
    (okL : checkedWords wl = true) (okR : checkedWords wr = true)
    (canonical : PartialEquiv prof ⟨0, wl⟩ (dom 0 wl) 0 ⟨0, wr⟩ (dom 0 wr) 0 pre obs)
    (s l r : State) (entry : s.pc = base)
    (relEntry : RelEntry (dom 0 wl) (dom 0 wr) obs.zone (shiftPc (-base) s))
    (hp : pre (shiftPc (-base) s))
    (left : Run prof ⟨base, wl⟩ (dom base wl) s l)
    (right : Run prof ⟨base, wr⟩ (dom base wr) s r) :
    obs.Eq s l r := by
  have zero : base + -base = 0 := by bv_omega
  have pc0 : (shiftPc (-base) s).pc = 0 := by simp [shiftPc, State.setPc, entry, zero]
  have rightEntry : (shiftPc (-base) s).setPc 0 = shiftPc (-base) s := by
    simp [shiftPc, State.setPc, entry, zero]
  have l0 := runCanonical even okL entry relEntry.itClear left
  have r0 := runCanonical even okR entry relEntry.itClear right
  obtain ⟨pc, live, itL, itR, regs, mem⟩ :=
    canonical _ _ _ ⟨pc0, relEntry, hp⟩ l0 (rightEntry.symm ▸ r0)
  have samePc : l.pc = r.pc := by
    change l.pc + -base = r.pc + -base at pc
    bv_omega
  refine ⟨samePc, live, itL, itR, ?_, mem⟩
  intro reg included
  by_cases isPc : reg = Reg4.pc
  · simp [State.reg, isPc, samePc]
  · simpa [State.reg, shiftPc, State.setPc, isPc] using regs reg included

private theorem execLocalInside {prof : Profile} {base : Addr32} {hs : Array Halfword}
    {s t : State} {i : Instr} (valid : Safe i) (noLink : keepsLink i = true) (it : s.itState = 0)
    (localEdge : stays (hs.size * 2) (s.pc-base) i = true) (acted : exec prof i s = some t) :
    (dom base hs).mem t.pc ∧ t.reg Reg4.lr = s.reg Reg4.lr ∧ t.itState = 0 ∧ t.halted = s.halted := by
  obtain ⟨pc, link, clean, live⟩ := execLocalFacts valid it acted
  have computed : (t.pc-base).toNat < hs.size * 2 := by
    have next (x : Addr32) : s.pc+x-base = s.pc-base+x := by bv_omega
    have far (x : Addr32) : s.pc+4#32+x-base = s.pc-base+4#32+x := by bv_omega
    rw [pc]
    cases valid with
    | cond =>
      rename_i cc off width
      simp only [stays, Bool.and_eq_true, decide_eq_true_eq] at localEdge
      by_cases h : condHolds cc s.flagN s.flagZ s.flagC s.flagV = true
      · simpa [nextPc, h, far, -BitVec.toNat_sub] using localEdge.1
      · simpa [nextPc, h, next, -BitVec.toNat_sub] using localEdge.2
    | branch =>
      simpa [stays, nextPc, far, -BitVec.toNat_sub] using localEdge
    | nop | immediate | moveTop | compareNegative | compareNegativeImmediate | movRegister | extendRegister | addConst | subConst | dualAccumulate | addShifted | shiftByReg | shiftByImm | saturate | multiply | multiplySubtract | clearBits | storeRegister | logicImmediate | logicRegister | extendLanes | accumulateLanes | compareImmediate | compareRegister | longAccumulate | loadRegister | loadPre | loadPost | loadOffset | packHalfwords | multiplyLanes | storePost | multiplyLong | storePre | accumulateHalfwords | storeDouble | unsignedLong | unsignedAccumulate | subtractShifted | addCarryImmediate | addCarryShifted | reverseSubtract | multiplyAdd | extractBits | multiplyHalfwords | loadDouble | loadDoublePre | storeOffset =>
      simpa [stays, nextPc, next, -BitVec.toNat_sub] using localEdge
  refine ⟨?_, link noLink, clean, live⟩
  simpa only [dom, NoCompiler.Machine.Dom.mem, List.any_cons, List.any_nil,
    Bool.or_false, decide_eq_true_eq] using computed

private theorem returnEffect (prof : Profile) (s : State) (clear : s.itState = 0)
    (thumb : (s.reg Reg4.lr).getLsbD 0 = true) (exc : (s.reg Reg4.lr).toNat < 0xF0000000)
    (feature : prof.allowsFeature returnInstr.feature = true) :
    exec prof returnInstr s = some (s.setPc (returnPc (s.reg Reg4.lr))) := by
  change prof.allowsFeature (Instr.bx Reg4.lr).feature = true at feature
  simp [exec, returnInstr, itIllegal, Instr.isBranch, State.inITBlock, clear, feature,
    spWriteGuard, bxWritePC, thumb, Nat.not_le_of_lt exc, State.setPc, State.advanceIT, returnPc]

private theorem returningStep {P : Perm32} {prof : Profile} {base d dst : Addr32} (offset : base+d = dst) (normal : (-base).getLsbD 0 = false) {hs : Array Halfword} {s t : State}
    (even : (d).getLsbD 0 = false) (checked : checkedReturns hs = true)
    (inside : (dom base hs).mem s.pc) (it : s.itState = 0)
    (thumb : (s.reg Reg4.lr).getLsbD 0 = true) (exc : (s.reg Reg4.lr).toNat < 0xF0000000)
    (one : Step prof ⟨base, hs⟩ P s t) :
    (t.pc = returnPc (s.reg Reg4.lr) ∧ Step prof ⟨dst, hs⟩ P (shiftPc d s) t) ∨
    (InD (dom base hs) t ∧ t.reg Reg4.lr = s.reg Reg4.lr ∧ t.itState = 0 ∧
      Step prof ⟨dst, hs⟩ P (shiftPc d s) (shiftPc d t)) := by
  have zero : base + -base = 0 := by bv_omega
  have toOffset : s.pc + -base = s.pc-base := by bv_omega
  cases one with
  | @exec i live di permitted acted =>
    have normalized := instrShift base (-base) hs s.pc normal
    rw [zero, di] at normalized
    have relocated := instrShift base d hs s.pc even
    rw [offset,di] at relocated
    have qOffset : (s.pc-base).toNat < hs.size * 2 := by
      simpa [dom, NoCompiler.Machine.Dom.mem, -BitVec.toNat_sub] using inside
    have index : BitVec.ofNat 32 (s.pc-base).toNat = s.pc-base := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have verdict := List.all_eq_true.mp checked _ (List.mem_range.mpr qOffset)
    change ((⟨0,hs⟩ : Code).instr (BitVec.ofNat 32 (s.pc-base).toNat)).all
      (returningCheck (hs.size * 2) (BitVec.ofNat 32 (s.pc-base).toNat)) = true at verdict
    rw [index, ← toOffset, normalized] at verdict
    change returningCheck (hs.size * 2) (s.pc + -base) i = true at verdict
    rw [toOffset] at verdict
    rcases Bool.or_eq_true_iff.mp verdict with hret | regular
    · obtain ⟨⟨h⟩, _⟩ := Option.isSome_iff_exists.mp hret
      subst i
      have feature : prof.allowsFeature returnInstr.feature = true := by
        by_cases h : prof.allowsFeature returnInstr.feature = true
        · exact h
        · simp [exec, h] at acted
      have final := returnEffect prof s it thumb exc feature
      rw [final] at acted
      cases Option.some.inj acted
      refine .inl ⟨rfl, .exec live relocated ?_ ?_⟩
      · simpa [InstrOk, access, shiftPc, State.setPc, State.inITBlock, State.lastInITBlock,
          State.currentCond, returnInstr] using permitted
      · exact returnEffect prof _ it thumb exc feature
    · have both := Bool.and_eq_true_iff.mp regular
      obtain ⟨safeI, noLink⟩ := Bool.and_eq_true_iff.mp both.1
      obtain ⟨valid, _⟩ := Option.isSome_iff_exists.mp safeI
      obtain ⟨active, link, clear, alive⟩ := execLocalInside valid noLink it both.2 acted
      refine .inr ⟨⟨active, alive.trans live⟩, link, clear,
        .exec live relocated (allowed prof d s valid permitted) ?_⟩
      rw [execShift prof _ s even valid, acted]
      rfl

theorem returningRunAt {P : Perm32} {prof : Profile} {base d dst : Addr32} (offset : base+d = dst) {hs : Array Halfword} {s t : State}
    (normal : (-base).getLsbD 0 = false) (even : d.getLsbD 0 = false) (checked : checkedReturns hs = true)
    (inside : InD (dom base hs) s) (it : s.itState = 0)
    (thumb : (s.reg Reg4.lr).getLsbD 0 = true) (exc : (s.reg Reg4.lr).toNat < 0xF0000000)
    (out : ¬ (dom base hs).mem (returnPc (s.reg Reg4.lr)))
    (outDest : ¬ (dom dst hs).mem (returnPc (s.reg Reg4.lr)))
    (run : Core.Run (Step prof ⟨base, hs⟩ P) (InD (dom base hs)) s t) :
    Core.Run (Step prof ⟨dst, hs⟩ P) (InD (dom dst hs)) (shiftPc d s) t := by
  induction run with
  | done done => exact False.elim (done inside)
  | @step s u t active one tail transfer =>
    have activeDest : InD (dom dst hs) (shiftPc d s) :=
      offset ▸ (domShift base d hs _).mpr active
    rcases returningStep offset normal even checked active.1 it thumb exc one with
      ⟨pc, step⟩ | ⟨next, link, clear, step⟩
    · cases tail with
      | done _ => exact .step activeDest step (.done fun active' => outDest (pc ▸ active'.1))
      | step active' _ _ => exact False.elim (out (pc ▸ active'.1))
    · exact .step activeDest step
        (transfer next clear (link ▸ thumb) (link ▸ exc) (link ▸ out) (link ▸ outDest))

theorem placedReturns {wl wr : Array Halfword} {pre : State → Prop} {obs : Obs}
    (prof : Profile) (base : Addr32) (even : (-base).getLsbD 0 = false)
    (dest : Addr32) (evenR : (-dest).getLsbD 0 = false)
    (okL : checkedReturns wl = true) (okR : checkedReturns wr = true)
    (nonemptyL : 0 < wl.size) (nonemptyR : 0 < wr.size)
    (canonical : PartialEquiv prof ⟨0, wl⟩ (dom 0 wl) 0 ⟨0, wr⟩ (dom 0 wr) 0 pre obs)
    (s l r : State) (entry : s.pc = base)
    (relEntry : RelEntry (dom 0 wl) (dom 0 wr) obs.zone (shiftPc (-base) s))
    (retL : ¬ (dom base wl).mem (returnPc (s.reg Reg4.lr)))
    (retR : ¬ (dom dest wr).mem (returnPc (s.reg Reg4.lr)))
    (hp : pre (shiftPc (-base) s))
    (left : Run prof ⟨base, wl⟩ (dom base wl) s l)
    (right : Run prof ⟨dest, wr⟩ (dom dest wr) (s.setPc dest) r) : obs.Eq s l r := by
  have zero : base + -base = 0 := by bv_omega
  have pc0 : (shiftPc (-base) s).pc = 0 := by simp [shiftPc, State.setPc, entry, zero]
  have rightEntry : shiftPc (-dest) (s.setPc dest) = (shiftPc (-base) s).setPc 0 := by
    simp [shiftPc, State.setPc, show dest + -dest = 0 by bv_omega]
  have insideL : (dom base wl).mem s.pc := by
    simp [dom, NoCompiler.Machine.Dom.mem, entry, nonemptyL, -BitVec.toNat_sub]
  have insideR : (dom dest wr).mem dest := by
    simp [dom, NoCompiler.Machine.Dom.mem, nonemptyR, -BitVec.toNat_sub]
  have l0 := returningRunAt (show base + -base = 0 by bv_omega) even even okL ⟨insideL, relEntry.live⟩ relEntry.itClear
    relEntry.lrThumb relEntry.lrNotExc retL relEntry.retL left
  have r0 := returningRunAt (s := s.setPc dest) (show dest + -dest = 0 by bv_omega) evenR evenR okR ⟨insideR, relEntry.live⟩ relEntry.itClear
    relEntry.lrThumb relEntry.lrNotExc retR relEntry.retR right
  rw [rightEntry] at r0
  exact canonical (shiftPc (-base) s) l r ⟨pc0, relEntry, hp⟩ l0 r0

end NoCompiler.Deployment.Binding.ThumbCanonical
