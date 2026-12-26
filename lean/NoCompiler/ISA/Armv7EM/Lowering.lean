import NoCompiler.ISA.Armv7EM.Lowering.RegisterShift
import NoCompiler.ISA.Armv7EM.Lowering.Data
import NoCompiler.ISA.Armv7EM.Lowering.LoadBlock
import NoCompiler.ISA.Armv7EM.Lowering.Move
import NoCompiler.ISA.Armv7EM.Lowering.Fields
import NoCompiler.ISA.Armv7EM.Lowering.Memory
import NoCompiler.ISA.Armv7EM.Lowering.Exclusive
import NoCompiler.ISA.Armv7EM.Lowering.Primask

namespace NoCompiler.ISA.Armv7EM

open Machine

namespace Lowering

def lower : Instr → Option (List Op)
  | .nop width => some (fallthrough width)
  | .barrier _ => some (fallthrough 4)
  | .it firstCond mask => some (enterIT firstCond mask)
  | .b imm width => some (branch imm width)
  | .bCond cond imm width => some (conditionalBranch cond imm width)
  | .cbz nz rn imm => some (compareBranch nz rn imm)
  | .bl imm => some (branchLink imm)
  | .bx rm => some (branchExchange rm)
  | .blx rm => some (branchLinkExchange rm)
  | .movReg rd rm sf width => some (registerMove rd rm sf width)
  | .movt rd imm => some (moveTop rd imm)
  | .movImm rd value sf sup carry width => some (moveImmediate rd value sf sup carry width)
  | .mvnImm rd value sf carry => some (moveImmediate rd (~~~value) sf false carry 4)
  | .addImm rd rn imm sf sup width =>
    some (arithmeticImmediate rd (readReg rn) (.lit imm) false true sf sup width)
  | .subImm rd rn imm sf sup width =>
    some (arithmeticImmediate rd (readReg rn) (.lit (~~~imm)) true true sf sup width)
  | .rsbImm rd rn imm sf sup width =>
    some (arithmeticImmediate rd (.not (readReg rn)) (.lit imm) true false sf sup width)
  | .shiftReg st rd rn rm sf sup width => some (registerShift st rd rn rm sf sup width)
  | .shiftImm st rd rm amt sf sup width => some (shiftedWrite st rd rm amt sf sup width)
  | .mvnReg rd rm st amt sf sup width => some (shiftedNot rd rm st amt sf sup width)
  | .logReg op rd rn rm st amt sf sup width => some (shiftedLog op rd rn rm st amt sf sup width)
  | .div signed rd rn rm => some (divide signed rd rn rm)
  | .clz rd rm => some (countLeadingZeros rd rm)
  | .rev kind rd rm width => some (reverse kind rd rm width)
  | .extend signed half rd rm rot width => some (extendData signed half rd rm rot width)
  | .sat signed rd rn satBits sh amt => some (saturating signed rd rn satBits sh amt)
  | .smlaxy rd rn rm ra nTop mTop => some (multiplyHalfAccumulate rd rn rm ra nTop mTop)
  | .smulxy rd rn rm nTop mTop => some (multiplyHalves rd rn rm nTop mTop)
  | .smuad rd rn rm exchange => some (multiplyDual rd rn rm exchange)
  | .smlad rd rn rm ra exchange => some (multiplyDualAccumulate rd rn rm ra exchange)
  | .qaddsub sub dbl rd rm rn => some (saturatingAddSub sub dbl rd rm rn)
  | .padd16 signed sub rd rn rm => some (parallelAdd sub rd rn rm)
  | .extendAdd signed half rd rn rm rot => some (extendAddData signed half rd rn rm rot)
  | .extend16 signed rd rn rm rot => some (extend16Data signed rd rn rm rot)
  | .pkh tb rd rn rm amt => some (packData tb rd rn rm amt)
  | .umull rdLo rdHi rn rm => some (multiplyWide false rdLo rdHi rn rm)
  | .smull rdLo rdHi rn rm => some (multiplyWide true rdLo rdHi rn rm)
  | .umlal rdLo rdHi rn rm => some (multiplyWideAccumulate false rdLo rdHi rn rm)
  | .smlal rdLo rdHi rn rm => some (multiplyWideAccumulate true rdLo rdHi rn rm)
  | .smlalxy rdLo rdHi rn rm nTop mTop => some (multiplyHalfWideAccumulate rdLo rdHi rn rm nTop mTop)
  | .smlald rdLo rdHi rn rm swap => some (multiplyDualWideAccumulate rdLo rdHi rn rm swap)
  | .umaal rdLo rdHi rn rm => some (multiplyDoubleAccumulate rdLo rdHi rn rm)
  | .smmul rd rn rm ra sub round => some (multiplyMostSignificant rd rn rm ra sub round)
  | .bfc rd lsb msb => some (clearBits rd lsb msb)
  | .bfi rd rn lsb msb => some (insertBits rd rn lsb msb)
  | .bfx signed rd rn lsb wm1 => some (extractBits signed rd rn lsb wm1)
  | .adcImm rd rn imm sf => some (immediateCarry rd rn imm sf)
  | .adcReg rd rn rm st amt sf sup width => some (shiftedCarry false rd rn rm st amt sf sup width)
  | .sbcReg rd rn rm st amt sf sup width => some (shiftedCarry true rd rn rm st amt sf sup width)
  | .addReg rd rn rm st amt sf sup width => some (shiftedAdd rd rn rm st amt sf sup width)
  | .subReg rd rn rm st amt sf sup width => some (shiftedSub rd rn rm st amt sf sup width)
  | .rsbReg rd rn rm st amt sf => some (shiftedRsb rd rn rm st amt sf)
  | .cmpReg rn rm st amt width => some (compareShifted true rn rm st amt width)
  | .cmnReg rn rm st amt width => some (compareShifted false rn rm st amt width)
  | .tstReg rn rm st amt width => some (testShifted rn rm st amt width)
  | .logImm op rd rn imm sf carry =>
    some (writeValue rd (logExpression op (readReg rn) (.lit imm)) sf false carry 4)
  | .mul rd rn rm sf sup width =>
    some (writeValue rd (.bin .mul (readReg rn) (readReg rm)) sf sup none width)
  | .mla rd rn rm ra =>
    some (writeValue rd (.bin .add (.bin .mul (readReg rn) (readReg rm)) (readReg ra)) false false none 4)
  | .mls rd rn rm ra =>
    some (writeValue rd (.bin .sub (readReg ra) (.bin .mul (readReg rn) (readReg rm))) false false none 4)
  | .cmpImm rn imm width => some (compareImmediate rn (~~~imm) true width)
  | .cmnImm rn imm => some (compareImmediate rn imm false 4)
  | .tstImm rn imm carry => some (testImmediate rn imm carry)
  | .adr rd imm width => some (adr rd imm width)
  | .ldrLit size signed rt imm width =>
    if rt = NoCompiler.ISA.Armv7EM.Reg4.pc ∨ rt = NoCompiler.ISA.Armv7EM.Reg4.sp then none else some (loadLiteral size signed rt imm width)
  | .ldr size signed rt rn mode width =>
    if rt = NoCompiler.ISA.Armv7EM.Reg4.pc ∨ rt = NoCompiler.ISA.Armv7EM.Reg4.sp then none else some (loadReg size signed rt rn mode width)
  | .str size rt rn mode width => some (store size rt rn mode width)
  | .pop rl width => some (pop rl width)
  | .ldm rn rl wb width => some (ldm rn rl wb width)
  | .push rl width => some (push rl width)
  | .stm rn rl wb width => some (stm rn rl wb width)
  | .strd rt rt2 rn mode => some (storeDual rt rt2 rn mode)
  | .ldrd rt rt2 rn mode => some (loadDual rt rt2 rn mode)
  | .ldrex w rt rn imm => some (loadExclusive w rt rn imm)
  | .strex w rd rt rn imm => some (storeExclusive w rd rt rn imm)
  | .clrex => some clearExclusive
  | .mrsPrimask rd => some (readPrimask rd)
  | .msrPrimask rn => some (writePrimask rn)
  | .cps disable => some (changePrimask disable)
  | .fpUnsupported _ | .sysUnsupported _ _ => none

def lowerFor (prof : Profile) (i : Instr) : Option (List Op) :=
  if prof.allowsFeature i.feature then lower i else none

theorem lowerFor_some {prof : Profile} {i : Instr} {ops : List Op}
    (h : lowerFor prof i = some ops) :
    prof.allowsFeature i.feature = true ∧ lower i = some ops := by
  by_cases hf : prof.allowsFeature i.feature = true
  · exact ⟨hf, by simpa [lowerFor, hf] using h⟩
  · simp [lowerFor, hf] at h

private theorem outcome (prof : Profile) (i : Instr) (ops : List Op) (s : State)
    (hallow : prof.allowsFeature i.feature = true) (hl : lower i = some ops) :
    (MOp.run sem ops (view s)).1 = (exec prof i s).elim .fault (fun s' => .ok (view s')) := by
  cases i <;> simp [lower] at hl
  case nop width => subst ops; rw [nop_run, nop_exec]; rfl
  case barrier kind => subst ops; rw [nop_run, barrier_exec]; rfl
  case it firstCond mask => subst ops; rw [enterIT_run prof]
  case b imm width => subst ops; rw [branch_run prof]
  case bCond cond imm width => subst ops; rw [conditionalBranch_run prof]
  case cbz nz rn imm => subst ops; rw [compareBranch_run prof]
  case bl imm => subst ops; rw [branchLink_run prof]
  case bx rm => subst ops; rw [branchExchange_run prof]
  case blx rm => subst ops; rw [branchLinkExchange_run prof]
  case movImm rd value sf sup carry width =>
    subst ops
    rw [moveImmediate_run, movImm_exec]
  case mvnImm rd value sf carry =>
    subst ops
    rw [moveImmediate_run, mvnImm_exec]
  case addImm rd rn imm sf sup width =>
    subst ops
    rw [addImm_exec]
    exact congrArg Prod.fst (arithmetic_run rd rn false imm false true sf sup width s)
  case subImm rd rn imm sf sup width =>
    subst ops
    rw [subImm_exec]
    exact congrArg Prod.fst (arithmetic_run rd rn false (~~~imm) true true sf sup width s)
  case rsbImm rd rn imm sf sup width =>
    subst ops
    rw [rsbImm_exec]
    exact congrArg Prod.fst (arithmetic_run rd rn true imm true false sf sup width s)
  case movReg rd rm sf width => subst ops; rw [registerMove_run prof]
  case movt rd imm => subst ops; rw [moveTop_run prof]
  case shiftReg st rd rn rm sf sup width => subst ops; rw [registerShift_run prof]
  case shiftImm st rd rm amt sf sup width => subst ops; rw [shiftedWrite_run prof]
  case mvnReg rd rm st amt sf sup width => subst ops; rw [shiftedNot_run prof]
  case logReg op rd rn rm st amt sf sup width => subst ops; rw [shiftedLog_run prof]
  case div signed rd rn rm => subst ops; rw [divide_run prof]
  case clz rd rm => subst ops; rw [countLeadingZeros_run prof]
  case rev kind rd rm width => subst ops; rw [reverse_run prof]
  case extend signed half rd rm rot width => subst ops; rw [extendData_run prof]
  case sat signed rd rn satBits sh amt => subst ops; rw [saturating_run prof]
  case smlaxy rd rn rm ra nTop mTop => subst ops; rw [multiplyHalfAccumulate_run prof rd rn rm ra nTop mTop s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
  case smulxy rd rn rm nTop mTop => subst ops; rw [multiplyHalves_run prof rd rn rm nTop mTop s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
  case smuad rd rn rm exchange => subst ops; rw [multiplyDual_run prof rd rn rm exchange s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
  case smlad rd rn rm ra exchange => subst ops; rw [multiplyDualAccumulate_run prof rd rn rm ra exchange s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
  case qaddsub sub dbl rd rm rn => subst ops; rw [saturatingAddSub_run prof sub dbl rd rm rn s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
  case padd16 signed sub rd rn rm => subst ops; rw [parallelAdd_run prof signed sub rd rn rm s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
  case extendAdd signed half rd rn rm rot => subst ops; rw [extendAddData_run prof signed half rd rn rm rot s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
  case extend16 signed rd rn rm rot => subst ops; rw [extend16Data_run prof signed rd rn rm rot s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
  case pkh tb rd rn rm amt => subst ops; rw [packData_run prof tb rd rn rm amt s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
  case umull rdLo rdHi rn rm => subst ops; rw [umull_run prof]
  case smull rdLo rdHi rn rm => subst ops; rw [smull_run prof]
  case umlal rdLo rdHi rn rm => subst ops; rw [umlal_run prof]
  case smlal rdLo rdHi rn rm => subst ops; rw [smlal_run prof]
  case smlalxy rdLo rdHi rn rm nTop mTop => subst ops; rw [smlalxy_run prof rdLo rdHi rn rm nTop mTop s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
  case smlald rdLo rdHi rn rm swap => subst ops; rw [smlald_run prof rdLo rdHi rn rm swap s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
  case umaal rdLo rdHi rn rm => subst ops; rw [umaal_run prof rdLo rdHi rn rm s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
  case smmul rd rn rm ra sub round => subst ops; rw [smmul_run prof rd rn rm ra sub round s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
  case bfc rd lsb msb => subst ops; rw [clearBits_run prof]
  case bfi rd rn lsb msb => subst ops; rw [insertBits_run prof]
  case bfx signed rd rn lsb wm1 => subst ops; rw [extractBits_run prof]
  case adcImm => subst ops; rw [immediateAdc_run prof]
  case adcReg rd rn rm st amt sf sup width => subst ops; rw [shiftedAdc_run prof]
  case sbcReg rd rn rm st amt sf sup width => subst ops; rw [shiftedSbc_run prof]
  case addReg rd rn rm st amt sf sup width => subst ops; rw [shiftedAdd_run prof]
  case subReg rd rn rm st amt sf sup width => subst ops; rw [shiftedSub_run prof]
  case rsbReg rd rn rm st amt sf => subst ops; rw [shiftedRsb_run prof]
  case cmpReg rn rm st amt width => subst ops; rw [cmpShifted_run prof]
  case cmnReg rn rm st amt width => subst ops; rw [cmnShifted_run prof]
  case tstReg rn rm st amt width => subst ops; rw [tstShifted_run prof]
  case logImm op rd rn imm sf carry => subst ops; rw [logImmediate_run prof]
  case mul rd rn rm sf sup width => subst ops; rw [multiply_run prof]
  case mla rd rn rm ra => subst ops; rw [multiplyAdd_run prof]
  case mls rd rn rm ra => subst ops; rw [multiplySub_run prof]
  case cmpImm rn imm width => subst ops; rw [cmpImmediate_run prof]
  case cmnImm rn imm => subst ops; rw [cmnImmediate_run prof]
  case tstImm rn imm carry => subst ops; rw [tstImmediate_run prof]
  case adr rd imm width => subst ops; rw [adr_run prof]
  case ldrLit size signed rt imm width =>
    obtain ⟨⟨hpc, hsp⟩, rfl⟩ := hl
    rw [loadLiteral_run prof _ _ _ _ _ _ hpc hsp]
  case ldr size signed rt rn mode width =>
    obtain ⟨⟨hpc, hsp⟩, rfl⟩ := hl
    rw [loadReg_run prof _ _ _ _ _ _ _ hpc hsp]
  case str size rt rn mode width => subst ops; rw [store_run prof]
  case pop rl width => subst ops; rw [pop_run prof]
  case ldm rn rl wb width => subst ops; rw [ldm_run prof]
  case push rl width => subst ops; rw [push_run prof]
  case stm rn rl wb width => subst ops; rw [stm_run prof]
  case strd rt rt2 rn mode => subst ops; rw [storeDual_run prof]
  case ldrd rt rt2 rn mode => subst ops; rw [loadDual_run prof]
  case ldrex sz rt rn imm => subst ops; exact congrArg Prod.fst (loadExclusive_run prof sz rt rn imm s)
  case strex sz rd rt rn imm =>
    subst ops; exact congrArg Prod.fst (storeExclusive_run prof sz rd rt rn imm s)
  case clrex => subst ops; exact congrArg Prod.fst (clearExclusive_run prof s)
  case mrsPrimask rd => subst ops; exact congrArg Prod.fst (readPrimask_run prof rd s)
  case msrPrimask rn => subst ops; exact congrArg Prod.fst (writePrimask_run prof rn s)
  case cps disable => subst ops; exact congrArg Prod.fst (changePrimask_run prof disable s)

/-- Shared lowering for the opcode classes with an established exact correspondence. -/
def isa (prof : Profile) : IsaLowering 32 where
  State := State
  Instr := Instr
  R := Reg
  X := Opaque
  A := Aux
  I := sem
  view := view
  unview := unview
  unview_view := unview_view
  exec := exec prof
  InstrOk := InstrOk prof
  handoff := fun _ _ => none
  handoffOk := fun _ _ => True
  lower := lowerFor prof
  lower_exact := by
    intro i ops s hc
    obtain ⟨hallow, hl⟩ := lowerFor_some hc
    rw [outcome prof i ops s hallow hl]
    cases exec prof i s <;> rfl
  lower_access := by
    intro i ops s P hc hnf
    simp only [implies_true, and_true]
    obtain ⟨hallow, hl⟩ := lowerFor_some hc
    cases i <;> simp [lower] at hl
    case nop width =>
      subst ops
      rw [nop_run]
      simp [nop_ok]
    case barrier kind =>
      subst ops
      rw [nop_run]
      simp [barrier_ok]
    case b imm width =>
      subst ops
      rw [branch_run prof] at hnf ⊢
      have hex : exec prof (.b imm width) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      simp [branch_ok prof P imm width s hex]
    case bCond cond imm width =>
      subst ops
      rw [conditionalBranch_run prof] at hnf ⊢
      have hex : exec prof (.bCond cond imm width) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      simp [conditionalBranch_ok prof P cond imm width s hex]
    case cbz nz rn imm =>
      subst ops
      rw [compareBranch_run prof] at hnf ⊢
      have hex : exec prof (.cbz nz rn imm) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      simp [compareBranch_ok prof P nz rn imm s hex]
    case bl imm =>
      subst ops
      rw [branchLink_run prof] at hnf ⊢
      have hex : exec prof (.bl imm) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      simp [linkBranches_ok prof P (.bl imm) s rfl hex]
    case bx rm =>
      subst ops
      rw [branchExchange_run prof] at hnf ⊢
      have hex : exec prof (.bx rm) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      simp [linkBranches_ok prof P (.bx rm) s rfl hex]
    case blx rm =>
      subst ops
      rw [branchLinkExchange_run prof] at hnf ⊢
      have hex : exec prof (.blx rm) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      simp [linkBranches_ok prof P (.blx rm) s rfl hex]
    case it firstCond mask =>
      subst ops
      rw [enterIT_run prof] at hnf ⊢
      have hex : exec prof (.it firstCond mask) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      simp [enterIT_ok prof P firstCond mask s hex]
    case movImm rd value sf sup carry width =>
      subst ops
      rw [moveImmediate_run]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case mvnImm rd value sf carry =>
      subst ops
      rw [moveImmediate_run]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case addImm rd rn imm sf sup width =>
      subst ops
      rw [show MOp.run sem (arithmeticImmediate rd (readReg rn) (.lit imm) false true sf sup width) (view s) =
        _ from arithmetic_run rd rn false imm false true sf sup width s]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case subImm rd rn imm sf sup width =>
      subst ops
      rw [show MOp.run sem (arithmeticImmediate rd (readReg rn) (.lit (~~~imm)) true true sf sup width) (view s) =
        _ from arithmetic_run rd rn false (~~~imm) true true sf sup width s]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case rsbImm rd rn imm sf sup width =>
      subst ops
      rw [show MOp.run sem (arithmeticImmediate rd (.not (readReg rn)) (.lit imm) true false sf sup width) (view s) =
        _ from arithmetic_run rd rn true imm true false sf sup width s]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case movReg rd rm sf width =>
      subst ops
      rw [registerMove_run prof] at hnf ⊢
      have hex : exec prof (.movReg rd rm sf width) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      simp [registerMove_ok prof P rd rm sf width s hex]
    case movt rd imm =>
      subst ops
      rw [moveTop_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case shiftReg st rd rn rm sf sup width =>
      subst ops
      rw [registerShift_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case shiftImm st rd rm amt sf sup width =>
      subst ops
      rw [shiftedWrite_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case mvnReg rd rm st amt sf sup width =>
      subst ops
      rw [shiftedNot_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case logReg op rd rn rm st amt sf sup width =>
      subst ops
      rw [shiftedLog_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case div signed rd rn rm =>
      subst ops
      rw [divide_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case clz rd rm =>
      subst ops
      rw [countLeadingZeros_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case rev kind rd rm width =>
      subst ops
      rw [reverse_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case extend signed half rd rm rot width =>
      subst ops
      rw [extendData_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case sat signed rd rn satBits sh amt =>
      subst ops
      rw [saturating_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case smlaxy rd rn rm ra nTop mTop =>
      subst ops
      rw [multiplyHalfAccumulate_run prof rd rn rm ra nTop mTop s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, show prof.dsp = true from hallow]
    case smulxy rd rn rm nTop mTop =>
      subst ops
      rw [multiplyHalves_run prof rd rn rm nTop mTop s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, show prof.dsp = true from hallow]
    case smuad rd rn rm exchange =>
      subst ops
      rw [multiplyDual_run prof rd rn rm exchange s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, show prof.dsp = true from hallow]
    case smlad rd rn rm ra exchange =>
      subst ops
      rw [multiplyDualAccumulate_run prof rd rn rm ra exchange s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, show prof.dsp = true from hallow]
    case qaddsub sub dbl rd rm rn =>
      subst ops
      rw [saturatingAddSub_run prof sub dbl rd rm rn s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, show prof.dsp = true from hallow]
    case padd16 signed sub rd rn rm =>
      subst ops
      rw [parallelAdd_run prof signed sub rd rn rm s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, show prof.dsp = true from hallow]
    case extendAdd signed half rd rn rm rot =>
      subst ops
      rw [extendAddData_run prof signed half rd rn rm rot s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, show prof.dsp = true from hallow]
    case extend16 signed rd rn rm rot =>
      subst ops
      rw [extend16Data_run prof signed rd rn rm rot s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, show prof.dsp = true from hallow]
    case pkh tb rd rn rm amt =>
      subst ops
      rw [packData_run prof tb rd rn rm amt s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, show prof.dsp = true from hallow]
    case umull rdLo rdHi rn rm =>
      subst ops
      rw [umull_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case smull rdLo rdHi rn rm =>
      subst ops
      rw [smull_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case umlal rdLo rdHi rn rm =>
      subst ops
      rw [umlal_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case smlal rdLo rdHi rn rm =>
      subst ops
      rw [smlal_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case smlalxy rdLo rdHi rn rm nTop mTop =>
      subst ops
      rw [smlalxy_run prof rdLo rdHi rn rm nTop mTop s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, show prof.dsp = true from hallow]
    case smlald rdLo rdHi rn rm swap =>
      subst ops
      rw [smlald_run prof rdLo rdHi rn rm swap s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, show prof.dsp = true from hallow]
    case umaal rdLo rdHi rn rm =>
      subst ops
      rw [umaal_run prof rdLo rdHi rn rm s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, show prof.dsp = true from hallow]
    case smmul rd rn rm ra sub round =>
      subst ops
      rw [smmul_run prof rd rn rm ra sub round s (by simpa [Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] using hallow)]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, show prof.dsp = true from hallow]
    case bfc rd lsb msb =>
      subst ops
      rw [clearBits_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case bfi rd rn lsb msb =>
      subst ops
      rw [insertBits_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case bfx signed rd rn lsb wm1 =>
      subst ops
      rw [extractBits_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case adcImm =>
      subst ops
      rw [immediateAdc_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case adcReg rd rn rm st amt sf sup width =>
      subst ops
      rw [shiftedAdc_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case sbcReg rd rn rm st amt sf sup width =>
      subst ops
      rw [shiftedSbc_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case addReg rd rn rm st amt sf sup width =>
      subst ops
      rw [shiftedAdd_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case subReg rd rn rm st amt sf sup width =>
      subst ops
      rw [shiftedSub_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case rsbReg rd rn rm st amt sf =>
      subst ops
      rw [shiftedRsb_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case cmpReg rn rm st amt width =>
      subst ops
      rw [cmpShifted_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case cmnReg rn rm st amt width =>
      subst ops
      rw [cmnShifted_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case tstReg rn rm st amt width =>
      subst ops
      rw [tstShifted_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case logImm op rd rn imm sf carry =>
      subst ops
      rw [logImmediate_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case mul rd rn rm sf sup width =>
      subst ops
      rw [multiply_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case mla rd rn rm ra =>
      subst ops
      rw [multiplyAdd_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case mls rd rn rm ra =>
      subst ops
      rw [multiplySub_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case cmpImm rn imm width =>
      subst ops
      rw [cmpImmediate_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case cmnImm rn imm =>
      subst ops
      rw [cmnImmediate_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case tstImm rn imm carry =>
      subst ops
      rw [tstImmediate_run prof]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case adr rd imm width =>
      subst ops
      rw [adr_run prof]
      simp [adr_ok]
    case ldrLit size signed rt imm width =>
      obtain ⟨⟨hpc, hsp⟩, rfl⟩ := hl
      rw [loadLiteral_run prof _ _ _ _ _ _ hpc hsp] at hnf ⊢
      cases hex : exec prof (.ldrLit size signed rt imm width) s with
      | none => simp [hex] at hnf
      | some _ => simpa [hex] using loadLiteral_ok prof P size signed rt imm width s hpc
    case ldr size signed rt rn mode width =>
      obtain ⟨⟨hpc, hsp⟩, rfl⟩ := hl
      rw [loadReg_run prof _ _ _ _ _ _ _ hpc hsp] at hnf ⊢
      cases hex : exec prof (.ldr size signed rt rn mode width) s with
      | none => simp [hex] at hnf
      | some _ => simpa [hex] using loadReg_ok prof P size signed rt rn mode width s hpc
    case str size rt rn mode width =>
      subst ops
      rw [store_run prof] at hnf ⊢
      cases hex : exec prof (.str size rt rn mode width) s with
      | none => simp [hex] at hnf
      | some _ => simpa [hex] using store_ok prof P size rt rn mode width s
    case pop rl width =>
      subst ops
      rw [pop_run prof] at hnf ⊢
      have hex : exec prof (.pop rl width) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      exact pop_access prof P rl width s hex
    case ldrex sz rt rn imm =>
      subst ops
      have hr := loadExclusive_run prof sz rt rn imm s
      rw [hr] at hnf ⊢
      cases he : exec prof (.ldrex sz rt rn imm) s
      · rw [he] at hnf; exact absurd rfl hnf
      · simp only [Option.isSome_some, ↓reduceIte]
        exact loadExclusive_ok prof P sz rt rn imm s
    case strex sz rd rt rn imm =>
      subst ops
      have hr := storeExclusive_run prof sz rd rt rn imm s
      rw [hr] at hnf ⊢
      cases he : exec prof (.strex sz rd rt rn imm) s
      · rw [he] at hnf; exact absurd rfl hnf
      · simp only [Option.isSome_some, ↓reduceIte]
        exact storeExclusive_ok prof P sz rd rt rn imm s
    case clrex =>
      subst ops
      rw [clearExclusive_run prof s]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case mrsPrimask rd =>
      subst ops
      rw [readPrimask_run prof rd s]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case msrPrimask rn =>
      subst ops
      rw [writePrimask_run prof rn s]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case cps disable =>
      subst ops
      rw [changePrimask_run prof disable s]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]
    case ldm rn rl wb width =>
      subst ops
      rw [ldm_run prof] at hnf ⊢
      have hex : exec prof (.ldm rn rl wb width) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      exact ldm_access prof P rn rl wb width s hex
    case push rl width =>
      subst ops
      rw [push_run prof] at hnf ⊢
      have hex : exec prof (.push rl width) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      exact push_access prof P rl width s hex
    case stm rn rl wb width =>
      subst ops
      rw [stm_run prof] at hnf ⊢
      have hex : exec prof (.stm rn rl wb width) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      exact stm_access prof P rn rl wb width s hex
    case strd rt rt2 rn mode =>
      subst ops
      rw [storeDual_run prof] at hnf ⊢
      cases hex : exec prof (.strd rt rt2 rn mode) s with
      | none => simp [hex] at hnf
      | some _ => simpa [hex] using storeDual_ok prof P rt rt2 rn mode s
    case ldrd rt rt2 rn mode =>
      subst ops
      rw [loadDual_run prof] at hnf ⊢
      cases hex : exec prof (.ldrd rt rt2 rn mode) s with
      | none => simp [hex] at hnf
      | some _ => simpa [hex] using loadDual_ok prof P rt rt2 rn mode s
  lower_sys := by
    intro i ops s hc
    obtain ⟨hallow, hl⟩ := lowerFor_some hc
    rw [outcome prof i ops s hallow hl]
    cases exec prof i s <;> rfl

/-- Strip the taken IT wrappers, retaining data-dependent branches in the micro-op tree. -/
def takenBody (width : Nat) (allowBranch : Bool) : List Op → Option (List Op)
  | [.ite cond yes no] => do
    let yes' ← takenBody width allowBranch yes
    let no' ← takenBody width allowBranch no
    some [.ite cond yes' no']
  | .opaque .itActive [none] [] :: .guard (.eq (.reg none) (.lit zero)) :: ops => do
    if zero != 0#32 then none else
      let body ← takenBody width allowBranch ops
      some (outsideIT ++ body)
  | ops => linearBody width allowBranch ops
termination_by ops => sizeOf ops

theorem takenBody_run {width : Nat} {allowBranch : Bool} {ops body : List Op} {s : State}
    (h : takenBody width allowBranch ops = some body)
    (hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = false)
    (hbranch : allowBranch = true → (s.inITBlock && !s.lastInITBlock) = false) :
    MOp.run sem ops (view s) = seqR (MOp.run sem body (view s)) (fun m => (.ok (m.setReg none 0), [])) := by
  unfold takenBody at h
  split at h
  next cond yes no =>
    cases hy : takenBody width allowBranch yes <;> cases hn : takenBody width allowBranch no <;>
      simp [hy, hn] at h
    subst body
    rw [runSingleCond, runSingleCond]
    split
    · exact takenBody_run hy hs hbranch
    · exact takenBody_run hn hs hbranch
  next zero ops =>
    by_cases hz : zero = 0#32 <;> simp [hz] at h
    subst zero
    cases hbody : takenBody width allowBranch ops <;> simp [hbody] at h
    subst body
    have ih := takenBody_run hbody hs hbranch
    have hpfx : MOp.run sem outsideIT (view s) =
        (if s.itState.toNat &&& 15 = 0 then .ok (view s) else .fault, []) := by
      by_cases hit : s.itState.toNat &&& 15 = 0
      · simp [outsideIT, MOp.run_cons, MOp.exec1, MOp.step, MState.setReg, MState.setRegs,
          VExp.eval, CExp.eval, seqR, sem, view, hit]
        funext r
        cases r <;> simp
      · simp [outsideIT, MOp.run_cons, MOp.exec1, MOp.step, MState.setReg, MState.setRegs,
          VExp.eval, CExp.eval, seqR, sem, view, hit]
    rw [show MOp.opaque .itActive [none] [] :: MOp.guard (.eq (.reg none) (.lit 0#32)) :: ops =
      outsideIT ++ ops from rfl, MOp.run_append, MOp.run_append, hpfx]
    by_cases hit : s.itState.toNat &&& 15 = 0 <;> simp [hit, seqR, ih]
  next =>
    obtain ⟨branch, rfl, hb⟩ := linearBody_sound h
    have hl : (s.inITBlock && branch && !s.lastInITBlock) = false := by
      cases hbr : branch
      · simp
      · simpa using hbranch (hb hbr)
    rw [withIT_branch_run, hl, hs]
    rfl
termination_by sizeOf ops

end Lowering
end NoCompiler.ISA.Armv7EM
