import NoCompiler.ISA.Armv7EM.Lowering.Base

namespace NoCompiler.ISA.Armv7EM

open Machine

namespace Lowering

def enterIT (firstCond : Cond) (mask : BitVec 4) : List Op :=
  [.opaque .itActive [none] [],
   .guard (.eq (.reg none) (.lit 0#32)),
   .guard (if firstCond = 0xF#4 ∨ mask = 0#4 then .not .tt else .tt),
   .setPc (.bin .add .pc (.lit 2#32)),
   .opaque (.setIT (firstCond ++ mask)) [] [],
   .setReg none (.lit 0#32)]

def branch (imm : Int) (width : Nat) : List Op :=
  let target := VExp.bin .add (.bin .add .pc (.lit 4#32)) (.lit (BitVec.ofInt 32 imm))
  withIT true width [.guard (.eq (.bin .and target (.lit 1#32)) (.lit 0#32)), .setPc target,
    .opaque .advanceIT [] []]

def thumbBit (target : VExp 32 Reg) : CExp 32 Reg :=
  .eq (.bin .and target (.lit 1#32)) (.lit 1#32)

def maskThumb (target : VExp 32 Reg) : VExp 32 Reg :=
  .bin .and target (.lit 0xfffffffe#32)

def branchLink (imm : Int) : List Op :=
  let target := VExp.bin .add (.bin .add .pc (.lit 4#32)) (.lit (BitVec.ofInt 32 imm))
  let link := VExp.bin .or (.bin .add .pc (.lit 4#32)) (.lit 1#32)
  withIT true 4
    [.guard (.not (thumbBit target)), .setReg (some NoCompiler.ISA.Armv7EM.Reg4.lr) link, .setPc target,
     .opaque .advanceIT [] []]

def branchExchange (rm : Reg4) : List Op :=
  let target := readReg rm
  withIT true 2
    [.guard (.and (.ult target (.lit 0xf0000000#32)) (thumbBit target)),
     .setPc (maskThumb target), .opaque .advanceIT [] []]

def branchLinkExchange (rm : Reg4) : List Op :=
  let target : VExp 32 Reg := .reg none
  let link := VExp.bin .or (.bin .add .pc (.lit 2#32)) (.lit 1#32)
  withIT true 2
    [.setReg none (readReg rm), .guard (thumbBit target),
     .setReg (some NoCompiler.ISA.Armv7EM.Reg4.lr) link, .setPc (maskThumb target), .opaque .advanceIT [] []]

def outsideIT : List Op :=
  [.opaque .itActive [none] [], .guard (.eq (.reg none) (.lit 0#32))]

def conditionalJump (cond : CExp 32 Reg) (offset : Word32) (width : Nat) : Op :=
  let target := VExp.bin .add (.bin .add .pc (.lit 4#32)) (.lit offset)
  .ite cond [.guard (.eq (.bin .and target (.lit 1#32)) (.lit 0#32)), .setPc target]
    [.setPc (.bin .add .pc (.lit (BitVec.ofNat 32 width)))]

def conditionalBranch (cond : Cond) (imm : Int) (width : Nat) : List Op :=
  outsideIT ++ [.opaque (.condValue cond) [none] [],
    conditionalJump (.eq (.reg none) (.lit 1#32)) (BitVec.ofInt 32 imm) width, .setReg none (.lit 0#32)]

def compareBranch (nz : Bool) (rn : Reg4) (imm : Nat) : List Op :=
  let zero := CExp.eq (readReg rn) (.lit 0#32)
  outsideIT ++ [conditionalJump (if nz then .not zero else zero) (BitVec.ofNat 32 imm) 2,
    .setReg none (.lit 0#32)]

def flagUpdates (flags : FlagExp 32 Reg) (update suppress : Bool) : List Op :=
  if !update then []
  else if !suppress then [.setFlags flags]
  else [.opaque .itActive [none] [],
    .ite (.eq (.reg none) (.lit 0#32)) [.setFlags flags] []]

def writeValueBody (rd : Reg4) (value : VExp 32 Reg) (setFlags suppress : Bool)
    (carry : Option Bool) (width : Nat) : List Op :=
  let cin := match carry with
    | none => CExp.flag .c
    | some b => if b then .tt else .not .tt
  let written := VExp.reg (some rd)
  [.guard (if rd = NoCompiler.ISA.Armv7EM.Reg4.pc then .not .tt else .tt), .setReg (some rd) value] ++
    flagUpdates (.nzc written cin) setFlags suppress ++ fallthrough width

def writeValue (rd : Reg4) (value : VExp 32 Reg) (setFlags suppress : Bool)
    (carry : Option Bool) (width : Nat) : List Op :=
  withIT false width (writeValueBody rd value setFlags suppress carry width)

abbrev moveImmediate (rd : Reg4) (value : Word32) (setFlags suppress : Bool)
    (carry : Option Bool) (width : Nat) : List Op :=
  writeValue rd (.lit value) setFlags suppress carry width

def arithmeticImmediate (rd : Reg4) (x y : VExp 32 Reg) (carry checkSp flags suppress : Bool)
    (width : Nat) : List Op :=
  let sum := VExp.bin .add (VExp.bin .add x y) (.lit (if carry then 1#32 else 0#32))
  let cin : CExp 32 Reg := if carry then .tt else .not .tt
  let guardSp : List Op :=
    if checkSp && rd == NoCompiler.ISA.Armv7EM.Reg4.sp then [.guard (.eq (.bin .and sum (.lit 3#32)) (.lit 0#32))] else []
  withIT false width
    (guardSp ++ [.guard (if rd = NoCompiler.ISA.Armv7EM.Reg4.pc then .not .tt else .tt)] ++
      flagUpdates (.awc x y cin) flags suppress ++
      [.setReg (some rd) sum] ++ fallthrough width)

def adr (rd : Reg4) (imm : Int) (width : Nat) : List Op :=
  let base := VExp.bin .and (readReg NoCompiler.ISA.Armv7EM.Reg4.pc) (.lit 0xfffffffc#32)
  let value := VExp.bin .add base (.lit (BitVec.ofInt 32 imm))
  withIT false width
    (.guard (if rd = NoCompiler.ISA.Armv7EM.Reg4.pc then .not .tt else .tt) ::
      .setReg (some rd) value :: fallthrough width)

theorem nop_run (width : Nat) (s : State) :
    MOp.run sem (fallthrough width) (view s) =
      (.ok (view ((s.setPc (s.pc + BitVec.ofNat 32 width)).advanceIT)), []) := by
  simp [fallthrough, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, BinOp.eval, seqR,
    MState.setRegs, sem, view, State.setPc, NoCompiler.ISA.Armv7EM.State.advanceIT, NoCompiler.ISA.Armv7EM.State.inITBlock]
  split <;> simp

theorem nop_exec (prof : Profile) (width : Nat) (s : State) :
    exec prof (.nop width) s = some ((s.setPc (s.pc + BitVec.ofNat 32 width)).advanceIT) := by
  simp [exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch,
    spWriteGuard, Instr.width]

theorem nop_ok (prof : Profile) (P : Perm32) (width : Nat) (s : State) :
    InstrOk prof P (.nop width) s := by
  simp [InstrOk, access, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, Instr.isBranch]

theorem barrier_exec (prof : Profile) (kind : Barrier) (s : State) :
    exec prof (.barrier kind) s = some ((s.setPc (s.pc + BitVec.ofNat 32 4)).advanceIT) := by
  simp [exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch,
    spWriteGuard, Instr.width]

theorem barrier_ok (prof : Profile) (P : Perm32) (kind : Barrier) (s : State) :
    InstrOk prof P (.barrier kind) s := by
  simp [InstrOk, access, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, Instr.isBranch]

theorem enterIT_run (prof : Profile) (firstCond : Cond) (mask : BitVec 4) (s : State) :
    MOp.run sem (enterIT firstCond mask) (view s) =
      ((exec prof (.it firstCond mask) s).elim .fault (fun s' => .ok (view s')), []) := by
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  by_cases hfc : firstCond = 0xF#4 <;>
  by_cases hmask : mask = 0#4 <;>
  simp [enterIT, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, CExp.eval, BinOp.eval,
    seqR, MState.setReg, MState.setRegs, sem, view, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature,
    itIllegal, NoCompiler.ISA.Armv7EM.State.inITBlock, spWriteGuard, Instr.width, hzero, hfc, hmask] <;>
  funext r <;> cases r <;> simp

theorem enterIT_ok (prof : Profile) (P : Perm32) (firstCond : Cond) (mask : BitVec 4)
    (s : State) (hex : exec prof (.it firstCond mask) s ≠ none) :
    InstrOk prof P (.it firstCond mask) s := by
  cases hi : s.inITBlock
  · simp [InstrOk, access, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, hi]
  · simp [exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, hi] at hex

private theorem lowBit_clear (a : Addr32) : ((a &&& 1#32) == 0#32) = !a.getLsbD 0 := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases a.getLsbD 0 <;> rfl

private theorem lowBit_set (a : Addr32) : ((a &&& 1#32) == 1#32) = a.getLsbD 0 := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases a.getLsbD 0 <;> rfl

theorem branch_run (prof : Profile) (imm : Int) (width : Nat) (s : State) :
    MOp.run sem (branch imm width) (view s) =
      ((exec prof (.b imm width) s).elim .fault (fun s' => .ok (view s')), []) := by
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  by_cases hlast : s.itState.toNat &&& 15 = 8 <;>
  by_cases hcond : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
    s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hodd : ((s.pc + 4#32) + BitVec.ofInt 32 imm)[0] = true <;>
  simp [branch, withIT, fallthrough, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, CExp.eval,
    BinOp.eval, seqR, MState.setReg, MState.setRegs, sem, view, lowBit_clear,
    exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch, NoCompiler.ISA.Armv7EM.State.currentCond,
    NoCompiler.ISA.Armv7EM.State.inITBlock, NoCompiler.ISA.Armv7EM.State.lastInITBlock, State.setPc, NoCompiler.ISA.Armv7EM.State.advanceIT, spWriteGuard, Instr.width,
    hzero, hlast, hcond, hodd] <;>
  funext r <;> cases r <;> simp

theorem branch_ok (prof : Profile) (P : Perm32) (imm : Int) (width : Nat) (s : State)
    (hex : exec prof (.b imm width) s ≠ none) : InstrOk prof P (.b imm width) s := by
  by_cases hi : s.inITBlock = true <;>
  by_cases hl : s.lastInITBlock = true <;>
  by_cases hc : condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = true <;>
  simp [InstrOk, access, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, Instr.isBranch, hi, hl, hc] <;>
  simp [exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch, hi, hl] at hex

theorem conditionalBranch_run (prof : Profile) (cond : Cond) (imm : Int)
    (width : Nat) (s : State) :
    MOp.run sem (conditionalBranch cond imm width) (view s) =
      ((exec prof (.bCond cond imm width) s).elim .fault (fun s' => .ok (view s')), []) := by
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  by_cases hcond : condHolds cond s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hodd : ((s.pc + 4#32) + BitVec.ofInt 32 imm)[0] = true <;>
  simp [conditionalBranch, conditionalJump, outsideIT, MOp.run_cons, MOp.exec1, MOp.step,
    VExp.eval, CExp.eval, BinOp.eval, seqR, MState.setReg, MState.setRegs, sem, view, lowBit_clear,
    exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, NoCompiler.ISA.Armv7EM.State.inITBlock, State.setPc,
    spWriteGuard, Instr.width, hzero, hcond, hodd] <;>
  funext r <;> cases r <;> simp

theorem compareBranch_run (prof : Profile) (nz : Bool) (rn : Reg4)
    (imm : Nat) (s : State) :
    MOp.run sem (compareBranch nz rn imm) (view s) =
      ((exec prof (.cbz nz rn imm) s).elim .fault (fun s' => .ok (view s')), []) := by
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  by_cases hpc : rn = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases hreg : s.reg rn = 0#32 <;>
  cases nz <;>
  by_cases hodd : ((s.pc + 4#32) + BitVec.ofNat 32 imm)[0] = true <;>
  simp [State.reg, hpc] at hreg <;>
  (try simp [hreg] at hodd) <;>
  simp [compareBranch, conditionalJump, outsideIT, MOp.run_cons, MOp.exec1, MOp.step,
    VExp.eval, CExp.eval, BinOp.eval, seqR, MState.setReg, MState.setRegs, sem, view, readReg,
    lowBit_clear, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, NoCompiler.ISA.Armv7EM.State.inITBlock, State.reg,
    State.setPc, spWriteGuard, Instr.width, hzero, hpc, hreg, hodd] <;>
  funext r <;> cases r <;> simp [Option.elim]

theorem conditionalBranch_ok (prof : Profile) (P : Perm32) (cond : Cond) (imm : Int)
    (width : Nat) (s : State) (hex : exec prof (.bCond cond imm width) s ≠ none) :
    InstrOk prof P (.bCond cond imm width) s := by
  cases hi : s.inITBlock
  · simp [InstrOk, access, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, hi]
  · simp [exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, hi] at hex

theorem compareBranch_ok (prof : Profile) (P : Perm32) (nz : Bool) (rn : Reg4)
    (imm : Nat) (s : State) (hex : exec prof (.cbz nz rn imm) s ≠ none) :
    InstrOk prof P (.cbz nz rn imm) s := by
  cases hi : s.inITBlock
  · simp [InstrOk, access, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, hi]
  · simp [exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, hi] at hex

theorem branchLink_run (prof : Profile) (imm : Int) (s : State) :
    MOp.run sem (branchLink imm) (view s) =
      ((exec prof (.bl imm) s).elim .fault (fun s' => .ok (view s')), []) := by
  by_cases hz : s.itState.toNat &&& 15 = 0 <;>
  by_cases hlast : s.itState.toNat &&& 15 = 8 <;>
  by_cases hc : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
    s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hodd : ((s.pc + 4#32) + BitVec.ofInt 32 imm)[0] = true <;>
  simp [branchLink, thumbBit, withIT, fallthrough, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval,
    CExp.eval, BinOp.eval, seqR, MState.setReg, MState.setRegs, sem, view, lowBit_set, exec,
    Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch, NoCompiler.ISA.Armv7EM.State.currentCond, NoCompiler.ISA.Armv7EM.State.inITBlock,
    NoCompiler.ISA.Armv7EM.State.lastInITBlock, State.setPc, State.setReg, NoCompiler.ISA.Armv7EM.State.advanceIT, spWriteGuard, Instr.width,
    hz, hlast, hc, hodd] <;>
  funext r <;> cases r <;> simp [Option.elim]

theorem branchExchange_run (prof : Profile) (rm : Reg4) (s : State) :
    MOp.run sem (branchExchange rm) (view s) =
      ((exec prof (.bx rm) s).elim .fault (fun s' => .ok (view s')), []) := by
  by_cases hz : s.itState.toNat &&& 15 = 0 <;>
  by_cases hlast : s.itState.toNat &&& 15 = 8 <;>
  by_cases hc : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
    s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hpc : rm = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases hodd : (s.reg rm)[0] = true <;>
  by_cases hhigh : (s.reg rm).toNat ≥ 0xf0000000 <;>
  simp [State.reg, hpc] at hodd hhigh <;>
  (first | have hother := Nat.not_lt.mpr hhigh | have hother := Nat.not_le.mpr hhigh) <;>
  simp [branchExchange, thumbBit, maskThumb, readReg, withIT, fallthrough, MOp.run_cons,
    MOp.exec1, MOp.step, VExp.eval, CExp.eval, BinOp.eval, BitVec.ult, seqR, MState.setReg,
    MState.setRegs, sem, view, lowBit_set, exec, bxWritePC, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature,
    itIllegal, Instr.isBranch, NoCompiler.ISA.Armv7EM.State.currentCond, NoCompiler.ISA.Armv7EM.State.inITBlock, NoCompiler.ISA.Armv7EM.State.lastInITBlock, State.reg,
    State.setPc, NoCompiler.ISA.Armv7EM.State.advanceIT, spWriteGuard, Instr.width, hz, hlast, hc, hpc, hodd, hhigh,
    hother, Function.comp_def] <;>
  have hnotHigh := Nat.not_le.mpr hhigh <;>
  simp [hnotHigh, Option.elim] <;>
  funext r <;> cases r <;> simp

theorem branchLinkExchange_run (prof : Profile) (rm : Reg4) (s : State) :
    MOp.run sem (branchLinkExchange rm) (view s) =
      ((exec prof (.blx rm) s).elim .fault (fun s' => .ok (view s')), []) := by
  by_cases hz : s.itState.toNat &&& 15 = 0 <;>
  by_cases hlast : s.itState.toNat &&& 15 = 8 <;>
  by_cases hc : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
    s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hpc : rm = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases hodd : (s.reg rm)[0] = true <;>
  simp [State.reg, hpc] at hodd <;>
  simp [branchLinkExchange, thumbBit, maskThumb, readReg, withIT, fallthrough, MOp.run_cons,
    MOp.exec1, MOp.step, VExp.eval, CExp.eval, BinOp.eval, seqR, MState.setReg, MState.setRegs,
    sem, view, lowBit_set, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch,
    NoCompiler.ISA.Armv7EM.State.currentCond, NoCompiler.ISA.Armv7EM.State.inITBlock, NoCompiler.ISA.Armv7EM.State.lastInITBlock, State.reg, State.setPc,
    State.setReg, NoCompiler.ISA.Armv7EM.State.advanceIT, spWriteGuard, Instr.width, hz, hlast, hc, hpc, hodd] <;>
  funext r <;> cases r <;> simp [Option.elim]

theorem linkBranches_ok (prof : Profile) (P : Perm32) (i : Instr) (s : State)
    (hi : (match i with | .bl _ | .bx _ | .blx _ => true | _ => false) = true)
    (hex : exec prof i s ≠ none) : InstrOk prof P i s := by
  cases i <;> simp at hi
  all_goals
    by_cases hactive : s.inITBlock = true <;>
    by_cases hlast : s.lastInITBlock = true <;>
    by_cases hcond : condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = true <;>
    simp [InstrOk, access, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, Instr.isBranch, hactive, hlast, hcond] <;>
    simp [exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch, hactive, hlast] at hex

def moveResult (rd : Reg4) (value : Word32) (setFlags suppress : Bool)
    (carry : Option Bool) (width : Nat) (s : State) : Option State :=
  let next := s.pc + BitVec.ofNat 32 width
  if s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV then
    some ((s.setPc next).advanceIT)
  else if rd = NoCompiler.ISA.Armv7EM.Reg4.pc then none
  else
    let moved := s.setReg rd value
    let flagged := if setFlags && !(suppress && s.inITBlock) then
      moved.setNZC value.msb (value == 0#32) (carry.getD s.flagC)
      else moved
    some ((flagged.setPc next).advanceIT)

theorem movImm_exec (prof : Profile) (rd : Reg4) (value : Word32) (sf sup : Bool)
    (carry : Option Bool) (width : Nat) (s : State) :
    exec prof (.movImm rd value sf sup carry width) s = moveResult rd value sf sup carry width s := by
  simp [exec, moveResult, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch,
    spWriteGuard, Instr.width]

theorem mvnImm_exec (prof : Profile) (rd : Reg4) (value : Word32) (sf : Bool)
    (carry : Option Bool) (s : State) :
    exec prof (.mvnImm rd value sf carry) s = moveResult rd (~~~value) sf false carry 4 s := by
  simp [exec, moveResult, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch,
    spWriteGuard, Instr.width]

private theorem addWithCarry_bits (x y : Word32) (cin : Bool) :
    x + y + (if cin then 1#32 else 0#32) = (addWithCarry x y cin).1 := by
  cases cin <;> apply BitVec.eq_of_toNat_eq <;> simp [addWithCarry, Nat.mod_add_mod]

theorem addWithCarry_flags (x y : Word32) (cin : Bool) (f : Flags) :
    Machine.awcFlags x y cin f =
      let (v, c, o) := addWithCarry x y cin
      { f with n := v.msb, z := v == 0#32, c := c, v := o } := rfl

private theorem seqR_ok_nil (s : MState 32 Reg Aux)
    (k : MState 32 Reg Aux → Out 32 Reg Aux × List (Ev 32)) :
    seqR (.ok s, []) k = k s := by simp [seqR]

theorem withIT_branch_run (branch : Bool) (width : Nat) (body : List Op) (s : State) :
    MOp.run sem (withIT branch width body) (view s) =
      if s.inITBlock && branch && !s.lastInITBlock then (.fault, [])
      else if s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV then
        (.ok (view ((s.setPc (s.pc + BitVec.ofNat 32 width)).advanceIT)), [])
      else seqR (MOp.run sem body (view s)) (fun m => (.ok (m.setReg none 0), [])) := by
  have hreg : (fun r : Reg => if r = none then 0#32 else r.elim 0 s.regs) =
      fun r => r.elim 0 s.regs := by
    funext r
    cases r <;> simp
  have hrestored (v : Word32) :
      (fun r : Reg => if r = none then 0#32 else if r = none then v else r.elim 0 s.regs) =
        fun r => r.elim 0 s.regs := by
    funext r
    cases r <;> simp
  by_cases hz : s.itState.toNat &&& 15 = 0 <;>
  by_cases hlast : s.itState.toNat &&& 15 = 8 <;>
  cases branch <;>
  by_cases hc : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
    s.flagN s.flagZ s.flagC s.flagV = true <;>
  simp [withIT, fallthrough, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, CExp.eval,
    BinOp.eval, seqR_ok_nil, MState.setRegs, MState.setReg, sem, view,
    NoCompiler.ISA.Armv7EM.State.currentCond, NoCompiler.ISA.Armv7EM.State.inITBlock, NoCompiler.ISA.Armv7EM.State.lastInITBlock,
    State.setPc, NoCompiler.ISA.Armv7EM.State.advanceIT, hz, hc, hlast, hreg, hrestored] <;>
  all_goals try (funext r; cases r <;> simp)
  all_goals congr 3 <;> try (funext r; cases r <;> simp)

theorem withIT_linear_run (width : Nat) (body : List Op) (s : State) :
    MOp.run sem (withIT false width body) (view s) =
      if s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV then
        (.ok (view ((s.setPc (s.pc + BitVec.ofNat 32 width)).advanceIT)), [])
      else seqR (MOp.run sem body (view s)) (fun m => (.ok (m.setReg none 0), [])) := by
  simpa using withIT_branch_run false width body s

def writeWithCarry (rd : Reg4) (value : VExp 32 Reg) (carry : CExp 32 Reg)
    (sf sup : Bool) (width : Nat) : List Op :=
  withIT false width
    ([.guard (if rd = NoCompiler.ISA.Armv7EM.Reg4.pc then .not .tt else .tt)] ++
      flagUpdates (.nzc value carry) sf sup ++ [.setReg (some rd) value] ++ fallthrough width)

theorem writeWithCarry_run (rd : Reg4) (value : VExp 32 Reg) (carry : CExp 32 Reg)
    (sf sup : Bool) (width : Nat) (s : State)
    (hv : ∀ word flags, value.eval { (view s).setReg none word with flags } = value.eval (view s))
    (hc : ∀ word, carry.eval ((view s).setReg none word) = carry.eval (view s)) :
    MOp.run sem (writeWithCarry rd value carry sf sup width) (view s) =
      ((moveResult rd (value.eval (view s)) sf sup (some (carry.eval (view s))) width s).elim
        .fault (fun s' => .ok (view s')), []) := by
  unfold writeWithCarry
  rw [withIT_linear_run]
  have hv' (flags : Flags) : value.eval {view s with flags} = value.eval (view s) := by
    have hs : (view s).setReg none 0 = view s := by
      simp [view, MState.setReg]
      funext r
      cases r <;> simp
    simpa only [hs] using hv 0 flags
  by_cases hin : s.itState.toNat &&& 15 = 0 <;>
  by_cases hcond : condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hrd : rd = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  cases sf <;> cases sup <;>
  simp [hcond, hrd, moveResult, flagUpdates, fallthrough, MOp.run_cons, MOp.exec1, MOp.step,
    VExp.eval, CExp.eval, FlagExp.eval, Flags.get, BinOp.eval, seqR, MState.setReg, MState.setRegs,
    sem, view, NoCompiler.ISA.Armv7EM.State.inITBlock, NoCompiler.ISA.Armv7EM.State.setNZC, State.setReg, State.setPc, NoCompiler.ISA.Armv7EM.State.advanceIT, hin] at hv hv' hc ⊢ <;>
  (try simp [hv, hv', hc]) <;> funext r <;> cases r <;> simp

theorem writeValue_run (rd : Reg4) (value : VExp 32 Reg) (sf sup : Bool)
    (carry : Option Bool) (width : Nat) (s : State) :
    MOp.run sem (writeValue rd value sf sup carry width) (view s) =
      ((moveResult rd (value.eval (view s)) sf sup carry width s).elim .fault
        (fun s' => .ok (view s')), []) := by
  unfold writeValue writeValueBody
  rw [withIT_linear_run]
  by_cases hin : s.itState.toNat &&& 15 = 0 <;>
  by_cases hcond : condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hrd : rd = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  cases sf <;> cases sup <;> cases carry <;> (try cases ‹Bool›) <;>
  simp [hcond, hrd, moveResult, flagUpdates, fallthrough, MOp.run_cons, MOp.exec1, MOp.step,
    VExp.eval, CExp.eval, FlagExp.eval, Flags.get, BinOp.eval, seqR, MState.setReg, MState.setRegs,
    sem, view, NoCompiler.ISA.Armv7EM.State.inITBlock, NoCompiler.ISA.Armv7EM.State.setNZC, State.setReg, State.setPc, NoCompiler.ISA.Armv7EM.State.advanceIT, hin] <;>
  funext r <;> cases r <;> simp

theorem moveImmediate_run (rd : Reg4) (value : Word32) (sf sup : Bool)
    (carry : Option Bool) (width : Nat) (s : State) :
    MOp.run sem (moveImmediate rd value sf sup carry width) (view s) =
      ((moveResult rd value sf sup carry width s).elim .fault (fun s' => .ok (view s')), []) :=
  writeValue_run rd (.lit value) sf sup carry width s

theorem evalReadReg (s : State) (r : Reg4) : (readReg r).eval (view s) = s.reg r := by
  by_cases h : r = NoCompiler.ISA.Armv7EM.Reg4.pc <;> simp [readReg, VExp.eval, BinOp.eval, view, State.reg, h]

def arithmeticValuesResult (rd : Reg4) (x y : Word32)
    (carry checkSp flags suppress : Bool) (width : Nat) (s : State) : Option State :=
  let next := s.pc + BitVec.ofNat 32 width
  let (res, cout, ovf) := addWithCarry x y carry
  if s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV then
    some ((s.setPc next).advanceIT)
  else if rd = NoCompiler.ISA.Armv7EM.Reg4.pc ∨ (checkSp = true ∧ rd = NoCompiler.ISA.Armv7EM.Reg4.sp ∧ res &&& 3#32 ≠ 0#32) then none
  else
    let moved := s.setReg rd res
    let flagged := if flags && !(suppress && s.inITBlock) then
      moved.setNZCV res.msb (res == 0#32) cout ovf else moved
    some ((flagged.setPc next).advanceIT)

def StableOperand (s : State) (op : VExp 32 Reg) : Prop :=
  ∀ scratch flags, op.eval { (view s).setReg none scratch with flags } = op.eval (view s)

private theorem StableOperand.flags {s : State} {op : VExp 32 Reg} (h : StableOperand s op) (flags : Flags) :
    op.eval { view s with flags } = op.eval (view s) := by
  have hz : (view s).setReg none 0 = view s := by
    simp [MState.setReg, view]
    funext r
    cases r <;> simp
  simpa only [hz] using h 0 flags

set_option maxHeartbeats 900000 in
theorem arithmeticValues_run (rd : Reg4) (x y : VExp 32 Reg)
    (carry checkSp flags suppress : Bool) (width : Nat) (s : State)
    (hx : StableOperand s x) (hy : StableOperand s y) :
    MOp.run sem (arithmeticImmediate rd x y carry checkSp flags suppress width) (view s) =
      ((arithmeticValuesResult rd (x.eval (view s)) (y.eval (view s)) carry checkSp flags suppress width s).elim
        .fault (fun t => .ok (view t)), []) := by
  unfold arithmeticImmediate
  rw [withIT_linear_run]
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true
  · simp [arithmeticValuesResult, hs]
  unfold arithmeticValuesResult
  simp only [hs, ↓reduceIte]
  by_cases hr : rd = NoCompiler.ISA.Armv7EM.Reg4.pc
  · subst rd
    have hd : (NoCompiler.ISA.Armv7EM.Reg4.pc == NoCompiler.ISA.Armv7EM.Reg4.sp) = false := by decide
    simp [hd, MOp.run_cons, MOp.exec1, MOp.step, CExp.eval, seqR]
  have hxf := hx.flags
  have hyf := hy.flags
  unfold StableOperand at hx hy
  by_cases hp : rd = NoCompiler.ISA.Armv7EM.Reg4.sp <;>
  by_cases hz : s.itState.toNat &&& 15 = 0 <;>
  by_cases hn : (addWithCarry (x.eval (view s)) (y.eval (view s)) carry).1 &&& 3#32 = 0#32 <;>
  cases flags <;> cases suppress <;> cases carry <;> cases checkSp <;>
  simp [view, MState.setReg, ← addWithCarry_bits] at hx hy hxf hyf hn <;>
  simp [flagUpdates, fallthrough, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, CExp.eval,
    BinOp.eval, seqR, MState.setReg, MState.setRegs, sem, view, NoCompiler.ISA.Armv7EM.State.inITBlock, State.setReg,
    NoCompiler.ISA.Armv7EM.State.setNZCV, State.setPc, NoCompiler.ISA.Armv7EM.State.advanceIT, FlagExp.eval, ← addWithCarry_bits, addWithCarry_flags,
    hz, hr, hp, hn] <;>
  (try simp [hx, hy, hxf, hyf]) <;> funext r <;> cases r <;> simp

theorem stableReadReg (s : State) (r : Reg4) : StableOperand s (readReg r) := by
  intro scratch flags
  by_cases h : r = NoCompiler.ISA.Armv7EM.Reg4.pc <;> simp [readReg, VExp.eval, BinOp.eval, view, MState.setReg, h]

theorem StableOperand.not {s : State} {op : VExp 32 Reg} (h : StableOperand s op) :
    StableOperand s (.not op) := by
  intro scratch flags
  exact congrArg (fun v : Word32 => ~~~v) (h scratch flags)

abbrev arithmeticResult (rd rn : Reg4) (invert : Bool) (y : Word32)
    (carry checkSp flags suppress : Bool) (width : Nat) (s : State) : Option State :=
  arithmeticValuesResult rd (if invert then ~~~(s.reg rn) else s.reg rn) y carry checkSp flags suppress width s

theorem arithmetic_run (rd rn : Reg4) (invert : Bool) (y : Word32)
    (carry checkSp flags suppress : Bool) (width : Nat) (s : State) :
    MOp.run sem (arithmeticImmediate rd
      (if invert then .not (readReg rn) else readReg rn) (.lit y) carry checkSp flags suppress width)
      (view s) =
      ((arithmeticResult rd rn invert y carry checkSp flags suppress width s).elim
        .fault (fun s' => .ok (view s')), []) := by
  have hx : StableOperand s (if invert then .not (readReg rn) else readReg rn) := by
    cases invert
    · exact stableReadReg s rn
    · exact (stableReadReg s rn).not
  have hy : StableOperand s (.lit y) := fun _ _ => rfl
  rw [arithmeticValues_run _ _ _ _ _ _ _ _ _ hx hy]
  have hv : (if invert then VExp.not (readReg rn) else readReg rn).eval (view s) =
      if invert then ~~~(s.reg rn) else s.reg rn := by
    cases invert <;> simp [VExp.eval, evalReadReg]
  rw [hv]
  rfl

theorem addImm_exec (prof : Profile) (rd rn : Reg4) (imm : Word32) (sf sup : Bool)
    (width : Nat) (s : State) :
    exec prof (.addImm rd rn imm sf sup width) s =
      arithmeticResult rd rn false imm false true sf sup width s := by
  by_cases hrd : rd = NoCompiler.ISA.Armv7EM.Reg4.pc <;> by_cases hsp : rd = NoCompiler.ISA.Armv7EM.Reg4.sp <;>
  simp [exec, arithmeticResult, arithmeticValuesResult, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch,
    spWriteGuard, spWriteOk, Instr.width, hrd, hsp]

theorem subImm_exec (prof : Profile) (rd rn : Reg4) (imm : Word32) (sf sup : Bool)
    (width : Nat) (s : State) :
    exec prof (.subImm rd rn imm sf sup width) s =
      arithmeticResult rd rn false (~~~imm) true true sf sup width s := by
  by_cases hrd : rd = NoCompiler.ISA.Armv7EM.Reg4.pc <;> by_cases hsp : rd = NoCompiler.ISA.Armv7EM.Reg4.sp <;>
  simp [exec, arithmeticResult, arithmeticValuesResult, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch,
    spWriteGuard, spWriteOk, Instr.width, hrd, hsp]

theorem rsbImm_exec (prof : Profile) (rd rn : Reg4) (imm : Word32) (sf sup : Bool)
    (width : Nat) (s : State) :
    exec prof (.rsbImm rd rn imm sf sup width) s =
      arithmeticResult rd rn true imm true false sf sup width s := by
  simp [exec, arithmeticResult, arithmeticValuesResult, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch,
    spWriteGuard, Instr.width]

theorem adr_run (prof : Profile) (rd : Reg4) (imm : Int) (width : Nat) (s : State) :
    MOp.run sem (adr rd imm width) (view s) =
      ((exec prof (.adr rd imm width) s).elim .fault (fun s' => .ok (view s')), []) := by
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  by_cases hcond : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
    s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hrd : rd = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  simp [adr, withIT, fallthrough, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, CExp.eval,
    BinOp.eval, seqR, MState.setReg, MState.setRegs, sem, view, readReg, alignDown4,
    exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch, NoCompiler.ISA.Armv7EM.State.currentCond,
    NoCompiler.ISA.Armv7EM.State.inITBlock, State.setReg, State.setPc, NoCompiler.ISA.Armv7EM.State.advanceIT, spWriteGuard, Instr.width,
    hzero, hcond, hrd] <;>
  funext r <;> cases r <;> simp

theorem adr_ok (prof : Profile) (P : Perm32) (rd : Reg4) (imm : Int)
    (width : Nat) (s : State) : InstrOk prof P (.adr rd imm width) s := by
  simp [InstrOk, access, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, Instr.isBranch]

def moveTop (rd : Reg4) (imm : BitVec 16) : List Op :=
  let lo := VExp.bin .and (readReg rd) (.lit 0xffff#32)
  withIT false 4
    ([.guard (if rd = NoCompiler.ISA.Armv7EM.Reg4.pc ∨ rd = NoCompiler.ISA.Armv7EM.Reg4.sp then .not .tt else .tt),
      .setReg (some rd) (.bin .or (.lit (imm ++ 0#16)) lo)] ++ fallthrough 4)

private theorem topMask (imm : BitVec 16) (v : Word32) :
    (imm ++ 0#16) ||| (v &&& 0xffff#32) = (imm ++ v.extractLsb' 0 16) := by
  have hv := BitVec.extractLsb'_append_extractLsb' (w := 16) (len := 16) (x := v)
  calc
    ((imm ++ 0#16) ||| (v &&& 0xffff#32)) =
      ((imm ++ 0#16) ||| ((v.extractLsb' 16 16 ++ v.extractLsb' 0 16) &&&
        (0#16 ++ BitVec.allOnes 16))) := by rw [hv]; rfl
    _ = (imm ++ v.extractLsb' 0 16) := by
      simp only [BitVec.and_append, BitVec.or_append, BitVec.and_zero, BitVec.and_allOnes,
        BitVec.or_zero, BitVec.zero_or]

theorem moveTop_run (prof : Profile) (rd : Reg4) (imm : BitVec 16) (s : State) :
    MOp.run sem (moveTop rd imm) (view s) =
      ((exec prof (.movt rd imm) s).elim .fault (fun s' => .ok (view s')), []) := by
  by_cases hz : s.itState.toNat &&& 15 = 0 <;>
  by_cases hc : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
    s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hpc : rd = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases hsp : rd = NoCompiler.ISA.Armv7EM.Reg4.sp <;>
  simp [moveTop, readReg, withIT, fallthrough, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval,
    CExp.eval, BinOp.eval, seqR, MState.setReg, MState.setRegs, sem, view, topMask, exec,
    Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch, NoCompiler.ISA.Armv7EM.State.currentCond, NoCompiler.ISA.Armv7EM.State.inITBlock,
    State.reg, State.setPc, State.setReg, NoCompiler.ISA.Armv7EM.State.advanceIT, spWriteGuard, Instr.width, hz, hc, hpc, hsp] <;>
  funext r <;> cases r <;> simp [Option.elim]

def compareImmediate (rn : Reg4) (rhs : Word32) (carry : Bool) (width : Nat) : List Op :=
  withIT false width
    ([.setFlags (.awc (readReg rn) (.lit rhs) (if carry then .tt else .not .tt))] ++ fallthrough width)

def testImmediate (rn : Reg4) (rhs : Word32) (carry : Option Bool) : List Op :=
  let cin := match carry with
    | none => CExp.flag .c
    | some b => if b then .tt else .not .tt
  let value := VExp.bin .and (readReg rn) (.lit rhs)
  withIT false 4 ([.setFlags (.nzc value cin)] ++ fallthrough 4)

private def compareResult (rn : Reg4) (rhs : Word32) (carry : Bool) (width : Nat)
    (s : State) : State :=
  let next := s.pc + BitVec.ofNat 32 width
  let (res, cout, ovf) := addWithCarry (s.reg rn) rhs carry
  let flagged := if s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV then s
    else s.setNZCV res.msb (res == 0#32) cout ovf
  (flagged.setPc next).advanceIT

theorem compareImmediate_run (rn : Reg4) (rhs : Word32) (carry : Bool) (width : Nat) (s : State) :
    MOp.run sem (compareImmediate rn rhs carry width) (view s) =
      (.ok (view (compareResult rn rhs carry width s)), []) := by
  by_cases hz : s.itState.toNat &&& 15 = 0 <;>
  by_cases hc : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
    s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hpc : rn = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  cases carry <;>
  simp [compareImmediate, compareResult, readReg, withIT, fallthrough, MOp.run_cons, MOp.exec1,
    MOp.step, VExp.eval, CExp.eval, FlagExp.eval, BinOp.eval, seqR, MState.setReg, MState.setRegs,
    sem, view, addWithCarry_flags, NoCompiler.ISA.Armv7EM.State.currentCond, NoCompiler.ISA.Armv7EM.State.inITBlock, State.reg, State.setPc,
    NoCompiler.ISA.Armv7EM.State.setNZCV, NoCompiler.ISA.Armv7EM.State.advanceIT, hz, hc, hpc] <;>
  funext r <;> cases r <;> simp

theorem cmpImmediate_run (prof : Profile) (rn : Reg4) (imm : Word32) (width : Nat) (s : State) :
    MOp.run sem (compareImmediate rn (~~~imm) true width) (view s) =
      ((exec prof (.cmpImm rn imm width) s).elim .fault (fun s' => .ok (view s')), []) := by
  rw [compareImmediate_run]
  by_cases h : s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV <;>
    simp [compareResult, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch,
      spWriteGuard, Instr.width, h]

theorem cmnImmediate_run (prof : Profile) (rn : Reg4) (imm : Word32) (s : State) :
    MOp.run sem (compareImmediate rn imm false 4) (view s) =
      ((exec prof (.cmnImm rn imm) s).elim .fault (fun s' => .ok (view s')), []) := by
  rw [compareImmediate_run]
  by_cases h : s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV <;>
    simp [compareResult, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch,
      spWriteGuard, Instr.width, h]

theorem tstImmediate_run (prof : Profile) (rn : Reg4) (imm : Word32) (carry : Option Bool) (s : State) :
    MOp.run sem (testImmediate rn imm carry) (view s) =
      ((exec prof (.tstImm rn imm carry) s).elim .fault (fun s' => .ok (view s')), []) := by
  by_cases hz : s.itState.toNat &&& 15 = 0 <;>
  by_cases hc : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
    s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hpc : rn = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  cases carry <;> (try cases ‹Bool›) <;>
      simp [testImmediate, readReg, withIT, fallthrough, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval,
        CExp.eval, Flags.get, FlagExp.eval, BinOp.eval, seqR, MState.setReg, MState.setRegs, sem, view, exec,
        Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch, NoCompiler.ISA.Armv7EM.State.currentCond, NoCompiler.ISA.Armv7EM.State.inITBlock,
        State.reg, State.setPc, NoCompiler.ISA.Armv7EM.State.setNZC, NoCompiler.ISA.Armv7EM.State.advanceIT, spWriteGuard, Instr.width, hz, hc, hpc] <;>
      funext r <;> cases r <;> simp

def logExpression (op : LogOp) (a b : VExp 32 Reg) : VExp 32 Reg :=
  match op with
  | .and_ => .bin .and a b
  | .bic => .bin .and a (.not b)
  | .orr => .bin .or a b
  | .orn => .bin .or a (.not b)
  | .eor => .bin .xor a b

theorem logImmediate_run (prof : Profile) (op : LogOp) (rd rn : Reg4) (imm : Word32)
    (sf : Bool) (carry : Option Bool) (s : State) :
    MOp.run sem (writeValue rd (logExpression op (readReg rn) (.lit imm)) sf false carry 4) (view s) =
      ((exec prof (.logImm op rd rn imm sf carry) s).elim .fault (fun s' => .ok (view s')), []) := by
  rw [writeValue_run]
  have hv : (logExpression op (readReg rn) (.lit imm)).eval (view s) = evalLog op (s.reg rn) imm := by
    cases op <;> simp [logExpression, VExp.eval, BinOp.eval, evalReadReg, evalLog]
  rw [hv]
  simp [exec, moveResult, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch,
    spWriteGuard, Instr.width]

theorem multiply_run (prof : Profile) (rd rn rm : Reg4) (sf sup : Bool) (width : Nat) (s : State) :
    MOp.run sem (writeValue rd (.bin .mul (readReg rn) (readReg rm)) sf sup none width) (view s) =
      ((exec prof (.mul rd rn rm sf sup width) s).elim .fault (fun s' => .ok (view s')), []) := by
  rw [writeValue_run]
  simp [VExp.eval, BinOp.eval, evalReadReg, exec, moveResult, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width]

theorem multiplyAdd_run (prof : Profile) (rd rn rm ra : Reg4) (s : State) :
    MOp.run sem (writeValue rd (.bin .add (.bin .mul (readReg rn) (readReg rm)) (readReg ra))
      false false none 4) (view s) =
      ((exec prof (.mla rd rn rm ra) s).elim .fault (fun s' => .ok (view s')), []) := by
  rw [writeValue_run]
  simp [VExp.eval, BinOp.eval, evalReadReg, exec, moveResult, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width]

theorem multiplySub_run (prof : Profile) (rd rn rm ra : Reg4) (s : State) :
    MOp.run sem (writeValue rd (.bin .sub (readReg ra) (.bin .mul (readReg rn) (readReg rm)))
      false false none 4) (view s) =
      ((exec prof (.mls rd rn rm ra) s).elim .fault (fun s' => .ok (view s')), []) := by
  rw [writeValue_run]
  simp [VExp.eval, BinOp.eval, evalReadReg, exec, moveResult, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width]

/-- Recognize the unchecked body of the policy's nonbranching IT wrapper. -/
def linearBody (width : Nat) (allowBranch : Bool) : List Op → Option (List Op)
  | [.opaque (.itDecision branch) [none] [],
     .guard (.not (.eq (.reg none) (.lit fault))),
     .ite (.eq (.reg none) (.lit skip))
       [.setPc (.bin .add .pc (.lit step)), .opaque .advanceIT [] []] body,
     .setReg none (.lit reset)] =>
    if (!branch || allowBranch) && fault == 2#32 && skip == 1#32 && step == BitVec.ofNat 32 width && reset == 0#32 then
      some body else none
  | _ => none

theorem linearBody_sound {width : Nat} {allowBranch : Bool} {ops body : List Op}
    (h : linearBody width allowBranch ops = some body) :
    ∃ branch, ops = withIT branch width body ∧ (branch = true → allowBranch = true) := by
  unfold linearBody at h
  split at h
  next branch fault skip step body' reset =>
    split at h
    · rename_i ok
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨⟨⟨⟨hl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := ok
      cases h
      exact ⟨branch, rfl, fun hb => by simpa [hb] using hl⟩
    · cases h
  next => cases h

end Lowering
end NoCompiler.ISA.Armv7EM
