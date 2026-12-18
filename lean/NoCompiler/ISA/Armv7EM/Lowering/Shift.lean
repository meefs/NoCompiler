import NoCompiler.ISA.Armv7EM.Lowering.Control

namespace NoCompiler.ISA.Armv7EM.Lowering

open NoCompiler.Machine

def bitSet (x : VExp 32 Reg) (i : Nat) : CExp 32 Reg :=
  .eq (.bin .and (.bin .lshr x (.lit (BitVec.ofNat 32 i))) (.lit 1#32)) (.lit 1#32)

def shiftImmediate (x : VExp 32 Reg) (st : ShiftType) (amt : Nat) :
    VExp 32 Reg × CExp 32 Reg :=
  if amt = 0 then (x, .flag .c)
  else match st with
  | .lsl =>
    if amt < 32 then (.bin .shl x (.lit (BitVec.ofNat 32 amt)), bitSet x (32 - amt))
    else if amt = 32 then (.lit 0, bitSet x 0) else (.lit 0, .not .tt)
  | .lsr =>
    if amt < 32 then (.bin .lshr x (.lit (BitVec.ofNat 32 amt)), bitSet x (amt - 1))
    else if amt = 32 then (.lit 0, bitSet x 31) else (.lit 0, .not .tt)
  | .asr =>
    if amt < 32 then (.bin .ashr x (.lit (BitVec.ofNat 32 amt)), bitSet x (amt - 1))
    else (.bin .ashr x (.lit 31), bitSet x 31)
  | .ror =>
    let m := amt % 32
    let r := if m = 0 then x else
      .bin .or (.bin .lshr x (.lit (BitVec.ofNat 32 m))) (.bin .shl x (.lit (BitVec.ofNat 32 (32 - m))))
    (r, bitSet r 31)

theorem bitSet_sound (s : MState 32 Reg Aux) (x : VExp 32 Reg) (i : Nat)
    (hi : i < 2 ^ 32) : (bitSet x i).eval s = (x.eval s).getLsbD i := by
  simp only [bitSet, CExp.eval, VExp.eval, BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD, BitVec.getLsbD_ushiftRight]
  cases (x.eval s).getLsbD i <;> rfl

theorem asr31 (x : Word32) :
    x.sshiftRight 31 = (if x.msb then BitVec.allOnes 32 else 0#32) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  have hele : ¬32 ≤ i := by omega
  have hbit : (if 31 + i < 32 then x.getLsbD (31 + i) else x.msb) = x.msb := by
    split
    · have hi0 : i = 0 := by omega
      subst i
      exact (BitVec.msb_eq_getLsbD_last x).symm
    · rfl
  rw [hbit]
  cases hx : x.msb <;>
    simp only [hele, decide_false, Bool.not_false, Bool.true_and, hx, Bool.false_eq_true,
      ↓reduceIte, BitVec.getLsbD_zero, BitVec.getLsbD_allOnes, hi, decide_true]

theorem shiftImmediate_sound (s : MState 32 Reg Aux) (x : VExp 32 Reg) (st : ShiftType) (amt : Nat) :
    let (v, c) := shiftImmediate x st amt
    (v.eval s, c.eval s) = shiftC (x.eval s) st amt s.flags.c := by
  by_cases hz : amt = 0
  · simp [shiftImmediate, shiftC, hz, CExp.eval, Flags.get]
  have h0 : (amt == 0) = false := beq_false_of_ne hz
  have hm : amt % 32 < 32 := Nat.mod_lt _ (by decide)
  by_cases hlt : amt < 32 <;>
  by_cases h32 : amt = 32 <;>
  by_cases hr : amt % 32 = 0 <;>
  cases st <;>
  try omega
  all_goals simp (disch := omega) [shiftImmediate, shiftC, hz, h0, hlt, h32, hr, VExp.eval, BinOp.eval,
    CExp.eval, asr31, bitSet_sound, BitVec.msb_eq_getLsbD_last, Nat.mod_eq_of_lt]

private theorem shiftParts (m : MState 32 Reg Aux) (r : Reg4) (st : ShiftType) (amt : Nat)
    (s : State) (hx : (readReg r).eval m = s.reg r) :
    let p := shiftImmediate (readReg r) st amt
    p.1.eval m = (shiftC (s.reg r) st amt m.flags.c).1 ∧
      p.2.eval m = (shiftC (s.reg r) st amt m.flags.c).2 := by
  have h := shiftImmediate_sound m (readReg r) st amt
  rw [hx] at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

private theorem shiftValueCarryIrrelevant (x : Word32) (st : ShiftType) (amt : Nat) (c d : Bool) :
    (shiftC x st amt c).1 = (shiftC x st amt d).1 := by
  by_cases h : amt = 0 <;> simp [shiftC, h]

private theorem readReg_modified (s : State) (r : Reg4) (word : Word32) (flags : Flags) :
    (readReg r).eval { (view s).setReg none word with flags } = s.reg r := by
  by_cases h : r = NoCompiler.ISA.Armv7EM.Reg4.pc <;> simp [readReg, VExp.eval, BinOp.eval, view, State.reg, MState.setReg, h]

private theorem shiftValue_modified (s : State) (r : Reg4) (st : ShiftType) (amt : Nat)
    (word : Word32) (flags : Flags) :
    (shiftImmediate (readReg r) st amt).1.eval { (view s).setReg none word with flags } =
      (shiftImmediate (readReg r) st amt).1.eval (view s) := by
  rw [(shiftParts _ r st amt s (readReg_modified s r word flags)).1,
    (shiftParts _ r st amt s (evalReadReg s r)).1]
  exact shiftValueCarryIrrelevant _ _ _ _ _

private theorem shiftCarry_modified (s : State) (r : Reg4) (st : ShiftType) (amt : Nat)
    (word : Word32) :
    (shiftImmediate (readReg r) st amt).2.eval ((view s).setReg none word) =
      (shiftImmediate (readReg r) st amt).2.eval (view s) := by
  rw [(shiftParts ((view s).setReg none word) r st amt s (readReg_modified s r word (view s).flags)).2,
    (shiftParts _ r st amt s (evalReadReg s r)).2]
  rfl

def shiftedWrite (st : ShiftType) (rd rm : Reg4) (amt : Nat) (sf sup : Bool) (width : Nat) : List Op :=
  let shifted := shiftImmediate (readReg rm) st amt
  writeWithCarry rd shifted.1 shifted.2 sf sup width

def shiftedNot (rd rm : Reg4) (st : ShiftType) (amt : Nat) (sf sup : Bool) (width : Nat) : List Op :=
  let shifted := shiftImmediate (readReg rm) st amt
  writeWithCarry rd (.not shifted.1) shifted.2 sf sup width

def shiftedLog (op : LogOp) (rd rn rm : Reg4) (st : ShiftType) (amt : Nat) (sf sup : Bool)
    (width : Nat) : List Op :=
  let shifted := shiftImmediate (readReg rm) st amt
  writeWithCarry rd (logExpression op (readReg rn) shifted.1) shifted.2 sf sup width

theorem shiftedWrite_run (prof : Profile) (st : ShiftType) (rd rm : Reg4)
    (amt : Nat) (sf sup : Bool) (width : Nat) (s : State) :
    MOp.run sem (shiftedWrite st rd rm amt sf sup width) (view s) =
      ((exec prof (.shiftImm st rd rm amt sf sup width) s).elim .fault (fun s' => .ok (view s')), []) := by
  unfold shiftedWrite
  rw [writeWithCarry_run _ _ _ _ _ _ _ (shiftValue_modified s rm st amt) (shiftCarry_modified s rm st amt)]
  have h := shiftParts (view s) rm st amt s (evalReadReg s rm)
  rw [h.1, h.2]
  simp [moveResult, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch,
    spWriteGuard, Instr.width, view]

theorem shiftedNot_run (prof : Profile) (rd rm : Reg4) (st : ShiftType)
    (amt : Nat) (sf sup : Bool) (width : Nat) (s : State) :
    MOp.run sem (shiftedNot rd rm st amt sf sup width) (view s) =
      ((exec prof (.mvnReg rd rm st amt sf sup width) s).elim .fault (fun s' => .ok (view s')), []) := by
  unfold shiftedNot
  rw [writeWithCarry_run _ (.not (shiftImmediate (readReg rm) st amt).1) _ _ _ _ _
    (fun word flags => by simp only [VExp.eval, shiftValue_modified])
    (shiftCarry_modified s rm st amt)]
  have h := shiftParts (view s) rm st amt s (evalReadReg s rm)
  simp only [VExp.eval]
  rw [h.1, h.2]
  simp [moveResult, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch,
    spWriteGuard, Instr.width, view]

theorem shiftedLog_run (prof : Profile) (op : LogOp) (rd rn rm : Reg4) (st : ShiftType)
    (amt : Nat) (sf sup : Bool) (width : Nat) (s : State) :
    MOp.run sem (shiftedLog op rd rn rm st amt sf sup width) (view s) =
      ((exec prof (.logReg op rd rn rm st amt sf sup width) s).elim .fault (fun s' => .ok (view s')), []) := by
  unfold shiftedLog
  have heval (m : MState 32 Reg Aux) (a b : VExp 32 Reg) :
      (logExpression op a b).eval m = evalLog op (a.eval m) (b.eval m) := by
    cases op <;> rfl
  rw [writeWithCarry_run _ _ _ _ _ _ _ (fun word flags => by
    simp only [heval, readReg_modified, evalReadReg, shiftValue_modified]) (shiftCarry_modified s rm st amt)]
  have h := shiftParts (view s) rm st amt s (evalReadReg s rm)
  rw [heval, evalReadReg, h.1, h.2]
  simp [moveResult, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch,
    spWriteGuard, Instr.width, view]

def shiftedAdd (rd rn rm : Reg4) (st : ShiftType) (amt : Nat) (sf sup : Bool)
    (width : Nat) : List Op :=
  arithmeticImmediate rd (readReg rn) (shiftImmediate (readReg rm) st amt).1 false true sf sup width

def shiftedSub (rd rn rm : Reg4) (st : ShiftType) (amt : Nat) (sf sup : Bool)
    (width : Nat) : List Op :=
  arithmeticImmediate rd (readReg rn) (.not (shiftImmediate (readReg rm) st amt).1) true false sf sup width

def shiftedRsb (rd rn rm : Reg4) (st : ShiftType) (amt : Nat) (sf : Bool) : List Op :=
  arithmeticImmediate rd (.not (readReg rn)) (shiftImmediate (readReg rm) st amt).1 true false sf false 4

theorem shiftedAdd_run (prof : Profile) (rd rn rm : Reg4) (st : ShiftType) (amt : Nat)
    (sf sup : Bool) (width : Nat) (s : State) :
    MOp.run sem (shiftedAdd rd rn rm st amt sf sup width) (view s) =
      ((exec prof (.addReg rd rn rm st amt sf sup width) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold shiftedAdd
  rw [arithmeticValues_run _ _ _ _ _ _ _ _ _ (stableReadReg s rn) (shiftValue_modified s rm st amt)]
  have hs := (shiftParts (view s) rm st amt s (evalReadReg s rm)).1
  rw [evalReadReg, hs]
  by_cases hpc : rd = NoCompiler.ISA.Armv7EM.Reg4.pc <;> by_cases hsp : rd = NoCompiler.ISA.Armv7EM.Reg4.sp <;>
  simp [arithmeticValuesResult, view, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal,
    Instr.isBranch, spWriteGuard, spWriteOk, Instr.width, hpc, hsp]

theorem shiftedSub_run (prof : Profile) (rd rn rm : Reg4) (st : ShiftType) (amt : Nat)
    (sf sup : Bool) (width : Nat) (s : State) :
    MOp.run sem (shiftedSub rd rn rm st amt sf sup width) (view s) =
      ((exec prof (.subReg rd rn rm st amt sf sup width) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold shiftedSub
  have hy : StableOperand s (shiftImmediate (readReg rm) st amt).1 := shiftValue_modified s rm st amt
  rw [arithmeticValues_run _ _ _ _ _ _ _ _ _ (stableReadReg s rn) hy.not]
  have hs := (shiftParts (view s) rm st amt s (evalReadReg s rm)).1
  simp only [VExp.eval]
  rw [evalReadReg, hs]
  simp [arithmeticValuesResult, view, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal,
    Instr.isBranch, spWriteGuard, Instr.width]

theorem shiftedRsb_run (prof : Profile) (rd rn rm : Reg4) (st : ShiftType) (amt : Nat)
    (sf : Bool) (s : State) :
    MOp.run sem (shiftedRsb rd rn rm st amt sf) (view s) =
      ((exec prof (.rsbReg rd rn rm st amt sf) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold shiftedRsb
  rw [arithmeticValues_run _ _ _ _ _ _ _ _ _ (stableReadReg s rn).not (shiftValue_modified s rm st amt)]
  have hs := (shiftParts (view s) rm st amt s (evalReadReg s rm)).1
  simp only [VExp.eval]
  rw [evalReadReg, hs]
  simp [arithmeticValuesResult, view, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal,
    Instr.isBranch, spWriteGuard, Instr.width]

def flagsOnly (flags : FlagExp 32 Reg) (width : Nat) : List Op :=
  withIT false width (.setFlags flags :: fallthrough width)

private def applyFlags (s : State) (f : Flags) : State :=
  { s with flagN := f.n, flagZ := f.z, flagC := f.c, flagV := f.v, flagQ := f.q }

def flagsOnlyResult (flags : Flags) (width : Nat) (s : State) : State :=
  let t := if s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV then s else applyFlags s flags
  (t.setPc (s.pc + BitVec.ofNat 32 width)).advanceIT

theorem flagsOnly_run (flags : FlagExp 32 Reg) (width : Nat) (s : State) :
    MOp.run sem (flagsOnly flags width) (view s) =
      (.ok (view (flagsOnlyResult (flags.eval (view s)) width s)), []) := by
  unfold flagsOnly
  rw [withIT_linear_run]
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true
  · simp [flagsOnlyResult, hs]
  rw [if_neg hs]
  unfold flagsOnlyResult
  simp only [hs, ↓reduceIte]
  by_cases hn : s.itState.toNat &&& 15 = 0 <;>
    simp [applyFlags, fallthrough, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, CExp.eval,
      BinOp.eval, seqR, MState.setReg, MState.setRegs, sem, view, NoCompiler.ISA.Armv7EM.State.inITBlock,
      State.setPc, NoCompiler.ISA.Armv7EM.State.advanceIT, hn] <;>
    funext r <;> cases r <;> simp

def compareShifted (subtract : Bool) (rn rm : Reg4) (st : ShiftType) (amt width : Nat) : List Op :=
  let rhs := (shiftImmediate (readReg rm) st amt).1
  flagsOnly (.awc (readReg rn) (if subtract then .not rhs else rhs) (if subtract then .tt else .not .tt)) width

def testShifted (rn rm : Reg4) (st : ShiftType) (amt width : Nat) : List Op :=
  let rhs := shiftImmediate (readReg rm) st amt
  flagsOnly (.nzc (.bin .and (readReg rn) rhs.1) rhs.2) width

theorem cmpShifted_run (prof : Profile) (rn rm : Reg4) (st : ShiftType) (amt width : Nat) (s : State) :
    MOp.run sem (compareShifted true rn rm st amt width) (view s) =
      ((exec prof (.cmpReg rn rm st amt width) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold compareShifted
  rw [flagsOnly_run]
  have hv := (shiftParts (view s) rm st amt s (evalReadReg s rm)).1
  simp only [↓reduceIte, FlagExp.eval, CExp.eval, VExp.eval, evalReadReg, hv, addWithCarry_flags]
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [hs, flagsOnlyResult, applyFlags, view, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal,
    Instr.isBranch, spWriteGuard, Instr.width, NoCompiler.ISA.Armv7EM.State.setNZCV]

theorem cmnShifted_run (prof : Profile) (rn rm : Reg4) (st : ShiftType) (amt width : Nat) (s : State) :
    MOp.run sem (compareShifted false rn rm st amt width) (view s) =
      ((exec prof (.cmnReg rn rm st amt width) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold compareShifted
  rw [flagsOnly_run]
  have hv := (shiftParts (view s) rm st amt s (evalReadReg s rm)).1
  simp only [Bool.false_eq_true, ↓reduceIte, FlagExp.eval, CExp.eval, VExp.eval, evalReadReg, hv,
    Bool.not_true, addWithCarry_flags]
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [hs, flagsOnlyResult, applyFlags, view, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal,
    Instr.isBranch, spWriteGuard, Instr.width, NoCompiler.ISA.Armv7EM.State.setNZCV]

theorem tstShifted_run (prof : Profile) (rn rm : Reg4) (st : ShiftType) (amt width : Nat) (s : State) :
    MOp.run sem (testShifted rn rm st amt width) (view s) =
      ((exec prof (.tstReg rn rm st amt width) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold testShifted
  rw [flagsOnly_run]
  have hv := shiftParts (view s) rm st amt s (evalReadReg s rm)
  simp only [FlagExp.eval, VExp.eval, BinOp.eval, evalReadReg, hv.1, hv.2]
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [hs, flagsOnlyResult, applyFlags, view, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal,
    Instr.isBranch, spWriteGuard, Instr.width, NoCompiler.ISA.Armv7EM.State.setNZC]

def shiftedCarry (subtract : Bool) (rd rn rm : Reg4) (st : ShiftType) (amt : Nat)
    (sf sup : Bool) (width : Nat) : List Op :=
  let arg := (shiftImmediate (readReg rm) st amt).1
  let rhs := if subtract then VExp.not arg else arg
  [.ite (.flag .c) (arithmeticImmediate rd (readReg rn) rhs true false sf sup width)
    (arithmeticImmediate rd (readReg rn) rhs false false sf sup width)]

theorem runSingleCond (s : MState 32 Reg Aux) (c : CExp 32 Reg) (yes no : List Op) :
    MOp.run sem [.ite c yes no] s = if c.eval s then MOp.run sem yes s else MOp.run sem no s := by
  simp only [MOp.run_cons, MOp.exec1]
  have hid (r : Out 32 Reg Aux × List (Ev 32)) : seqR r (MOp.run sem []) = r := by
    rcases r with ⟨o, es⟩
    cases o <;> simp [MOp.run, seqR]
  exact hid _

theorem shiftedCarry_run (subtract : Bool) (rd rn rm : Reg4) (st : ShiftType) (amt : Nat)
    (sf sup : Bool) (width : Nat) (s : State) :
    MOp.run sem (shiftedCarry subtract rd rn rm st amt sf sup width) (view s) =
      ((arithmeticValuesResult rd (s.reg rn)
        (if subtract then ~~~(shiftC (s.reg rm) st amt s.flagC).1 else (shiftC (s.reg rm) st amt s.flagC).1)
        s.flagC false sf sup width s).elim .fault (fun t => .ok (view t)), []) := by
  unfold shiftedCarry
  rw [runSingleCond]
  have hy : StableOperand s (shiftImmediate (readReg rm) st amt).1 := shiftValue_modified s rm st amt
  have hys : StableOperand s
      (if subtract then VExp.not (shiftImmediate (readReg rm) st amt).1 else
        (shiftImmediate (readReg rm) st amt).1) := by cases subtract <;> first | exact hy | exact hy.not
  have hv : (shiftImmediate (readReg rm) st amt).1.eval (view s) =
      (shiftC (s.reg rm) st amt s.flagC).1 :=
    (shiftParts (view s) rm st amt s (evalReadReg s rm)).1
  rw [show (CExp.flag .c : CExp 32 Reg).eval (view s) = s.flagC from rfl]
  cases hc : s.flagC <;>
  simp only [Bool.false_eq_true, ↓reduceIte] <;>
  rw [arithmeticValues_run _ _ _ _ _ _ _ _ _ (stableReadReg s rn) hys] <;>
  cases subtract <;>
  simp [VExp.eval, evalReadReg, hv, hc]

def immediateCarry (rd rn : Reg4) (imm : Word32) (sf : Bool) : List Op :=
  [.ite (.flag .c) (arithmeticImmediate rd (readReg rn) (.lit imm) true false sf false 4)
    (arithmeticImmediate rd (readReg rn) (.lit imm) false false sf false 4)]

theorem immediateAdc_run (prof : Profile) (rd rn : Reg4) (imm : Word32) (sf : Bool) (s : State) :
    MOp.run sem (immediateCarry rd rn imm sf) (view s) =
      ((exec prof (.adcImm rd rn imm sf) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold immediateCarry
  rw [runSingleCond, show (CExp.flag .c : CExp 32 Reg).eval (view s) = s.flagC from rfl]
  have hy : StableOperand s (.lit imm) := fun _ _ => rfl
  cases hc : s.flagC <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    rw [arithmeticValues_run _ _ _ _ _ _ _ _ _ (stableReadReg s rn) hy] <;>
    simp [VExp.eval, evalReadReg, arithmeticValuesResult, exec, Instr.feature,
      NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch, spWriteGuard,
      Instr.width, hc]

theorem shiftedAdc_run (prof : Profile) (rd rn rm : Reg4) (st : ShiftType) (amt : Nat)
    (sf sup : Bool) (width : Nat) (s : State) :
    MOp.run sem (shiftedCarry false rd rn rm st amt sf sup width) (view s) =
      ((exec prof (.adcReg rd rn rm st amt sf sup width) s).elim .fault (fun t => .ok (view t)), []) := by
  rw [shiftedCarry_run]
  simp [arithmeticValuesResult, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal,
    Instr.isBranch, spWriteGuard, Instr.width]

theorem shiftedSbc_run (prof : Profile) (rd rn rm : Reg4) (st : ShiftType) (amt : Nat)
    (sf sup : Bool) (width : Nat) (s : State) :
    MOp.run sem (shiftedCarry true rd rn rm st amt sf sup width) (view s) =
      ((exec prof (.sbcReg rd rn rm st amt sf sup width) s).elim .fault (fun t => .ok (view t)), []) := by
  rw [shiftedCarry_run]
  simp [arithmeticValuesResult, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal,
    Instr.isBranch, spWriteGuard, Instr.width]

end NoCompiler.ISA.Armv7EM.Lowering
