import NoCompiler.ISA.AArch64.Lowering.VectorAcross
import NoCompiler.ISA.AArch64.Lowering.VectorShift
import NoCompiler.ISA.AArch64.Lowering.VectorThree

namespace NoCompiler.ISA.AArch64.Lowering

/-- Operations with vector, FPSR and NZCV effects and no integer operands. -/
def vectorOnly : Arm64.Instr → Bool
  | .fpDataProc1 .. | .fpDataProc2 .. | .fpDataProc3 .. | .fpImm ..
  | .fpCompare .. | .fpCondCompare .. | .fpCondSelect ..
  | .simdTwoRegMisc .. | .simdAcrossLanes .. | .simdThreeSame .. => true
  | .simdImmShift _ _ immh _ opc _ _ =>
    !decide ((immh = 0 ∧ opc.getLsbD 0 = true) ∨ (immh ≠ 0 ∧ opc = 0b11101))
  | .simdPermute .. | .simdExt .. | .simdTbl .. => true
  | .simdAddpScalar .. | .simdFaddpScalar .. | .simdFpElem .. | .simdDupScalar .. | .simdPmull .. | .simdThreeDiff .. => true
  | _ => false

abbrev VectorOp := { i : Arm64.Instr // vectorOnly i = true }

def vectorOp? (i : Arm64.Instr) : Option VectorOp :=
  if h : vectorOnly i = true then some ⟨i, h⟩ else none

def VectorOp.eval (op : VectorOp) (s : Arm64.State) : Arm64.State :=
  NoCompiler.ISA.AArch64.exec op.val (vectorInput s)

set_option maxHeartbeats 1200000 in
/-- On a running input, the only ordinary effects of the native operation are
the vector result, FPSR, NZCV and fallthrough. Faults preserve the evaluator's
native status and do not advance PC. -/
theorem vector_result (op : VectorOp) (s : Arm64.State) (hs : s.status = .Running) :
    NoCompiler.ISA.AArch64.exec op.val s =
      let out := op.eval s
      let t := vectorResult s out
      if out.status = .Running then t.advancePC else t := by
  rcases op with ⟨i, h⟩
  cases i <;> simp only [vectorOnly] at h <;> try contradiction
  case simdAcrossLanes q u size opc rn rd _ => exact across_result s hs q u size opc rn rd
  case simdThreeSame q u size rm opc rn rd _ => exact three_same_result s hs q u size rm opc rn rd
  case simdImmShift => exact immediate_shift_result s hs _ _ _ _ _ _ _
  case simdTwoRegMisc q u size opc rn rd _ =>
    by_cases hc : simdFpCvt64Ok u size opc = true
    · simp only [VectorOp.eval, NoCompiler.ISA.AArch64.exec, hc, ite_true, vectorInput,
        vectorResult, Arm64.State.readVReg128, Arm64.State.writeVReg128,
        Arm64.State.orFpsr, Arm64.State.advancePC, hs]
    · simp only [VectorOp.eval, NoCompiler.ISA.AArch64.exec, hc, ite_false, Arm64.execInstWithSvc,
        vectorInput, Arm64.State.readVReg128, Arm64.State.writeVReg128,
        Arm64.State.orFpsr, Arm64.State.advancePC, Arm64.applySimdSatResult, hs]
      simp only [vectorResult, Arm64.State.advancePC, hs, ↓reduceIte]
      cases u <;> cases q <;> simp only [Bool.not_false, Bool.not_true, Bool.false_and,
        Bool.true_and, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
      all_goals repeat' (first | rfl | (split <;> try simp_all only
        [vectorResult, Arm64.State.advancePC, ↓reduceIte, Arm64.ExecStatus.noConfusion]))
  all_goals
    simp only [VectorOp.eval, NoCompiler.ISA.AArch64.exec, Arm64.execInstWithSvc, vectorInput,
      Arm64.State.readVReg128, Arm64.State.readVReg64, Arm64.State.readVReg32,
      Arm64.State.writeVReg128, Arm64.State.writeVReg64, Arm64.State.writeVReg32,
      Arm64.State.setPState, Arm64.State.orFpsr, Arm64.State.advancePC,
      Arm64.applySimdResult, Arm64.applySimdSatResult, hs]
    simp only [vectorResult, Arm64.State.advancePC, hs, ↓reduceIte]
    repeat' (first
      | rfl
      | (split <;> try simp_all only [vectorResult, Arm64.State.advancePC,
          ↓reduceIte, Arm64.ExecStatus.noConfusion]))
  case fpDataProc1 ft opc rn rd _ =>
    by_cases h0 : (ft == 0#2) = true <;> by_cases h1 : (ft == 1#2) = true <;>
      try simp only [h0, h1, Bool.false_eq_true, Bool.true_and, Bool.false_and, ↓reduceIte]
    all_goals repeat' (first | rfl | (split <;> try simp_all only
      [vectorResult, Arm64.State.advancePC, ↓reduceIte, Arm64.ExecStatus.noConfusion]))

end NoCompiler.ISA.AArch64.Lowering
