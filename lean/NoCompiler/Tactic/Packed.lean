import NoCompiler.Rel.Symbolic.HandGoal
import NoCompiler.Machine.Bytes.Packed
open NoCompiler.Machine.Bytes.Packed

open NoCompiler NoCompiler.Rel

set_option hygiene false in
macro "solvePackedAdd" : tactic => `(tactic| (
  goal_unfold
  first | have rejected := h.1 | have rejected := h
  simp only [← packHalf_def] at rejected
  simp only [packAdd, packAddComm] at rejected
  simp only [BitVec.add_comm] at rejected
  first | rw [sumCancel] at rejected | rw [sumCancelReverse] at rejected
  contradiction))

set_option hygiene false in
macro "solvePackedCut" : tactic => `(tactic| (
  goal_unfold
  first | have rejected := h.1 | have rejected := h
  simp only [← packHalf_def] at rejected
  simp only [packAdd, packAddComm, packLowAdd, packByteAdd] at rejected
  try simp only [packHigh, packHighAdd] at rejected
  simp only [BitVec.add_comm] at rejected
  first | rw [sumCancel] at rejected | rw [sumCancelReverse] at rejected
  contradiction))
