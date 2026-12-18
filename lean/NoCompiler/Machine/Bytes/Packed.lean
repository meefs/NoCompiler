import NoCompiler.Machine.Word64

namespace NoCompiler.Machine.Bytes.Packed
open NoCompiler

theorem maskHalf (x : Word) :
    65535#64 &&& x = (x.setWidth 16).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simpa [Nat.and_comm, BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 64)] using
    Nat.and_two_pow_sub_one_eq_mod x.toNat 16

def packHalf (lo hi : Word) : Word :=
  65535#64 &&& lo ||| 65536#64 * (65535#64 &&& hi)

theorem packLow (lo hi : Word) :
    (packHalf lo hi).setWidth 16 = lo.setWidth 16 := by
  unfold packHalf
  rw [BitVec.mul_comm, show 65536#64 = BitVec.twoPow 64 16 from rfl, ← BitVec.shiftLeft_eq_mul_twoPow]
  simp only [maskHalf]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

theorem packHigh (lo hi : Word) :
    packHalf lo hi >>> 16 = 65535#64 &&& hi := by
  unfold packHalf
  rw [BitVec.mul_comm, show 65536#64 = BitVec.twoPow 64 16 from rfl, ← BitVec.shiftLeft_eq_mul_twoPow]
  simp only [maskHalf]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft]
  by_cases h : i < 16
  · simp [h, show 16 + i < 64 by omega, show ¬ 16 + i < 16 by omega, hi]
  · simp [h, show ¬ 16 + i < 16 by omega]

theorem packAdd (lo hi offset highOffset : Word) :
    packHalf (packHalf lo hi + offset) ((packHalf lo hi >>> 16) + highOffset) =
      packHalf (lo + offset) (hi + highOffset) := by
  change 65535#64 &&& (packHalf lo hi + offset) |||
      65536#64 * (65535#64 &&& ((packHalf lo hi >>> 16) + highOffset)) =
    65535#64 &&& (lo + offset) ||| 65536#64 * (65535#64 &&& (hi + highOffset))
  rw [packHigh]
  simp only [maskHalf, BitVec.setWidth_add _ _ (by decide : 16 ≤ 64),
    packLow, BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 64)]
  simp

theorem packAddComm (lo hi offset highOffset : Word) :
    packHalf (offset + packHalf lo hi) ((packHalf lo hi >>> 16) + highOffset) =
      packHalf (offset + lo) (hi + highOffset) := by
  rw [BitVec.add_comm offset, packAdd, BitVec.add_comm offset]

theorem sumCancel (x : Word) : (x + 18446744073709551615#64 * x == 0#64) = true := by
  rw [show 18446744073709551615#64 = -1#64 from rfl, ← BitVec.neg_eq_neg_one_mul]
  simp [BitVec.add_neg_eq_sub]

theorem packHalf_def (lo hi : Word) :
    packHalf lo hi = (65535#64 &&& lo ||| 65536#64 * (65535#64 &&& hi)) := rfl

theorem sumCancelReverse (x : Word) :
    (18446744073709551615#64 * x + x == 0#64) = true := by
  rw [BitVec.add_comm]
  exact sumCancel x

theorem packLowAdd (lo hi offset : Word) :
    65535#64 &&& (offset + packHalf lo hi) = 65535#64 &&& (offset + lo) := by
  simp only [maskHalf, BitVec.setWidth_add _ _ (by decide : 16 ≤ 64), packLow]

theorem byteHalf (x : Word) : 255#64 &&& (65535#64 &&& x) = 255#64 &&& x := by
  rw [← BitVec.and_assoc]
  rfl

theorem packByteAdd (lo hi offset : Word) :
    255#64 &&& (offset + packHalf lo hi) = 255#64 &&& (offset + lo) := by
  rw [← byteHalf (offset + packHalf lo hi), packLowAdd, byteHalf]

theorem packHighAdd (lo hi offset : Word) :
    packHalf lo ((65535#64 &&& hi) + offset) = packHalf lo (hi + offset) := by
  simp [packHalf, maskHalf, BitVec.setWidth_add _ _ (by decide : 16 ≤ 64)]

theorem signLowHalf (x : Word) :
    (281474976710656#64 * x).sshiftRight 48 = (x.setWidth 16).signExtend 64 := by
  rw [BitVec.mul_comm, show 281474976710656#64 = BitVec.twoPow 64 48 from rfl,
    ← BitVec.shiftLeft_eq_mul_twoPow]
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend,
    BitVec.getLsbD_shiftLeft, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
  by_cases low : bit < 16
  · simp [low, show ¬64 ≤ bit by omega, show ¬48 + bit < 48 by omega,
      show 48 + bit < 64 by omega, show 48 + bit - 48 = bit by omega]
    intro _
    omega
  · simp [hbit, low, show ¬48 + bit < 64 by omega]

end NoCompiler.Machine.Bytes.Packed
