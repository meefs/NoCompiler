import NoCompiler.Machine.Memory.Basic

namespace NoCompiler.Machine.Bytes
variable {w : Nat}

theorem ofNat_add_ofNat (a : BitVec w) (n k : Nat) :
    a + BitVec.ofNat w n + BitVec.ofNat w k = a + BitVec.ofNat w (n + k) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem readLE_add (f : BitVec w → Byte) : ∀ (n k : Nat) (a : BitVec w),
    readLE f a (n + k) = readLE f a n + 256 ^ n * readLE f (a + BitVec.ofNat w n) k
  | 0, k, a => by simp [readLE]
  | n + 1, k, a => by
    rw [Nat.add_right_comm]
    simp only [readLE]
    rw [readLE_add f n k (a + 1), show a + 1 + BitVec.ofNat w n = a + BitVec.ofNat w (n + 1) by
      rw [show (1 : BitVec w) = BitVec.ofNat w 1 from rfl, ofNat_add_ofNat, Nat.add_comm 1 n],
      Nat.pow_succ, Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ n)]

/-- Bytes `k … k+b-1` of a little-endian read. -/
theorem readLE_digits (f : BitVec w → Byte) (a : BitVec w) {n k b : Nat} (h : k + b ≤ n) :
    readLE f a n / 256 ^ k % 256 ^ b = readLE f (a + BitVec.ofNat w k) b := by
  have e : n = k + (b + (n - k - b)) := by omega
  rw [e, readLE_add, readLE_add]
  have h1 := Machine.readLE_lt f a k
  have h2 := Machine.readLE_lt f (a + BitVec.ofNat w k) b
  rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < 256)), Nat.div_eq_of_lt h1, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]

end NoCompiler.Machine.Bytes
