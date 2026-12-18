import NoCompiler.Machine.Bytes.LittleEndian
import NoCompiler.ISA.AArch64.Rel.VecLanes
import NoCompiler.ISA.AArch64.Rel.VecExec
import NoCompiler.ISA.AArch64.Rel.Lemmas
import NoCompiler.Machine.Bytes

/-!
Vector loads and stores byte by byte: a 64- or 128-bit value read little-endian is its lanes'
reads (`laneN_readLE`), and a 128-bit store is the stores of its lanes (`writeLE_add`).
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.Rel Arm64

export NoCompiler.Machine.Bytes (readLE_digits readLE_add ofNat_add_ofNat)

theorem readLE_lt_of_le (f : Word → Byte) (a : Word) {n m : Nat} (h : n ≤ m) :
    readLE f a n < 256 ^ m :=
  Nat.lt_of_lt_of_le (Machine.readLE_lt f a n) (Nat.pow_le_pow_right (by omega) h)

/-- The lane sizes in bytes. -/
theorem okE_bytes {e : Nat} (he : okE e = true) : e = 8 * (e / 8) ∧ (e / 8 = 1 ∨ e / 8 = 2 ∨ e / 8 = 4 ∨ e / 8 = 8) := by
  simp only [okE, Bool.or_eq_true, beq_iff_eq] at he; omega

/-- A lane of a value read little-endian: the read of its bytes, zero past the value. -/
theorem laneN_readLE {f : Word → Byte} {a : Word} {n : Nat} {V : BitVec 128}
    (hV : V.toNat = readLE f a n) {e : Nat} (he : okE e = true) (hn : n = 8 ∨ n = 16) (i : Nat) :
    laneN V e i = if i * (e / 8) < n then BitVec.ofNat 64 (readLE f (a + BitVec.ofNat 64 (i * (e / 8))) (e / 8))
      else 0 := by
  obtain ⟨he8, hb⟩ := okE_bytes he
  generalize e / 8 = b at he8 hb
  subst he8
  unfold laneN
  rw [hV, show 2 ^ (8 * b * i) = 256 ^ (i * b) by
      rw [show 8 * b * i = 8 * (i * b) by rw [Nat.mul_assoc, Nat.mul_comm b i], Nat.pow_mul],
    show 2 ^ (8 * b) = 256 ^ b by rw [Nat.pow_mul]]
  split
  · rename_i h
    have : i * b + b ≤ n := by rcases hb with rfl | rfl | rfl | rfl <;> rcases hn with rfl | rfl <;> omega
    rw [readLE_digits f a this]
  · rename_i h
    rw [Nat.div_eq_of_lt (readLE_lt_of_le f a (by omega))]; rfl

theorem loadVal_ldOfWidth (f : Word → Byte) (a : Word) {b : Nat} (hb : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) :
    loadVal (ldOfWidth b) f a = BitVec.ofNat 64 (readLE f a b) := by
  rcases hb with rfl | rfl | rfl | rfl <;> rfl

theorem read128_readLE (m : Memory) (a : Word) : (m.read128 a).toNat = readLE (view m) a 16 := by
  rw [show (16 : Nat) = 8 + 8 from rfl, readLE_add, readLE_view8, readLE_view8]
  simp only [Memory.read128, toNat_app]
  rw [show a + BitVec.ofNat 64 8 = a + 8#64 from rfl]
  omega

theorem read64z_readLE (m : Memory) (a : Word) :
    ((m.read64 a).zeroExtend 128).toNat = readLE (view m) a 8 := by
  have := (m.read64 a).isLt; rw [readLE_view8]; simp; omega

/-! ## Stores -/

theorem writeLE_mod (f : Word → Byte) (a : Word) (v : Nat) {n : Nat} (hn : n < 2 ^ 64) :
    writeLE f a (v % 256 ^ n) n = writeLE f a v n := by
  funext p
  rw [Machine.Bytes.writeLE_apply _ _ _ hn, Machine.Bytes.writeLE_apply _ _ _ hn]
  split
  · rename_i h
    generalize (p - a).toNat = d at h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    have e : 256 ^ n = 256 ^ d * 256 ^ (n - d) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hdv : 2 ^ 8 ∣ 256 ^ (n - d) := Nat.dvd_trans ⟨1, rfl⟩ (Nat.pow_dvd_pow 256 (show 1 ≤ n - d by omega))
    rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hdv]
  · rfl

theorem writeLE_add (f : Word → Byte) (a : Word) (v : Nat) {n k : Nat} (hnk : n + k < 2 ^ 64) :
    writeLE f a v (n + k) = writeLE (writeLE f a v n) (a + BitVec.ofNat 64 n) (v / 256 ^ n) k := by
  funext p
  rw [Machine.Bytes.writeLE_apply _ _ _ hnk, Machine.Bytes.writeLE_apply _ _ _ (by omega),
    Machine.Bytes.writeLE_apply _ _ _ (by omega)]
  have hd : p - (a + BitVec.ofNat 64 n) = (p - a) - BitVec.ofNat 64 n := by bv_omega
  have hn64 : n < 2 ^ 64 := by omega
  by_cases h1 : (p - a).toNat < n
  · have : ¬ (p - (a + BitVec.ofNat 64 n)).toNat < k := by
      rw [hd, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
      have := (p - a).isLt
      rw [show 2 ^ 64 - n + (p - a).toNat = 2 ^ 64 - (n - (p - a).toNat) by omega]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [if_pos (by omega), if_neg this, if_pos h1]
  · have e : (p - (a + BitVec.ofNat 64 n)).toNat = (p - a).toNat - n := by
      rw [hd, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
      have := (p - a).isLt
      rw [show 2 ^ 64 - n + (p - a).toNat = 2 ^ 64 + ((p - a).toNat - n) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [e, if_neg h1]
    by_cases h2 : (p - a).toNat < n + k
    · rw [if_pos h2, if_pos (by omega), Nat.div_div_eq_div_mul, ← Nat.pow_add]
      congr 3; omega
    · rw [if_neg h2, if_neg (by omega)]

theorem view_write64 (m : Memory) (a v : Word) :
    view (m.write64 a v) = writeLE (view m) a v.toNat 8 :=
  view_writeSized m .X64 a v

theorem view_write128 (m : Memory) (a : Word) (V : BitVec 128) :
    view (m.write128 a V) = writeLE (view m) a V.toNat 16 := by
  simp only [Memory.write128]
  rw [view_write64, view_write64, show (16 : Nat) = 8 + 8 from rfl, writeLE_add _ _ _ (by decide)]
  have hlo : (V.extractLsb' 0 64).toNat = V.toNat % 256 ^ 8 := by
    simp [BitVec.extractLsb'_toNat]
  have hhi : (V.extractLsb' 64 64).toNat = V.toNat / 256 ^ 8 % 256 ^ 8 := by
    simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [hlo, hhi, writeLE_mod _ _ _ (by decide), writeLE_mod _ _ _ (by decide)]

end NoCompiler.ISA.AArch64.Rel
