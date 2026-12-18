import NoCompiler.Machine.Bytes.Packed
import NoCompiler.Rel.Symbolic.HandGoal
import NoCompiler.Machine.Bytes.LittleEndian

open NoCompiler NoCompiler.Rel NoCompiler.Machine.Bytes.Packed
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

private theorem finalPair_load (m : Word → Byte) (addr : Word) :
    let packed := (BitVec.ofNat 32 (readLE m addr 4)).setWidth 64
    loadVal .lh m addr = (281474976710656#64 * packed).sshiftRight 48 ∧
    loadVal .lh m (addr + 2#64) = (281474976710656#64 * (packed >>> 16)).sshiftRight 48 := by
  have lo := NoCompiler.Machine.Bytes.readLE_digits m addr (n := 4) (k := 0) (b := 2) (by decide)
  have hi := NoCompiler.Machine.Bytes.readLE_digits m addr (n := 4) (k := 2) (b := 2) (by decide)
  simp at lo hi
  simp only [loadVal]
  rw [← lo, ← hi]
  generalize readLE m addr 4 = n
  have low : BitVec.ofNat 16 (n % 65536) = (BitVec.ofNat 32 n).setWidth 16 := by
    apply BitVec.eq_of_toNat_eq
    simp
  have high : BitVec.ofNat 16 (n / 65536 % 65536) = ((BitVec.ofNat 32 n) >>> 16).setWidth 16 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  rw [low, high]
  generalize BitVec.ofNat 32 n = word
  simp only [signLowHalf]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 64), true_and]
  congr 1

private theorem finalPair_arith (a b : Word) :
    let lo := (281474976710656#64 * a).sshiftRight 48
    ((4294967295#64 &&& (4294967295#64 &&& b) * (4294967295#64 &&& b) + lo * lo) +
      18446744073709551615#64 * (4294967295#64 &&& (b * b + lo * lo)) == 0#64) = true := by
  have mask (x : Word) : 4294967295#64 &&& x = (x.setWidth 32).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    have maskNat := Nat.and_two_pow_sub_one_eq_mod x.toNat 32
    simpa [Nat.and_comm, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] using maskNat
  have cancel (x : Word) : (x + 18446744073709551615#64 * x == 0#64) = true := by
    rw [show 18446744073709551615#64 = -1#64 from rfl, ← BitVec.neg_eq_neg_one_mul]
    simp [BitVec.add_neg_eq_sub]
  simp only [mask, BitVec.setWidth_add _ _ (by decide : 32 ≤ 64), BitVec.setWidth_mul _ _ (by decide : 32 ≤ 64)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  exact cancel _

theorem goal_1 : HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.rop
    NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.rop
    NoCompiler.ROp.and (.lit 0xffffffff#64) (.ld NoCompiler.LdOp.lh (.mvar 0) (.rop
    NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.add (.var 5) (.lit 0x1e#64)))))
    (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.ld NoCompiler.LdOp.lh (.mvar 0) (.rop
    NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.add (.var 5) (.lit 0x1e#64))))))
    (.rop NoCompiler.ROp.mul (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit
    0x1000000000000#64) (.ld NoCompiler.LdOp.lh (.mvar 0) (.rop NoCompiler.ROp.and (.lit
    0xffffffff#64) (.rop NoCompiler.ROp.add (.var 5) (.lit 0x1c#64))))) 48) (.sh
    NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x1000000000000#64) (.ld NoCompiler.LdOp.lh
    (.mvar 0) (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.add (.var 5) (.lit
    0x1c#64))))) 48)))) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rop
    NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.sh
    NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x1000000000000#64) (.sh
    NoCompiler.ShOp.srli (.ld NoCompiler.LdOp.lwu (.mvar 0) (.rop NoCompiler.ROp.and (.lit
    0xffffffff#64) (.rop NoCompiler.ROp.add (.var 5) (.lit 0x1c#64)))) 16)) 48) (.sh
    NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x1000000000000#64) (.sh
    NoCompiler.ShOp.srli (.ld NoCompiler.LdOp.lwu (.mvar 0) (.rop NoCompiler.ROp.and (.lit
    0xffffffff#64) (.rop NoCompiler.ROp.add (.var 5) (.lit 0x1c#64)))) 16)) 48)) (.rop
    NoCompiler.ROp.mul (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x1000000000000#64)
    (.ld NoCompiler.LdOp.lwu (.mvar 0) (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop
    NoCompiler.ROp.add (.var 5) (.lit 0x1c#64))))) 48) (.sh NoCompiler.ShOp.srai (.rop
    NoCompiler.ROp.mul (.lit 0x1000000000000#64) (.ld NoCompiler.LdOp.lwu (.mvar 0) (.rop
    NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.add (.var 5) (.lit 0x1c#64)))))
    48)))))) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.bltu (.lit 0xffffffdf#64) (.var 5)),
    false), ((.br NoCompiler.BrOp.bltu (.lit 0xffffffeb#64) (.var 11)), false), ((.br
    NoCompiler.BrOp.bltu (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.and (.lit 0xffffffff#64)
    (.rop NoCompiler.ROp.add (.var 5) (.lit 0x1c#64))) (.lit 0x4#64)) (.rop NoCompiler.ROp.and (.lit
    0xffffffff#64) (.rop NoCompiler.ROp.add (.var 5) (.lit 0x1c#64)))), false), ((.br
    NoCompiler.BrOp.bltu (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.and (.lit 0xffffffff#64)
    (.rop NoCompiler.ROp.add (.var 11) (.lit 0xc#64))) (.lit 0x8#64)) (.rop NoCompiler.ROp.and (.lit
    0xffffffff#64) (.rop NoCompiler.ROp.add (.var 11) (.lit 0xc#64)))), false), ((.ite (.bnot (.br
    NoCompiler.BrOp.bltu (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.add
    (.var 11) (.lit 0xc#64))) (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.and (.lit 0xffffffff#64)
    (.rop NoCompiler.ROp.add (.var 5) (.lit 0x1c#64))) (.lit 0x4#64)))) (.blit true) (.bnot (.br
    NoCompiler.BrOp.bltu (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.add
    (.var 5) (.lit 0x1c#64))) (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.and (.lit 0xffffffff#64)
    (.rop NoCompiler.ROp.add (.var 11) (.lit 0xc#64))) (.lit 0x8#64))))), true)] := by
  goal_unfold
  have addr_add (base : Word) (bound : (4294967263#64).ult base = false) :
      (4294967295#64 &&& (base + 30#64)) = (4294967295#64 &&& (base + 28#64)) + 2#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat] at bound
    simp only [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [show 4294967295 % 2 ^ 64 = 2 ^ 32 - 1 by decide, Nat.and_comm (2 ^ 32 - 1),
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  have address := addr_add (ρ.w 5) h.2.1
  have loads := finalPair_load (ρ.m 0) (4294967295#64 &&& ρ.w 5 + 28#64)
  have pack_hi (word : Word) :
      (281474976710656#64 * (281474976710656#64 * word).sshiftRight 48).sshiftRight 48 =
        (281474976710656#64 * word).sshiftRight 48 := by
    simp only [signLowHalf]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro bit hbit
    simp [BitVec.getLsbD_signExtend, hbit]
    intro _
    omega
  let packed := (BitVec.ofNat 32 (readLE (ρ.m 0) (4294967295#64 &&& ρ.w 5 + 28#64) 4)).setWidth 64
  let high := (281474976710656#64 * (packed >>> 16)).sshiftRight 48
  have valid := finalPair_arith packed high
  have invalid := h.1
  rw [address, loads.2, loads.1, pack_hi] at invalid
  exact Bool.noConfusion (valid.symm.trans invalid)
