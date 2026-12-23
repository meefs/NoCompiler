import NoCompiler.Rel.Symbolic.HandGoal
/-!
# OctoMap `getAverageChildColor` v5: normalized proof obligation

`nocompiler equiv prove orig/getAverageChildColor.s candidates/getAverageChildColor_v5.s --target aarch64
--infer rust --cert certs/getAverageChildColor_v5.cert` decides every condition of the original-vs-
candidate check but one (`goals.lem`, `goal_1`): at the return of the candidate's fast path (its guard:
the count c, low 32 bits, is at most 8 and not 0, and the sums r, g, b are below 8192) the returned words
are equal. The original packs `r / c`, `g / c`, `b / c` (three `udiv`); the candidate packs
`(x * m) >> 16` with `m = (c + 65535) / c`.

This is the same division identity as ColorDiv.lean, with the redundant result masks
removed by the current checker. The proof script is unchanged.

Proof: the guard gives c in 1..8; in each case the divisors are constants and `bv_decide` checks the
two words equal for every r, g, b below 8192.
-/
open NoCompiler NoCompiler.Rel
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

theorem colour_div : HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xff#64) (.rwop NoCompiler.RWOp.divuw (.var 224) (.var 227))) (.rop NoCompiler.ROp.and (.lit 0xffffff00#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff00ff#64) (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.rwop NoCompiler.RWOp.divuw (.var 226) (.var 227)))) (.rop NoCompiler.ROp.mul (.lit 0x100#64) (.rop NoCompiler.ROp.and (.lit 0xff#64) (.rwop NoCompiler.RWOp.divuw (.var 225) (.var 227))))))) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xff#64) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.mul (.var 224) (.rwop NoCompiler.RWOp.divuw (.rop NoCompiler.ROp.add (.var 227) (.lit 0xffff#64)) (.var 227))) 16)) (.rop NoCompiler.ROp.and (.lit 0xffffff00#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff00ff#64) (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.mul (.var 226) (.rwop NoCompiler.RWOp.divuw (.rop NoCompiler.ROp.add (.var 227) (.lit 0xffff#64)) (.var 227)))) 16))) (.rop NoCompiler.ROp.mul (.lit 0x100#64) (.rop NoCompiler.ROp.and (.lit 0xff#64) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.mul (.var 225) (.rwop NoCompiler.RWOp.divuw (.rop NoCompiler.ROp.add (.var 227) (.lit 0xffff#64)) (.var 227))) 16)))))))) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.and (.var 227) (.lit 0xffffffff#64)) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.beq (.b2w (.ite (.bnot (.br NoCompiler.BrOp.bltu (.lit 0x8#64) (.rop NoCompiler.ROp.and (.var 227) (.lit 0xffffffff#64)))) (.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.var 226) (.lit 0xffffffff#64)) (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.var 224) (.lit 0xffffffff#64)) (.rop NoCompiler.ROp.and (.var 225) (.lit 0xffffffff#64)))))) 13)) (.lit 0x0#64)) (.blit false))) (.lit 0x1#64)), true)] := by
  goal_unfold
  obtain ⟨h1, h2, h3⟩ := h
  -- the guard: c (low 32 bits) is 1..8, r, g, b (low 32 bits) below 8192
  have hg : (!(8#64).ult (ρ.w 227 &&& 4294967295#64)) = true ∧
      (4294967295#64 &&& (4294967295#64 &&& (ρ.w 226 &&& 4294967295#64 ||| 4294967295#64 &&&
        (ρ.w 224 &&& 4294967295#64 ||| ρ.w 225 &&& 4294967295#64))) >>> 13 == 0#64) = true := by
    by_cases hc : (!(8#64).ult (ρ.w 227 &&& 4294967295#64)) = true
    · simp only [hc, ↓reduceIte, V.B_b] at h3
      refine ⟨hc, ?_⟩
      revert h3; split <;> simp_all
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, V.B_b] at h3
      simp at h3
  obtain ⟨hc8, hx⟩ := hg
  have hm : BitVec.setWidth 32 (ρ.w 227 + 65535#64) = BitVec.setWidth 32 (ρ.w 227) + 65535#32 := by bv_decide
  rw [hm] at h1
  have hk : BitVec.setWidth 32 (ρ.w 227) = 1#32 ∨ BitVec.setWidth 32 (ρ.w 227) = 2#32 ∨ BitVec.setWidth 32 (ρ.w 227) = 3#32 ∨
      BitVec.setWidth 32 (ρ.w 227) = 4#32 ∨ BitVec.setWidth 32 (ρ.w 227) = 5#32 ∨ BitVec.setWidth 32 (ρ.w 227) = 6#32 ∨
      BitVec.setWidth 32 (ρ.w 227) = 7#32 ∨ BitVec.setWidth 32 (ρ.w 227) = 8#32 := by bv_decide
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk <;>
  · rw [hk] at h1
    simp only [rvDivu, BitVec.reduceAdd] at h1
    simp (config := { decide := true }) only [ite_false] at h1
    bv_decide
