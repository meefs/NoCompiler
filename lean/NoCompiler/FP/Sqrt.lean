import NoCompiler.FP.Ops

/-!
A square root's NaN (upstream's `fpSqrt`, round to nearest even): the result is a NaN exactly
when FCMP against `0` sets `lt` (N ≠ V), i.e. the operand is a NaN or below `0` (`-0` is not).
The symbolic executor uses it for the NaN check after an inlined `sqrtf` (`fcmp s, s; b.vs`).
-/
namespace NoCompiler.FP
open Arm64

theorem fpEq_fpLt (fmt : FpFormat) (a b : BitVec fmt.width) (h : fpEq fmt a b = true) :
    fpLt fmt a b = false := by
  unfold fpEq at h
  unfold fpLt
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨-, -⟩, hz | rfl⟩ := h
  · simp [hz.1, hz.2]
  · simp

theorem fpIsNaN_bits (fmt : FpFormat) (x : BitVec fmt.width) :
    fpIsNaN fmt x = decide (exOf fmt x = fmt.maxExp ∧ frOf fmt x ≠ 0) := by
  unfold fpIsNaN
  have h := fpAbs_toNat' fmt x
  have hm := maxExp_eq fmt
  have hE : exOf fmt x < 2 ^ fmt.expBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hF : frOf fmt x < 2 ^ fmt.fracBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlt : fmt.maxExp <<< fmt.fracBits < 2 ^ fmt.width := maxExp_shift_lt fmt
  apply decide_eq_decide.2
  rw [gt_iff_lt, BitVec.lt_def, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.shiftLeft_eq]
  have hp := Nat.two_pow_pos fmt.fracBits
  constructor
  · intro h'
    have : fmt.maxExp ≤ exOf fmt x := by
      rcases Nat.lt_or_ge (exOf fmt x) fmt.maxExp with h1 | h1
      · have : 2 ^ fmt.fracBits * exOf fmt x + frOf fmt x < fmt.maxExp * 2 ^ fmt.fracBits := by
          have := Nat.mul_le_mul_left (2 ^ fmt.fracBits) (show exOf fmt x + 1 ≤ fmt.maxExp by omega)
          rw [Nat.mul_comm fmt.maxExp]; rw [Nat.mul_add] at this; omega
        omega
      · exact h1
    have he : exOf fmt x = fmt.maxExp := by omega
    refine ⟨he, ?_⟩
    intro h0; rw [he, h0, Nat.mul_comm] at h'; omega
  · rintro ⟨he, h0⟩; rw [he, Nat.mul_comm]; omega

theorem fpIsZero_bits (fmt : FpFormat) (x : BitVec fmt.width) :
    fpIsZero fmt x = decide (exOf fmt x = 0 ∧ frOf fmt x = 0) := by
  rw [fpIsZero_mag]; exact decide_eq_decide.2 (magG_zero_iff _ _ _)

theorem unpackFp_bits (fmt : FpFormat) (x : BitVec fmt.width) :
    ∃ sg, sg = x.msb ∧ fmt.unpackFp x =
      if exOf fmt x = fmt.maxExp then (if frOf fmt x = 0 then .inf sg
        else .nan (((frOf fmt x >>> (fmt.fracBits - 1)) &&& 1) == 0))
      else if exOf fmt x = 0 ∧ frOf fmt x = 0 then .zero sg
      else if exOf fmt x = 0 then .finite sg (frOf fmt x) fmt.minExp2
      else .finite sg ((1 <<< fmt.fracBits) ||| frOf fmt x)
        (Int.ofNat (exOf fmt x) - fmt.bias - Int.ofNat fmt.fracBits) := by
  have hr := unpackRaw_spec fmt x.toNat
  have hs := unpackRaw_sign fmt x
  rw [hr] at hs
  exact ⟨_, hs, unpackFp_raw fmt x hr⟩


theorem fpIsNaN_quiet (fmt : FpFormat) (hF : FmtOk fmt) (x : BitVec fmt.width) (h : fpIsNaN fmt x = true) :
    fpIsNaN fmt (x ||| BitVec.ofNat fmt.width (1 <<< (fmt.fracBits - 1))) = true := by
  rw [fpIsNaN_bits] at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  have hk : 1 <<< (fmt.fracBits - 1) < 2 ^ fmt.width := by
    rw [Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right (by decide) (by unfold FpFormat.width; have := hF.frac; omega)
  have ht : (x ||| BitVec.ofNat fmt.width (1 <<< (fmt.fracBits - 1))).toNat =
      x.toNat ||| 2 ^ (fmt.fracBits - 1) := by
    rw [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.one_shiftLeft]
  have hf := hF.frac
  unfold exOf frOf at h ⊢
  rw [ht]
  constructor
  · rw [← h.1]; congr 1
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_div_two_pow, Nat.testBit_or, Nat.testBit_two_pow]
    have : ¬ (fmt.fracBits - 1 = i + fmt.fracBits) := by omega
    simp [this]
  · intro h0
    have := congrArg (fun n => n.testBit (fmt.fracBits - 1)) h0
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow, Nat.zero_testBit] at this
    have h1 : fmt.fracBits - 1 < fmt.fracBits := by omega
    simp [h1] at this


theorem maxExp_ge3 (fmt : FpFormat) (hF : FmtOk fmt) : 3 ≤ fmt.maxExp := by
  rw [maxExp_eq]
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) hF.exp
  simp at this; omega

theorem zero_bits (fmt : FpFormat) : exOf fmt (0#fmt.width) = 0 ∧ frOf fmt (0#fmt.width) = 0 := by
  unfold exOf frOf; simp

/-- A square root is a NaN exactly when FCMP's `lt` (N ≠ V) holds against `0`: a NaN or a value
    below `0` (`-0` is not). -/
theorem fpSqrt_nan (fmt : FpFormat) (hF : FmtOk fmt) (B : Rat) (hB0 : 0 ≤ B)
    (hB : p2 (fmt.minExp2 + fmt.fracBits + (fmt.maxExp - 1 : Nat)) ≤ B * B)
    (hBm : 2 * B ≤ maxFin fmt)
    (hdn : fpIsNaN fmt (BitVec.ofNat fmt.width fmt.defaultNaN) = true) (s : Bool)
    (m : BitVec fmt.width) :
    fpIsNaN fmt (fpSqrt fmt .RNE m).1 = ((fpCmp fmt s m 0#fmt.width).1.n != (fpCmp fmt s m 0#fmt.width).1.v) := by
  have h3 := maxExp_ge3 fmt hF
  have hz0 := zero_bits fmt
  have n0 : fpIsNaN fmt (0#fmt.width) = false := by
    rw [fpIsNaN_bits]; simp only [hz0.1, hz0.2]; simp; try omega
  have z0 : fpIsZero fmt (0#fmt.width) = true := by rw [fpIsZero_bits]; exact decide_eq_true hz0
  have msb0 : (0#fmt.width).msb = false := by simp
  obtain ⟨sg, hsg, hu⟩ := unpackFp_bits fmt m
  have hnan := fpIsNaN_bits fmt m
  have hzero := fpIsZero_bits fmt m
  by_cases hN : fpIsNaN fmt m = true
  · -- NaN in, NaN out; `lt` set (unordered).
    have hc : ((fpCmp fmt s m 0#fmt.width).1.n != (fpCmp fmt s m 0#fmt.width).1.v) = true := by
      unfold fpCmp; simp [hN]
    rw [hc]
    rw [hN] at hnan
    have hx := (decide_eq_true_iff.1 hnan.symm)
    unfold fpSqrt
    rw [hu, if_pos hx.1, if_neg hx.2]
    split <;> first | exact fpIsNaN_quiet fmt hF m hN | exact hN | exact hdn | (rename_i heq; cases heq)
  · simp only [Bool.not_eq_true] at hN
    have hpre : ∀ ps, (fpCmp fmt s m 0#fmt.width).1 = ps → (ps.n != ps.v) = (fpLt fmt m 0#fmt.width) := by
      intro ps hps
      rw [← hps]
      unfold fpCmp
      simp only [hN, n0, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases he : fpEq fmt m 0#fmt.width = true
      · simp [he, fpEq_fpLt fmt m 0#fmt.width he]
      · simp only [he, Bool.false_eq_true, ↓reduceIte]
        split <;> simp_all
    rw [hpre _ rfl]
    have hnz : fpEq fmt m 0#fmt.width = false → fpIsZero fmt m = false := by
      intro he; unfold fpEq at he; simp [hN, n0, z0] at he; simp [he.1]
    by_cases hZ : fpIsZero fmt m = true
    · -- ±0: the root is the operand; `lt` clear.
      have hl : fpLt fmt m 0#fmt.width = false := by unfold fpLt; simp [hZ, z0]
      rw [hl]
      rw [hZ] at hzero
      have hx := decide_eq_true_iff.1 hzero.symm
      unfold fpSqrt
      rw [hu, if_neg (by omega), if_pos hx]
      exact hN
    · simp only [Bool.not_eq_true] at hZ
      rw [hZ] at hzero
      have hx : ¬ (exOf fmt m = 0 ∧ frOf fmt m = 0) := by simpa using hzero
      cases hm : m.msb
      · -- positive: `lt` clear; the root of `+∞` or of a positive number is no NaN.
        have hl : fpLt fmt m 0#fmt.width = false := by
          unfold fpLt; simp only [hm, msb0]; simp [BitVec.lt_def]
          intros; rw [fpAbs_toNat' fmt 0#fmt.width, hz0.1, hz0.2]; omega
        rw [hl]
        subst hsg
        by_cases hE : exOf fmt m = fmt.maxExp
        · have hf : frOf fmt m = 0 := by
            rw [hN] at hnan; have := hnan; simp [hE] at this; exact this
          unfold fpSqrt; rw [hu, if_pos hE, if_pos hf, hm]; exact hN
        · have hv : ∃ x, fpVal fmt m = some x := by
            unfold fpVal; rw [hu, if_neg hE, if_neg hx]; split <;> exact ⟨_, rfl⟩
          obtain ⟨x, hv⟩ := hv
          have hxm := fpVal_mag fmt m hv
          rw [hm] at hxm
          have hE' : exOf fmt m < fmt.maxExp := raw_exp_lt fmt m hv
          have hF' : frOf fmt m < 2 ^ fmt.fracBits := Nat.mod_lt _ (Nat.two_pow_pos _)
          have hmag := magG_lt_top fmt.fracBits (exOf fmt m) (frOf fmt m) hF'
          have hmag' : magG fmt.fracBits (exOf fmt m) (frOf fmt m) ≤ 2 ^ fmt.fracBits * 2 ^ (fmt.maxExp - 1) := by
            have := Nat.mul_le_mul_left (2 ^ fmt.fracBits) (Nat.pow_le_pow_right (show 0 < 2 by decide) (show exOf fmt m ≤ fmt.maxExp - 1 by omega))
            omega
          have hp := p2_pos fmt.minExp2
          have hx0 : 0 ≤ x := by
            rw [hxm]; simp only [sgnR, Bool.false_eq_true, ↓reduceIte, Rat.one_mul]
            exact Rat.mul_nonneg (Rat.le_of_lt hp) (by exact_mod_cast Nat.zero_le _)
          have hxB : x ≤ B * B := by
            refine Rat.le_trans ?_ hB
            rw [p2_add, p2_add, Rat.mul_assoc, p2_nat, p2_nat, ← Rat.natCast_mul]
            rw [hxm]; simp only [sgnR, Bool.false_eq_true, ↓reduceIte, Rat.one_mul]
            exact Rat.mul_le_mul_of_nonneg_left (by exact_mod_cast hmag') (Rat.le_of_lt hp)
          obtain ⟨r, hr, -⟩ := fpSqrt_near fmt hF m hv hx0 hB0 hxB hBm
          exact fpIsNaN_false fmt _ hr
      · -- negative and not zero: `lt` set; the root is the default NaN.
        have hl : fpLt fmt m 0#fmt.width = true := by
          unfold fpLt; simp [hN, n0, hZ, hm, msb0]
        rw [hl]
        subst hsg
        unfold fpSqrt
        rw [hu]
        by_cases hE : exOf fmt m = fmt.maxExp
        · have hf : frOf fmt m = 0 := by
            rw [hN] at hnan; have := hnan; simp [hE] at this; exact this
          rw [if_pos hE, if_pos hf, hm]; exact hdn
        · rw [if_neg hE, if_neg hx, hm]
          by_cases h0 : exOf fmt m = 0
          · rw [if_pos h0]; exact hdn
          · rw [if_neg h0]; exact hdn


theorem sqrtB32 : p2 (fpFormat32.minExp2 + fpFormat32.fracBits + (fpFormat32.maxExp - 1 : Nat)) ≤
    p2 64 * p2 64 ∧ 2 * p2 64 ≤ maxFin fpFormat32 := by
  constructor
  · rw [← p2_add]; exact p2_mono (by decide)
  · unfold maxFin
    have h2 : (2 : Rat) * p2 64 = p2 65 := by rw [← p2_one, ← p2_add]; rfl
    rw [h2]
    have h1 : (1 : Rat) ≤ ((2 ^ (fpFormat32.fracBits + 1) - 1 : Nat) : Rat) := by
      exact_mod_cast (show 1 ≤ 2 ^ (fpFormat32.fracBits + 1) - 1 by decide)
    have h3 : p2 65 ≤ p2 fpFormat32.maxExp2 := p2_mono (by decide)
    have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (p2_pos fpFormat32.maxExp2))
    rw [Rat.one_mul] at this
    exact Rat.le_trans h3 this

theorem dnan32 : fpIsNaN fpFormat32 (BitVec.ofNat fpFormat32.width fpFormat32.defaultNaN) = true := by decide
theorem dnan64 : fpIsNaN fpFormat64 (BitVec.ofNat fpFormat64.width fpFormat64.defaultNaN) = true := by decide

theorem sqrtB64 : p2 (fpFormat64.minExp2 + fpFormat64.fracBits + (fpFormat64.maxExp - 1 : Nat)) ≤
    p2 512 * p2 512 ∧ 2 * p2 512 ≤ maxFin fpFormat64 := by
  constructor
  · rw [← p2_add]; exact p2_mono (by decide)
  · unfold maxFin
    have h2 : (2 : Rat) * p2 512 = p2 513 := by rw [← p2_one, ← p2_add]; rfl
    rw [h2]
    have h1 : (1 : Rat) ≤ ((2 ^ (fpFormat64.fracBits + 1) - 1 : Nat) : Rat) := by
      exact_mod_cast (show 1 ≤ 2 ^ (fpFormat64.fracBits + 1) - 1 by decide)
    have h3 : p2 513 ≤ p2 fpFormat64.maxExp2 := p2_mono (by decide)
    have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (p2_pos fpFormat64.maxExp2))
    rw [Rat.one_mul] at this
    exact Rat.le_trans h3 this

theorem fpSqrt32_nan (s : Bool) (m : BitVec 32) :
    fpIsNaN fpFormat32 (fpSqrt fpFormat32 .RNE m).1 =
      ((fpCmp fpFormat32 s m 0#32).1.n != (fpCmp fpFormat32 s m 0#32).1.v) :=
  fpSqrt_nan fpFormat32 fmtOk32 (p2 64) (Rat.le_of_lt (p2_pos _)) sqrtB32.1 sqrtB32.2 dnan32 s m

theorem fpSqrt64_nan (s : Bool) (m : BitVec 64) :
    fpIsNaN fpFormat64 (fpSqrt fpFormat64 .RNE m).1 =
      ((fpCmp fpFormat64 s m 0#64).1.n != (fpCmp fpFormat64 s m 0#64).1.v) :=
  fpSqrt_nan fpFormat64 fmtOk64 (p2 512) (Rat.le_of_lt (p2_pos _)) sqrtB64.1 sqrtB64.2 dnan64 s m

end NoCompiler.FP
