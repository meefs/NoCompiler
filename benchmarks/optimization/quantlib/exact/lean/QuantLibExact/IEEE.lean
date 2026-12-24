import NoCompiler.ISA.AArch64.Model.Machine
import Std.Tactic.BVDecide

/-!
# Exact IEEE-754 Bit-Level Lemmas on NoCompiler's Vendored Arm64 Model

These theorems operate directly on `Arm64.fpMul`, `Arm64.fpFma`, `Arm64.fp3Op`,
and `Arm64.simdFpThreeSame` (not on abstract or axiomatized floating-point ops).
They establish:
1. Exact boundary decoupling for the Thomas tridiagonal solver when `u[m-1] = ±0.0`
   and `l[m] = ±0.0`, under the exact runtime guards checked by the AArch64 binary
   (`isFinite64`, `≠ -0.0`).
2. Lane-by-lane bit-exactness of AArch64 NEON `.2d` `fmul` and `fmla` against
   scalar `fmul` and `fmadd`.
-/
namespace QuantLibExact.IEEE

open Arm64

abbrev W := BitVec 64

/-- Matches the AArch64 guard `ubfx tmp, tmp, #52, #11; cmp tmp, #0x7ff; b.eq fail`. -/
def isFinite64 (x : W) : Bool :=
  x.extractLsb' 52 11 != 0x7ff#11

/-- Matches the AArch64 guard `eor tmp, tmp, #0x8000000000000000; cbz tmp, fail`. -/
def notNegZero64 (x : W) : Bool :=
  x != 0x8000000000000000#64

/-- Matches the AArch64 guard `fcmp d, #0.0; b.ne fail`. -/
def isZero64 (x : W) : Bool :=
  fpIsZero fpFormat64 x

private theorem fpAbs64_eq (x : W) : fpAbs fpFormat64 x = x &&& 0x7fffffffffffffff#64 := rfl
private theorem fpNeg64_eq (x : W) : fpNeg fpFormat64 x = x ^^^ 0x8000000000000000#64 := rfl

private theorem finite_not_nan {x : W} (h : isFinite64 x = true) :
    fpIsNaN fpFormat64 x = false := by
  change decide (0x7ff0000000000000#64 < (x &&& 0x7fffffffffffffff#64)) = false
  unfold isFinite64 at h
  bv_decide

private theorem finite_not_snan {x : W} (h : isFinite64 x = true) :
    fpIsSignalingNaN fpFormat64 x = false := by
  unfold fpIsSignalingNaN
  rw [finite_not_nan h]
  rfl

private theorem finite_not_inf {x : W} (h : isFinite64 x = true) :
    fpIsInf fpFormat64 x = false := by
  change ((x &&& 0x7fffffffffffffff#64) == 0x7ff0000000000000#64) = false
  unfold isFinite64 at h
  bv_decide

private theorem zero_is_finite {x : W} (h : isZero64 x = true) :
    isFinite64 x = true := by
  change ((x &&& 0x7fffffffffffffff#64) == 0#64) = true at h
  unfold isFinite64
  bv_decide

private theorem zero_not_neg_zero_msb {x : W}
    (hz : isZero64 x = true) (hnz : notNegZero64 x = true) :
    x = 0#64 := by
  change ((x &&& 0x7fffffffffffffff#64) == 0#64) = true at hz
  unfold notNegZero64 at hnz
  bv_decide

private theorem fpNeg_finite {x : W} (h : isFinite64 x = true) :
    isFinite64 (fpNeg fpFormat64 x) = true := by
  rw [fpNeg64_eq]
  unfold isFinite64 at *
  bv_decide

private theorem fpNeg_zero {x : W} (h : isZero64 x = true) :
    isZero64 (fpNeg fpFormat64 x) = true := by
  rw [fpNeg64_eq]
  change ((x &&& 0x7fffffffffffffff#64) == 0#64) = true at h
  change (((x ^^^ 0x8000000000000000#64) &&& 0x7fffffffffffffff#64) == 0#64) = true
  bv_decide

private theorem unpack_finite_not_inf_nan {x : W} (h : isFinite64 x = true) :
    (∀ s, fpFormat64.unpackFp x ≠ .nan s) ∧ (∀ s, fpFormat64.unpackFp x ≠ .inf s) := by
  have h1 : x.extractLsb' 52 11 ≠ 0x7ff#11 := by
    unfold isFinite64 at h; simpa using h
  have hExp : (fpFormat64.unpackRaw x.toNat).2.1 ≠ fpFormat64.maxExp := by
    intro heq
    apply h1
    apply BitVec.eq_of_toNat_eq
    have hex : (x.extractLsb' 52 11).toNat = (x.toNat >>> 52) % 2048 := by
      simp [BitVec.extractLsb']
    have hand : (x.toNat >>> 52) &&& 2047 = (x.toNat >>> 52) % 2048 :=
      Nat.and_two_pow_sub_one_eq_mod (x.toNat >>> 52) 11
    have hraw : (fpFormat64.unpackRaw x.toNat).2.1 = (x.toNat >>> 52) &&& 2047 := rfl
    have hmax : fpFormat64.maxExp = 2047 := by decide
    have hlit : (0x7ff#11 : BitVec 11).toNat = 2047 := by decide
    omega
  constructor
  · intro s hu
    unfold FpFormat.unpackFp at hu
    simp only [beq_iff_eq] at hu
    split at hu
    · exact hExp ‹_›
    · split at hu <;> cases hu
  · intro s hu
    unfold FpFormat.unpackFp at hu
    simp only [beq_iff_eq] at hu
    split at hu
    · exact hExp ‹_›
    · split at hu <;> cases hu

private theorem unpack_zero_is_zero {x : W} (h : isZero64 x = true) :
    fpFormat64.unpackFp x = .zero x.msb := by
  have hcases : x = 0#64 ∨ x = 0x8000000000000000#64 := by
    change ((x &&& 0x7fffffffffffffff#64) == 0#64) = true at h
    bv_decide
  rcases hcases with rfl | rfl <;> decide

private theorem processNaNs2_none_of_finite {a b : W}
    (ha : isFinite64 a = true) (hb : isFinite64 b = true) :
    processNaNs2 fpFormat64 a b = none := by
  unfold processNaNs2
  obtain ⟨hna, _⟩ := unpack_finite_not_inf_nan ha
  obtain ⟨hnb, _⟩ := unpack_finite_not_inf_nan hb
  cases hua : fpFormat64.unpackFp a with
  | nan s => exact absurd hua (hna s)
  | _ =>
    cases hub : fpFormat64.unpackFp b with
    | nan s => exact absurd hub (hnb s)
    | _ => rfl

private theorem packZero_isZero (b : Bool) :
    isZero64 (BitVec.ofNat fpFormat64.width (fpFormat64.packZero b)) = true := by
  cases b <;> decide

private theorem packZero_false :
    BitVec.ofNat fpFormat64.width (fpFormat64.packZero false) = 0#64 := rfl

/-- Multiplying any finite double by `±0.0` produces `±0.0` (with zero FPSR flags). -/
theorem fpMul_zero_right (a z : W) (ha : isFinite64 a = true) (hz : isZero64 z = true) :
    isZero64 (fpMul fpFormat64 .RNE a z).1 = true ∧ (fpMul fpFormat64 .RNE a z).2 = 0#32 := by
  unfold fpMul
  rw [processNaNs2_none_of_finite ha (zero_is_finite hz)]
  rw [unpack_zero_is_zero hz]
  obtain ⟨hnan, hinf⟩ := unpack_finite_not_inf_nan ha
  cases hu : fpFormat64.unpackFp a with
  | nan s => exact absurd hu (hnan s)
  | inf s => exact absurd hu (hinf s)
  | zero s => exact ⟨packZero_isZero _, rfl⟩
  | finite s sig e => exact ⟨packZero_isZero _, rfl⟩

/-- Multiplying `±0.0` by any finite double produces `±0.0` (with zero FPSR flags). -/
theorem fpMul_zero_left (z b : W) (hz : isZero64 z = true) (hb : isFinite64 b = true) :
    isZero64 (fpMul fpFormat64 .RNE z b).1 = true ∧ (fpMul fpFormat64 .RNE z b).2 = 0#32 := by
  unfold fpMul
  rw [processNaNs2_none_of_finite (zero_is_finite hz) hb]
  rw [unpack_zero_is_zero hz]
  obtain ⟨hnan, hinf⟩ := unpack_finite_not_inf_nan hb
  cases hu : fpFormat64.unpackFp b with
  | nan s => exact absurd hu (hnan s)
  | inf s => exact absurd hu (hinf s)
  | zero s => exact ⟨packZero_isZero _, rfl⟩
  | finite s sig e => exact ⟨packZero_isZero _, rfl⟩

/-- Exact IEEE-754 FMA cancellation with zero product:
    If `addend`, `x`, `y` are finite, `addend ≠ -0.0`, and `x = ±0.0 ∨ y = ±0.0`,
    then `fpFma fpFormat64 .RNE addend x y = (addend, 0#32)` bit-for-bit! -/
theorem fpFma_zero_product (addend x y : W)
    (ha : isFinite64 addend = true) (hanz : notNegZero64 addend = true)
    (hx : isFinite64 x = true) (hy : isFinite64 y = true)
    (hz : isZero64 x = true ∨ isZero64 y = true) :
    fpFma fpFormat64 .RNE addend x y = (addend, 0#32) := by
  unfold fpFma
  have hzOr : (fpIsZero fpFormat64 x || fpIsZero fpFormat64 y) = true := by
    rcases hz with h | h <;> simp [isZero64] at h <;> simp [h]
  simp only [finite_not_snan ha, finite_not_snan hx, finite_not_snan hy,
    finite_not_nan ha, finite_not_nan hx, finite_not_nan hy,
    finite_not_inf ha, finite_not_inf hx, finite_not_inf hy,
    hzOr, Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  cases haz : fpIsZero fpFormat64 addend with
  | false => rfl
  | true =>
    have ha0 : addend = 0#64 := zero_not_neg_zero_msb haz hanz
    subst ha0
    simp only [↓reduceIte]
    generalize (@BitVec.msb fpFormat64.width x != @BitVec.msb fpFormat64.width y) = b
    cases b <;> rfl

/-- Exact Thomas forward-step boundary decoupling on `Arm64` IEEE-754 doubles:
    At a decoupled boundary `m` (`uPrev = ±0.0`, `lCurr = ±0.0`), with finite `a`,
    finite `dCurr ≠ -0.0`, finite `rCurr ≠ -0.0`, and finite incoming `prevBeta`, `prevRes`,
    both the new pivot `beta` and the new forward value `res` are bit-for-bit identical
    to starting a fresh Thomas sweep at `m`! -/
theorem thomas_forward_decouple (a b uPrev lCurr dCurr rCurr prevBeta prevRes : W)
    (ha : isFinite64 a = true)
    (hu : isZero64 uPrev = true)
    (hl : isZero64 lCurr = true)
    (hd : isFinite64 dCurr = true) (hdnz : notNegZero64 dCurr = true)
    (hr : isFinite64 rCurr = true) (hrnz : notNegZero64 rCurr = true)
    (hbPrev : isFinite64 prevBeta = true)
    (hrPrev : isFinite64 prevRes = true) :
    let t := fpMul64 prevBeta (fpMul64 uPrev a)
    let sub := (fp3Op fpFormat64 false true t lCurr dCurr).1
    let denom := (fp3Op fpFormat64 false false a sub b).1
    let beta := fpDiv64 0x3ff0000000000000#64 denom
    let na := fpNeg fpFormat64 a
    let nl := fpMul64 lCurr na
    let rhs := (fp3Op fpFormat64 false false nl prevRes rCurr).1
    let res := fpMul64 beta rhs
    -- Exact decoupling:
    isZero64 t = true ∧
    sub = dCurr ∧
    denom = (fp3Op fpFormat64 false false a dCurr b).1 ∧
    beta = fpDiv64 0x3ff0000000000000#64 (fp3Op fpFormat64 false false a dCurr b).1 ∧
    rhs = rCurr ∧
    res = fpMul64 (fpDiv64 0x3ff0000000000000#64 (fp3Op fpFormat64 false false a dCurr b).1) rCurr := by
  have hau : isZero64 (fpMul64 uPrev a) = true := (fpMul_zero_left uPrev a hu ha).1
  have ht : isZero64 (fpMul64 prevBeta (fpMul64 uPrev a)) = true :=
    (fpMul_zero_right prevBeta (fpMul64 uPrev a) hbPrev hau).1
  have hsub : (fp3Op fpFormat64 false true (fpMul64 prevBeta (fpMul64 uPrev a)) lCurr dCurr).1 = dCurr := by
    unfold fp3Op
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.bne_true, Bool.not_false]
    have h := fpFma_zero_product dCurr (fpNeg fpFormat64 (fpMul64 prevBeta (fpMul64 uPrev a))) lCurr
      hd hdnz (fpNeg_finite (zero_is_finite ht)) (zero_is_finite hl) (Or.inr hl)
    exact congrArg Prod.fst h
  have hnl : isZero64 (fpMul64 lCurr (fpNeg fpFormat64 a)) = true :=
    (fpMul_zero_left lCurr (fpNeg fpFormat64 a) hl (fpNeg_finite ha)).1
  have hrhs : (fp3Op fpFormat64 false false (fpMul64 lCurr (fpNeg fpFormat64 a)) prevRes rCurr).1 = rCurr := by
    unfold fp3Op
    simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
    have h := fpFma_zero_product rCurr (fpMul64 lCurr (fpNeg fpFormat64 a)) prevRes
      hr hrnz (zero_is_finite hnl) hrPrev (Or.inl hnl)
    exact congrArg Prod.fst h
  refine ⟨ht, hsub, ?_, ?_, hrhs, ?_⟩
  · rw [hsub]
  · rw [hsub]
  · rw [hsub, hrhs]

/-- Exact Thomas backward-step boundary decoupling on `Arm64` IEEE-754 doubles:
    If `t = ±0.0`, `nextRes` is finite, and `curRes` is finite `≠ -0.0`,
    then `fmsub t nextRes curRes = curRes` bit-for-bit! -/
theorem thomas_backward_decouple (t nextRes curRes : W)
    (ht : isZero64 t = true)
    (hn : isFinite64 nextRes = true)
    (hc : isFinite64 curRes = true) (hcnz : notNegZero64 curRes = true) :
    (fp3Op fpFormat64 false true t nextRes curRes).1 = curRes := by
  unfold fp3Op
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.bne_true, Bool.not_false]
  exact congrArg Prod.fst
    (fpFma_zero_product curRes (fpNeg fpFormat64 t) nextRes hc hcnz
      (fpNeg_finite (zero_is_finite ht)) hn (Or.inl (fpNeg_zero ht)))

private theorem pack2d_lo (a b : W) :
    (BitVec.zeroExtend 128 a <<< 0 ||| BitVec.zeroExtend 128 b <<< 64).extractLsb' 0 64 = a := by
  bv_decide

private theorem pack2d_hi (a b : W) :
    (BitVec.zeroExtend 128 a <<< 0 ||| BitVec.zeroExtend 128 b <<< 64).extractLsb' 64 64 = b := by
  bv_decide

private theorem getLane64_0 (v : BitVec 128) :
    BitVec.truncate 64 (getSimdLane v 64 0) = v.extractLsb' 0 64 := by
  unfold getSimdLane; bv_decide

private theorem getLane64_1 (v : BitVec 128) :
    BitVec.truncate 64 (getSimdLane v 64 1) = v.extractLsb' 64 64 := by
  unfold getSimdLane; bv_decide

private theorem genSimdLanes_2d (f : Nat → BitVec 128) :
    genSimdLanes true 64 f =
      ((f 0 &&& 0xffffffffffffffff#128) <<< 0 ||| (f 1 &&& 0xffffffffffffffff#128) <<< 64) := by
  unfold genSimdLanes
  simp only [↓reduceIte, show 128 / 64 = 2 by decide, Id.run_pure, Id.run_bind,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, List.range'_succ, List.range'_zero,
    List.forIn_cons, List.forIn_nil, Nat.zero_add]
  generalize f 0 = a
  generalize f 1 = b
  bv_decide

private theorem mask64_zext (x : W) :
    (BitVec.zeroExtend 128 x &&& 0xffffffffffffffff#128) = BitVec.zeroExtend 128 x := by
  bv_decide

/-- NEON `.2d` `fmul` computes the exact scalar `fpMul64` on both 64-bit lanes. -/
theorem simd_fmul2d_exact (vn vm : BitVec 128) :
    let r := (simdFpThreeSame true true 1#2 0b11011#5 0#128 vn vm).1
    r.extractLsb' 0 64 = fpMul64 (vn.extractLsb' 0 64) (vm.extractLsb' 0 64) ∧
    r.extractLsb' 64 64 = fpMul64 (vn.extractLsb' 64 64) (vm.extractLsb' 64 64) := by
  simp only [simdFpThreeSame, simdFp2Lane, show (0b11011#5 == 0b11001#5) = false by decide,
    show (0b11011#5 == 0b11011#5) = true by decide,
    show ((1#2 : BitVec 2).getLsbD 0) = true by decide,
    Bool.false_eq_true, ↓reduceIte, genSimdLanes_2d, mask64_zext, getLane64_0, getLane64_1,
    pack2d_lo, pack2d_hi]
  exact ⟨rfl, rfl⟩

/-- NEON `.2d` `fmla` computes the exact scalar `fmadd` (`fpFma64`) on both 64-bit lanes. -/
theorem simd_fmla2d_exact (vd vn vm : BitVec 128) :
    let r := (simdFpThreeSame true false 1#2 0b11001#5 vd vn vm).1
    r.extractLsb' 0 64 = fpFma64 (vd.extractLsb' 0 64) (vn.extractLsb' 0 64) (vm.extractLsb' 0 64) ∧
    r.extractLsb' 64 64 = fpFma64 (vd.extractLsb' 64 64) (vn.extractLsb' 64 64) (vm.extractLsb' 64 64) := by
  simp only [simdFpThreeSame, simdFp3Lane, show (0b11001#5 == 0b11001#5) = true by decide,
    show ((1#2 : BitVec 2).getLsbD 0) = true by decide,
    show ((1#2 : BitVec 2).getLsbD 1) = false by decide,
    ↓reduceIte, genSimdLanes_2d, mask64_zext, getLane64_0, getLane64_1,
    pack2d_lo, pack2d_hi]
  exact ⟨rfl, rfl⟩

#print axioms thomas_forward_decouple
#print axioms thomas_backward_decouple
#print axioms simd_fmul2d_exact
#print axioms simd_fmla2d_exact

end QuantLibExact.IEEE
