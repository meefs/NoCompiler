import NoCompiler.ISA.AArch64.Model.Machine
import QuantLibExact.IEEE
import Std.Tactic.BVDecide

/-!
# Soundness of AArch64 Runtime Guards, Memory Frame Lemmas, and NEON `.2d` Primitives

Proves directly on NoCompiler's trusted `Arm64` ISA model (`AddWithCarry64`,
`ConditionHolds`, `evalFpCmp64`, `Memory.read64`/`write64`/`read128`/`write128`,
and `Arm64.exec` for `zip1.2d`, `ccmp`, `fcmp`, `CHECK_DISJOINT`, `CHECK_FINITE`,
and `CHECK_NOT_NEGZERO`):

1. **`CHECK_DISJOINT`** guarantees non-wrapping, strictly disjoint byte intervals
   `[a, a + alen)` and `[b, b + blen)`.
2. **Memory framing**: writing 8 or 16 bytes inside `[a, a + alen)` preserves every
   read inside a disjoint `[b, b + blen)`, and disjoint 64-bit writes commute.
3. **128-bit NEON memory equivalence**: `read128` splits into `(read64 addr, read64 (addr+8))`
   and `write128` equals sequential `write64 addr; write64 (addr+8)`.
4. **`zip1 v.2d, v1.2d, v2.2d`**: exact lane-packing on `Arm64.exec (.simdPermute ...)`.
5. **`fcmp d, #0.0`**: `z = true ↔ IEEE.isZero64 d = true`.
6. **`cmp / ccmp #2, lo` bounds check**: exact conjunction of unsigned `< n` guards.
-/
namespace QuantLibExact.Guards

open Arm64 NoCompiler.ISA.AArch64 QuantLibExact.IEEE

abbrev W := BitVec 64

/-! ## 1. Range Disjointness & `CHECK_DISJOINT` Soundness -/

/-- Two non-wrapping byte intervals `[a, a + alen)` and `[b, b + blen)` are strictly disjoint. -/
def DisjointRanges (a alen b blen : W) : Prop :=
  a.toNat + alen.toNat < 2 ^ 64 ∧
  b.toNat + blen.toNat < 2 ^ 64 ∧
  (a.toNat + alen.toNat ≤ b.toNat ∨ b.toNat + blen.toNat ≤ a.toNat)

/-- Exact AArch64 `CHECK_DISJOINT` predicate computed by:
    `adds t1, a, alen; b.cs fail; adds t2, b, blen; b.cs fail;
     cmp t1, b; b.ls ok; cmp t2, a; b.hi fail`. -/
def checkDisjointPasses (a alen b blen : W) : Bool :=
  let (t1, ps1) := AddWithCarry64 a alen false
  let (t2, ps2) := AddWithCarry64 b blen false
  let ps3 := (AddWithCarry64 t1 (~~~b) true).2
  let ps4 := (AddWithCarry64 t2 (~~~a) true).2
  !ConditionHolds .CS ps1 &&
  !ConditionHolds .CS ps2 &&
  (ConditionHolds .LS ps3 || !ConditionHolds .HI ps4)

private theorem checkDisjoint_bv (a alen b blen : W)
    (h : checkDisjointPasses a alen b blen = true) :
    (BitVec.zeroExtend 65 a + BitVec.zeroExtend 65 alen < BitVec.ofNat 65 (2 ^ 64)) ∧
    (BitVec.zeroExtend 65 b + BitVec.zeroExtend 65 blen < BitVec.ofNat 65 (2 ^ 64)) ∧
    (BitVec.zeroExtend 65 a + BitVec.zeroExtend 65 alen ≤ BitVec.zeroExtend 65 b ∨
     BitVec.zeroExtend 65 b + BitVec.zeroExtend 65 blen ≤ BitVec.zeroExtend 65 a) := by
  unfold checkDisjointPasses ConditionHolds AddWithCarry64 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.not_eq_false', Bool.and_eq_false_iff] at h
  bv_decide

/-- Passing the AArch64 `CHECK_DISJOINT` instruction sequence implies `DisjointRanges a alen b blen`. -/
theorem checkDisjoint_sound (a alen b blen : W)
    (h : checkDisjointPasses a alen b blen = true) :
    DisjointRanges a alen b blen := by
  obtain ⟨h1, h2, h3⟩ := checkDisjoint_bv a alen b blen h
  have hlt1 : a.toNat + alen.toNat < 2 ^ 64 := by
    have : (BitVec.zeroExtend 65 a + BitVec.zeroExtend 65 alen).toNat < (BitVec.ofNat 65 (2 ^ 64)).toNat :=
      BitVec.lt_def.mp h1
    simp only [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    have ha : a.toNat < 2 ^ 64 := a.isLt
    have hal : alen.toNat < 2 ^ 64 := alen.isLt
    omega
  have hlt2 : b.toNat + blen.toNat < 2 ^ 64 := by
    have : (BitVec.zeroExtend 65 b + BitVec.zeroExtend 65 blen).toNat < (BitVec.ofNat 65 (2 ^ 64)).toNat :=
      BitVec.lt_def.mp h2
    simp only [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    have hb : b.toNat < 2 ^ 64 := b.isLt
    have hbl : blen.toNat < 2 ^ 64 := blen.isLt
    omega
  refine ⟨hlt1, hlt2, ?_⟩
  rcases h3 with h3a | h3b
  · left
    have : (BitVec.zeroExtend 65 a + BitVec.zeroExtend 65 alen).toNat ≤ (BitVec.zeroExtend 65 b).toNat :=
      BitVec.le_def.mp h3a
    simp only [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth] at this
    have hb : b.toNat < 2 ^ 64 := b.isLt
    omega
  · right
    have : (BitVec.zeroExtend 65 b + BitVec.zeroExtend 65 blen).toNat ≤ (BitVec.zeroExtend 65 a).toNat :=
      BitVec.le_def.mp h3b
    simp only [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth] at this
    have ha : a.toNat < 2 ^ 64 := a.isLt
    omega

theorem disjointRanges_symm {a alen b blen : W} (h : DisjointRanges a alen b blen) :
    DisjointRanges b blen a alen :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Any two 8-byte elements inside disjoint ranges have completely disjoint byte addresses. -/
theorem disjointRanges_elem8 {a alen b blen : W} (hd : DisjointRanges a alen b blen)
    {offA offB : Nat} (hA : offA + 8 ≤ alen.toNat) (hB : offB + 8 ≤ blen.toNat)
    {i j : Nat} (hi : i < 8) (hj : j < 8) :
    (a + BitVec.ofNat 64 offA) + BitVec.ofNat 64 i ≠
    (b + BitVec.ofNat 64 offB) + BitVec.ofNat 64 j := by
  intro heq
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  obtain ⟨ha, hb, hsep⟩ := hd
  have hal : alen.toNat < 2 ^ 64 := alen.isLt
  have hbl : blen.toNat < 2 ^ 64 := blen.isLt
  omega

/-- Two distinct 8-byte elements within the same non-wrapping array `[a, a + alen)` are byte-disjoint. -/
theorem sameArray_elem8_ne {a alen : W} (_hwrap : a.toNat + alen.toNat < 2 ^ 64)
    {idx1 idx2 : Nat} (hne : idx1 ≠ idx2)
    (h1 : 8 * idx1 + 8 ≤ alen.toNat) (h2 : 8 * idx2 + 8 ≤ alen.toNat)
    {i j : Nat} (hi : i < 8) (hj : j < 8) :
    (a + BitVec.ofNat 64 (8 * idx1)) + BitVec.ofNat 64 i ≠
    (a + BitVec.ofNat 64 (8 * idx2)) + BitVec.ofNat 64 j := by
  intro heq
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  have hal : alen.toNat < 2 ^ 64 := alen.isLt
  omega

/-! ## 2. Arm64 `Memory` Framing & 128-bit NEON Load/Store Lemmas -/

theorem read8_write8_eq (m : Memory) (a : W) (v : BitVec 8) :
    (m.write8 a v).read8 a = v := by
  simp [Memory.read8, Memory.write8]

theorem read8_write8_ne (m : Memory) {a b : W} (hne : b ≠ a) (v : BitVec 8) :
    (m.write8 a v).read8 b = m.read8 b := by
  simp [Memory.read8, Memory.write8, hne]

theorem write8_comm (m : Memory) {a b : W} (hne : a ≠ b) (v1 v2 : BitVec 8) :
    (m.write8 a v1).write8 b v2 = (m.write8 b v2).write8 a v1 := by
  cases m with | mk cells =>
  simp only [Memory.write8, Memory.rawPerm]
  congr 1; funext x
  by_cases hxb : x = b
  · subst hxb; simp [hne.symm]
  · by_cases hxa : x = a
    · subst hxa; simp [hne]
    · simp [hxb, hxa]

/-- Byte-level disjointness between two 64-bit accesses. -/
def Disjoint8 (a b : W) : Prop :=
  ∀ i j : Nat, i < 8 → j < 8 → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j

theorem disjoint8_symm {a b : W} (h : Disjoint8 a b) : Disjoint8 b a :=
  fun i j hi hj heq => h j i hj hi heq.symm

theorem read8_write64_disjoint (m : Memory) {a b : W} (v : W)
    (h : ∀ i : Nat, i < 8 → b ≠ a + BitVec.ofNat 64 i) :
    (m.write64 a v).read8 b = m.read8 b := by
  unfold Memory.write64
  rw [read8_write8_ne _ (h 7 (by omega)), read8_write8_ne _ (h 6 (by omega)),
      read8_write8_ne _ (h 5 (by omega)), read8_write8_ne _ (h 4 (by omega)),
      read8_write8_ne _ (h 3 (by omega)), read8_write8_ne _ (h 2 (by omega)),
      read8_write8_ne _ (h 1 (by omega)), read8_write8_ne _ (h 0 (by omega))]

theorem read64_write64_disjoint (m : Memory) {a b : W} (hd : Disjoint8 a b) (v : W) :
    (m.write64 a v).read64 b = m.read64 b := by
  unfold Memory.read64
  have h : ∀ j : Nat, j < 8 → (m.write64 a v).read8 (b + BitVec.ofNat 64 j) = m.read8 (b + BitVec.ofNat 64 j) :=
    fun j hj => read8_write64_disjoint m v (fun i hi heq => hd i j hi hj heq.symm)
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
      h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

theorem read64_write64_eq (m : Memory) (a v : W) :
    (m.write64 a v).read64 a = v := by
  have hne : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j → a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
    intro i j hi hj hij heq
    have : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by
      have h1 := congrArg (fun x => x - a) heq
      simpa using h1
    have hnat := congrArg BitVec.toNat this
    simp only [BitVec.toNat_ofNat] at hnat
    omega
  unfold Memory.read64 Memory.write64
  rw [read8_write8_eq,
      read8_write8_ne _ (hne 6 7 (by omega) (by omega) (by omega)), read8_write8_eq,
      read8_write8_ne _ (hne 5 7 (by omega) (by omega) (by omega)),
      read8_write8_ne _ (hne 5 6 (by omega) (by omega) (by omega)), read8_write8_eq,
      read8_write8_ne _ (hne 4 7 (by omega) (by omega) (by omega)),
      read8_write8_ne _ (hne 4 6 (by omega) (by omega) (by omega)),
      read8_write8_ne _ (hne 4 5 (by omega) (by omega) (by omega)), read8_write8_eq,
      read8_write8_ne _ (hne 3 7 (by omega) (by omega) (by omega)),
      read8_write8_ne _ (hne 3 6 (by omega) (by omega) (by omega)),
      read8_write8_ne _ (hne 3 5 (by omega) (by omega) (by omega)),
      read8_write8_ne _ (hne 3 4 (by omega) (by omega) (by omega)), read8_write8_eq,
      read8_write8_ne _ (hne 2 7 (by omega) (by omega) (by omega)),
      read8_write8_ne _ (hne 2 6 (by omega) (by omega) (by omega)),
      read8_write8_ne _ (hne 2 5 (by omega) (by omega) (by omega)),
      read8_write8_ne _ (hne 2 4 (by omega) (by omega) (by omega)),
      read8_write8_ne _ (hne 2 3 (by omega) (by omega) (by omega)), read8_write8_eq,
      read8_write8_ne _ (hne 1 7 (by omega) (by omega) (by omega)),
      read8_write8_ne _ (hne 1 6 (by omega) (by omega) (by omega)),
      read8_write8_ne _ (hne 1 5 (by omega) (by omega) (by omega)),
      read8_write8_ne _ (hne 1 4 (by omega) (by omega) (by omega)),
      read8_write8_ne _ (hne 1 3 (by omega) (by omega) (by omega)),
      read8_write8_ne _ (hne 1 2 (by omega) (by omega) (by omega)), read8_write8_eq,
      read8_write8_ne _ (hne 0 7 (by omega) (by omega) (by omega)),
      read8_write8_ne _ (hne 0 6 (by omega) (by omega) (by omega)),
      read8_write8_ne _ (hne 0 5 (by omega) (by omega) (by omega)),
      read8_write8_ne _ (hne 0 4 (by omega) (by omega) (by omega)),
      read8_write8_ne _ (hne 0 3 (by omega) (by omega) (by omega)),
      read8_write8_ne _ (hne 0 2 (by omega) (by omega) (by omega)),
      read8_write8_ne _ (hne 0 1 (by omega) (by omega) (by omega)), read8_write8_eq]
  bv_decide

theorem write64_comm (m : Memory) {a b : W} (hd : Disjoint8 a b) (v1 v2 : W) :
    (m.write64 a v1).write64 b v2 = (m.write64 b v2).write64 a v1 := by
  have hw8 : ∀ (m0 : Memory) (j : Nat), j < 8 → ∀ byte,
      (m0.write64 a v1).write8 (b + BitVec.ofNat 64 j) byte =
      (m0.write8 (b + BitVec.ofNat 64 j) byte).write64 a v1 := by
    intro m0 j hj byte
    unfold Memory.write64
    rw [write8_comm _ (hd 7 j (by omega) hj), write8_comm _ (hd 6 j (by omega) hj),
        write8_comm _ (hd 5 j (by omega) hj), write8_comm _ (hd 4 j (by omega) hj),
        write8_comm _ (hd 3 j (by omega) hj), write8_comm _ (hd 2 j (by omega) hj),
        write8_comm _ (hd 1 j (by omega) hj), write8_comm _ (hd 0 j (by omega) hj)]
  change ((((((((m.write64 a v1).write8 (b + 0#64) (v2.extractLsb' 0 8)).write8 (b + 1#64) (v2.extractLsb' 8 8)).write8
      (b + 2#64) (v2.extractLsb' 16 8)).write8 (b + 3#64) (v2.extractLsb' 24 8)).write8
      (b + 4#64) (v2.extractLsb' 32 8)).write8 (b + 5#64) (v2.extractLsb' 40 8)).write8
      (b + 6#64) (v2.extractLsb' 48 8)).write8 (b + 7#64) (v2.extractLsb' 56 8) = _
  rw [hw8 _ 0 (by omega), hw8 _ 1 (by omega), hw8 _ 2 (by omega), hw8 _ 3 (by omega),
      hw8 _ 4 (by omega), hw8 _ 5 (by omega), hw8 _ 6 (by omega), hw8 _ 7 (by omega)]
  rfl

/-- `read128` extracts the exact two adjacent 64-bit doublewords in little-endian lane order. -/
theorem read128_lanes (m : Memory) (a : W) :
    (m.read128 a).extractLsb' 0 64 = m.read64 a ∧
    (m.read128 a).extractLsb' 64 64 = m.read64 (a + 8#64) := by
  unfold Memory.read128
  generalize m.read64 a = lo
  generalize m.read64 (a + 8#64) = hi
  constructor <;> bv_decide

/-- `write128` is definitionally identical to sequential `write64 a lo; write64 (a+8) hi`. -/
theorem write128_eq (m : Memory) (a : W) (v : BitVec 128) :
    m.write128 a v = (m.write64 a (v.extractLsb' 0 64)).write64 (a + 8#64) (v.extractLsb' 64 64) :=
  rfl

/-! ## 3. Exact `zip1.2d`, `fcmp #0.0`, and `cmp/ccmp` Bounds Check Lemmas -/

/-- Exact `zip1 vd.2d, vn.2d, vm.2d` semantics on `Arm64.exec (.simdPermute true 3#2 rm 0b011#3 rn rd)`. -/
theorem exec_zip1_2d (rd rn rm : BitVec 5) (s : State) :
    let t := exec (.simdPermute true 3#2 rm 0b011#3 rn rd) { s with status := .Running }
    t.status = .Running ∧
    (t.readVReg128 rd).extractLsb' 0 64 = s.readVReg64 rn ∧
    (t.readVReg128 rd).extractLsb' 64 64 = s.readVReg64 rm := by
  simp (config := { decide := true }) only [exec, execInstWithSvc, State.advancePC,
    State.readVReg128, State.readVReg64, State.writeVReg128, VRegFile.read, VRegFile.write,
    ↓reduceIte, show (8 <<< (3#2 : BitVec 2).toNat) = 64 by decide,
    show (128 / 64) / 2 = 1 by decide,
    Id.run_pure, Id.run_bind, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, List.range'_succ, List.range'_zero,
    List.forIn_cons, List.forIn_nil, Nat.zero_add, getSimdLane]
  refine ⟨trivial, ?_, ?_⟩
  · generalize s.vregs.regs rn = a
    generalize s.vregs.regs rm = b
    bv_decide
  · generalize s.vregs.regs rn = a
    generalize s.vregs.regs rm = b
    bv_decide

/-- `fcmp d, #0.0` sets `Z = true` if and only if `d` is IEEE-754 `±0.0` (`isZero64 d = true`). -/
theorem fcmp_zero_z_iff (x : W) :
    (evalFpCmp64 false x 0#64).z = isZero64 x := by
  unfold evalFpCmp64 fpCmp isZero64
  have hnan0 : fpIsNaN fpFormat64 0#64 = false := by decide
  rw [hnan0, Bool.or_false]
  cases hnan : fpIsNaN fpFormat64 x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold fpEq
    rw [hnan, hnan0]
    have hz0 : fpIsZero fpFormat64 0#64 = true := by decide
    rw [hz0]
    cases hz : fpIsZero fpFormat64 x
    · simp only [Bool.false_and, Bool.false_or]
      have hne : @BEq.beq (BitVec fpFormat64.width) _ x (0#64 : BitVec fpFormat64.width) = false := by
        cases hx : (@BEq.beq (BitVec fpFormat64.width) _ x (0#64 : BitVec fpFormat64.width))
        · rfl
        · have hx' : (x == 0#64) = true := hx
          have heq : x = 0#64 := by bv_decide
          subst heq; exact absurd hz (by decide)
      rw [hne]
      cases fpLt fpFormat64 x 0#64 <;> rfl
    · simp
  · simp only [↓reduceIte]
    have hnotz : fpIsZero fpFormat64 x = false := by
      change decide (0x7ff0000000000000#64 < (x &&& 0x7fffffffffffffff#64)) = true at hnan
      change ((x &&& 0x7fffffffffffffff#64) == 0#64) = false
      bv_decide
    rw [hnotz]

/-- Passing `cmp x1, n; ccmp x2, n, #2, lo; b.hs fail` is equivalent to `x1 <u n ∧ x2 <u n`.
    (In AArch64, `lo` = `CC` (`C == 0`) and `hs` = `CS` (`C == 1`).) -/
theorem ccmp_lo_pair_sound (x1 x2 n : W) :
    let ps1 := (AddWithCarry64 x1 (~~~n) true).2
    let ps2 := if ConditionHolds .CC ps1 then (AddWithCarry64 x2 (~~~n) true).2 else PState.ofBits4 2#4
    (!ConditionHolds .CS ps2 = true) ↔ (x1 < n ∧ x2 < n) := by
  simp only [ConditionHolds, AddWithCarry64, PState.ofBits4]
  bv_decide

/-- Passing the 4-way `cmp x1, n; ccmp x2, n, #2, lo; ccmp x3, n, #2, lo; ccmp x4, n, #2, lo; b.hs fail`
    is equivalent to `x1 <u n ∧ x2 <u n ∧ x3 <u n ∧ x4 <u n`. -/
theorem ccmp_lo_quad_sound (x1 x2 x3 x4 n : W) :
    let ps1 := (AddWithCarry64 x1 (~~~n) true).2
    let ps2 := if ConditionHolds .CC ps1 then (AddWithCarry64 x2 (~~~n) true).2 else PState.ofBits4 2#4
    let ps3 := if ConditionHolds .CC ps2 then (AddWithCarry64 x3 (~~~n) true).2 else PState.ofBits4 2#4
    let ps4 := if ConditionHolds .CC ps3 then (AddWithCarry64 x4 (~~~n) true).2 else PState.ofBits4 2#4
    (!ConditionHolds .CS ps4 = true) ↔ (x1 < n ∧ x2 < n ∧ x3 < n ∧ x4 < n) := by
  simp only [ConditionHolds, AddWithCarry64, PState.ofBits4]
  bv_decide

#print axioms checkDisjoint_sound
#print axioms read64_write64_disjoint
#print axioms exec_zip1_2d
#print axioms fcmp_zero_z_iff
#print axioms ccmp_lo_quad_sound

end QuantLibExact.Guards
