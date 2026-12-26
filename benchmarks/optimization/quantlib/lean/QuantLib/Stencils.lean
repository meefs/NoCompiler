import NoCompiler.ISA.AArch64.Model.Machine
import QuantLib.IEEE
import QuantLib.Guards

/-!
# Formal Bit-Exact Equivalence Proofs for NEON `.2d` Stencil Kernels

Proves directly on NoCompiler's trusted `Arm64` IEEE-754 and `Memory` semantics
(`fpMul64`, `fpFma64`, `simdFpThreeSame`, `Memory.read64`/`write64`/`read128`/`write128`)
that our 2-way NEON `.2d` kernels produce **bit-for-bit identical `Memory`** to the
original Clang 15 `-O3` scalar loops for ALL grid sizes `n` and ALL memory states
(including arbitrary aliasing and out-of-bounds indices, handled via runtime guards):

1. `TripleBandLinearOp::mult` (`0xa3af70..0xa3afac` vs `nc_tb_mult`)
2. `TripleBandLinearOp::apply` (`0xa3b4b0..0xa3b57c` vs `nc_tb_apply`)
3. `NinePointLinearOp::apply` (`0xa35b40..0xa35be0` vs `nc_np_apply`)
-/
namespace QuantLib.Stencils

-- These records need no generated SizeOf instances in the audited modules.
set_option genSizeOf false

open Arm64 QuantLib.IEEE QuantLib.Guards

abbrev W := BitVec 64

/-- Byte offset `8 * i` as a 64-bit word. -/
abbrev off8 (i : Nat) : W := BitVec.ofNat 64 (8 * i)

private theorem addr_off8_succ (base : W) (i : Nat) :
    (base + off8 i) + 8#64 = base + off8 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [off8, BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : 8 * (i + 1) = 8 * i + 8 := by omega
  rw [h1]
  omega

private theorem elem8_disjoint_of_ranges {a b : W} {n : Nat}
    (hn : 8 * n < 2 ^ 64)
    (hd : DisjointRanges a (BitVec.ofNat 64 (8 * n)) b (BitVec.ofNat 64 (8 * n)))
    {i j : Nat} (hi : i < n) (hj : j < n) :
    Disjoint8 (a + off8 i) (b + off8 j) := by
  intro x y hx hy
  have hlen : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  exact disjointRanges_elem8 hd (by rw [hlen]; omega) (by rw [hlen]; omega) hx hy

private theorem elem8_same_disjoint {a : W} {n : Nat}
    (hn : 8 * n < 2 ^ 64)
    (hwrap : a.toNat + (BitVec.ofNat 64 (8 * n)).toNat < 2 ^ 64)
    {i j : Nat} (hne : i ≠ j) (hi : i < n) (hj : j < n) :
    Disjoint8 (a + off8 i) (a + off8 j) := by
  intro x y hx hy
  have hlen : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  exact sameArray_elem8_ne hwrap hne (by rw [hlen]; omega) (by rw [hlen]; omega) hx hy

/-- Pack two 64-bit values as `zip1.2d` does (`lo` in lane 0, `hi` in lane 1). -/
def pack2d (lo hi : W) : BitVec 128 :=
  hi ++ lo

private theorem pack2d_extract0 (lo hi : W) : (pack2d lo hi).extractLsb' 0 64 = lo := by
  unfold pack2d; bv_decide

private theorem pack2d_extract1 (lo hi : W) : (pack2d lo hi).extractLsb' 64 64 = hi := by
  unfold pack2d; bv_decide

/-- NEON `fmul.2d` operation on `Arm64.simdFpThreeSame`. -/
def neonFmul2d (a b : BitVec 128) : BitVec 128 :=
  (simdFpThreeSame true true 1#2 0b11011#5 0#128 a b).1

/-- NEON `fmla.2d` operation on `Arm64.simdFpThreeSame`. -/
def neonFmla2d (acc a b : BitVec 128) : BitVec 128 :=
  (simdFpThreeSame true false 1#2 0b11001#5 acc a b).1

private theorem neonFmul2d_lanes (a b : BitVec 128) :
    (neonFmul2d a b).extractLsb' 0 64 = fpMul64 (a.extractLsb' 0 64) (b.extractLsb' 0 64) ∧
    (neonFmul2d a b).extractLsb' 64 64 = fpMul64 (a.extractLsb' 64 64) (b.extractLsb' 64 64) :=
  simd_fmul2d_exact a b

private theorem neonFmla2d_lanes (acc a b : BitVec 128) :
    (neonFmla2d acc a b).extractLsb' 0 64 = fpFma64 (acc.extractLsb' 0 64) (a.extractLsb' 0 64) (b.extractLsb' 0 64) ∧
    (neonFmla2d acc a b).extractLsb' 64 64 = fpFma64 (acc.extractLsb' 64 64) (a.extractLsb' 64 64) (b.extractLsb' 64 64) :=
  simd_fmla2d_exact acc a b

/-! ## 1. `TripleBandLinearOp::mult` (`0xa3af70..0xa3afac` vs `nc_tb_mult`) -/

structure MultPtrs where
  r  : W   -- x10
  l  : W   -- x11
  d  : W   -- x12
  u  : W   -- x15
  rl : W   -- x13 (output)
  rd : W   -- x14 (output)
  ru : W   -- x16 (output)

/-- One scalar iteration of original `TripleBandLinearOp::mult` (`0xa3af74..0xa3afa8`). -/
def tbMultScalarStep (p : MultPtrs) (m : Memory) (i : Nat) : Memory :=
  let off := off8 i
  let rv := m.read64 (p.r + off)
  let lv := m.read64 (p.l + off)
  let m1 := m.write64 (p.rl + off) (fpMul64 rv lv)
  let dv := m1.read64 (p.d + off)
  let m2 := m1.write64 (p.rd + off) (fpMul64 rv dv)
  let uv := m2.read64 (p.u + off)
  m2.write64 (p.ru + off) (fpMul64 rv uv)

/-- Run original scalar loop from `start` for `count` iterations. -/
def tbMultScalarLoop (p : MultPtrs) : Nat → Nat → Memory → Memory
  | _, 0, m => m
  | i, k + 1, m => tbMultScalarLoop p (i + 1) k (tbMultScalarStep p m i)

/-- One 2-way NEON `.2d` iteration of `nc_tb_mult` (`.Lmult_vec`). -/
def tbMultVecStep (p : MultPtrs) (m : Memory) (i : Nat) : Memory :=
  let off := off8 i
  let vr := m.read128 (p.r + off)
  let vl := m.read128 (p.l + off)
  let m1 := m.write128 (p.rl + off) (neonFmul2d vr vl)
  let vd := m1.read128 (p.d + off)
  let m2 := m1.write128 (p.rd + off) (neonFmul2d vr vd)
  let vu := m2.read128 (p.u + off)
  m2.write128 (p.ru + off) (neonFmul2d vr vu)

/-- Run `nc_tb_mult` vector loop for `pairs` 2-element steps starting at `start`. -/
def tbMultVecLoop (p : MultPtrs) : Nat → Nat → Memory → Memory
  | _, 0, m => m
  | i, k + 1, m => tbMultVecLoop p (i + 2) k (tbMultVecStep p m i)

/-- The exact 15 `CHECK_DISJOINT` guards checked by `nc_tb_mult`. -/
def tbMultGuards (p : MultPtrs) (n : Nat) : Bool :=
  let len := BitVec.ofNat 64 (8 * n)
  checkDisjointPasses p.rl len p.r len &&
  checkDisjointPasses p.rl len p.l len &&
  checkDisjointPasses p.rl len p.d len &&
  checkDisjointPasses p.rl len p.u len &&
  checkDisjointPasses p.rl len p.rd len &&
  checkDisjointPasses p.rl len p.ru len &&
  checkDisjointPasses p.rd len p.r len &&
  checkDisjointPasses p.rd len p.l len &&
  checkDisjointPasses p.rd len p.d len &&
  checkDisjointPasses p.rd len p.u len &&
  checkDisjointPasses p.rd len p.ru len &&
  checkDisjointPasses p.ru len p.r len &&
  checkDisjointPasses p.ru len p.l len &&
  checkDisjointPasses p.ru len p.d len &&
  checkDisjointPasses p.ru len p.u len

/-- Full `nc_tb_mult` memory transformer (fast path + odd tail + fallback). -/
def tbMultOpt (p : MultPtrs) (n : Nat) (m : Memory) : Memory :=
  if n >= 2 && n < 2 ^ 32 && tbMultGuards p n then
    let mVec := tbMultVecLoop p 0 (n / 2) m
    if n % 2 == 1 then tbMultScalarStep p mVec (2 * (n / 2)) else mVec
  else
    tbMultScalarLoop p 0 n m

/-- Single 2-way NEON step equals 2 scalar steps of `TripleBandLinearOp::mult`. -/
theorem tbMult_vec_eq_two_scalar (p : MultPtrs) (n i : Nat) (m : Memory)
    (hn : 8 * n < 2 ^ 64) (hi : i + 1 < n) (hg : tbMultGuards p n = true) :
    tbMultVecStep p m i = tbMultScalarStep p (tbMultScalarStep p m i) (i + 1) := by
  unfold tbMultGuards at hg
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrl_r, hrl_l⟩, hrl_d⟩, hrl_u⟩, hrl_rd⟩, hrl_ru⟩,
    hrd_r⟩, hrd_l⟩, hrd_d⟩, hrd_u⟩, hrd_ru⟩, hru_r⟩, hru_l⟩, hru_d⟩, hru_u⟩
  have d_rl_r  := checkDisjoint_sound _ _ _ _ hrl_r
  have d_rl_l  := checkDisjoint_sound _ _ _ _ hrl_l
  have d_rl_d  := checkDisjoint_sound _ _ _ _ hrl_d
  have d_rl_u  := checkDisjoint_sound _ _ _ _ hrl_u
  have d_rl_rd := checkDisjoint_sound _ _ _ _ hrl_rd
  have d_rl_ru := checkDisjoint_sound _ _ _ _ hrl_ru
  have d_rd_r  := checkDisjoint_sound _ _ _ _ hrd_r
  have d_rd_l  := checkDisjoint_sound _ _ _ _ hrd_l
  have d_rd_d  := checkDisjoint_sound _ _ _ _ hrd_d
  have d_rd_u  := checkDisjoint_sound _ _ _ _ hrd_u
  have d_rd_ru := checkDisjoint_sound _ _ _ _ hrd_ru
  have d_ru_r  := checkDisjoint_sound _ _ _ _ hru_r
  have d_ru_l  := checkDisjoint_sound _ _ _ _ hru_l
  have d_ru_d  := checkDisjoint_sound _ _ _ _ hru_d
  have d_ru_u  := checkDisjoint_sound _ _ _ _ hru_u
  have hi0 : i < n := by omega
  have hi1 : i + 1 < n := hi
  -- Disjointness of element accesses
  have e_rl0_d0 := elem8_disjoint_of_ranges hn d_rl_d hi0 hi0
  have e_rl0_d1 := elem8_disjoint_of_ranges hn d_rl_d hi0 hi1
  have e_rl1_d0 := elem8_disjoint_of_ranges hn d_rl_d hi1 hi0
  have e_rl1_d1 := elem8_disjoint_of_ranges hn d_rl_d hi1 hi1
  have e_rl0_u0 := elem8_disjoint_of_ranges hn d_rl_u hi0 hi0
  have e_rl0_u1 := elem8_disjoint_of_ranges hn d_rl_u hi0 hi1
  have e_rl1_u0 := elem8_disjoint_of_ranges hn d_rl_u hi1 hi0
  have e_rl1_u1 := elem8_disjoint_of_ranges hn d_rl_u hi1 hi1
  have e_rd0_u0 := elem8_disjoint_of_ranges hn d_rd_u hi0 hi0
  have e_rd0_u1 := elem8_disjoint_of_ranges hn d_rd_u hi0 hi1
  have e_rd1_u0 := elem8_disjoint_of_ranges hn d_rd_u hi1 hi0
  have e_rd1_u1 := elem8_disjoint_of_ranges hn d_rd_u hi1 hi1
  have e_rl0_r1 := elem8_disjoint_of_ranges hn d_rl_r hi0 hi1
  have e_rd0_r1 := elem8_disjoint_of_ranges hn d_rd_r hi0 hi1
  have e_ru0_r1 := elem8_disjoint_of_ranges hn d_ru_r hi0 hi1
  have e_rl0_l1 := elem8_disjoint_of_ranges hn d_rl_l hi0 hi1
  have e_rd0_l1 := elem8_disjoint_of_ranges hn d_rd_l hi0 hi1
  have e_ru0_l1 := elem8_disjoint_of_ranges hn d_ru_l hi0 hi1
  have e_rd0_d1 := elem8_disjoint_of_ranges hn d_rd_d hi0 hi1
  have e_ru0_d1 := elem8_disjoint_of_ranges hn d_ru_d hi0 hi1
  have e_ru0_u1 := elem8_disjoint_of_ranges hn d_ru_u hi0 hi1
  have e_rl1_rd0 := elem8_disjoint_of_ranges hn d_rl_rd hi1 hi0
  have e_rl1_ru0 := elem8_disjoint_of_ranges hn d_rl_ru hi1 hi0
  have e_rd1_ru0 := elem8_disjoint_of_ranges hn d_rd_ru hi1 hi0
  -- Unfold both sides and simplify read128 / write128 / neonFmul2d
  unfold tbMultVecStep tbMultScalarStep
  simp only [write128_eq, neonFmul2d_lanes, read128_lanes, addr_off8_succ]
  -- Simplify all reads through disjoint writes
  simp only [read64_write64_disjoint _ e_rl0_d0, read64_write64_disjoint _ e_rl0_d1,
    read64_write64_disjoint _ e_rl1_d0, read64_write64_disjoint _ e_rl1_d1,
    read64_write64_disjoint _ e_rl0_u0, read64_write64_disjoint _ e_rl0_u1,
    read64_write64_disjoint _ e_rl1_u0, read64_write64_disjoint _ e_rl1_u1,
    read64_write64_disjoint _ e_rd0_u0, read64_write64_disjoint _ e_rd0_u1,
    read64_write64_disjoint _ e_rd1_u0, read64_write64_disjoint _ e_rd1_u1,
    read64_write64_disjoint _ e_rl0_r1, read64_write64_disjoint _ e_rd0_r1,
    read64_write64_disjoint _ e_ru0_r1, read64_write64_disjoint _ e_rl0_l1,
    read64_write64_disjoint _ e_rd0_l1, read64_write64_disjoint _ e_ru0_l1,
    read64_write64_disjoint _ e_rd0_d1, read64_write64_disjoint _ e_ru0_d1,
    read64_write64_disjoint _ e_ru0_u1]
  -- Commute the 6 disjoint stores into identical order:
  -- LHS order: rl0, rl1, rd0, rd1, ru0, ru1
  -- RHS order: rl0, rd0, ru0, rl1, rd1, ru1
  rw [write64_comm _ e_rl1_rd0,
      write64_comm _ (disjoint8_symm e_rl1_ru0),
      write64_comm _ (disjoint8_symm e_rd1_ru0)]

private theorem tbMult_loop_equiv (p : MultPtrs) (n : Nat) (hn : 8 * n < 2 ^ 64)
    (hg : tbMultGuards p n = true) :
    ∀ (k start : Nat) (m : Memory), start + 2 * k ≤ n →
      tbMultVecLoop p start k m = tbMultScalarLoop p start (2 * k) m := by
  intro k
  induction k with
  | zero => intro start m _; rfl
  | succ k ih =>
    intro start m hle
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]
    simp only [tbMultVecLoop, tbMultScalarLoop]
    rw [tbMult_vec_eq_two_scalar p n start m hn (by omega) hg]
    exact ih (start + 2) _ (by omega)

private theorem tbMultScalarLoop_add (p : MultPtrs) (start a b : Nat) (m : Memory) :
    tbMultScalarLoop p start (a + b) m = tbMultScalarLoop p (start + a) b (tbMultScalarLoop p start a m) := by
  induction a generalizing start m with
  | zero => simp [tbMultScalarLoop]
  | succ a ih =>
    have h : a + 1 + b = (a + b) + 1 := by omega
    rw [h]
    simp only [tbMultScalarLoop]
    rw [ih (start + 1) (tbMultScalarStep p m start)]
    congr 1; omega

/-- Main Theorem 1: `nc_tb_mult` is 100% bit-exact with original `TripleBandLinearOp::mult`
    for ALL sizes `n` and ALL memory states (zero preconditions!). -/
theorem tbMult_full_equiv (p : MultPtrs) (n : Nat) (m : Memory) :
    tbMultOpt p n m = tbMultScalarLoop p 0 n m := by
  unfold tbMultOpt
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨_, hlt32⟩, hg⟩
    have hn : 8 * n < 2 ^ 64 := by omega
    rw [tbMult_loop_equiv p n hn hg (n / 2) 0 m (by omega)]
    cases hmod : (n % 2 == 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : n % 2 ≠ 1 := by simpa using hmod
      have heq : 2 * (n / 2) = n := by omega
      rw [heq]
    · simp only [↓reduceIte]
      have heq1 : n % 2 = 1 := by simpa using hmod
      have hsplit : n = 2 * (n / 2) + 1 := by omega
      have hadd := tbMultScalarLoop_add p 0 (2 * (n / 2)) 1 m
      rw [← hsplit] at hadd
      rw [hadd]
      simp [tbMultScalarLoop]
  · rfl

/-! ## 2. `TripleBandLinearOp::apply` (`0xa3b4b0..0xa3b57c` vs `nc_tb_apply`) -/

structure TbApplyPtrs where
  r   : W   -- x10 (r.data_)
  i0  : W   -- x23
  i2  : W   -- x25
  lo  : W   -- x27 (lower_)
  di  : W   -- x28 (diag_)
  up  : W   -- x24 (upper_)
  ret : W   -- x22 (retVal)

/-- One scalar iteration of original `TripleBandLinearOp::apply` (`0xa3b4d0..0xa3b508`). -/
def tbApplyScalarStep (p : TbApplyPtrs) (m : Memory) (i : Nat) : Memory :=
  let off := off8 i
  let idx0 := m.read64 (p.i0 + off)
  let r_i  := m.read64 (p.r + off)
  let d_i  := m.read64 (p.di + off)
  let idx2 := m.read64 (p.i2 + off)
  let r_0  := m.read64 (p.r + (idx0 <<< 3))
  let l_i  := m.read64 (p.lo + off)
  let acc0 := fpMul64 r_i d_i
  let r_2  := m.read64 (p.r + (idx2 <<< 3))
  let acc1 := fpFma64 acc0 r_0 l_i
  let u_i  := m.read64 (p.up + off)
  let acc2 := fpFma64 acc1 r_2 u_i
  m.write64 (p.ret + off) acc2

def tbApplyScalarLoop (p : TbApplyPtrs) : Nat → Nat → Memory → Memory
  | _, 0, m => m
  | i, k + 1, m => tbApplyScalarLoop p (i + 1) k (tbApplyScalarStep p m i)

/-- One 2-way NEON `.2d` iteration of `nc_tb_apply` (`.Ltb_vec`) when `cmp/ccmp` passes. -/
def tbApplyVecStep (p : TbApplyPtrs) (m : Memory) (i : Nat) : Memory :=
  let off := off8 i
  let idx0_a := m.read64 (p.i0 + off)
  let idx0_b := m.read64 (p.i0 + off + 8#64)
  let idx2_a := m.read64 (p.i2 + off)
  let idx2_b := m.read64 (p.i2 + off + 8#64)
  let vr  := m.read128 (p.r + off)
  let vd  := m.read128 (p.di + off)
  let vr0 := pack2d (m.read64 (p.r + (idx0_a <<< 3))) (m.read64 (p.r + (idx0_b <<< 3)))
  let vl  := m.read128 (p.lo + off)
  let v0  := neonFmul2d vr vd
  let vr2 := pack2d (m.read64 (p.r + (idx2_a <<< 3))) (m.read64 (p.r + (idx2_b <<< 3)))
  let v1  := neonFmla2d v0 vr0 vl
  let vu  := m.read128 (p.up + off)
  let v2  := neonFmla2d v1 vr2 vu
  m.write128 (p.ret + off) v2

/-- The exact 6 array `CHECK_DISJOINT` guards checked by `nc_tb_apply`
    (metadata pointer disjointness ensures `r, n` stay constant across the loop). -/
def tbApplyGuards (p : TbApplyPtrs) (n : Nat) : Bool :=
  let len := BitVec.ofNat 64 (8 * n)
  checkDisjointPasses p.ret len p.r len &&
  checkDisjointPasses p.ret len p.i0 len &&
  checkDisjointPasses p.ret len p.i2 len &&
  checkDisjointPasses p.ret len p.lo len &&
  checkDisjointPasses p.ret len p.di len &&
  checkDisjointPasses p.ret len p.up len

/-- Exact `cmp/ccmp #2, lo` bounds check for `i0[i], i0[i+1], i2[i], i2[i+1] < n`. -/
def tbApplyBoundsOk (p : TbApplyPtrs) (n i : Nat) (m : Memory) : Bool :=
  let nw := BitVec.ofNat 64 n
  let off := off8 i
  let x11 := m.read64 (p.i0 + off)
  let x14 := m.read64 (p.i0 + off + 8#64)
  let x12 := m.read64 (p.i2 + off)
  let x15 := m.read64 (p.i2 + off + 8#64)
  let ps1 := (AddWithCarry64 x11 (~~~nw) true).2
  let ps2 := if ConditionHolds .CC ps1 then (AddWithCarry64 x14 (~~~nw) true).2 else PState.ofBits4 2#4
  let ps3 := if ConditionHolds .CC ps2 then (AddWithCarry64 x12 (~~~nw) true).2 else PState.ofBits4 2#4
  let ps4 := if ConditionHolds .CC ps3 then (AddWithCarry64 x15 (~~~nw) true).2 else PState.ofBits4 2#4
  !ConditionHolds .CS ps4

/-- Full `nc_tb_apply` vector loop with on-the-fly fallback to original scalar loop on bounds failure. -/
def tbApplyVecLoop (p : TbApplyPtrs) (n : Nat) : Nat → Nat → Memory → Memory
  | i, 0, m => tbApplyScalarLoop p i (n - i) m
  | i, k + 1, m =>
    if tbApplyBoundsOk p n i m then
      tbApplyVecLoop p n (i + 2) k (tbApplyVecStep p m i)
    else
      tbApplyScalarLoop p i (n - i) m

def tbApplyOpt (p : TbApplyPtrs) (n : Nat) (m : Memory) : Memory :=
  if n >= 2 && n < 2 ^ 32 && tbApplyGuards p n then
    tbApplyVecLoop p n 0 (n / 2) m
  else
    tbApplyScalarLoop p 0 n m

private theorem shl3_eq_off8 {x : W} {n : Nat} (hn : 8 * n < 2 ^ 64)
    (hlt : x < BitVec.ofNat 64 n) :
    x <<< 3 = off8 x.toNat ∧ x.toNat < n := by
  have hx : x.toNat < n := by
    have h1 := BitVec.lt_def.mp hlt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
    exact h1
  refine ⟨?_, hx⟩
  apply BitVec.eq_of_toNat_eq
  simp only [off8, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have : x.toNat * 2 ^ 3 = 8 * x.toNat := by omega
  simp [Nat.shiftLeft_eq, this]

/-- Single 2-way NEON step equals 2 scalar steps of `TripleBandLinearOp::apply`. -/
theorem tbApply_vec_eq_two_scalar (p : TbApplyPtrs) (n i : Nat) (m : Memory)
    (hn : 8 * n < 2 ^ 64) (hi : i + 1 < n)
    (hg : tbApplyGuards p n = true) (hb : tbApplyBoundsOk p n i m = true) :
    tbApplyVecStep p m i = tbApplyScalarStep p (tbApplyScalarStep p m i) (i + 1) := by
  unfold tbApplyGuards at hg
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨⟨⟨⟨hr, hi0⟩, hi2⟩, hlo⟩, hdi⟩, hup⟩
  have d_r  := checkDisjoint_sound _ _ _ _ hr
  have d_i0 := checkDisjoint_sound _ _ _ _ hi0
  have d_i2 := checkDisjoint_sound _ _ _ _ hi2
  have d_lo := checkDisjoint_sound _ _ _ _ hlo
  have d_di := checkDisjoint_sound _ _ _ _ hdi
  have d_up := checkDisjoint_sound _ _ _ _ hup
  have hbounds := (ccmp_lo_quad_sound _ _ _ _ (BitVec.ofNat 64 n)).mp hb
  rcases hbounds with ⟨_, hb14, _, hb15⟩
  have hi0_lt : i < n := by omega
  have hi1_lt : i + 1 < n := hi
  have e_i0 := elem8_disjoint_of_ranges hn d_i0 hi0_lt hi1_lt
  have e_i2 := elem8_disjoint_of_ranges hn d_i2 hi0_lt hi1_lt
  have e_r  := elem8_disjoint_of_ranges hn d_r  hi0_lt hi1_lt
  have e_lo := elem8_disjoint_of_ranges hn d_lo hi0_lt hi1_lt
  have e_di := elem8_disjoint_of_ranges hn d_di hi0_lt hi1_lt
  have e_up := elem8_disjoint_of_ranges hn d_up hi0_lt hi1_lt
  have ⟨hsh14, hlt14⟩ := shl3_eq_off8 hn hb14
  have ⟨hsh15, hlt15⟩ := shl3_eq_off8 hn hb15
  have e_r14 := elem8_disjoint_of_ranges hn d_r hi0_lt hlt14
  have e_r15 := elem8_disjoint_of_ranges hn d_r hi0_lt hlt15
  unfold tbApplyVecStep tbApplyScalarStep
  simp only [write128_eq, neonFmla2d_lanes, neonFmul2d_lanes, read128_lanes,
    pack2d_extract0, pack2d_extract1, addr_off8_succ]
  simp only [read64_write64_disjoint _ e_i0, read64_write64_disjoint _ e_i2,
    read64_write64_disjoint _ e_r, read64_write64_disjoint _ e_lo,
    read64_write64_disjoint _ e_di, read64_write64_disjoint _ e_up]
  rw [← addr_off8_succ p.i0 i, ← addr_off8_succ p.i2 i] at *
  rw [hsh14, hsh15, read64_write64_disjoint _ e_r14, read64_write64_disjoint _ e_r15]

private theorem tbApply_loop_equiv (p : TbApplyPtrs) (n : Nat) (hn : 8 * n < 2 ^ 64)
    (hg : tbApplyGuards p n = true) :
    ∀ (k start : Nat) (m : Memory), start + 2 * k ≤ n →
      tbApplyVecLoop p n start k m = tbApplyScalarLoop p start (n - start) m := by
  intro k
  induction k with
  | zero => intro start m _; rfl
  | succ k ih =>
    intro start m hle
    unfold tbApplyVecLoop
    cases hb : tbApplyBoundsOk p n start m
    · simp
    · simp only [↓reduceIte]
      rw [tbApply_vec_eq_two_scalar p n start m hn (by omega) hg hb]
      rw [ih (start + 2) _ (by omega)]
      have hrem : n - start = (n - (start + 2)) + 2 := by omega
      rw [hrem]
      rfl

/-- Main Theorem 2: `nc_tb_apply` is 100% bit-exact with original `TripleBandLinearOp::apply`
    for ALL sizes `n` and ALL memory states (zero preconditions — even out-of-bounds indices!). -/
theorem tbApply_full_equiv (p : TbApplyPtrs) (n : Nat) (m : Memory) :
    tbApplyOpt p n m = tbApplyScalarLoop p 0 n m := by
  unfold tbApplyOpt
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨_, hlt32⟩, hg⟩
    have hn : 8 * n < 2 ^ 64 := by omega
    have h := tbApply_loop_equiv p n hn hg (n / 2) 0 m (by omega)
    simpa using h
  · rfl

/-! ## 3. `NinePointLinearOp::apply` (`0xa35b40..0xa35be0` vs `nc_np_apply`) -/

structure NpApplyPtrs where
  ret : W   -- x0 (output)
  u   : W   -- x19
  -- 8 neighbor index pointers (in Clang's exact 9-term FMA order: terms 0..3, center=4, terms 5..8)
  idx0 : W  -- x2  (term 0)
  idx1 : W  -- x18 (term 1)
  idx2 : W  -- x4  (term 2)
  idx3 : W  -- x1  (term 3)
  idx5 : W  -- x6  (term 5)
  idx6 : W  -- x3  (term 6)
  idx7 : W  -- x5  (term 7)
  idx8 : W  -- x7  (term 8)
  -- 9 coefficient pointers in Clang's exact FMA order
  c0 : W    -- x13
  c1 : W    -- x9
  c2 : W    -- x11
  c3 : W    -- x10
  c4 : W    -- x15 (center)
  c5 : W    -- x12
  c6 : W    -- x14
  c7 : W    -- x16
  c8 : W    -- x17

/-- One scalar iteration of original `NinePointLinearOp::apply` (`0xa35b40..0xa35bdc`)
    in Clang 15's exact 9-term FMA evaluation order. -/
def npApplyScalarStep (p : NpApplyPtrs) (m : Memory) (i : Nat) : Memory :=
  let off := off8 i
  let a0 := fpMul64 (m.read64 (p.c0 + off)) (m.read64 (p.u + (m.read64 (p.idx0 + off) <<< 3)))
  let a1 := fpFma64 a0 (m.read64 (p.c1 + off)) (m.read64 (p.u + (m.read64 (p.idx1 + off) <<< 3)))
  let a2 := fpFma64 a1 (m.read64 (p.c2 + off)) (m.read64 (p.u + (m.read64 (p.idx2 + off) <<< 3)))
  let a3 := fpFma64 a2 (m.read64 (p.c3 + off)) (m.read64 (p.u + (m.read64 (p.idx3 + off) <<< 3)))
  let a4 := fpFma64 a3 (m.read64 (p.c4 + off)) (m.read64 (p.u + off))
  let a5 := fpFma64 a4 (m.read64 (p.c5 + off)) (m.read64 (p.u + (m.read64 (p.idx5 + off) <<< 3)))
  let a6 := fpFma64 a5 (m.read64 (p.c6 + off)) (m.read64 (p.u + (m.read64 (p.idx6 + off) <<< 3)))
  let a7 := fpFma64 a6 (m.read64 (p.c7 + off)) (m.read64 (p.u + (m.read64 (p.idx7 + off) <<< 3)))
  let a8 := fpFma64 a7 (m.read64 (p.c8 + off)) (m.read64 (p.u + (m.read64 (p.idx8 + off) <<< 3)))
  m.write64 (p.ret + off) a8

def npApplyScalarLoop (p : NpApplyPtrs) : Nat → Nat → Memory → Memory
  | _, 0, m => m
  | i, k + 1, m => npApplyScalarLoop p (i + 1) k (npApplyScalarStep p m i)

/-- Gather two elements `u[idx[i]]` and `u[idx[i+1]]` via `zip1.2d`. -/
def gather2d (m : Memory) (u idx : W) (i : Nat) : BitVec 128 :=
  let off := off8 i
  let k0 := m.read64 (idx + off)
  let k1 := m.read64 (idx + off + 8#64)
  pack2d (m.read64 (u + (k0 <<< 3))) (m.read64 (u + (k1 <<< 3)))

/-- One 2-way NEON `.2d` iteration of `nc_np_apply` (`.Lnp_vec`). -/
def npApplyVecStep (p : NpApplyPtrs) (m : Memory) (i : Nat) : Memory :=
  let off := off8 i
  let v0 := neonFmul2d (m.read128 (p.c0 + off)) (gather2d m p.u p.idx0 i)
  let v1 := neonFmla2d v0 (m.read128 (p.c1 + off)) (gather2d m p.u p.idx1 i)
  let v2 := neonFmla2d v1 (m.read128 (p.c2 + off)) (gather2d m p.u p.idx2 i)
  let v3 := neonFmla2d v2 (m.read128 (p.c3 + off)) (gather2d m p.u p.idx3 i)
  let v4 := neonFmla2d v3 (m.read128 (p.c4 + off)) (m.read128 (p.u + off))
  let v5 := neonFmla2d v4 (m.read128 (p.c5 + off)) (gather2d m p.u p.idx5 i)
  let v6 := neonFmla2d v5 (m.read128 (p.c6 + off)) (gather2d m p.u p.idx6 i)
  let v7 := neonFmla2d v6 (m.read128 (p.c7 + off)) (gather2d m p.u p.idx7 i)
  let v8 := neonFmla2d v7 (m.read128 (p.c8 + off)) (gather2d m p.u p.idx8 i)
  m.write128 (p.ret + off) v8

/-- Exact 18 `CHECK_DISJOINT` guards checked by `nc_np_apply`. -/
def npApplyGuards (p : NpApplyPtrs) (n : Nat) : Bool :=
  let len := BitVec.ofNat 64 (8 * n)
  checkDisjointPasses p.ret len p.u len &&
  checkDisjointPasses p.ret len p.idx0 len &&
  checkDisjointPasses p.ret len p.idx1 len &&
  checkDisjointPasses p.ret len p.idx2 len &&
  checkDisjointPasses p.ret len p.idx3 len &&
  checkDisjointPasses p.ret len p.idx5 len &&
  checkDisjointPasses p.ret len p.idx6 len &&
  checkDisjointPasses p.ret len p.idx7 len &&
  checkDisjointPasses p.ret len p.idx8 len &&
  checkDisjointPasses p.ret len p.c0 len &&
  checkDisjointPasses p.ret len p.c1 len &&
  checkDisjointPasses p.ret len p.c2 len &&
  checkDisjointPasses p.ret len p.c3 len &&
  checkDisjointPasses p.ret len p.c4 len &&
  checkDisjointPasses p.ret len p.c5 len &&
  checkDisjointPasses p.ret len p.c6 len &&
  checkDisjointPasses p.ret len p.c7 len &&
  checkDisjointPasses p.ret len p.c8 len

/-- Exact pair `cmp/ccmp #2, lo` bounds check for one index array. -/
def pairBoundsOk (m : Memory) (idx : W) (n i : Nat) : Bool :=
  let nw := BitVec.ofNat 64 n
  let off := off8 i
  let x1 := m.read64 (idx + off)
  let x2 := m.read64 (idx + off + 8#64)
  let ps1 := (AddWithCarry64 x1 (~~~nw) true).2
  let ps2 := if ConditionHolds .CC ps1 then (AddWithCarry64 x2 (~~~nw) true).2 else PState.ofBits4 2#4
  !ConditionHolds .CS ps2

def npApplyBoundsOk (p : NpApplyPtrs) (n i : Nat) (m : Memory) : Bool :=
  pairBoundsOk m p.idx0 n i &&
  pairBoundsOk m p.idx1 n i &&
  pairBoundsOk m p.idx2 n i &&
  pairBoundsOk m p.idx3 n i &&
  pairBoundsOk m p.idx5 n i &&
  pairBoundsOk m p.idx6 n i &&
  pairBoundsOk m p.idx7 n i &&
  pairBoundsOk m p.idx8 n i

def npApplyVecLoop (p : NpApplyPtrs) (n : Nat) : Nat → Nat → Memory → Memory
  | i, 0, m => npApplyScalarLoop p i (n - i) m
  | i, k + 1, m =>
    if npApplyBoundsOk p n i m then
      npApplyVecLoop p n (i + 2) k (npApplyVecStep p m i)
    else
      npApplyScalarLoop p i (n - i) m

def npApplyOpt (p : NpApplyPtrs) (n : Nat) (m : Memory) : Memory :=
  if n >= 2 && n < 2 ^ 32 && npApplyGuards p n then
    npApplyVecLoop p n 0 (n / 2) m
  else
    npApplyScalarLoop p 0 n m

private theorem gather_after_write {m : Memory} {ret u idx : W} {n i : Nat} (val : W)
    (hn : 8 * n < 2 ^ 64) (hi : i + 1 < n)
    (du : DisjointRanges ret (BitVec.ofNat 64 (8 * n)) u (BitVec.ofNat 64 (8 * n)))
    (didx : DisjointRanges ret (BitVec.ofNat 64 (8 * n)) idx (BitVec.ofNat 64 (8 * n)))
    (hb : pairBoundsOk m idx n i = true) :
    (m.write64 (ret + off8 i) val).read64 (u + ((m.write64 (ret + off8 i) val).read64 (idx + off8 (i + 1)) <<< 3)) =
      m.read64 (u + (m.read64 (idx + off8 i + 8#64) <<< 3)) := by
  have hi0 : i < n := by omega
  have hi1 : i + 1 < n := hi
  have e_idx := elem8_disjoint_of_ranges hn didx hi0 hi1
  rw [read64_write64_disjoint _ e_idx, ← addr_off8_succ idx i]
  have ⟨_, hlt2⟩ := (ccmp_lo_pair_sound _ _ (BitVec.ofNat 64 n)).mp hb
  have ⟨hsh, hlt⟩ := shl3_eq_off8 hn hlt2
  rw [hsh]
  exact read64_write64_disjoint m (elem8_disjoint_of_ranges hn du hi0 hlt) val

/-- Single 2-way NEON step equals 2 scalar steps of `NinePointLinearOp::apply`. -/
theorem npApply_vec_eq_two_scalar (p : NpApplyPtrs) (n i : Nat) (m : Memory)
    (hn : 8 * n < 2 ^ 64) (hi : i + 1 < n)
    (hg : npApplyGuards p n = true) (hb : npApplyBoundsOk p n i m = true) :
    npApplyVecStep p m i = npApplyScalarStep p (npApplyScalarStep p m i) (i + 1) := by
  unfold npApplyGuards at hg
  unfold npApplyBoundsOk at hb
  simp only [Bool.and_eq_true] at hg hb
  rcases hg with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu, hidx0⟩, hidx1⟩, hidx2⟩, hidx3⟩, hidx5⟩, hidx6⟩, hidx7⟩, hidx8⟩,
    hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩, hc8⟩
  rcases hb with ⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb5⟩, hb6⟩, hb7⟩, hb8⟩
  have du    := checkDisjoint_sound _ _ _ _ hu
  have di0   := checkDisjoint_sound _ _ _ _ hidx0
  have di1   := checkDisjoint_sound _ _ _ _ hidx1
  have di2   := checkDisjoint_sound _ _ _ _ hidx2
  have di3   := checkDisjoint_sound _ _ _ _ hidx3
  have di5   := checkDisjoint_sound _ _ _ _ hidx5
  have di6   := checkDisjoint_sound _ _ _ _ hidx6
  have di7   := checkDisjoint_sound _ _ _ _ hidx7
  have di8   := checkDisjoint_sound _ _ _ _ hidx8
  have dc0   := checkDisjoint_sound _ _ _ _ hc0
  have dc1   := checkDisjoint_sound _ _ _ _ hc1
  have dc2   := checkDisjoint_sound _ _ _ _ hc2
  have dc3   := checkDisjoint_sound _ _ _ _ hc3
  have dc4   := checkDisjoint_sound _ _ _ _ hc4
  have dc5   := checkDisjoint_sound _ _ _ _ hc5
  have dc6   := checkDisjoint_sound _ _ _ _ hc6
  have dc7   := checkDisjoint_sound _ _ _ _ hc7
  have dc8   := checkDisjoint_sound _ _ _ _ hc8
  have hi0 : i < n := by omega
  have hi1 : i + 1 < n := hi
  unfold npApplyVecStep npApplyScalarStep gather2d
  simp only [write128_eq, neonFmla2d_lanes, neonFmul2d_lanes, read128_lanes,
    pack2d_extract0, pack2d_extract1, addr_off8_succ]
  simp only [
    read64_write64_disjoint _ (elem8_disjoint_of_ranges hn du  hi0 hi1),
    read64_write64_disjoint _ (elem8_disjoint_of_ranges hn dc0 hi0 hi1),
    read64_write64_disjoint _ (elem8_disjoint_of_ranges hn dc1 hi0 hi1),
    read64_write64_disjoint _ (elem8_disjoint_of_ranges hn dc2 hi0 hi1),
    read64_write64_disjoint _ (elem8_disjoint_of_ranges hn dc3 hi0 hi1),
    read64_write64_disjoint _ (elem8_disjoint_of_ranges hn dc4 hi0 hi1),
    read64_write64_disjoint _ (elem8_disjoint_of_ranges hn dc5 hi0 hi1),
    read64_write64_disjoint _ (elem8_disjoint_of_ranges hn dc6 hi0 hi1),
    read64_write64_disjoint _ (elem8_disjoint_of_ranges hn dc7 hi0 hi1),
    read64_write64_disjoint _ (elem8_disjoint_of_ranges hn dc8 hi0 hi1),
    gather_after_write _ hn hi du di0 hb0,
    gather_after_write _ hn hi du di1 hb1,
    gather_after_write _ hn hi du di2 hb2,
    gather_after_write _ hn hi du di3 hb3,
    gather_after_write _ hn hi du di5 hb5,
    gather_after_write _ hn hi du di6 hb6,
    gather_after_write _ hn hi du di7 hb7,
    gather_after_write _ hn hi du di8 hb8,
    addr_off8_succ]

private theorem npApply_loop_equiv (p : NpApplyPtrs) (n : Nat) (hn : 8 * n < 2 ^ 64)
    (hg : npApplyGuards p n = true) :
    ∀ (k start : Nat) (m : Memory), start + 2 * k ≤ n →
      npApplyVecLoop p n start k m = npApplyScalarLoop p start (n - start) m := by
  intro k
  induction k with
  | zero => intro start m _; rfl
  | succ k ih =>
    intro start m hle
    unfold npApplyVecLoop
    cases hb : npApplyBoundsOk p n start m
    · simp
    · simp only [↓reduceIte]
      rw [npApply_vec_eq_two_scalar p n start m hn (by omega) hg hb]
      rw [ih (start + 2) _ (by omega)]
      have hrem : n - start = (n - (start + 2)) + 2 := by omega
      rw [hrem]
      rfl

/-- Main Theorem 3: `nc_np_apply` is 100% bit-exact with original `NinePointLinearOp::apply`
    for ALL sizes `n` and ALL memory states (zero preconditions!). -/
theorem npApply_full_equiv (p : NpApplyPtrs) (n : Nat) (m : Memory) :
    npApplyOpt p n m = npApplyScalarLoop p 0 n m := by
  unfold npApplyOpt
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨_, hlt32⟩, hg⟩
    have hn : 8 * n < 2 ^ 64 := by omega
    have h := npApply_loop_equiv p n hn hg (n / 2) 0 m (by omega)
    simpa using h
  · rfl

#print axioms tbMult_full_equiv
#print axioms tbApply_full_equiv
#print axioms npApply_full_equiv

end QuantLib.Stencils
