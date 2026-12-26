import NoCompiler.ISA.AArch64.Model.Adequacy
import NoCompiler.ISA.AArch64.Rel.Spec
import NoCompiler.Core.RelComposition
import QuantLib.Code
import QuantLib.IEEE
import QuantLib.Guards
import QuantLib.Thomas
import QuantLib.Steps
import QuantLib.InstrLemmas
import QuantLib.ExtraLemmas
import Std.Tactic.BVDecide

/-!
# Standard NoCompiler Machine-Code Equivalence Proof: `TripleBandLinearOp::solve_splitting` (Indirect)

Connects the actual AArch64 machine code of `TripleBandLinearOp::solve_splitting` (indirect path,
`0xa3b968..0xa3ba64` + shared tail `0xa3bd60..0xa3bd74` vs `nc_solve_indirect` at
`0x1f00ea0..0x1f01450`) to NoCompiler's **standard** equivalence and refinement theorems:
- `NoCompiler.Core.RelSim` (`thomasIndirect_relSim`)
- `NoCompiler.Core.RegionRefines` (`thomasIndirect_regionRefines`)
- `NoCompiler.Core.PartialEquiv` (`thomasIndirect_partialEquiv`)
- `NoCompiler.Core.CondTotalRefine` (`thomasIndirect_condTotalRefine`)

## Scope & Fallback Verification
- **Normal returns (`0xa3bd74`)**: Bit-exact equivalence on observable memory `MemZ Z` (modulo code
  region `Z`), `sp`, live-out / callee-saved registers `x20..x30` (note `x19` is immediately
  overwritten by `ldp x20, x19, [sp, #96]` at `0xa3bd7c` without being read), `d8`, `d9`.
  Floating-point status flags (`FPSR`) are excluded, matching NoCompiler's `Rel.Obs.Eq`.
- **Pre-write fallback**: Any failed entry check, failed 11-way `CHECK_DISJOINT` guard, failed 2D
  transpose `rev` verification, failed column-boundary decoupling check, or initial column-0
  zero-pivot falls back before writing `result` or `temp_` -> exact lockstep simulation via
  `lockstep_indirect` + `prewrite_fallback`.
- **Post-write fallback (`orig_indirect_overwrites_scratch`)**: Proven directly on machine code:
  once the 11 `CHECK_DISJOINT` guards and `rev = transposePerm lines L` bijection check pass, any
  mid-sweep / post-fwd / post-bwd fallback to `0x1f01448` (`ldr x10, [x9]; b 0xa3b970`) completely
  overwrites every `result[0..n-1]` (via bijection `π`) and `temp_[1..n-1]`, guaranteeing bit-exact
  equivalence on all normal returns (`0xa3bd74`).
- **Exception exits (`0xa3ba80`, `0xa3be4c`)**: Excluded by `SafeEntryRel` (zero-pivot
  `QL_REQUIRE` throws).
-/

namespace QuantLib.ThomasIndirectEquiv

open NoCompiler NoCompiler.Core NoCompiler.ISA.AArch64 Arm64
open QuantLib.Code QuantLib.IEEE QuantLib.Guards QuantLib.Thomas QuantLib.Steps

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

private theorem fpFma64_eq_fp3Op (acc a b : Word) :
    fpFma64 acc a b = (fp3Op fpFormat64 false false a b acc).1 := rfl

private theorem thomasFwdStep_none {a b uP lC dC rC beta prevR : Word}
    (hz : (evalFpCmp64 false (fp3Op fpFormat64 false false a (fp3Op fpFormat64 false true (fpMul64 beta (fpMul64 uP a)) lC dC).1 b).1 0#64).z = true) :
    thomasFwdStep a b uP lC dC rC beta prevR = none := by
  unfold thomasFwdStep; simp only [hz, ↓reduceIte]

private theorem thomasInit_some {a b d0 r0 : Word}
    (hz : (evalFpCmp64 false (fp3Op fpFormat64 false false a d0 b).1 0#64).z = false) :
    thomasInit a b d0 r0 =
      let denom := (fp3Op fpFormat64 false false a d0 b).1
      let beta := fpDiv64 one64 denom
      some (beta, fpMul64 beta r0) := by
  unfold thomasInit; simp only [hz, Bool.false_eq_true, ↓reduceIte]

private theorem thomasFwdStep_some {a b uP lC dC rC beta prevR : Word}
    (hz : (evalFpCmp64 false (fp3Op fpFormat64 false false a (fp3Op fpFormat64 false true (fpMul64 beta (fpMul64 uP a)) lC dC).1 b).1 0#64).z = false) :
    thomasFwdStep a b uP lC dC rC beta prevR =
      let t := fpMul64 beta (fpMul64 uP a)
      let sub := (fp3Op fpFormat64 false true t lC dC).1
      let denom := (fp3Op fpFormat64 false false a sub b).1
      let beta' := fpDiv64 one64 denom
      let nl := fpMul64 lC (fpNeg fpFormat64 a)
      let rhs := (fp3Op fpFormat64 false false nl prevR rC).1
      some (t, beta', fpMul64 beta' rhs) := by
  unfold thomasFwdStep; simp only [hz, Bool.false_eq_true, ↓reduceIte]

/-! ## 1. Domains, Observable State, Memory Predicates, and 4-Column Algebraic Lemmas -/

def DL : Dom := [(0xa3b968#64, 0xfc), (0xa3bd60#64, 0x14)]
def DR : Dom := [(0xa3b968#64, 0xfc), (0xa3bd60#64, 0x14), (0x1f00ea0#64, 0x5b0)]

/-- Observable exit equivalence at `0xa3bd74` (`x19` is dead: immediately restored by `ldp x20, x19` at `0xa3bd7c`). -/
def ExitObs (Z : Word → Prop) (l r : State) : Prop :=
  l.pc = 0xa3bd74#64 ∧ r.pc = 0xa3bd74#64 ∧
  l.status = .Running ∧ r.status = .Running ∧
  l.sp = r.sp ∧ MemZ Z l.mem r.mem ∧
  (∀ j : BitVec 5, 20 ≤ j.toNat ∧ j.toNat ≤ 30 → l.regs.read j = r.regs.read j) ∧
  l.readVReg64 8#5 = r.readVReg64 8#5 ∧ l.readVReg64 9#5 = r.readVReg64 9#5

private theorem memDL_of {s : State} (a : Word) (hpc : s.pc = a) (h : DL.mem a) : DL.mem s.pc := hpc ▸ h
private theorem memDR_of {s : State} (a : Word) (hpc : s.pc = a) (h : DR.mem a) : DR.mem s.pc := hpc ▸ h

private theorem memDL_orig {a : Word} (h1 : a.toNat ≥ 0xa3b968) (h2 : a.toNat < 0xa3ba64) : DL.mem a := by
  unfold DL Machine.Dom.mem; simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
  left; have hsub : (a - 0xa3b968#64).toNat = a.toNat - 0xa3b968 := by rw [BitVec.toNat_sub]; simp; omega
  omega

private theorem memDL_tail {a : Word} (h1 : a.toNat ≥ 0xa3bd60) (h2 : a.toNat < 0xa3bd74) : DL.mem a := by
  unfold DL Machine.Dom.mem; simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
  right; have hsub : (a - 0xa3bd60#64).toNat = a.toNat - 0xa3bd60 := by rw [BitVec.toNat_sub]; simp; omega
  omega

private theorem memDR_orig {a : Word} (h1 : a.toNat ≥ 0xa3b968) (h2 : a.toNat < 0xa3ba64) : DR.mem a := by
  unfold DR Machine.Dom.mem; simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
  left; have hsub : (a - 0xa3b968#64).toNat = a.toNat - 0xa3b968 := by rw [BitVec.toNat_sub]; simp; omega
  omega

private theorem memDR_tail {a : Word} (h1 : a.toNat ≥ 0xa3bd60) (h2 : a.toNat < 0xa3bd74) : DR.mem a := by
  unfold DR Machine.Dom.mem; simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
  right; left; have hsub : (a - 0xa3bd60#64).toNat = a.toNat - 0xa3bd60 := by rw [BitVec.toNat_sub]; simp; omega
  omega

private theorem memDR_opt {a : Word} (h1 : a.toNat ≥ 0x1f00ea0) (h2 : a.toNat < 0x1f01450) : DR.mem a := by
  unfold DR Machine.Dom.mem; simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
  right; right; have hsub : (a - 0x1f00ea0#64).toNat = a.toNat - 0x1f00ea0 := by rw [BitVec.toNat_sub]; simp; omega
  omega

private theorem memDR_opt' (a : Word) (h1 : a.toNat ≥ 0x1f00ea0 := by decide)
    (h2 : a.toNat < 0x1f01450 := by decide) : DR.mem a :=
  memDR_opt h1 h2

private theorem vread64_write_eq (vf : VRegFile) (r : BitVec 5) (v : Word) :
    ((vf.write r (v.zeroExtend 128)).read r).truncate 64 = v := by
  simp [VRegFile.read, VRegFile.write]

private theorem vread64_write_ne (vf : VRegFile) {r1 r2 : BitVec 5} (h : r2 ≠ r1) (v : BitVec 128) :
    ((vf.write r1 v).read r2).truncate 64 = (vf.read r2).truncate 64 := by
  simp [VRegFile.read, VRegFile.write, h]

private theorem add_sub_cancel_bv (a b : Word) : a + (b - a) = b := by bv_decide

private theorem lsl3_ofNat (i : Nat) : (BitVec.ofNat 64 i) <<< 3 = off8 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [off8, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.shiftLeft_eq, show 2 ^ 3 = 8 by decide, Nat.mul_comm 8 i, Nat.mod_mul_mod]

private theorem lsl3_shift (x : Word) : (x <<< (3 % 64)) = x <<< 3 := rfl

private theorem off8_add (i j : Nat) : off8 (i + j) = off8 i + off8 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [off8, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mul_add, Nat.add_mod]

private theorem off8_add1 (i : Nat) : off8 (i + 1) = off8 i + 8#64 := by
  simpa [off8] using off8_add i 1

private theorem off8_sub1 {i : Nat} (hi : 1 ≤ i) : off8 (i - 1) = off8 i - 8#64 := by
  have h := off8_add1 (i - 1)
  rw [show i - 1 + 1 = i by omega] at h
  rw [h]; bv_decide

private theorem add_off8_1 (base : Word) (i : Nat) :
    base + off8 i + 8#64 = base + off8 (i + 1) := by
  rw [off8_add1, BitVec.add_assoc]

private theorem add_off8_2 (base : Word) (i : Nat) :
    base + off8 i + 16#64 = base + off8 (i + 2) := by
  have h : off8 (i + 2) = off8 i + 16#64 := by simpa [off8] using off8_add i 2
  rw [h, BitVec.add_assoc]

private theorem add_off8_3 (base : Word) (i : Nat) :
    base + off8 i + 24#64 = base + off8 (i + 3) := by
  have h : off8 (i + 3) = off8 i + 24#64 := by simpa [off8] using off8_add i 3
  rw [h, BitVec.add_assoc]

private theorem condHI_sub_eq (a b : Word) :
    ConditionHolds .HI (AddWithCarry64 a (~~~b) true).2 = decide (b < a) := by
  unfold ConditionHolds AddWithCarry64; dsimp only; bv_decide

private theorem condLS_sub_eq (a b : Word) :
    ConditionHolds .LS (AddWithCarry64 a (~~~b) true).2 = decide (a ≤ b) := by
  unfold ConditionHolds AddWithCarry64; dsimp only; bv_decide

private theorem condNE_sub_eq (a b : Word) :
    ConditionHolds .NE (AddWithCarry64 a (~~~b) true).2 = (a != b) := by
  unfold ConditionHolds AddWithCarry64; dsimp only; bv_decide

private theorem condCC_sub_eq (a b : Word) :
    ConditionHolds .CC (AddWithCarry64 a (~~~b) true).2 = decide (a < b) := by
  unfold ConditionHolds AddWithCarry64; dsimp only; bv_decide

private theorem condEQ_sub_eq (a b : Word) :
    ConditionHolds .EQ (AddWithCarry64 a (~~~b) true).2 = (a == b) := by
  unfold ConditionHolds AddWithCarry64; dsimp only; bv_decide

private theorem read8_eq_of_read64_eq {m1 m2 : Memory} {base : Word}
    (h : m1.read64 base = m2.read64 base) :
    ∀ k < 8, m1.read8 (base + BitVec.ofNat 64 k) = m2.read8 (base + BitVec.ofNat 64 k) := by
  have hb : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 : BitVec 8),
      (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0) =
      (y7 ++ y6 ++ y5 ++ y4 ++ y3 ++ y2 ++ y1 ++ y0) →
      x0 = y0 ∧ x1 = y1 ∧ x2 = y2 ∧ x3 = y3 ∧ x4 = y4 ∧ x5 = y5 ∧ x6 = y6 ∧ x7 = y7 := by
    intro x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 heq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide
  simp only [Memory.read64] at h
  have h8 := hb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  intro k hk
  match k with
  | 0 => simpa [BitVec.add_zero] using h8.1
  | 1 => exact h8.2.1
  | 2 => exact h8.2.2.1
  | 3 => exact h8.2.2.2.1
  | 4 => exact h8.2.2.2.2.1
  | 5 => exact h8.2.2.2.2.2.1
  | 6 => exact h8.2.2.2.2.2.2.1
  | 7 => exact h8.2.2.2.2.2.2.2
  | k + 8 => omega

private theorem elem8_disjoint_of_ranges {a b : Word} {n : Nat}
    (hn : 8 * n < 2 ^ 64)
    (hd : DisjointRanges a (BitVec.ofNat 64 (8 * n)) b (BitVec.ofNat 64 (8 * n)))
    {i j : Nat} (hi : i < n) (hj : j < n) :
    Disjoint8 (a + off8 i) (b + off8 j) := by
  intro x y hx hy
  have hlen : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  exact disjointRanges_elem8 hd (by rw [hlen]; omega) (by rw [hlen]; omega) hx hy

private theorem elem8_same_disjoint {a : Word} {n : Nat}
    (hn : 8 * n < 2 ^ 64)
    (hwrap : a.toNat + (BitVec.ofNat 64 (8 * n)).toNat < 2 ^ 64)
    {i j : Nat} (hne : i ≠ j) (hi : i < n) (hj : j < n) :
    Disjoint8 (a + off8 i) (a + off8 j) := by
  intro x y hx hy
  have hlen : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  exact sameArray_elem8_ne hwrap hne (by rw [hlen]; omega) (by rw [hlen]; omega) hx hy

/-- The 7 array base pointers for indirect `TripleBandLinearOp::solve_splitting`. -/
structure IndirectPtrs where
  res : Word  -- x20 (`result`)
  tmp : Word  -- `[x22, #64]` (`temp_`)
  r   : Word  -- `[x23]` (`rhs`)
  l   : Word  -- x25 (`lower_`)
  d   : Word  -- x26 (`diag_`)
  u   : Word  -- x27 (`upper_`)
  rev : Word  -- `[x22, #32]` (`reverseIndex_`)

/-- Exact 11 `CHECK_DISJOINT` guards checked by `nc_solve_indirect` at `0x1f00ed0..0x1f01030`. -/
def indirectGuards (p : IndirectPtrs) (n : Nat) : Bool :=
  let len := BitVec.ofNat 64 (8 * n)
  checkDisjointPasses p.res len p.tmp len &&
  checkDisjointPasses p.res len p.r len &&
  checkDisjointPasses p.res len p.l len &&
  checkDisjointPasses p.res len p.d len &&
  checkDisjointPasses p.res len p.u len &&
  checkDisjointPasses p.res len p.rev len &&
  checkDisjointPasses p.tmp len p.r len &&
  checkDisjointPasses p.tmp len p.l len &&
  checkDisjointPasses p.tmp len p.d len &&
  checkDisjointPasses p.tmp len p.u len &&
  checkDisjointPasses p.tmp len p.rev len

/-- Valid-memory + code-disjointness invariant for indirect fast path & post-write fallback. -/
structure IndirectFastMemOk (Z : Word → Prop) (x22 x23 : Word) (p : IndirectPtrs) (n : Nat) (m : Memory) : Prop where
  rdPtrRev : m.canRead (x22 + 32#64) 8 = true
  valPtrRev : m.read64 (x22 + 32#64) = p.rev
  rdPtrR : m.canRead x23 8 = true
  valPtrR : m.read64 x23 = p.r
  rdPtrTmp : m.canRead (x22 + 64#64) 8 = true
  valPtrTmp : m.read64 (x22 + 64#64) = p.tmp
  disjPtrRevRes : ∀ i < n, Disjoint8 (p.res + off8 i) (x22 + 32#64)
  disjPtrRevTmp : ∀ i < n, Disjoint8 (p.tmp + off8 i) (x22 + 32#64)
  disjPtrRRes : ∀ i < n, Disjoint8 (p.res + off8 i) x23
  disjPtrRTmp : ∀ i < n, Disjoint8 (p.tmp + off8 i) x23
  disjPtrTRes : ∀ i < n, Disjoint8 (p.res + off8 i) (x22 + 64#64)
  disjPtrTTmp : ∀ i < n, Disjoint8 (p.tmp + off8 i) (x22 + 64#64)
  rdR : ∀ i < n, m.canRead (p.r + off8 i) 8 = true
  rdL : ∀ i < n, m.canRead (p.l + off8 i) 8 = true
  rdD : ∀ i < n, m.canRead (p.d + off8 i) 8 = true
  rdU : ∀ i < n, m.canRead (p.u + off8 i) 8 = true
  rdRev : ∀ i < n, m.canRead (p.rev + off8 i) 8 = true
  rdRes : ∀ i < n, m.canRead (p.res + off8 i) 8 = true
  wrRes : ∀ i < n, m.canWrite (p.res + off8 i) 8 = true
  rdTmp : ∀ i, 1 ≤ i → i < n → m.canRead (p.tmp + off8 i) 8 = true
  wrTmp : ∀ i, 1 ≤ i → i < n → m.canWrite (p.tmp + off8 i) 8 = true
  missZ : ∀ i < n, ∀ k < 8,
    ¬ Z (p.res + off8 i + BitVec.ofNat 64 k) ∧ ¬ Z (p.tmp + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.r + off8 i + BitVec.ofNat 64 k) ∧ ¬ Z (p.l + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.d + off8 i + BitVec.ofNat 64 k) ∧ ¬ Z (p.u + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.rev + off8 i + BitVec.ofNat 64 k)
  missZPtr : ∀ k < 8,
    ¬ Z (x22 + 32#64 + BitVec.ofNat 64 k) ∧ ¬ Z (x23 + BitVec.ofNat 64 k) ∧
    ¬ Z (x22 + 64#64 + BitVec.ofNat 64 k)

private theorem IndirectFastMemOk.writeRes {Z : Word → Prop} {x22 x23 : Word} {p : IndirectPtrs} {n i : Nat} {m : Memory}
    (h : IndirectFastMemOk Z x22 x23 p n m) (hi : i < n) (v : Word) :
    IndirectFastMemOk Z x22 x23 p n (m.write64 (p.res + off8 i) v) := {
  rdPtrRev := by rw [canRead_write64]; exact h.rdPtrRev
  valPtrRev := by rw [read64_write64_disjoint m (h.disjPtrRevRes i hi), h.valPtrRev]
  rdPtrR := by rw [canRead_write64]; exact h.rdPtrR
  valPtrR := by rw [read64_write64_disjoint m (h.disjPtrRRes i hi), h.valPtrR]
  rdPtrTmp := by rw [canRead_write64]; exact h.rdPtrTmp
  valPtrTmp := by rw [read64_write64_disjoint m (h.disjPtrTRes i hi), h.valPtrTmp]
  disjPtrRevRes := h.disjPtrRevRes
  disjPtrRevTmp := h.disjPtrRevTmp
  disjPtrRRes := h.disjPtrRRes
  disjPtrRTmp := h.disjPtrRTmp
  disjPtrTRes := h.disjPtrTRes
  disjPtrTTmp := h.disjPtrTTmp
  rdR := fun j hj => by rw [canRead_write64]; exact h.rdR j hj
  rdL := fun j hj => by rw [canRead_write64]; exact h.rdL j hj
  rdD := fun j hj => by rw [canRead_write64]; exact h.rdD j hj
  rdU := fun j hj => by rw [canRead_write64]; exact h.rdU j hj
  rdRev := fun j hj => by rw [canRead_write64]; exact h.rdRev j hj
  rdRes := fun j hj => by rw [canRead_write64]; exact h.rdRes j hj
  wrRes := fun j hj => by rw [canWrite_write64]; exact h.wrRes j hj
  rdTmp := fun j h1 h2 => by rw [canRead_write64]; exact h.rdTmp j h1 h2
  wrTmp := fun j h1 h2 => by rw [canWrite_write64]; exact h.wrTmp j h1 h2
  missZ := h.missZ
  missZPtr := h.missZPtr }

private theorem IndirectFastMemOk.writeTmp {Z : Word → Prop} {x22 x23 : Word} {p : IndirectPtrs} {n i : Nat} {m : Memory}
    (h : IndirectFastMemOk Z x22 x23 p n m) (hi : i < n) (v : Word) :
    IndirectFastMemOk Z x22 x23 p n (m.write64 (p.tmp + off8 i) v) := {
  rdPtrRev := by rw [canRead_write64]; exact h.rdPtrRev
  valPtrRev := by rw [read64_write64_disjoint m (h.disjPtrRevTmp i hi), h.valPtrRev]
  rdPtrR := by rw [canRead_write64]; exact h.rdPtrR
  valPtrR := by rw [read64_write64_disjoint m (h.disjPtrRTmp i hi), h.valPtrR]
  rdPtrTmp := by rw [canRead_write64]; exact h.rdPtrTmp
  valPtrTmp := by rw [read64_write64_disjoint m (h.disjPtrTTmp i hi), h.valPtrTmp]
  disjPtrRevRes := h.disjPtrRevRes
  disjPtrRevTmp := h.disjPtrRevTmp
  disjPtrRRes := h.disjPtrRRes
  disjPtrRTmp := h.disjPtrRTmp
  disjPtrTRes := h.disjPtrTRes
  disjPtrTTmp := h.disjPtrTTmp
  rdR := fun j hj => by rw [canRead_write64]; exact h.rdR j hj
  rdL := fun j hj => by rw [canRead_write64]; exact h.rdL j hj
  rdD := fun j hj => by rw [canRead_write64]; exact h.rdD j hj
  rdU := fun j hj => by rw [canRead_write64]; exact h.rdU j hj
  rdRev := fun j hj => by rw [canRead_write64]; exact h.rdRev j hj
  rdRes := fun j hj => by rw [canRead_write64]; exact h.rdRes j hj
  wrRes := fun j hj => by rw [canWrite_write64]; exact h.wrRes j hj
  rdTmp := fun j h1 h2 => by rw [canRead_write64]; exact h.rdTmp j h1 h2
  wrTmp := fun j h1 h2 => by rw [canWrite_write64]; exact h.wrTmp j h1 h2
  missZ := h.missZ
  missZPtr := h.missZPtr }

/-- Memory `m` agrees with `m0` everywhere outside `Z` and the scratch arrays `res[0..n)` and `tmp[1..n)`. -/
def MemModScratch (Z : Word → Prop) (p : IndirectPtrs) (n : Nat) (m0 m : Memory) : Prop :=
  ∀ a : Word, ¬ Z a →
    (∀ i < n, ∀ k < 8, a ≠ p.res + off8 i + BitVec.ofNat 64 k) →
    (∀ i, 1 ≤ i → i < n → ∀ k < 8, a ≠ p.tmp + off8 i + BitVec.ofNat 64 k) →
    m.read8 a = m0.read8 a

private theorem memModScratch_refl (Z : Word → Prop) (p : IndirectPtrs) (n : Nat) (m : Memory) :
    MemModScratch Z p n m m := fun _ _ _ _ => rfl

private theorem memModScratch_of_memZ {Z : Word → Prop} {p : IndirectPtrs} {n : Nat} {m0 m : Memory}
    (h : MemZ Z m0 m) : MemModScratch Z p n m0 m := fun a ha _ _ => (h a ha).symm

private theorem memModScratch_trans {Z : Word → Prop} {p : IndirectPtrs} {n : Nat} {m0 m1 m2 : Memory}
    (h1 : MemModScratch Z p n m0 m1) (h2 : MemModScratch Z p n m1 m2) : MemModScratch Z p n m0 m2 :=
  fun a ha hr ht => (h2 a ha hr ht).trans (h1 a ha hr ht)

private theorem memModScratch_writeRes {Z : Word → Prop} {p : IndirectPtrs} {n i : Nat} {m0 m : Memory}
    (h : MemModScratch Z p n m0 m) (hi : i < n) (v : Word) :
    MemModScratch Z p n m0 (m.write64 (p.res + off8 i) v) := by
  intro a ha hnr hnt
  rw [read8_write64_disjoint m v (fun k hk => hnr i hi k hk)]
  exact h a ha hnr hnt

private theorem memModScratch_writeTmp {Z : Word → Prop} {p : IndirectPtrs} {n i : Nat} {m0 m : Memory}
    (h : MemModScratch Z p n m0 m) (hi1 : 1 ≤ i) (hi2 : i < n) (v : Word) :
    MemModScratch Z p n m0 (m.write64 (p.tmp + off8 i) v) := by
  intro a ha hnr hnt
  rw [read8_write64_disjoint m v (fun k hk => hnt i hi1 hi2 k hk)]
  exact h a ha hnr hnt

/-- Exact memory specification after completing the indirect Thomas solve. -/
structure MemMatchesMaps (Z : Word → Prop) (p : IndirectPtrs) (n : Nat) (m0 m : Memory)
    (resMap tmpMap : Nat → Word) : Prop where
  resEq : ∀ i < n, m.read64 (p.res + off8 i) = resMap i
  tmpEq : ∀ i, 1 ≤ i → i < n → m.read64 (p.tmp + off8 i) = tmpMap i
  frame : MemModScratch Z p n m0 m

private theorem memMatchesMaps_memZ {Z : Word → Prop} {p : IndirectPtrs} {n : Nat}
    {m0L m0R mL mR : Memory} {resMap tmpMap : Nat → Word}
    (hL : MemMatchesMaps Z p n m0L mL resMap tmpMap)
    (hR : MemMatchesMaps Z p n m0R mR resMap tmpMap)
    (hbase : MemModScratch Z p n m0L m0R) :
    MemZ Z mL mR := by
  intro a ha
  by_cases hres : ∃ i < n, ∃ k < 8, a = p.res + off8 i + BitVec.ofNat 64 k
  · rcases hres with ⟨i, hi, k, hk, rfl⟩
    exact read8_eq_of_read64_eq ((hL.resEq i hi).trans (hR.resEq i hi).symm) k hk
  · by_cases htmp : ∃ i, 1 ≤ i ∧ i < n ∧ ∃ k < 8, a = p.tmp + off8 i + BitVec.ofNat 64 k
    · rcases htmp with ⟨i, h1, hi, k, hk, rfl⟩
      exact read8_eq_of_read64_eq ((hL.tmpEq i h1 hi).trans (hR.tmpEq i h1 hi).symm) k hk
    · have hnr : ∀ i < n, ∀ k < 8, a ≠ p.res + off8 i + BitVec.ofNat 64 k :=
        fun i hi k hk heq => hres ⟨i, hi, k, hk, heq⟩
      have hnt : ∀ i, 1 ≤ i → i < n → ∀ k < 8, a ≠ p.tmp + off8 i + BitVec.ofNat 64 k :=
        fun i h1 hi k hk heq => htmp ⟨i, h1, hi, k, hk, heq⟩
      rw [hL.frame a ha hnr hnt, hR.frame a ha hnr hnt, hbase a ha hnr hnt]

/-- `ThomasArrays` read directly from memory `m` via pointers `p`. -/
def arrOfMem (a b : Word) (p : IndirectPtrs) (m : Memory) : ThomasArrays where
  a := a
  b := b
  r i := m.read64 (p.r + off8 i)
  l i := m.read64 (p.l + off8 i)
  d i := m.read64 (p.d + off8 i)
  u i := m.read64 (p.u + off8 i)

private theorem read64_eq_of_modScratch {Z : Word → Prop} {p : IndirectPtrs} {n : Nat}
    {m0 m : Memory} (hn64 : 8 * n < 2 ^ 64) {base : Word} {i : Nat} (hi : i < n)
    (hres : DisjointRanges p.res (BitVec.ofNat 64 (8 * n)) base (BitVec.ofNat 64 (8 * n)))
    (htmp : DisjointRanges p.tmp (BitVec.ofNat 64 (8 * n)) base (BitVec.ofNat 64 (8 * n)))
    (hz : ∀ k < 8, ¬ Z (base + off8 i + BitVec.ofNat 64 k))
    (hscr : MemModScratch Z p n m0 m) :
    m.read64 (base + off8 i) = m0.read64 (base + off8 i) := by
  have hbyte : ∀ k < 8, m.read8 (base + off8 i + BitVec.ofNat 64 k) = m0.read8 (base + off8 i + BitVec.ofNat 64 k) := by
    intro k hk
    refine hscr _ (hz k hk) (fun j hj k' hk' heq => ?_) (fun j _ hj k' hk' heq => ?_)
    · exact elem8_disjoint_of_ranges hn64 hres hj hi k' k hk' hk heq.symm
    · exact elem8_disjoint_of_ranges hn64 htmp hj hi k' k hk' hk heq.symm
  simp only [Memory.read64]
  rw [hbyte 0 (by omega), hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
      hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]

private theorem arrOfMem_eq_of_scratch {Z : Word → Prop} {x22 x23 : Word} {p : IndirectPtrs} {n : Nat}
    {m0 m : Memory} (hn64 : 8 * n < 2 ^ 64) (hg : indirectGuards p n = true)
    (hfm : IndirectFastMemOk Z x22 x23 p n m0) (hscr : MemModScratch Z p n m0 m) :
    (∀ i < n, m.read64 (p.r + off8 i) = m0.read64 (p.r + off8 i)) ∧
    (∀ i < n, m.read64 (p.l + off8 i) = m0.read64 (p.l + off8 i)) ∧
    (∀ i < n, m.read64 (p.d + off8 i) = m0.read64 (p.d + off8 i)) ∧
    (∀ i < n, m.read64 (p.u + off8 i) = m0.read64 (p.u + off8 i)) ∧
    (∀ i < n, m.read64 (p.rev + off8 i) = m0.read64 (p.rev + off8 i)) := by
  unfold indirectGuards at hg
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨gRT, gRR⟩, gRL⟩, gRD⟩, gRU⟩, gRRev⟩, gTR⟩, gTL⟩, gTD⟩, gTU⟩, gTRev⟩
  exact ⟨
    fun i hi => read64_eq_of_modScratch hn64 hi (checkDisjoint_sound _ _ _ _ gRR) (checkDisjoint_sound _ _ _ _ gTR) (fun k hk => (hfm.missZ i hi k hk).2.2.1) hscr,
    fun i hi => read64_eq_of_modScratch hn64 hi (checkDisjoint_sound _ _ _ _ gRL) (checkDisjoint_sound _ _ _ _ gTL) (fun k hk => (hfm.missZ i hi k hk).2.2.2.1) hscr,
    fun i hi => read64_eq_of_modScratch hn64 hi (checkDisjoint_sound _ _ _ _ gRD) (checkDisjoint_sound _ _ _ _ gTD) (fun k hk => (hfm.missZ i hi k hk).2.2.2.2.1) hscr,
    fun i hi => read64_eq_of_modScratch hn64 hi (checkDisjoint_sound _ _ _ _ gRU) (checkDisjoint_sound _ _ _ _ gTU) (fun k hk => (hfm.missZ i hi k hk).2.2.2.2.2.1) hscr,
    fun i hi => read64_eq_of_modScratch hn64 hi (checkDisjoint_sound _ _ _ _ gRRev) (checkDisjoint_sound _ _ _ _ gTRev) (fun k hk => (hfm.missZ i hi k hk).2.2.2.2.2.2) hscr⟩

/-! ### Transpose Bijection & Generalized `fwdSweep`/`bwdSweep` Congruence Lemmas -/

/-- `transposePerm lines L` maps `[0, lines * L)` into `[0, lines * L)`. -/
private theorem transposePerm_lt (lines L t : Nat) (hL : 0 < L) (ht : t < lines * L) :
    transposePerm lines L t < lines * L := by
  unfold transposePerm
  have hmod : t % L < L := Nat.mod_lt t hL
  have hdiv : t / L < lines := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
  have h1 : (t % L) * lines + t / L < (t % L + 1) * lines := by
    rw [Nat.succ_mul]; omega
  have h2 : (t % L + 1) * lines ≤ L * lines := Nat.mul_le_mul_right lines (by omega)
  rw [Nat.mul_comm L lines] at h2
  omega

/-- Surjectivity (explicit inverse) of `transposePerm lines L` on `[0, lines * L)`. -/
private theorem transposePerm_surj (lines L idx : Nat) (hlines : 0 < lines) (_hL : 0 < L)
    (hidx : idx < lines * L) :
    let t := (idx % lines) * L + (idx / lines)
    t < lines * L ∧ transposePerm lines L t = idx := by
  have hm : idx % lines < lines := Nat.mod_lt idx hlines
  have hd : idx / lines < L := Nat.div_lt_of_lt_mul hidx
  refine ⟨?_, ?_⟩
  · have h1 : (idx % lines) * L + idx / lines < (idx % lines + 1) * L := by
      rw [Nat.succ_mul]; omega
    have h2 : (idx % lines + 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega)
    omega
  · rw [transposePerm_eq lines L (idx % lines) (idx / lines) hd]
    rw [Nat.mul_comm (idx / lines) lines, Nat.div_add_mod]

/-- Generalized `fwdSweep` independence of overwritten region (for arbitrary injective `π`). -/
private theorem fwdSweep_indep (arr : ThomasArrays) (π : Nat → Nat) (start len : Nat)
    (hInj : ∀ a b, a < start + len → b < start + len → π a = π b → a = b)
    (beta prevR : Word) (res1 tmp1 res2 tmp2 : Nat → Word) :
    match fwdSweep arr π start len beta prevR res1 tmp1, fwdSweep arr π start len beta prevR res2 tmp2 with
    | none, none => True
    | some (b1, r1, resO1, tmpO1), some (b2, r2, resO2, tmpO2) =>
      b1 = b2 ∧ r1 = r2 ∧
      (∀ t, start ≤ t → t < start + len → resO1 (π t) = resO2 (π t) ∧ tmpO1 t = tmpO2 t) ∧
      (∀ idx, (∀ t, start ≤ t → t < start + len → idx ≠ π t) → resO1 idx = res1 idx) ∧
      (∀ t, (t < start ∨ start + len ≤ t) → tmpO1 t = tmp1 t) ∧
      (∀ idx, (∀ t, start ≤ t → t < start + len → idx ≠ π t) → resO2 idx = res2 idx) ∧
      (∀ t, (t < start ∨ start + len ≤ t) → tmpO2 t = tmp2 t)
    | _, _ => False := by
  induction len generalizing start beta prevR res1 tmp1 res2 tmp2 with
  | zero =>
    dsimp only [fwdSweep]
    exact ⟨rfl, rfl, fun _ h1 h2 => by omega, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ k ih =>
    simp only [fwdSweep]
    cases thomasFwdStep arr.a arr.b (arr.u (π (start - 1))) (arr.l (π start)) (arr.d (π start)) (arr.r (π start)) beta prevR with
    | none => trivial
    | some st =>
      rcases st with ⟨tv, b', r'⟩
      dsimp only
      have hInj' : ∀ a b, a < start + 1 + k → b < start + 1 + k → π a = π b → a = b :=
        fun a b ha hb => hInj a b (by omega) (by omega)
      have h := ih (start + 1) hInj' b' r'
        (fun i => if i = π start then r' else res1 i) (fun i => if i = start then tv else tmp1 i)
        (fun i => if i = π start then r' else res2 i) (fun i => if i = start then tv else tmp2 i)
      cases h1 : fwdSweep arr π (start + 1) k b' r'
          (fun i => if i = π start then r' else res1 i) (fun i => if i = start then tv else tmp1 i) with
      | none =>
        rw [h1] at h
        cases h2 : fwdSweep arr π (start + 1) k b' r'
            (fun i => if i = π start then r' else res2 i) (fun i => if i = start then tv else tmp2 i) with
        | none => trivial
        | some _ => rw [h2] at h; exact h
      | some o1 =>
        rw [h1] at h
        cases h2 : fwdSweep arr π (start + 1) k b' r'
            (fun i => if i = π start then r' else res2 i) (fun i => if i = start then tv else tmp2 i) with
        | none => rw [h2] at h; exact h
        | some o2 =>
          rw [h2] at h
          rcases o1 with ⟨b1, r1, resO1, tmpO1⟩
          rcases o2 with ⟨b2, r2, resO2, tmpO2⟩
          rcases h with ⟨hb, hr, hin, hfr1, hft1, hfr2, hft2⟩
          refine ⟨hb, hr, ?_, ?_, ?_, ?_, ?_⟩
          · intro t ht1 ht2
            by_cases hts : t = start
            · rw [hts]
              have hneR : ∀ t', start + 1 ≤ t' → t' < start + 1 + k → π start ≠ π t' := fun t' h1' h2' heq => by
                have := hInj start t' (by omega) (by omega) heq; omega
              rw [hfr1 (π start) hneR, hfr2 (π start) hneR, hft1 start (Or.inl (by omega)), hft2 start (Or.inl (by omega))]
              simp
            · exact hin t (by omega) (by omega)
          · intro idx hne
            have hne' : ∀ t', start + 1 ≤ t' → t' < start + 1 + k → idx ≠ π t' := fun t' a b => hne t' (by omega) (by omega)
            rw [hfr1 idx hne']; simp [hne start (by omega) (by omega)]
          · intro t ht
            rw [hft1 t (by omega)]; simp [show t ≠ start by omega]
          · intro idx hne
            have hne' : ∀ t', start + 1 ≤ t' → t' < start + 1 + k → idx ≠ π t' := fun t' a b => hne t' (by omega) (by omega)
            rw [hfr2 idx hne']; simp [hne start (by omega) (by omega)]
          · intro t ht
            rw [hft2 t (by omega)]; simp [show t ≠ start by omega]

private theorem seqFwd_indep (arr : ThomasArrays) (π : Nat → Nat) (n : Nat) (hn : n ≥ 1)
    (hInj : ∀ a b, a < n → b < n → π a = π b → a = b)
    (res1 tmp1 res2 tmp2 : Nat → Word) :
    match seqFwd arr π n res1 tmp1, seqFwd arr π n res2 tmp2 with
    | none, none => True
    | some (b1, r1, resO1, tmpO1), some (b2, r2, resO2, tmpO2) =>
      b1 = b2 ∧ r1 = r2 ∧
      (∀ t < n, resO1 (π t) = resO2 (π t)) ∧ (∀ t, 1 ≤ t → t < n → tmpO1 t = tmpO2 t)
    | _, _ => False := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [seqFwd]
  cases hinit : thomasInit arr.a arr.b (arr.d (π 0)) (arr.r (π 0)) with
  | none => trivial
  | some br =>
    rcases br with ⟨b0, r0⟩; dsimp only
    have h := fwdSweep_indep arr π 1 m (fun a b ha hb => hInj a b (by omega) (by omega)) b0 r0
      (fun i => if i = π 0 then r0 else res1 i) tmp1
      (fun i => if i = π 0 then r0 else res2 i) tmp2
    cases h1 : fwdSweep arr π 1 m b0 r0 (fun i => if i = π 0 then r0 else res1 i) tmp1 with
    | none =>
      rw [h1] at h
      cases h2 : fwdSweep arr π 1 m b0 r0 (fun i => if i = π 0 then r0 else res2 i) tmp2 with
      | none => trivial
      | some _ => rw [h2] at h; exact h
    | some o1 =>
      rw [h1] at h
      cases h2 : fwdSweep arr π 1 m b0 r0 (fun i => if i = π 0 then r0 else res2 i) tmp2 with
      | none => rw [h2] at h; exact h
      | some o2 =>
        rw [h2] at h
        rcases o1 with ⟨b1, r1, resO1, tmpO1⟩
        rcases o2 with ⟨b2, r2, resO2, tmpO2⟩
        rcases h with ⟨hb, hr, hin, hfr1, _, hfr2, _⟩
        refine ⟨hb, hr, fun t ht => ?_, fun t h1' h2' => (hin t h1' (by omega)).2⟩
        by_cases ht0 : t = 0
        · subst ht0
          have hne0 : ∀ t', 1 ≤ t' → t' < 1 + m → π 0 ≠ π t' := fun t' a b heq => by
            have := hInj 0 t' (by omega) (by omega) heq; omega
          rw [hfr1 (π 0) hne0, hfr2 (π 0) hne0]; simp
        · exact (hin t (by omega) (by omega)).1

/-- `fwdSweep` depends only on `arr` values at `π(t)` for `t ∈ [start - 1, start + len)`. -/
private theorem fwdSweep_arr_congr (arr1 arr2 : ThomasArrays) (π : Nat → Nat) (start len : Nat)
    (beta prevR : Word) (res tmp : Nat → Word)
    (ha : arr1.a = arr2.a) (hb : arr1.b = arr2.b)
    (hr : ∀ t, start ≤ t → t < start + len → arr1.r (π t) = arr2.r (π t))
    (hl : ∀ t, start ≤ t → t < start + len → arr1.l (π t) = arr2.l (π t))
    (hd : ∀ t, start ≤ t → t < start + len → arr1.d (π t) = arr2.d (π t))
    (hu : ∀ t, start ≤ t → t < start + len → arr1.u (π (t - 1)) = arr2.u (π (t - 1))) :
    fwdSweep arr1 π start len beta prevR res tmp = fwdSweep arr2 π start len beta prevR res tmp := by
  induction len generalizing start beta prevR res tmp with
  | zero => rfl
  | succ k ih =>
    simp only [fwdSweep, ha, hb, hu start (by omega) (by omega), hl start (by omega) (by omega),
      hd start (by omega) (by omega), hr start (by omega) (by omega)]
    cases thomasFwdStep arr2.a arr2.b (arr2.u (π (start - 1))) (arr2.l (π start)) (arr2.d (π start)) (arr2.r (π start)) beta prevR with
    | none => rfl
    | some st =>
      exact ih (start + 1) st.2.1 st.2.2 _ _
        (fun t h1 h2 => hr t (by omega) (by omega)) (fun t h1 h2 => hl t (by omega) (by omega))
        (fun t h1 h2 => hd t (by omega) (by omega)) (fun t h1 h2 => hu t (by omega) (by omega))

private theorem seqFwd_arr_congr (arr1 arr2 : ThomasArrays) (π : Nat → Nat) (n : Nat)
    (res tmp : Nat → Word) (ha : arr1.a = arr2.a) (hb : arr1.b = arr2.b)
    (hr : ∀ t < n, arr1.r (π t) = arr2.r (π t)) (hl : ∀ t < n, arr1.l (π t) = arr2.l (π t))
    (hd : ∀ t < n, arr1.d (π t) = arr2.d (π t)) (hu : ∀ t < n, arr1.u (π t) = arr2.u (π t)) :
    seqFwd arr1 π n res tmp = seqFwd arr2 π n res tmp := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [seqFwd, ha, hb, hd 0 (by omega), hr 0 (by omega)]
    cases thomasInit arr2.a arr2.b (arr2.d (π 0)) (arr2.r (π 0)) with
    | none => rfl
    | some br =>
      exact fwdSweep_arr_congr arr1 arr2 π 1 m br.1 br.2 _ _ ha hb
        (fun t _ h2 => hr t (by omega)) (fun t _ h2 => hl t (by omega))
        (fun t _ h2 => hd t (by omega)) (fun t h1 h2 => hu (t - 1) (by omega))

/-- Generalized `bwdSweep` congruence for arbitrary injective `π`. -/
private theorem bwdSweep_congr (π : Nat → Nat) (tmp1 tmp2 : Nat → Word) (hi k : Nat) (hk : k ≤ hi)
    (hInj : ∀ a b, hi - k ≤ a → a ≤ hi → hi - k ≤ b → b ≤ hi → π a = π b → a = b)
    (res1 res2 : Nat → Word)
    (ht : ∀ t, hi - k < t → t ≤ hi → tmp1 t = tmp2 t)
    (hr : ∀ t, hi - k ≤ t → t ≤ hi → res1 (π t) = res2 (π t)) :
    ∀ t, hi - k ≤ t → t ≤ hi → bwdSweep π tmp1 hi k res1 (π t) = bwdSweep π tmp2 hi k res2 (π t) := by
  induction k generalizing hi res1 res2 with
  | zero => intro t h1 h2; exact hr t h1 h2
  | succ k ih =>
    intro t h1 h2
    simp only [bwdSweep]
    by_cases hthi : t = hi
    · rw [hthi]
      have hne : ∀ u, hi - 1 - k ≤ u → u < hi - 1 → π hi ≠ π u := fun u hu1 hu2 heq => by
        have := hInj hi u (by omega) (by omega) (by omega) (by omega) heq; omega
      rw [bwdSweep_frame π tmp1 (hi - 1) k (by omega) _ (π hi) hne,
          bwdSweep_frame π tmp2 (hi - 1) k (by omega) _ (π hi) hne]
      have hne1 : π hi ≠ π (hi - 1) := fun heq => by
        have := hInj hi (hi - 1) (by omega) (by omega) (by omega) (by omega) heq; omega
      simp only [hne1, ↓reduceIte]
      exact hr hi (by omega) (by omega)
    · exact ih (hi - 1) (by omega) (fun a b ha1 ha2 hb1 hb2 => hInj a b (by omega) (by omega) (by omega) (by omega)) _ _
        (fun u hu1 hu2 => ht u (by omega) (by omega))
        (fun u hu1 hu2 => by
          by_cases hu : u = hi - 1
          · subst hu
            simp only [↓reduceIte, ht hi (by omega) (by omega), hr hi (by omega) (by omega), hr (hi - 1) (by omega) (by omega)]
          · have hne : π u ≠ π (hi - 1) := fun heq => hu (hInj u (hi - 1) (by omega) (by omega) (by omega) (by omega) heq)
            simp only [hne, ↓reduceIte]
            exact hr u (by omega) (by omega))
        t (by omega) (by omega)

/-! ### Column-Batch Decomposition Lemmas for `nc_solve_indirect` -/

/-- Backward sweep restricted to a single column `c` (`c * L + L - 1` down to `c * L`). -/
def colBwd (lines L c : Nat) (tmp res : Nat → Word) : Nat → Word :=
  bwdSweep (transposePerm lines L) tmp (c * L + L - 1) (L - 1) res

/-- `colBwd lines L c` does not modify any index outside column `c` (`{j * lines + c | j < L}`). -/
private theorem colBwd_frame (lines L c : Nat) (hL : L ≥ 2) (_hc : c < lines)
    (tmp res : Nat → Word) (idx : Nat) (hOut : ∀ j < L, idx ≠ j * lines + c) :
    colBwd lines L c tmp res idx = res idx := by
  unfold colBwd
  refine bwdSweep_frame (transposePerm lines L) tmp (c * L + L - 1) (L - 1) (by omega) res idx (fun t ht1 ht2 => ?_)
  have h1 : t = c * L + (t - c * L) := by omega
  have h2 : t - c * L < L := by omega
  rw [h1, transposePerm_eq lines L c (t - c * L) h2]
  exact hOut (t - c * L) h2

/-- `colBwd` on distinct columns `c1 ≠ c2` commutes! -/
private theorem colBwd_comm (lines L c1 c2 : Nat) (hL : L ≥ 2)
    (hc1 : c1 < lines) (hc2 : c2 < lines) (hne : c1 ≠ c2) (tmp res : Nat → Word) :
    colBwd lines L c1 tmp (colBwd lines L c2 tmp res) =
    colBwd lines L c2 tmp (colBwd lines L c1 tmp res) := by
  have hdisj : ∀ j1 < L, ∀ j2 < L, j1 * lines + c1 ≠ j2 * lines + c2 := by
    intro j1 _ j2 _ heq
    have h1 : (j1 * lines + c1) % lines = c1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc1]
    have h2 : (j2 * lines + c2) % lines = c2 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc2]
    exact hne (by rw [← h1, heq, h2])
  funext idx
  by_cases hIn1 : ∃ j1 < L, idx = j1 * lines + c1
  · rcases hIn1 with ⟨j1, hj1, rfl⟩
    rw [colBwd_frame lines L c2 hL hc2 tmp _ (j1 * lines + c1) (fun j2 hj2 => hdisj j1 hj1 j2 hj2)]
    have heq := transposePerm_eq lines L c1 j1 hj1
    rw [← heq]
    unfold colBwd
    refine bwdSweep_congr (transposePerm lines L) tmp tmp (c1 * L + L - 1) (L - 1) (by omega)
      (fun a b ha1 ha2 hb1 hb2 => transposePerm_inj lines L a b (by omega)
        (by have : (c1 + 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega); rw [Nat.succ_mul] at this; omega)
        (by have : (c1 + 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega); rw [Nat.succ_mul] at this; omega))
      (colBwd lines L c2 tmp res) res (fun _ _ _ => rfl)
      (fun t ht1 ht2 => by
        have h1 : t = c1 * L + (t - c1 * L) := by omega
        have h2 : t - c1 * L < L := by omega
        rw [h1, transposePerm_eq lines L c1 (t - c1 * L) h2]
        exact colBwd_frame lines L c2 hL hc2 tmp res _ (fun j2 hj2 => hdisj (t - c1 * L) h2 j2 hj2))
      (c1 * L + j1) (by omega) (by omega)
  · rw [colBwd_frame lines L c1 hL hc1 tmp _ idx (fun j1 hj1 heq => hIn1 ⟨j1, hj1, heq⟩)]
    by_cases hIn2 : ∃ j2 < L, idx = j2 * lines + c2
    · rcases hIn2 with ⟨j2, hj2, rfl⟩
      have heq := transposePerm_eq lines L c2 j2 hj2
      rw [← heq]
      unfold colBwd
      refine bwdSweep_congr (transposePerm lines L) tmp tmp (c2 * L + L - 1) (L - 1) (by omega)
        (fun a b ha1 ha2 hb1 hb2 => transposePerm_inj lines L a b (by omega)
          (by have : (c2 + 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega); rw [Nat.succ_mul] at this; omega)
          (by have : (c2 + 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega); rw [Nat.succ_mul] at this; omega))
        res (colBwd lines L c1 tmp res) (fun _ _ _ => rfl)
        (fun t ht1 ht2 => by
          have h1 : t = c2 * L + (t - c2 * L) := by omega
          have h2 : t - c2 * L < L := by omega
          rw [h1, transposePerm_eq lines L c2 (t - c2 * L) h2]
          exact (colBwd_frame lines L c1 hL hc1 tmp res _ (fun j1 hj1 heq' => hdisj j1 hj1 (t - c2 * L) h2 heq'.symm)).symm)
        (c2 * L + j2) (by omega) (by omega)
    · rw [colBwd_frame lines L c2 hL hc2 tmp res idx (fun j2 hj2 heq => hIn2 ⟨j2, hj2, heq⟩),
          colBwd_frame lines L c2 hL hc2 tmp _ idx (fun j2 hj2 heq => hIn2 ⟨j2, hj2, heq⟩),
          colBwd_frame lines L c1 hL hc1 tmp res idx (fun j1 hj1 heq => hIn1 ⟨j1, hj1, heq⟩)]

/-- Full backward sweep over columns `0 .. m - 1` (`m * L - 1` steps) splits column-by-column
    whenever every inter-column boundary `1 ≤ c < m` decouples! -/
private theorem bwdSweep_cols_split (lines L : Nat) (hL : L ≥ 2) (tmp res : Nat → Word) :
    ∀ m ≤ lines, 1 ≤ m →
    (∀ c, 1 ≤ c → c < m → isZero64 (tmp (c * L)) = true) →
    (∀ c < m, isFinite64 (colBwd lines L c tmp res c) = true) →
    (∀ c < m, isFinite64 (res ((L - 1) * lines + c)) = true ∧ notNegZero64 (res ((L - 1) * lines + c)) = true) →
    bwdSweep (transposePerm lines L) tmp (m * L - 1) (m * L - 1) res =
      colBwd lines L (m - 1) tmp
        (if m = 1 then res else bwdSweep (transposePerm lines L) tmp ((m - 1) * L - 1) ((m - 1) * L - 1) res) := by
  intro m hm hm1 hz hPost hPre
  by_cases h1 : m = 1
  · subst h1
    simp only [Nat.one_mul, ↓reduceIte, colBwd, Nat.sub_self, Nat.zero_mul, Nat.zero_add]
  · simp only [h1, ↓reduceIte]
    have hmL : m * L = (m - 1) * L + L := by
      cases m with | zero => omega | succ m' => simp [Nat.succ_mul]
    have hm1L : 1 ≤ (m - 1) * L := Nat.mul_le_mul (show 1 ≤ m - 1 by omega) (show 1 ≤ L by omega)
    have hsplit1 : m * L - 1 = (L - 1) + ((m - 1) * L) := by omega
    rw [show bwdSweep (transposePerm lines L) tmp (m * L - 1) (m * L - 1) res =
            bwdSweep (transposePerm lines L) tmp (m * L - 1) ((L - 1) + (1 + ((m - 1) * L - 1))) res by
          congr 1; omega]
    rw [bwdSweep_split, bwdSweep_split]
    have hhi1 : m * L - 1 - (L - 1) = (m - 1) * L := by omega
    rw [hhi1]
    have hcol : bwdSweep (transposePerm lines L) tmp (m * L - 1) (L - 1) res = colBwd lines L (m - 1) tmp res := by
      unfold colBwd; congr 1; omega
    rw [hcol]
    have hPrevEq : colBwd lines L (m - 1) tmp res ((L - 1) * lines + (m - 1 - 1)) = res ((L - 1) * lines + (m - 1 - 1)) :=
      colBwd_frame lines L (m - 1) hL (by omega) tmp res _ (fun j _ heq => by
        have ha : ((L - 1) * lines + (m - 1 - 1)) % lines = m - 1 - 1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hb : (j * lines + (m - 1)) % lines = m - 1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have := congrArg (· % lines) heq; rw [ha, hb] at this; omega)
    have hdec := indirect_col_bwd_decouple lines L (m - 1) hL (by omega) tmp (colBwd lines L (m - 1) tmp res)
      (hz (m - 1) (by omega) (by omega)) (hPost (m - 1) (by omega))
      (by rw [hPrevEq]; exact (hPre (m - 1 - 1) (by omega)).1)
      (by rw [hPrevEq]; exact (hPre (m - 1 - 1) (by omega)).2)
    rw [hdec]
    -- Now `bwdSweep ... ((m-1)*L - 1) ((m-1)*L - 1) (colBwd (m-1) res)` commutes with `colBwd (m-1)`!
    funext idx
    by_cases hIn : ∃ j < L, idx = j * lines + (m - 1)
    · rcases hIn with ⟨j, hj, rfl⟩
      rw [bwdSweep_frame (transposePerm lines L) tmp ((m - 1) * L - 1) ((m - 1) * L - 1) (by omega) _ _
        (fun t _ ht2 heq => by
          have hc' : t / L < m - 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
          have h1' : (j * lines + (m - 1)) % lines = m - 1 := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have h2' : transposePerm lines L t % lines = t / L := by
            unfold transposePerm; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have := congrArg (· % lines) heq; rw [h1', h2'] at this; omega)]
      -- Also RHS `colBwd (m-1)` only reads column `m-1`, which the earlier sweep doesn't modify!
      have heq := transposePerm_eq lines L (m - 1) j hj
      rw [← heq]; unfold colBwd
      refine bwdSweep_congr (transposePerm lines L) tmp tmp ((m - 1) * L + L - 1) (L - 1) (by omega)
        (fun a b ha1 ha2 hb1 hb2 => transposePerm_inj lines L a b (by omega)
          (by have : m * L ≤ lines * L := Nat.mul_le_mul_right L hm; omega)
          (by have : m * L ≤ lines * L := Nat.mul_le_mul_right L hm; omega))
        res _ (fun _ _ _ => rfl)
        (fun t ht1 ht2 => by
          have h1' : t = (m - 1) * L + (t - (m - 1) * L) := by omega
          have h2' : t - (m - 1) * L < L := by omega
          rw [h1', transposePerm_eq lines L (m - 1) (t - (m - 1) * L) h2']
          exact (bwdSweep_frame (transposePerm lines L) tmp ((m - 1) * L - 1) ((m - 1) * L - 1) (by omega) res _
            (fun u _ hu2 heq' => by
              have hc' : u / L < m - 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
              have ha : ((t - (m - 1) * L) * lines + (m - 1)) % lines = m - 1 := by
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              have hb : transposePerm lines L u % lines = u / L := by
                unfold transposePerm; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              have := congrArg (· % lines) heq'; rw [ha, hb] at this; omega)).symm)
        ((m - 1) * L + j) (by omega) (by omega)
    · rw [colBwd_frame lines L (m - 1) hL (by omega) tmp _ idx (fun j hj heq => hIn ⟨j, hj, heq⟩)]
      by_cases hLt : idx < lines * L
      · obtain ⟨htLt, htEq⟩ := transposePerm_surj lines L idx (by omega) (by omega) hLt
        let t0 := (idx % lines) * L + idx / lines
        by_cases hcol : idx % lines < m - 1
        · have ht0Lt : t0 ≤ (m - 1) * L - 1 := by
            have hd : idx / lines < L := Nat.div_lt_of_lt_mul hLt
            have h1' : (idx % lines + 1) * L ≤ (m - 1) * L := Nat.mul_le_mul_right L (by omega)
            rw [Nat.succ_mul] at h1'; dsimp only [t0]; omega
          rw [← htEq]
          exact bwdSweep_congr (transposePerm lines L) tmp tmp ((m - 1) * L - 1) ((m - 1) * L - 1) (by omega)
            (fun a b ha1 ha2 hb1 hb2 => transposePerm_inj lines L a b (by omega)
              (by have : (m - 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega); omega)
              (by have : (m - 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega); omega))
            (colBwd lines L (m - 1) tmp res) res (fun _ _ _ => rfl)
            (fun u _ hu2 => colBwd_frame lines L (m - 1) hL (by omega) tmp res (transposePerm lines L u)
              (fun j _ heq' => by
                have hc' : u / L < m - 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
                have ha : transposePerm lines L u % lines = u / L := by
                  unfold transposePerm; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                have hb : (j * lines + (m - 1)) % lines = m - 1 := by
                  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                have := congrArg (· % lines) heq'; rw [ha, hb] at this; omega))
            t0 (by rw [Nat.sub_self]; exact Nat.zero_le _) ht0Lt
        · have hne : ∀ u, (m - 1) * L - 1 - ((m - 1) * L - 1) ≤ u → u < (m - 1) * L - 1 → idx ≠ transposePerm lines L u := by
            intro u _ hu2 heq'
            have hc' : u / L < m - 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
            have ha : transposePerm lines L u % lines = u / L := by
              unfold transposePerm; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have := congrArg (· % lines) heq'; rw [ha] at this; omega
          rw [bwdSweep_frame (transposePerm lines L) tmp ((m - 1) * L - 1) ((m - 1) * L - 1) (by omega) _ idx hne,
              bwdSweep_frame (transposePerm lines L) tmp ((m - 1) * L - 1) ((m - 1) * L - 1) (by omega) res idx hne,
              colBwd_frame lines L (m - 1) hL (by omega) tmp res idx (fun j hj heq => hIn ⟨j, hj, heq⟩)]
      · have hne : ∀ u, (m - 1) * L - 1 - ((m - 1) * L - 1) ≤ u → u < (m - 1) * L - 1 → idx ≠ transposePerm lines L u := by
          intro u _ hu2 heq'
          have huLt : u < lines * L := by
            have : (m - 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega); omega
          have := transposePerm_lt lines L u (by omega) huLt; omega
        rw [bwdSweep_frame (transposePerm lines L) tmp ((m - 1) * L - 1) ((m - 1) * L - 1) (by omega) _ idx hne,
            bwdSweep_frame (transposePerm lines L) tmp ((m - 1) * L - 1) ((m - 1) * L - 1) (by omega) res idx hne,
            colBwd_frame lines L (m - 1) hL (by omega) tmp res idx (fun j hj heq => hIn ⟨j, hj, heq⟩)]

/-! ## 2. Parametric Original Indirect Decoder & Execution (`0xa3b970..0xa3ba64` + `0xa3bd60..0xa3bd74`) -/

/-- Decoded original indirect loop instructions (`0xa3b970..0xa3ba64`, shared by `orig` and `hook`). -/
structure IndirectOrigDec (c : Code) : Prop where
  ib48 : (c.fetch 0xa3b970#64).bind Arm64.decode = some (.ldrSimd .D64 0#5 (.RegOffset (.gpr 26#5) (.gpr 10#5) .UXTX 3))
  ib4c : (c.fetch 0xa3b974#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 0#5 false 8#5 9#5 1#5)
  ib50 : (c.fetch 0xa3b978#64).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 1#5 8#5)
  ib54 : (c.fetch 0xa3b97c#64).bind Arm64.decode = some (.bCond .EQ (0xa3ba80#64 - 0xa3b97c#64))
  ib58 : (c.fetch 0xa3b980#64).bind Arm64.decode = some (.fpImm 1#2 0x70#8 0#5)
  ib5c : (c.fetch 0xa3b984#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 8#5) (.gpr 10#5) 61 60)
  ib60 : (c.fetch 0xa3b988#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 23#5) 0#64))
  ib64 : (c.fetch 0xa3b98c#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 19#5) (.gpr 20#5) (.gpr 8#5) .LSL 0)
  ib68 : (c.fetch 0xa3b990#64).bind Arm64.decode = some (.addSubImm .W64 .SUBS .xzr (.gpr 24#5) 1#12 false)
  ib6c : (c.fetch 0xa3b994#64).bind Arm64.decode = some (.fpDataProc2 1#2 1#5 1#4 0#5 1#5)
  ib70 : (c.fetch 0xa3b998#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.RegOffset (.gpr 11#5) (.gpr 8#5) .UXTX 0))
  ib74 : (c.fetch 0xa3b99c#64).bind Arm64.decode = some (.fpDataProc2 1#2 2#5 0#4 1#5 2#5)
  ib78 : (c.fetch 0xa3b9a0#64).bind Arm64.decode = some (.strSimd .D64 2#5 (.Offset (.gpr 19#5) 0#64))
  ib7c : (c.fetch 0xa3b9a4#64).bind Arm64.decode = some (.bCond .LS (0xa3ba20#64 - 0xa3b9a4#64))
  ib80 : (c.fetch 0xa3b9a8#64).bind Arm64.decode = some (.fpDataProc1 1#2 2#6 9#5 2#5)
  ib84 : (c.fetch 0xa3b9ac#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 22#5) 64#64))
  ib88 : (c.fetch 0xa3b9b0#64).bind Arm64.decode = some (.moveWide .W32 .MOVZ (.gpr 12#5) 1#16 0)
  ib8c : (c.fetch 0xa3b9b4#64).bind Arm64.decode = some (.ldrSimd .D64 3#5 (.RegOffset (.gpr 27#5) (.gpr 10#5) .UXTX 3))
  ib90 : (c.fetch 0xa3b9b8#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 15#5) (.gpr 12#5) 61 60)
  ib94 : (c.fetch 0xa3b9bc#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 13#5) (.RegOffset (.gpr 9#5) (.gpr 15#5) .UXTX 0))
  ib98 : (c.fetch 0xa3b9c0#64).bind Arm64.decode = some (.fpDataProc2 1#2 9#5 0#4 3#5 3#5)
  ib9c : (c.fetch 0xa3b9c4#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 14#5) (.gpr 13#5) 61 60)
  iba0 : (c.fetch 0xa3b9c8#64).bind Arm64.decode = some (.fpDataProc2 1#2 3#5 0#4 1#5 1#5)
  iba4 : (c.fetch 0xa3b9cc#64).bind Arm64.decode = some (.strSimd .D64 1#5 (.RegOffset (.gpr 8#5) (.gpr 15#5) .UXTX 0))
  iba8 : (c.fetch 0xa3b9d0#64).bind Arm64.decode = some (.ldrSimd .D64 4#5 (.RegOffset (.gpr 26#5) (.gpr 14#5) .UXTX 0))
  ibac : (c.fetch 0xa3b9d4#64).bind Arm64.decode = some (.ldrSimd .D64 3#5 (.RegOffset (.gpr 25#5) (.gpr 14#5) .UXTX 0))
  ibb0 : (c.fetch 0xa3b9d8#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 3#5 true 4#5 1#5 1#5)
  ibb4 : (c.fetch 0xa3b9dc#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 1#5 false 8#5 9#5 1#5)
  ibb8 : (c.fetch 0xa3b9e0#64).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 1#5 8#5)
  ibbc : (c.fetch 0xa3b9e4#64).bind Arm64.decode = some (.bCond .EQ (0xa3be4c#64 - 0xa3b9e4#64))
  ibc0 : (c.fetch 0xa3b9e8#64).bind Arm64.decode = some (.fpDataProc2 1#2 1#5 1#4 0#5 1#5)
  ibc4 : (c.fetch 0xa3b9ec#64).bind Arm64.decode = some (.ldrSimd .D64 4#5 (.RegOffset (.gpr 11#5) (.gpr 14#5) .UXTX 0))
  ibc8 : (c.fetch 0xa3b9f0#64).bind Arm64.decode = some (.ldrSimd .D64 5#5 (.RegOffset (.gpr 20#5) (.gpr 10#5) .UXTX 3))
  ibcc : (c.fetch 0xa3b9f4#64).bind Arm64.decode = some (.fpDataProc2 1#2 2#5 0#4 3#5 3#5)
  ibd0 : (c.fetch 0xa3b9f8#64).bind Arm64.decode = some (.addSubImm .W32 .ADD (.gpr 12#5) (.gpr 12#5) 1#12 false)
  ibd4 : (c.fetch 0xa3b9fc#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 10#5) .xzr (.gpr 13#5) .LSL 0)
  ibd8 : (c.fetch 0xa3ba00#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 24#5) (.gpr 12#5) .LSL 0)
  ibdc : (c.fetch 0xa3ba04#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 5#5 false 4#5 3#5 3#5)
  ibe0 : (c.fetch 0xa3ba08#64).bind Arm64.decode = some (.fpDataProc2 1#2 3#5 0#4 1#5 3#5)
  ibe4 : (c.fetch 0xa3ba0c#64).bind Arm64.decode = some (.strSimd .D64 3#5 (.RegOffset (.gpr 20#5) (.gpr 14#5) .UXTX 0))
  ibe8 : (c.fetch 0xa3ba10#64).bind Arm64.decode = some (.bCond .HI (0xa3b9b4#64 - 0xa3ba10#64))
  ibec : (c.fetch 0xa3ba14#64).bind Arm64.decode = some (.addSubImm .W64 .SUBS (.gpr 10#5) (.gpr 24#5) 2#12 false)
  ibf0 : (c.fetch 0xa3ba18#64).bind Arm64.decode = some (.bCond .NE (0xa3ba28#64 - 0xa3ba18#64))
  ibf4 : (c.fetch 0xa3ba1c#64).bind Arm64.decode = some (.b (0xa3ba58#64 - 0xa3ba1c#64))
  ibf8 : (c.fetch 0xa3ba20#64).bind Arm64.decode = some (.addSubImm .W64 .SUB (.gpr 10#5) (.gpr 24#5) 2#12 false)
  ibfc : (c.fetch 0xa3ba24#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 22#5) 64#64))
  ic00 : (c.fetch 0xa3ba28#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 11#5) (.gpr 10#5) 61 60)
  ic04 : (c.fetch 0xa3ba2c#64).bind Arm64.decode = some (.addSubImm .W64 .SUBS (.gpr 10#5) (.gpr 10#5) 1#12 false)
  ic08 : (c.fetch 0xa3ba30#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 12#5) (.gpr 9#5) (.gpr 11#5) .LSL 0)
  ic0c : (c.fetch 0xa3ba34#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 11#5) (.gpr 8#5) (.gpr 11#5) .LSL 0)
  ic10 : (c.fetch 0xa3ba38#64).bind Arm64.decode = some (.ldp .W64 false (.gpr 13#5) (.gpr 12#5) (.Offset (.gpr 12#5) 0#64))
  ic14 : (c.fetch 0xa3ba3c#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.Offset (.gpr 11#5) 8#64))
  ic18 : (c.fetch 0xa3ba40#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 13#5) (.gpr 13#5) 61 60)
  ic1c : (c.fetch 0xa3ba44#64).bind Arm64.decode = some (.ldrSimd .D64 0#5 (.RegOffset (.gpr 20#5) (.gpr 12#5) .UXTX 3))
  ic20 : (c.fetch 0xa3ba48#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.RegOffset (.gpr 20#5) (.gpr 13#5) .UXTX 0))
  ic24 : (c.fetch 0xa3ba4c#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 0#5 true 1#5 2#5 0#5)
  ic28 : (c.fetch 0xa3ba50#64).bind Arm64.decode = some (.strSimd .D64 0#5 (.RegOffset (.gpr 20#5) (.gpr 13#5) .UXTX 0))
  ic2c : (c.fetch 0xa3ba54#64).bind Arm64.decode = some (.bCond .NE (0xa3ba28#64 - 0xa3ba54#64))
  ic30 : (c.fetch 0xa3ba58#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 9#5) 8#64))
  ic34 : (c.fetch 0xa3ba5c#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 9#5) (.gpr 20#5) (.gpr 9#5) .LSL 3)
  ic38 : (c.fetch 0xa3ba60#64).bind Arm64.decode = some (.b (0xa3bd60#64 - 0xa3ba60#64))

private theorem origIndirect_dec : IndirectOrigDec solveIndirectOrigCode :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem hookIndirect_dec : IndirectOrigDec solveIndirectHookCode :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Single iteration of original indirect forward loop (`0xa3b9b4..0xa3ba14`), split into
    Part A (`0xa3b9b4..0xa3b9e8`, up to pivot check) and Part B (`0xa3b9e8..0xa3ba14`). -/
private theorem orig_ind_fwd_stepA {Z : Word → Prop} {c : Code} {D : Dom} (dc : IndirectOrigDec c)
    (hD : ∀ a : Word, a.toNat ≥ 0xa3b968 → a.toNat < 0xa3ba64 → D.mem a)
    {s : State} {x22 x23 : Word} {p : IndirectPtrs} {lines L i : Nat}
    (hL : L ≥ 2) (_hlines : lines ≥ 4) (hn32 : lines * L < 2 ^ 32)
    (hi1 : 1 ≤ i) (hi2 : i < lines * L)
    (hg : indirectGuards p (lines * L) = true)
    (hpc : s.pc = 0xa3b9b4#64) (hrun : s.status = .Running)
    (hload : c.LoadedA s.mem) (hloadT : solveIndirectTailCode.LoadedA s.mem)
    (hfm : IndirectFastMemOk Z x22 x23 p (lines * L) s.mem)
    (h8 : s.regs.read 8#5 = p.tmp) (h9 : s.regs.read 9#5 = p.rev)
    (h10 : s.regs.read 10#5 = BitVec.ofNat 64 (transposePerm lines L (i - 1)))
    (h12 : s.regs.read 12#5 = BitVec.ofNat 64 i)
    (h25 : s.regs.read 25#5 = p.l) (h26 : s.regs.read 26#5 = p.d) (h27 : s.regs.read 27#5 = p.u)
    (hrevI : s.mem.read64 (p.rev + off8 i) = BitVec.ofNat 64 (transposePerm lines L i)) :
    let π := transposePerm lines L
    let a := s.readVReg64 9#5; let b := s.readVReg64 8#5; let beta := s.readVReg64 1#5
    let tv := fpMul64 beta (fpMul64 (s.mem.read64 (p.u + off8 (π (i - 1)))) a)
    let sub : Word := (fp3Op fpFormat64 false true tv (s.mem.read64 (p.l + off8 (π i))) (s.mem.read64 (p.d + off8 (π i)))).1
    let denom : Word := (fp3Op fpFormat64 false false a sub b).1
    let m1 := s.mem.write64 (p.tmp + off8 i) tv
    ∃ s', Core.Steps HwS (InD D) s s' ∧ s'.status = .Running ∧
      s'.sp = s.sp ∧ s'.mem = m1 ∧ c.LoadedA s'.mem ∧ solveIndirectTailCode.LoadedA s'.mem ∧
      IndirectFastMemOk Z x22 x23 p (lines * L) s'.mem ∧
      s'.regs.read 13#5 = BitVec.ofNat 64 (π i) ∧ s'.regs.read 14#5 = off8 (π i) ∧
      (∀ j : BitVec 5, j ≠ 13#5 → j ≠ 14#5 → j ≠ 15#5 → s'.regs.read j = s.regs.read j) ∧
      s'.readVReg64 0#5 = s.readVReg64 0#5 ∧ s'.readVReg64 1#5 = denom ∧
      s'.readVReg64 2#5 = s.readVReg64 2#5 ∧ s'.readVReg64 3#5 = s.mem.read64 (p.l + off8 (π i)) ∧
      s'.readVReg64 8#5 = b ∧ s'.readVReg64 9#5 = a ∧
      s'.pc = if (evalFpCmp64 false denom 0#64).z then 0xa3be4c#64 else 0xa3b9e8#64 := by
  have hn64 : 8 * (lines * L) < 2 ^ 64 := by omega
  let π := transposePerm lines L
  have hpiP : π (i - 1) < lines * L := transposePerm_lt lines L (i - 1) (by omega) (by omega)
  have hpiC : π i < lines * L := transposePerm_lt lines L i (by omega) (by omega)
  have hg' := hg; unfold indirectGuards at hg'; simp only [Bool.and_eq_true] at hg'
  have gTL := checkDisjoint_sound _ _ _ _ hg'.1.1.1.2
  have gTD := checkDisjoint_sound _ _ _ _ hg'.1.1.2
  let a := s.readVReg64 9#5; let b := s.readVReg64 8#5; let beta := s.readVReg64 1#5
  let uP := s.mem.read64 (p.u + off8 (π (i - 1)))
  let dC := s.mem.read64 (p.d + off8 (π i))
  let lC := s.mem.read64 (p.l + off8 (π i))
  let ua := fpMul64 uP a; let tv := fpMul64 beta ua
  let sub : Word := (fp3Op fpFormat64 false true tv lC dC).1
  let denom : Word := (fp3Op fpFormat64 false false a sub b).1
  let m1 := s.mem.write64 (p.tmp + off8 i) tv
  -- b8c: ldr d3, [x27, x10, lsl #3]
  let v1 := s.vregs.write 3#5 (uP.zeroExtend 128)
  let s1 : State := { s with pc := 0xa3b9b8#64, vregs := v1 }
  have t0 : HwS s s1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ib8c
    have hcr : s.mem.canRead (s.regs.read 27#5 + (s.regs.read 10#5 <<< 3)) 8 = true := by
      rw [h27, h10, lsl3_ofNat]; exact hfm.rdU (π (i - 1)) hpiP
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
    rw [exec_ldr_d_reg_lsl3 s 3#5 (by decide) (by decide) hcr, h27, h10, lsl3_ofNat] at this
    simpa only [s1, v1, uP, hpc, State.advancePC, setD, show (0xa3b9b4#64 : Word) + 4#64 = 0xa3b9b8#64 by decide] using this
  -- b90: lsl x15, x12, #3
  let r2 := s.regs.write 15#5 (off8 i)
  let s2 : State := { s1 with pc := 0xa3b9bc#64, regs := r2 }
  have t1 : HwS s1 s2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ib90
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_lsl3_64 s1 (by decide) (by decide), show s1.regs.read 12#5 = BitVec.ofNat 64 i from h12, lsl3_ofNat] at this
    simpa only [s2, s1, r2, State.advancePC, setR, show (0xa3b9b8#64 : Word) + 4#64 = 0xa3b9bc#64 by decide] using this
  -- b94: ldr x13, [x9, x15]
  let r3 := r2.write 13#5 (BitVec.ofNat 64 (π i))
  let s3 : State := { s2 with pc := 0xa3b9c0#64, regs := r3 }
  have t2 : HwS s2 s3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ib94
    have hr9 : s2.regs.read 9#5 = p.rev := by simp [s2, r2, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 15#5), h9]
    have hr15 : s2.regs.read 15#5 = off8 i := by simp [s2, r2]
    have hcr : s2.mem.canRead (s2.regs.read 9#5 + s2.regs.read 15#5) 8 = true := by
      rw [hr9, hr15]; exact hfm.rdRev i hi2
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_ldr64_reg s2 (by decide) (by decide) (by decide) hcr, hr9, hr15] at this
    simpa only [s3, s2, s1, r3, hrevI, State.advancePC, setR, show (0xa3b9bc#64 : Word) + 4#64 = 0xa3b9c0#64 by decide] using this
  -- b98: fmul d3, d3, d9
  let f4 := s.fpsr ||| evalFp2OpFlags64 0#4 uP a
  let v4 := v1.write 3#5 (ua.zeroExtend 128)
  let s4 : State := { s3 with pc := 0xa3b9c4#64, vregs := v4, fpsr := f4 }
  have t3 : HwS s3 s4 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ib98
    have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fmul64 s3 3#5 3#5 9#5] at this
    have hd3 : s3.readVReg64 3#5 = uP := by simp [State.readVReg64, State.readVReg128, s3, s2, s1, v1, vread64_write_eq]
    have hd9 : s3.readVReg64 9#5 = a := by simp [State.readVReg64, State.readVReg128, s3, s2, s1, v1, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 3#5), a]
    rw [hd3, hd9] at this
    simpa only [s4, s3, s2, s1, v4, f4, ua, State.advancePC, setD, State.orFpsr, show (0xa3b9c0#64 : Word) + 4#64 = 0xa3b9c4#64 by decide] using this
  -- b9c: lsl x14, x13, #3
  let r5 := r3.write 14#5 (off8 (π i))
  let s5 : State := { s4 with pc := 0xa3b9c8#64, regs := r5 }
  have t4 : HwS s4 s5 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ib9c
    have := hwStep_of_fetch (s := s4) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_lsl3_64 s4 (by decide) (by decide), show s4.regs.read 13#5 = BitVec.ofNat 64 (π i) by simp [s4, s3, r3], lsl3_ofNat] at this
    simpa only [s5, s4, r5, State.advancePC, setR, show (0xa3b9c4#64 : Word) + 4#64 = 0xa3b9c8#64 by decide] using this
  -- ba0: fmul d1, d1, d3
  let f6 := f4 ||| evalFp2OpFlags64 0#4 beta ua
  let v6 := v4.write 1#5 (tv.zeroExtend 128)
  let s6 : State := { s5 with pc := 0xa3b9cc#64, vregs := v6, fpsr := f6 }
  have t5 : HwS s5 s6 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.iba0
    have := hwStep_of_fetch (s := s5) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fmul64 s5 1#5 1#5 3#5] at this
    have hd1 : s5.readVReg64 1#5 = beta := by
      simp [State.readVReg64, State.readVReg128, s5, s4, v4, v1, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5), beta]
    have hd3 : s5.readVReg64 3#5 = ua := by simp [State.readVReg64, State.readVReg128, s5, s4, v4, vread64_write_eq]
    rw [hd1, hd3] at this
    simpa only [s6, s5, s4, v6, f6, tv, State.advancePC, setD, State.orFpsr, show (0xa3b9c8#64 : Word) + 4#64 = 0xa3b9cc#64 by decide] using this
  -- ba4: str d1, [x8, x15]
  let s7 : State := { s6 with pc := 0xa3b9d0#64, mem := m1 }
  have h5r : ∀ j : BitVec 5, j ≠ 13#5 → j ≠ 14#5 → j ≠ 15#5 → r5.read j = s.regs.read j := fun j a13 a14 a15 => by
    simp [r5, r3, r2, read_write_ne _ a14, read_write_ne _ a13, read_write_ne _ a15]
  have t6 : HwS s6 s7 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.iba4
    have hr8 : s6.regs.read 8#5 = p.tmp := (h5r 8#5 (by decide) (by decide) (by decide)).trans h8
    have hr15 : s6.regs.read 15#5 = off8 i := by
      simp [s6, s5, r5, r3, r2, read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 14#5), read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 13#5)]
    have hcw : s6.mem.canWrite (s6.regs.read 8#5 + s6.regs.read 15#5) 8 = true := by
      rw [hr8, hr15]; exact hfm.wrTmp i hi1 hi2
    have := hwStep_of_fetch (s := s6) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_str_d_reg s6 1#5 (by decide) (by decide) hcw, hr8, hr15,
        show s6.readVReg64 1#5 = tv by simp [State.readVReg64, State.readVReg128, s6, v6, vread64_write_eq]] at this
    simpa only [s7, s6, m1, State.advancePC, State.setMem, show (0xa3b9cc#64 : Word) + 4#64 = 0xa3b9d0#64 by decide] using this
  have hload1 : c.LoadedA m1 := loadedA_write64 (v := tv) hload (hfm.wrTmp i hi1 hi2)
  have hloadT1 : solveIndirectTailCode.LoadedA m1 := loadedA_write64 (v := tv) hloadT (hfm.wrTmp i hi1 hi2)
  have hfm1 : IndirectFastMemOk Z x22 x23 p (lines * L) m1 := hfm.writeTmp hi2 tv
  have hm1D : m1.read64 (p.d + off8 (π i)) = dC :=
    read64_write64_disjoint s.mem (elem8_disjoint_of_ranges hn64 gTD hi2 hpiC) tv
  have hm1L : m1.read64 (p.l + off8 (π i)) = lC :=
    read64_write64_disjoint s.mem (elem8_disjoint_of_ranges hn64 gTL hi2 hpiC) tv
  -- ba8: ldr d4, [x26, x14]
  let v8 := v6.write 4#5 (dC.zeroExtend 128)
  let s8 : State := { s7 with pc := 0xa3b9d4#64, vregs := v8 }
  have t7 : HwS s7 s8 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.iba8
    have hr26 : s7.regs.read 26#5 = p.d := (h5r 26#5 (by decide) (by decide) (by decide)).trans h26
    have hr14 : s7.regs.read 14#5 = off8 (π i) := by simp [s7, s6, s5, r5]
    have hcr : s7.mem.canRead (s7.regs.read 26#5 + s7.regs.read 14#5) 8 = true := by
      rw [hr26, hr14]; exact hfm1.rdD (π i) hpiC
    have := hwStep_of_fetch (s := s7) hrun (fetchMem_of_loaded hload1 hf hd) (by intro h; cases h)
    rw [exec_ldr_d_reg s7 4#5 (by decide) (by decide) hcr, hr26, hr14, show s7.mem = m1 from rfl, hm1D] at this
    simpa only [s8, s7, s6, s5, s4, s3, s2, s1, v8, State.advancePC, setD, show (0xa3b9d0#64 : Word) + 4#64 = 0xa3b9d4#64 by decide] using this
  -- bac: ldr d3, [x25, x14]
  let v9 := v8.write 3#5 (lC.zeroExtend 128)
  let s9 : State := { s8 with pc := 0xa3b9d8#64, vregs := v9 }
  have t8 : HwS s8 s9 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ibac
    have hr25 : s8.regs.read 25#5 = p.l := (h5r 25#5 (by decide) (by decide) (by decide)).trans h25
    have hr14 : s8.regs.read 14#5 = off8 (π i) := by simp [s8, s7, s6, s5, r5]
    have hcr : s8.mem.canRead (s8.regs.read 25#5 + s8.regs.read 14#5) 8 = true := by
      rw [hr25, hr14]; exact hfm1.rdL (π i) hpiC
    have := hwStep_of_fetch (s := s8) hrun (fetchMem_of_loaded hload1 hf hd) (by intro h; cases h)
    rw [exec_ldr_d_reg s8 3#5 (by decide) (by decide) hcr, hr25, hr14, show s8.mem = m1 from rfl, hm1L] at this
    simpa only [s9, s8, v9, State.advancePC, setD, show (0xa3b9d4#64 : Word) + 4#64 = 0xa3b9d8#64 by decide] using this
  -- bb0: fmsub d1, d1, d3, d4
  let f10 := f6 ||| evalFp3OpFlags64 false true tv lC dC
  let v10 := v9.write 1#5 (sub.zeroExtend 128)
  let s10 : State := { s9 with pc := 0xa3b9dc#64, vregs := v10, fpsr := f10 }
  have t9 : HwS s9 s10 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ibb0
    have := hwStep_of_fetch (s := s9) hrun (fetchMem_of_loaded hload1 hf hd) (by intro h; cases h)
    rw [exec_fmsub64 s9 1#5 1#5 3#5 4#5] at this
    have hd1 : s9.readVReg64 1#5 = tv := by
      simp [State.readVReg64, State.readVReg128, s9, v9, v8, v6,
        vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5),
        vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 4#5), vread64_write_eq]
    have hd3 : s9.readVReg64 3#5 = lC := by simp [State.readVReg64, State.readVReg128, s9, v9, vread64_write_eq]
    have hd4 : s9.readVReg64 4#5 = dC := by
      simp [State.readVReg64, State.readVReg128, s9, v9, v8,
        vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 3#5), vread64_write_eq]
    rw [hd1, hd3, hd4] at this
    simpa only [s10, s9, s8, s7, s6, v10, f10, sub, State.advancePC, setD, State.orFpsr, show (0xa3b9d8#64 : Word) + 4#64 = 0xa3b9dc#64 by decide] using this
  -- bb4: fmadd d1, d9, d1, d8
  let f11 := f10 ||| evalFp3OpFlags64 false false a sub b
  let v11 := v10.write 1#5 (denom.zeroExtend 128)
  let s11 : State := { s10 with pc := 0xa3b9e0#64, vregs := v11, fpsr := f11 }
  have t10 : HwS s10 s11 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ibb4
    have := hwStep_of_fetch (s := s10) hrun (fetchMem_of_loaded hload1 hf hd) (by intro h; cases h)
    rw [exec_fmadd64 s10 1#5 9#5 1#5 8#5] at this
    have hd1 : s10.readVReg64 1#5 = sub := by simp [State.readVReg64, State.readVReg128, s10, v10, vread64_write_eq]
    have hd8 : s10.readVReg64 8#5 = b := by
      simp [State.readVReg64, State.readVReg128, s10, v10, v9, v8, v6, v4, v1,
        vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5),
        vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 3#5),
        vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 4#5), b]
    have hd9 : s10.readVReg64 9#5 = a := by
      simp [State.readVReg64, State.readVReg128, s10, v10, v9, v8, v6, v4, v1,
        vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5),
        vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 3#5),
        vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 4#5), a]
    rw [hd1, hd8, hd9] at this
    simpa only [s11, s10, v11, f11, denom, fpFma64_eq_fp3Op, State.advancePC, setD, State.orFpsr, show (0xa3b9dc#64 : Word) + 4#64 = 0xa3b9e0#64 by decide] using this
  -- bb8: fcmp d1, #0.0
  let ps12 := evalFpCmp64 false denom 0#64
  let f12 := f11 ||| evalFpCmpFlags64 false denom 0#64
  let s12 : State := { s11 with pc := 0xa3b9e4#64, pstate := ps12, fpsr := f12 }
  have t11 : HwS s11 s12 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ibb8
    have := hwStep_of_fetch (s := s11) hrun (fetchMem_of_loaded hload1 hf hd) (by intro h; cases h)
    rw [exec_fcmp_zero64 s11 1#5, show s11.readVReg64 1#5 = denom by simp [State.readVReg64, State.readVReg128, s11, v11, vread64_write_eq]] at this
    simpa only [s12, s11, ps12, f12, State.advancePC, State.setPState, State.orFpsr, show (0xa3b9e0#64 : Word) + 4#64 = 0xa3b9e4#64 by decide] using this
  -- bbc: b.eq 0xa3be4c
  let s13 : State := { s12 with pc := if ps12.z then 0xa3be4c#64 else 0xa3b9e8#64 }
  have t12 : HwS s12 s13 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ibbc
    by_cases hz : ps12.z = true
    · have := hwStep_bCond_to (s := s12) (target := 0xa3be4c#64) hrun (fetchMem_of_loaded hload1 hf hd) (by simp [ConditionHolds, s12, hz]) (by simp only [s12]; decide)
      simpa only [s13, hz, ↓reduceIte] using this
    · have hzf : ps12.z = false := Bool.eq_false_iff.mpr hz
      have := hwStep_bCond_fall (s := s12) (next := 0xa3b9e8#64) hrun (fetchMem_of_loaded hload1 hf hd) (by simp [ConditionHolds, s12, hzf]) (by simp only [s12]; decide)
      simpa only [s13, hzf, Bool.false_eq_true, ↓reduceIte] using this
  have hS : Core.Steps HwS (InD D) s s13 :=
    .step ⟨hpc ▸ hD 0xa3b9b4#64 (by decide) (by decide), hrun⟩ t0
    (.step ⟨hD 0xa3b9b8#64 (by decide) (by decide), hrun⟩ t1
    (.step ⟨hD 0xa3b9bc#64 (by decide) (by decide), hrun⟩ t2
    (.step ⟨hD 0xa3b9c0#64 (by decide) (by decide), hrun⟩ t3
    (.step ⟨hD 0xa3b9c4#64 (by decide) (by decide), hrun⟩ t4
    (.step ⟨hD 0xa3b9c8#64 (by decide) (by decide), hrun⟩ t5
    (.step ⟨hD 0xa3b9cc#64 (by decide) (by decide), hrun⟩ t6
    (.step ⟨hD 0xa3b9d0#64 (by decide) (by decide), hrun⟩ t7
    (.step ⟨hD 0xa3b9d4#64 (by decide) (by decide), hrun⟩ t8
    (.step ⟨hD 0xa3b9d8#64 (by decide) (by decide), hrun⟩ t9
    (.step ⟨hD 0xa3b9dc#64 (by decide) (by decide), hrun⟩ t10
    (.step ⟨hD 0xa3b9e0#64 (by decide) (by decide), hrun⟩ t11
    (.step ⟨hD 0xa3b9e4#64 (by decide) (by decide), hrun⟩ t12 (.refl _)))))))))))))
  have hvOther : ∀ v : BitVec 5, v ≠ 1#5 → v ≠ 3#5 → v ≠ 4#5 → s13.readVReg64 v = s.readVReg64 v := fun v a1 a3 a4 => by
    simp [State.readVReg64, State.readVReg128, s13, s12, s11, v11, v10, v9, v8, v6, v4, v1,
      vread64_write_ne _ a1, vread64_write_ne _ a3, vread64_write_ne _ a4]
  exact ⟨s13, hS, hrun, rfl, rfl, hload1, hloadT1, hfm1,
    by simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, r5, r3, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 14#5), π],
    by simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, r5, π],
    fun j a13 a14 a15 => h5r j a13 a14 a15,
    hvOther 0#5 (by decide) (by decide) (by decide),
    by simp only [State.readVReg64, State.readVReg128, s13, s12, s11, v11, vread64_write_eq]; rfl,
    hvOther 2#5 (by decide) (by decide) (by decide),
    by simp [State.readVReg64, State.readVReg128, s13, s12, s11, v11, v10, v9,
         vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 1#5), vread64_write_eq, lC, π],
    hvOther 8#5 (by decide) (by decide) (by decide),
    hvOther 9#5 (by decide) (by decide) (by decide), rfl⟩

/-- Part B of original indirect forward loop (`0xa3b9e8..0xa3ba14`). -/
private theorem orig_ind_fwd_stepB {Z : Word → Prop} {c : Code} {D : Dom} (dc : IndirectOrigDec c)
    (hD : ∀ a : Word, a.toNat ≥ 0xa3b968 → a.toNat < 0xa3ba64 → D.mem a)
    {s : State} {x22 x23 : Word} {p : IndirectPtrs} {lines L i : Nat}
    (hL : L ≥ 2) (_hlines : lines ≥ 4) (hn32 : lines * L < 2 ^ 32)
    (hi1 : 1 ≤ i) (hi2 : i < lines * L)
    (hpc : s.pc = 0xa3b9e8#64) (hrun : s.status = .Running)
    (hload : c.LoadedA s.mem) (hloadT : solveIndirectTailCode.LoadedA s.mem)
    (hfm : IndirectFastMemOk Z x22 x23 p (lines * L) s.mem)
    (h10 : s.regs.read 10#5 = BitVec.ofNat 64 (transposePerm lines L (i - 1)))
    (h11 : s.regs.read 11#5 = p.r)
    (h12 : s.regs.read 12#5 = BitVec.ofNat 64 i)
    (h13 : s.regs.read 13#5 = BitVec.ofNat 64 (transposePerm lines L i))
    (h14 : s.regs.read 14#5 = off8 (transposePerm lines L i))
    (h20 : s.regs.read 20#5 = p.res) (h24 : s.regs.read 24#5 = BitVec.ofNat 64 (lines * L))
    (hd0 : s.readVReg64 0#5 = one64) (hd2 : s.readVReg64 2#5 = fpNeg fpFormat64 (s.readVReg64 9#5))
    (prevRes : Word) (hprev : s.mem.read64 (p.res + off8 (transposePerm lines L (i - 1))) = prevRes) :
    let π := transposePerm lines L
    let denom := s.readVReg64 1#5; let lC := s.readVReg64 3#5; let a := s.readVReg64 9#5
    let rC := s.mem.read64 (p.r + off8 (π i))
    let beta' := fpDiv64 one64 denom
    let res' := fpMul64 beta' (fp3Op fpFormat64 false false (fpMul64 lC (fpNeg fpFormat64 a)) prevRes rC).1
    let m1 := s.mem.write64 (p.res + off8 (π i)) res'
    ∃ s', Core.Steps HwS (InD D) s s' ∧ s'.status = .Running ∧
      s'.sp = s.sp ∧ s'.mem = m1 ∧ c.LoadedA s'.mem ∧ solveIndirectTailCode.LoadedA s'.mem ∧
      IndirectFastMemOk Z x22 x23 p (lines * L) s'.mem ∧
      s'.regs.read 10#5 = BitVec.ofNat 64 (π i) ∧ s'.regs.read 12#5 = BitVec.ofNat 64 (i + 1) ∧
      (∀ j : BitVec 5, j ≠ 10#5 → j ≠ 12#5 → s'.regs.read j = s.regs.read j) ∧
      s'.readVReg64 0#5 = one64 ∧ s'.readVReg64 1#5 = beta' ∧
      s'.readVReg64 2#5 = fpNeg fpFormat64 a ∧
      s'.readVReg64 8#5 = s.readVReg64 8#5 ∧ s'.readVReg64 9#5 = a ∧
      s'.pc = if i + 1 < lines * L then 0xa3b9b4#64 else 0xa3ba14#64 := by
  let π := transposePerm lines L
  have hpiP : π (i - 1) < lines * L := transposePerm_lt lines L (i - 1) (by omega) (by omega)
  have hpiC : π i < lines * L := transposePerm_lt lines L i (by omega) (by omega)
  let denom := s.readVReg64 1#5; let lC := s.readVReg64 3#5; let a := s.readVReg64 9#5
  let rC := s.mem.read64 (p.r + off8 (π i))
  let beta' := fpDiv64 one64 denom
  let prod := fpMul64 lC (fpNeg fpFormat64 a)
  let rhs : Word := (fp3Op fpFormat64 false false prod prevRes rC).1
  let res' := fpMul64 beta' rhs
  let m1 := s.mem.write64 (p.res + off8 (π i)) res'
  -- bc0: fdiv d1, d0, d1
  let f1 := s.fpsr ||| evalFp2OpFlags64 1#4 one64 denom
  let v1 := s.vregs.write 1#5 (beta'.zeroExtend 128)
  let s1 : State := { s with pc := 0xa3b9ec#64, vregs := v1, fpsr := f1 }
  have t0 : HwS s s1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ibc0
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
    rw [exec_fdiv64 s 1#5 0#5 1#5, hd0] at this
    simpa only [s1, v1, f1, beta', denom, hpc, State.advancePC, setD, State.orFpsr, show (0xa3b9e8#64 : Word) + 4#64 = 0xa3b9ec#64 by decide] using this
  -- bc4: ldr d4, [x11, x14]
  let v2 := v1.write 4#5 (rC.zeroExtend 128)
  let s2 : State := { s1 with pc := 0xa3b9f0#64, vregs := v2 }
  have t1 : HwS s1 s2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ibc4
    have hcr : s1.mem.canRead (s1.regs.read 11#5 + s1.regs.read 14#5) 8 = true := by
      rw [show s1.regs.read 11#5 = p.r from h11, show s1.regs.read 14#5 = off8 (π i) from h14]; exact hfm.rdR (π i) hpiC
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_ldr_d_reg s1 4#5 (by decide) (by decide) hcr, show s1.regs.read 11#5 = p.r from h11, show s1.regs.read 14#5 = off8 (π i) from h14] at this
    simpa only [s2, s1, v2, rC, State.advancePC, setD, show (0xa3b9ec#64 : Word) + 4#64 = 0xa3b9f0#64 by decide] using this
  -- bc8: ldr d5, [x20, x10, lsl #3]
  let v3 := v2.write 5#5 (prevRes.zeroExtend 128)
  let s3 : State := { s2 with pc := 0xa3b9f4#64, vregs := v3 }
  have t2 : HwS s2 s3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ibc8
    have hcr : s2.mem.canRead (s2.regs.read 20#5 + (s2.regs.read 10#5 <<< 3)) 8 = true := by
      rw [show s2.regs.read 20#5 = p.res from h20, show s2.regs.read 10#5 = BitVec.ofNat 64 (π (i - 1)) from h10, lsl3_ofNat]
      exact hfm.rdRes (π (i - 1)) hpiP
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_ldr_d_reg_lsl3 s2 5#5 (by decide) (by decide) hcr, show s2.regs.read 20#5 = p.res from h20,
        show s2.regs.read 10#5 = BitVec.ofNat 64 (π (i - 1)) from h10, lsl3_ofNat, show s2.mem = s.mem from rfl, hprev] at this
    simpa only [s3, s2, v3, State.advancePC, setD, show (0xa3b9f0#64 : Word) + 4#64 = 0xa3b9f4#64 by decide] using this
  -- bcc: fmul d3, d3, d2
  let f4 := f1 ||| evalFp2OpFlags64 0#4 lC (fpNeg fpFormat64 a)
  let v4 := v3.write 3#5 (prod.zeroExtend 128)
  let s4 : State := { s3 with pc := 0xa3b9f8#64, vregs := v4, fpsr := f4 }
  have t3 : HwS s3 s4 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ibcc
    have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fmul64 s3 3#5 3#5 2#5] at this
    have hd3 : s3.readVReg64 3#5 = lC := by
      simp [State.readVReg64, State.readVReg128, s3, v3, v2, v1,
        vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 5#5),
        vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 4#5),
        vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 1#5), lC]
    have hd2' : s3.readVReg64 2#5 = fpNeg fpFormat64 a := by
      simp [State.readVReg64, State.readVReg128, s3, v3, v2, v1,
        vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 5#5),
        vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 4#5),
        vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5)]; exact hd2
    rw [hd3, hd2'] at this
    simpa only [s4, s3, s2, s1, v4, f4, prod, State.advancePC, setD, State.orFpsr, show (0xa3b9f4#64 : Word) + 4#64 = 0xa3b9f8#64 by decide] using this
  -- bd0: add w12, w12, #1
  let r5 := s.regs.write 12#5 (BitVec.ofNat 64 (i + 1))
  let s5 : State := { s4 with pc := 0xa3b9fc#64, regs := r5 }
  have t4 : HwS s4 s5 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ibd0
    have := hwStep_of_fetch (s := s4) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_add_imm32 s4 (by decide) (by decide) 1#12, show s4.regs.read 12#5 = BitVec.ofNat 64 i from h12] at this
    have hinc : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 i) + BitVec.zeroExtend 32 (1#12 : BitVec 12)) = BitVec.ofNat 64 (i + 1) := by
      apply BitVec.eq_of_toNat_eq
      have hi32 : i < 2 ^ 32 := Nat.lt_trans hi2 hn32
      have hi1_32 : i + 1 < 2 ^ 32 := by omega
      simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [hinc] at this
    simpa only [s5, s4, r5, State.advancePC, setR, show (0xa3b9f8#64 : Word) + 4#64 = 0xa3b9fc#64 by decide] using this
  -- bd4: mov x10, x13
  let r6 := r5.write 10#5 (BitVec.ofNat 64 (π i))
  let s6 : State := { s5 with pc := 0xa3ba00#64, regs := r6 }
  have t5 : HwS s5 s6 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ibd4
    have := hwStep_of_fetch (s := s5) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_mov64 s5 (by decide) (by decide), show s5.regs.read 13#5 = BitVec.ofNat 64 (π i) by
      simp [s5, r5, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 12#5), h13, π]] at this
    simpa only [s6, s5, r6, State.advancePC, setR, show (0xa3b9fc#64 : Word) + 4#64 = 0xa3ba00#64 by decide] using this
  -- bd8: cmp x24, x12
  let ps7 := (AddWithCarry64 (BitVec.ofNat 64 (lines * L)) (~~~(BitVec.ofNat 64 (i + 1))) true).2
  let s7 : State := { s6 with pc := 0xa3ba04#64, pstate := ps7 }
  have t6 : HwS s6 s7 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ibd8
    have := hwStep_of_fetch (s := s6) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_cmp_reg s6 (by decide) (by decide),
        show s6.regs.read 24#5 = BitVec.ofNat 64 (lines * L) by simp [s6, r6, r5, read_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 10#5), read_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 12#5), h24],
        show s6.regs.read 12#5 = BitVec.ofNat 64 (i + 1) by simp [s6, r6, r5, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 10#5)]] at this
    simpa only [s7, s6, ps7, State.advancePC, State.setPState, show (0xa3ba00#64 : Word) + 4#64 = 0xa3ba04#64 by decide] using this
  -- bdc: fmadd d3, d3, d5, d4
  let f8 := f4 ||| evalFp3OpFlags64 false false prod prevRes rC
  let v8 := v4.write 3#5 (rhs.zeroExtend 128)
  let s8 : State := { s7 with pc := 0xa3ba08#64, vregs := v8, fpsr := f8 }
  have t7 : HwS s7 s8 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ibdc
    have := hwStep_of_fetch (s := s7) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fmadd64 s7 3#5 3#5 5#5 4#5] at this
    have hd3 : s7.readVReg64 3#5 = prod := by simp [State.readVReg64, State.readVReg128, s7, s6, s5, s4, v4, vread64_write_eq]
    have hd5 : s7.readVReg64 5#5 = prevRes := by
      simp [State.readVReg64, State.readVReg128, s7, s6, s5, s4, v4, v3, vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 3#5), vread64_write_eq]
    have hd4 : s7.readVReg64 4#5 = rC := by
      simp [State.readVReg64, State.readVReg128, s7, s6, s5, s4, v4, v3, v2,
        vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 3#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 5#5), vread64_write_eq]
    rw [hd3, hd5, hd4] at this
    simpa only [s8, s7, s6, s5, s4, v8, f8, rhs, fpFma64_eq_fp3Op, State.advancePC, setD, State.orFpsr, show (0xa3ba04#64 : Word) + 4#64 = 0xa3ba08#64 by decide] using this
  -- be0: fmul d3, d1, d3
  let f9 := f8 ||| evalFp2OpFlags64 0#4 beta' rhs
  let v9 := v8.write 3#5 (res'.zeroExtend 128)
  let s9 : State := { s8 with pc := 0xa3ba0c#64, vregs := v9, fpsr := f9 }
  have t8 : HwS s8 s9 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ibe0
    have := hwStep_of_fetch (s := s8) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fmul64 s8 3#5 1#5 3#5] at this
    have hd1 : s8.readVReg64 1#5 = beta' := by
      simp [State.readVReg64, State.readVReg128, s8, v8, v4, v3, v2, v1,
        vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5), vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 5#5),
        vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 4#5), vread64_write_eq]
    have hd3 : s8.readVReg64 3#5 = rhs := by simp [State.readVReg64, State.readVReg128, s8, v8, vread64_write_eq]
    rw [hd1, hd3] at this
    simpa only [s9, s8, v9, f9, res', State.advancePC, setD, State.orFpsr, show (0xa3ba08#64 : Word) + 4#64 = 0xa3ba0c#64 by decide] using this
  -- be4: str d3, [x20, x14]
  let s10 : State := { s9 with pc := 0xa3ba10#64, mem := m1 }
  have h6r : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 12#5 → r6.read j = s.regs.read j := fun j a10 a12 => by
    simp [r6, r5, read_write_ne _ a10, read_write_ne _ a12]
  have t9 : HwS s9 s10 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ibe4
    have hr20 : s9.regs.read 20#5 = p.res := (h6r 20#5 (by decide) (by decide)).trans h20
    have hr14 : s9.regs.read 14#5 = off8 (π i) := (h6r 14#5 (by decide) (by decide)).trans h14
    have hcw : s9.mem.canWrite (s9.regs.read 20#5 + s9.regs.read 14#5) 8 = true := by
      rw [hr20, hr14]; exact hfm.wrRes (π i) hpiC
    have := hwStep_of_fetch (s := s9) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_str_d_reg s9 3#5 (by decide) (by decide) hcw, hr20, hr14,
        show s9.readVReg64 3#5 = res' by simp [State.readVReg64, State.readVReg128, s9, v9, vread64_write_eq]] at this
    simpa only [s10, s9, m1, State.advancePC, State.setMem, show (0xa3ba0c#64 : Word) + 4#64 = 0xa3ba10#64 by decide] using this
  have hload1 : c.LoadedA m1 := loadedA_write64 (v := res') hload (hfm.wrRes (π i) hpiC)
  have hloadT1 : solveIndirectTailCode.LoadedA m1 := loadedA_write64 (v := res') hloadT (hfm.wrRes (π i) hpiC)
  have hfm1 : IndirectFastMemOk Z x22 x23 p (lines * L) m1 := hfm.writeRes hpiC res'
  -- be8: b.hi 0xa3b9b4
  have hhi : ConditionHolds .HI ps7 = decide (i + 1 < lines * L) := by
    dsimp only [ps7]; rw [condHI_sub_eq]; simp only [BitVec.lt_def, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  let s11 : State := { s10 with pc := if i + 1 < lines * L then 0xa3b9b4#64 else 0xa3ba14#64 }
  have t10 : HwS s10 s11 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ibe8
    by_cases hlt : i + 1 < lines * L
    · have := hwStep_bCond_to (s := s10) (target := 0xa3b9b4#64) hrun (fetchMem_of_loaded hload1 hf hd) (by simp [s10, s9, s8, s7, hhi, hlt]) (by simp only [s10]; decide)
      simpa only [s11, hlt, ↓reduceIte] using this
    · have := hwStep_bCond_fall (s := s10) (next := 0xa3ba14#64) hrun (fetchMem_of_loaded hload1 hf hd) (by simp [s10, s9, s8, s7, hhi, hlt]) (by simp only [s10]; decide)
      simpa only [s11, hlt, ↓reduceIte] using this
  have hS : Core.Steps HwS (InD D) s s11 :=
    .step ⟨hpc ▸ hD 0xa3b9e8#64 (by decide) (by decide), hrun⟩ t0
    (.step ⟨hD 0xa3b9ec#64 (by decide) (by decide), hrun⟩ t1
    (.step ⟨hD 0xa3b9f0#64 (by decide) (by decide), hrun⟩ t2
    (.step ⟨hD 0xa3b9f4#64 (by decide) (by decide), hrun⟩ t3
    (.step ⟨hD 0xa3b9f8#64 (by decide) (by decide), hrun⟩ t4
    (.step ⟨hD 0xa3b9fc#64 (by decide) (by decide), hrun⟩ t5
    (.step ⟨hD 0xa3ba00#64 (by decide) (by decide), hrun⟩ t6
    (.step ⟨hD 0xa3ba04#64 (by decide) (by decide), hrun⟩ t7
    (.step ⟨hD 0xa3ba08#64 (by decide) (by decide), hrun⟩ t8
    (.step ⟨hD 0xa3ba0c#64 (by decide) (by decide), hrun⟩ t9
    (.step ⟨hD 0xa3ba10#64 (by decide) (by decide), hrun⟩ t10 (.refl _)))))))))))
  have hvOther : ∀ v : BitVec 5, v ≠ 1#5 → v ≠ 3#5 → v ≠ 4#5 → v ≠ 5#5 → s11.readVReg64 v = s.readVReg64 v := fun v a1 a3 a4 a5 => by
    simp [State.readVReg64, State.readVReg128, s11, s10, s9, v9, v8, v4, v3, v2, v1,
      vread64_write_ne _ a1, vread64_write_ne _ a3, vread64_write_ne _ a4, vread64_write_ne _ a5]
  exact ⟨s11, hS, hrun, rfl, rfl, hload1, hloadT1, hfm1,
    by simp [s11, s10, s9, s8, s7, s6, r6, π],
    by simp [s11, s10, s9, s8, s7, s6, r6, r5, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 10#5)],
    fun j a10 a12 => h6r j a10 a12,
    (hvOther 0#5 (by decide) (by decide) (by decide) (by decide)).trans hd0,
    by simp only [State.readVReg64, State.readVReg128, s11, s10, s9, v9, v8, v4, v3, v2, v1, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5), vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 4#5), vread64_write_eq]; rfl,
    (hvOther 2#5 (by decide) (by decide) (by decide) (by decide)).trans hd2,
    hvOther 8#5 (by decide) (by decide) (by decide) (by decide),
    hvOther 9#5 (by decide) (by decide) (by decide) (by decide), rfl⟩

/-- Induction over the original indirect forward loop (`0xa3b9b4..0xa3ba14`) for `rem' + 1` iterations. -/
private theorem orig_ind_fwd_loop {Z : Word → Prop} {c : Code} {D : Dom} (dc : IndirectOrigDec c)
    (hD : ∀ a : Word, a.toNat ≥ 0xa3b968 → a.toNat < 0xa3ba64 → D.mem a)
    {x22 x23 : Word} {p : IndirectPtrs} {lines L : Nat}
    (hL : L ≥ 2) (hlines : lines ≥ 4) (hn32 : lines * L < 2 ^ 32)
    (hg : indirectGuards p (lines * L) = true) (m0 : Memory) (a b : Word)
    (hrev0 : ∀ t < lines * L, m0.read64 (p.rev + off8 t) = BitVec.ofNat 64 (transposePerm lines L t))
    (hfm0 : IndirectFastMemOk Z x22 x23 p (lines * L) m0) :
    ∀ (rem' i : Nat) (s : State) (resM tmpM : Nat → Word),
    i ≥ 1 → i + rem' + 1 = lines * L →
    s.pc = 0xa3b9b4#64 → s.status = .Running → c.LoadedA s.mem → solveIndirectTailCode.LoadedA s.mem →
    IndirectFastMemOk Z x22 x23 p (lines * L) s.mem →
    MemModScratch Z p (lines * L) m0 s.mem →
    (∀ t < i, s.mem.read64 (p.res + off8 (transposePerm lines L t)) = resM (transposePerm lines L t)) →
    (∀ t, 1 ≤ t → t < i → s.mem.read64 (p.tmp + off8 t) = tmpM t) →
    s.regs.read 8#5 = p.tmp → s.regs.read 9#5 = p.rev →
    s.regs.read 10#5 = BitVec.ofNat 64 (transposePerm lines L (i - 1)) →
    s.regs.read 11#5 = p.r → s.regs.read 12#5 = BitVec.ofNat 64 i →
    s.regs.read 20#5 = p.res → s.regs.read 24#5 = BitVec.ofNat 64 (lines * L) →
    s.regs.read 25#5 = p.l → s.regs.read 26#5 = p.d → s.regs.read 27#5 = p.u →
    s.readVReg64 0#5 = one64 → s.readVReg64 2#5 = fpNeg fpFormat64 a →
    s.readVReg64 8#5 = b → s.readVReg64 9#5 = a →
    let arr := arrOfMem a b p m0
    let π := transposePerm lines L
    match fwdSweep arr π i (rem' + 1) (s.readVReg64 1#5) (resM (π (i - 1))) resM tmpM with
    | none => ∃ s', Core.Steps HwS (InD D) s s' ∧ s'.pc = 0xa3be4c#64 ∧ s'.status = .Running
    | some (_, _, resOut, tmpOut) =>
      ∃ s', Core.Steps HwS (InD D) s s' ∧ s'.pc = 0xa3ba14#64 ∧ s'.status = .Running ∧
        s'.sp = s.sp ∧ c.LoadedA s'.mem ∧ solveIndirectTailCode.LoadedA s'.mem ∧
        IndirectFastMemOk Z x22 x23 p (lines * L) s'.mem ∧
        MemMatchesMaps Z p (lines * L) m0 s'.mem resOut tmpOut ∧
        s'.regs.read 8#5 = p.tmp ∧ s'.regs.read 9#5 = p.rev ∧ s'.regs.read 19#5 = s.regs.read 19#5 ∧
        (∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat ≤ 30 → s'.regs.read j = s.regs.read j) ∧
        s'.readVReg64 8#5 = b ∧ s'.readVReg64 9#5 = a := by
  have hn64 : 8 * (lines * L) < 2 ^ 64 := by omega
  have hg' := hg; unfold indirectGuards at hg'; simp only [Bool.and_eq_true] at hg'
  have hDisjRT := checkDisjoint_sound _ _ _ _ hg'.1.1.1.1.1.1.1.1.1.1
  let π := transposePerm lines L
  let arr := arrOfMem a b p m0
  intro rem'
  induction rem' with
  | zero =>
    intro i s resM tmpM hi1 hsum hpc hrun hload hloadT hfm hscr hresEq htmpEq
      h8 h9 h10 h11 h12 h20 h24 h25 h26 h27 hd0 hd2 hd8 hd9
    have hi2 : i < lines * L := by omega
    have hpiP : π (i - 1) < lines * L := transposePerm_lt lines L (i - 1) (by omega) (by omega)
    have hpiC : π i < lines * L := transposePerm_lt lines L i (by omega) hi2
    have ⟨hrS, hlS, hdS, huS, hrevS⟩ := arrOfMem_eq_of_scratch hn64 hg hfm0 hscr
    obtain ⟨sA, hSA, hrunA, hspA, hmemA, hloadA, hloadTA, hfmA, hA13, hA14, hAr, hAd0, hAd1, hAd2, hAd3, hAd8, hAd9, hApc⟩ :=
      orig_ind_fwd_stepA dc hD hL hlines hn32 hi1 hi2 hg hpc hrun hload hloadT hfm h8 h9 h10 h12 h25 h26 h27
        ((hrevS i hi2).trans (hrev0 i hi2))
    let tv := fpMul64 (s.readVReg64 1#5) (fpMul64 (arr.u (π (i - 1))) a)
    let sub : Word := (fp3Op fpFormat64 false true tv (arr.l (π i)) (arr.d (π i))).1
    let denom : Word := (fp3Op fpFormat64 false false a sub b).1
    have htvEq : fpMul64 (s.readVReg64 1#5) (fpMul64 (s.mem.read64 (p.u + off8 (π (i - 1)))) (s.readVReg64 9#5)) = tv := by
      rw [huS (π (i - 1)) hpiP, hd9]; rfl
    have hdenEq : (fp3Op fpFormat64 false false (s.readVReg64 9#5)
        (fp3Op fpFormat64 false true (fpMul64 (s.readVReg64 1#5) (fpMul64 (s.mem.read64 (p.u + off8 (π (i - 1)))) (s.readVReg64 9#5)))
          (s.mem.read64 (p.l + off8 (π i))) (s.mem.read64 (p.d + off8 (π i)))).1 (s.readVReg64 8#5)).1 = denom := by
      rw [htvEq, hlS (π i) hpiC, hdS (π i) hpiC, hd8, hd9]; rfl
    rw [hdenEq] at hApc hAd1
    dsimp only; rw [fwdSweep]; dsimp only
    by_cases hz : (evalFpCmp64 false denom 0#64).z = true
    · rw [show thomasFwdStep (arrOfMem a b p m0).a (arrOfMem a b p m0).b ((arrOfMem a b p m0).u (π (i - 1))) ((arrOfMem a b p m0).l (π i)) ((arrOfMem a b p m0).d (π i)) ((arrOfMem a b p m0).r (π i)) (s.readVReg64 1#5) (resM (π (i - 1))) = none from thomasFwdStep_none hz]
      exact ⟨sA, hSA, by simpa [hz] using hApc, hrunA⟩
    · have hzf : (evalFpCmp64 false denom 0#64).z = false := Bool.eq_false_iff.mpr hz
      let beta' := fpDiv64 one64 denom
      let res' := fpMul64 beta' (fp3Op fpFormat64 false false (fpMul64 (arr.l (π i)) (fpNeg fpFormat64 a)) (resM (π (i - 1))) (arr.r (π i))).1
      have hst : thomasFwdStep (arrOfMem a b p m0).a (arrOfMem a b p m0).b ((arrOfMem a b p m0).u (π (i - 1))) ((arrOfMem a b p m0).l (π i)) ((arrOfMem a b p m0).d (π i)) ((arrOfMem a b p m0).r (π i)) (s.readVReg64 1#5) (resM (π (i - 1))) = some (tv, beta', res') :=
        thomasFwdStep_some hzf
      rw [hst]; dsimp only [fwdSweep]
      have hpcA' : sA.pc = 0xa3b9e8#64 := by simpa [hzf] using hApc
      have hprevA : sA.mem.read64 (p.res + off8 (π (i - 1))) = resM (π (i - 1)) := by
        rw [hmemA, read64_write64_disjoint s.mem (disjoint8_symm (elem8_disjoint_of_ranges hn64 hDisjRT hpiP hi2)), hresEq (i - 1) (by omega)]
      obtain ⟨sB, hSB, hrunB, hspB, hmemB, hloadB, hloadTB, hfmB, _, _, hBr, _, _, _, hBd8, hBd9, hBpc⟩ :=
        orig_ind_fwd_stepB dc hD hL hlines hn32 hi1 hi2 hpcA' hrunA hloadA hloadTA hfmA
          ((hAr 10#5 (by decide) (by decide) (by decide)).trans h10)
          ((hAr 11#5 (by decide) (by decide) (by decide)).trans h11)
          ((hAr 12#5 (by decide) (by decide) (by decide)).trans h12)
          hA13 hA14
          ((hAr 20#5 (by decide) (by decide) (by decide)).trans h20)
          ((hAr 24#5 (by decide) (by decide) (by decide)).trans h24)
          (hAd0.trans hd0) (by rw [hAd2, hAd9, hd9]; exact hd2) (resM (π (i - 1))) hprevA
      have hpcB' : sB.pc = 0xa3ba14#64 := by simpa [show ¬ (i + 1 < lines * L) by omega] using hBpc
      have hrA : sA.mem.read64 (p.r + off8 (π i)) = arr.r (π i) := by
        rw [hmemA, read64_write64_disjoint s.mem (elem8_disjoint_of_ranges hn64 (checkDisjoint_sound _ _ _ _ hg'.1.1.1.1.2) hi2 hpiC), hrS (π i) hpiC]; rfl
      have hres'Eq : fpMul64 (fpDiv64 one64 (sA.readVReg64 1#5))
          (fp3Op fpFormat64 false false (fpMul64 (sA.readVReg64 3#5) (fpNeg fpFormat64 (sA.readVReg64 9#5))) (resM (π (i - 1))) (sA.mem.read64 (p.r + off8 (π i)))).1 = res' := by
        rw [hAd1, hAd3, hlS (π i) hpiC, hAd9, hd9, hrA]; rfl
      have hscrB : MemModScratch Z p (lines * L) m0 sB.mem := by
        rw [hmemB, hmemA]; exact memModScratch_writeRes (memModScratch_writeTmp hscr hi1 hi2 _) hpiC _
      refine ⟨sB, hSA.trans hSB, hpcB', hrunB, hspB.trans hspA, hloadB, hloadTB, hfmB, ?_,
        (hBr 8#5 (by decide) (by decide)).trans ((hAr 8#5 (by decide) (by decide) (by decide)).trans h8),
        (hBr 9#5 (by decide) (by decide)).trans ((hAr 9#5 (by decide) (by decide) (by decide)).trans h9),
        (hBr 19#5 (by decide) (by decide)).trans (hAr 19#5 (by decide) (by decide) (by decide)),
        fun j h1 h2 => (hBr j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)).trans
          (hAr j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)),
        hBd8.trans (hAd8.trans hd8), hBd9.trans (hAd9.trans hd9)⟩
      refine ⟨fun idx hidx => ?_, fun t ht1 ht2 => ?_, hscrB⟩
      · obtain ⟨htLt, htEq⟩ := transposePerm_surj lines L idx (by omega) (by omega) hidx
        let t := (idx % lines) * L + idx / lines
        have hpiT : transposePerm lines L t = idx := htEq
        rw [← hpiT]
        by_cases hti : t = i
        · rw [hti]; rw [hmemB, hres'Eq, read64_write64_eq]; simp only [↓reduceIte]
        · have hne : π t ≠ π i := fun heq => hti (transposePerm_inj lines L t i (by omega) htLt hi2 heq)
          rw [hmemB, hmemA, read64_write64_disjoint _ (elem8_same_disjoint hn64 hDisjRT.1 (Ne.symm hne) hpiC (transposePerm_lt lines L t (by omega) htLt)),
              read64_write64_disjoint _ (disjoint8_symm (elem8_disjoint_of_ranges hn64 hDisjRT (transposePerm_lt lines L t (by omega) htLt) hi2)),
              hresEq t (by omega)]
          simp only [show transposePerm lines L t ≠ transposePerm lines L i from hne, ↓reduceIte]
      · by_cases hti : t = i
        · subst hti
          rw [hmemB, hmemA, read64_write64_disjoint _ (elem8_disjoint_of_ranges hn64 hDisjRT hpiC hi2), read64_write64_eq, htvEq]
          simp only [↓reduceIte]
        · rw [hmemB, hmemA, read64_write64_disjoint _ (elem8_disjoint_of_ranges hn64 hDisjRT hpiC ht2),
              read64_write64_disjoint _ (elem8_same_disjoint hn64 hDisjRT.2.1 (Ne.symm hti) hi2 ht2),
              htmpEq t ht1 (by omega)]
          simp only [hti, ↓reduceIte]
  | succ k ih =>
    intro i s resM tmpM hi1 hsum hpc hrun hload hloadT hfm hscr hresEq htmpEq
      h8 h9 h10 h11 h12 h20 h24 h25 h26 h27 hd0 hd2 hd8 hd9
    have hi2 : i < lines * L := by omega
    have hpiP : π (i - 1) < lines * L := transposePerm_lt lines L (i - 1) (by omega) (by omega)
    have hpiC : π i < lines * L := transposePerm_lt lines L i (by omega) hi2
    have ⟨hrS, hlS, hdS, huS, hrevS⟩ := arrOfMem_eq_of_scratch hn64 hg hfm0 hscr
    obtain ⟨sA, hSA, hrunA, hspA, hmemA, hloadA, hloadTA, hfmA, hA13, hA14, hAr, hAd0, hAd1, hAd2, hAd3, hAd8, hAd9, hApc⟩ :=
      orig_ind_fwd_stepA dc hD hL hlines hn32 hi1 hi2 hg hpc hrun hload hloadT hfm h8 h9 h10 h12 h25 h26 h27
        ((hrevS i hi2).trans (hrev0 i hi2))
    let tv := fpMul64 (s.readVReg64 1#5) (fpMul64 (arr.u (π (i - 1))) a)
    let sub : Word := (fp3Op fpFormat64 false true tv (arr.l (π i)) (arr.d (π i))).1
    let denom : Word := (fp3Op fpFormat64 false false a sub b).1
    have htvEq : fpMul64 (s.readVReg64 1#5) (fpMul64 (s.mem.read64 (p.u + off8 (π (i - 1)))) (s.readVReg64 9#5)) = tv := by
      rw [huS (π (i - 1)) hpiP, hd9]; rfl
    have hdenEq : (fp3Op fpFormat64 false false (s.readVReg64 9#5)
        (fp3Op fpFormat64 false true (fpMul64 (s.readVReg64 1#5) (fpMul64 (s.mem.read64 (p.u + off8 (π (i - 1)))) (s.readVReg64 9#5)))
          (s.mem.read64 (p.l + off8 (π i))) (s.mem.read64 (p.d + off8 (π i)))).1 (s.readVReg64 8#5)).1 = denom := by
      rw [htvEq, hlS (π i) hpiC, hdS (π i) hpiC, hd8, hd9]; rfl
    rw [hdenEq] at hApc hAd1
    dsimp only; rw [fwdSweep]; dsimp only
    by_cases hz : (evalFpCmp64 false denom 0#64).z = true
    · rw [show thomasFwdStep (arrOfMem a b p m0).a (arrOfMem a b p m0).b ((arrOfMem a b p m0).u (π (i - 1))) ((arrOfMem a b p m0).l (π i)) ((arrOfMem a b p m0).d (π i)) ((arrOfMem a b p m0).r (π i)) (s.readVReg64 1#5) (resM (π (i - 1))) = none from thomasFwdStep_none hz]
      exact ⟨sA, hSA, by simpa [hz] using hApc, hrunA⟩
    · have hzf : (evalFpCmp64 false denom 0#64).z = false := Bool.eq_false_iff.mpr hz
      let beta' := fpDiv64 one64 denom
      let res' := fpMul64 beta' (fp3Op fpFormat64 false false (fpMul64 (arr.l (π i)) (fpNeg fpFormat64 a)) (resM (π (i - 1))) (arr.r (π i))).1
      have hst : thomasFwdStep (arrOfMem a b p m0).a (arrOfMem a b p m0).b ((arrOfMem a b p m0).u (π (i - 1))) ((arrOfMem a b p m0).l (π i)) ((arrOfMem a b p m0).d (π i)) ((arrOfMem a b p m0).r (π i)) (s.readVReg64 1#5) (resM (π (i - 1))) = some (tv, beta', res') :=
        thomasFwdStep_some hzf
      rw [hst]; dsimp only
      have hpcA' : sA.pc = 0xa3b9e8#64 := by simpa [hzf] using hApc
      have hprevA : sA.mem.read64 (p.res + off8 (π (i - 1))) = resM (π (i - 1)) := by
        rw [hmemA, read64_write64_disjoint s.mem (disjoint8_symm (elem8_disjoint_of_ranges hn64 hDisjRT hpiP hi2)), hresEq (i - 1) (by omega)]
      obtain ⟨sB, hSB, hrunB, hspB, hmemB, hloadB, hloadTB, hfmB, hB10, hB12, hBr, hBd0, hBd1, hBd2, hBd8, hBd9, hBpc⟩ :=
        orig_ind_fwd_stepB dc hD hL hlines hn32 hi1 hi2 hpcA' hrunA hloadA hloadTA hfmA
          ((hAr 10#5 (by decide) (by decide) (by decide)).trans h10)
          ((hAr 11#5 (by decide) (by decide) (by decide)).trans h11)
          ((hAr 12#5 (by decide) (by decide) (by decide)).trans h12)
          hA13 hA14
          ((hAr 20#5 (by decide) (by decide) (by decide)).trans h20)
          ((hAr 24#5 (by decide) (by decide) (by decide)).trans h24)
          (hAd0.trans hd0) (by rw [hAd2, hAd9, hd9]; exact hd2) (resM (π (i - 1))) hprevA
      have hpcB' : sB.pc = 0xa3b9b4#64 := by simpa [show i + 1 < lines * L by omega] using hBpc
      have hrA : sA.mem.read64 (p.r + off8 (π i)) = arr.r (π i) := by
        rw [hmemA, read64_write64_disjoint s.mem (elem8_disjoint_of_ranges hn64 (checkDisjoint_sound _ _ _ _ hg'.1.1.1.1.2) hi2 hpiC), hrS (π i) hpiC]; rfl
      have hres'Eq : fpMul64 (fpDiv64 one64 (sA.readVReg64 1#5))
          (fp3Op fpFormat64 false false (fpMul64 (sA.readVReg64 3#5) (fpNeg fpFormat64 (sA.readVReg64 9#5))) (resM (π (i - 1))) (sA.mem.read64 (p.r + off8 (π i)))).1 = res' := by
        rw [hAd1, hAd3, hlS (π i) hpiC, hAd9, hd9, hrA]; rfl
      let resM1 := fun idx => if idx = π i then res' else resM idx
      let tmpM1 := fun t => if t = i then tv else tmpM t
      have hscrB : MemModScratch Z p (lines * L) m0 sB.mem := by
        rw [hmemB, hmemA]; exact memModScratch_writeRes (memModScratch_writeTmp hscr hi1 hi2 _) hpiC _
      have hresEqB : ∀ t < i + 1, sB.mem.read64 (p.res + off8 (π t)) = resM1 (π t) := by
        intro t ht
        by_cases hti : t = i
        · subst hti; rw [hmemB, hres'Eq, read64_write64_eq]; simp only [resM1, ↓reduceIte]
        · have hne : π t ≠ π i := fun heq => hti (transposePerm_inj lines L t i (by omega) (by omega) hi2 heq)
          rw [hmemB, hmemA, read64_write64_disjoint _ (elem8_same_disjoint hn64 hDisjRT.1 (Ne.symm hne) hpiC (transposePerm_lt lines L t (by omega) (by omega))),
              read64_write64_disjoint _ (disjoint8_symm (elem8_disjoint_of_ranges hn64 hDisjRT (transposePerm_lt lines L t (by omega) (by omega)) hi2)),
              hresEq t (by omega)]
          simp only [resM1, show π t ≠ π i from hne, ↓reduceIte]; rfl
      have htmpEqB : ∀ t, 1 ≤ t → t < i + 1 → sB.mem.read64 (p.tmp + off8 t) = tmpM1 t := by
        intro t ht1 ht2
        by_cases hti : t = i
        · subst hti; rw [hmemB, hmemA, read64_write64_disjoint _ (elem8_disjoint_of_ranges hn64 hDisjRT hpiC hi2), read64_write64_eq, htvEq]; simp [tmpM1]
        · rw [hmemB, hmemA, read64_write64_disjoint _ (elem8_disjoint_of_ranges hn64 hDisjRT hpiC (by omega)),
              read64_write64_disjoint _ (elem8_same_disjoint hn64 hDisjRT.2.1 (Ne.symm hti) hi2 (by omega)),
              htmpEq t ht1 (by omega)]
          simp [tmpM1, hti]
      have hRec := ih (i + 1) sB resM1 tmpM1 (by omega) (by omega) hpcB' hrunB hloadB hloadTB hfmB hscrB
        hresEqB htmpEqB
        ((hBr 8#5 (by decide) (by decide)).trans ((hAr 8#5 (by decide) (by decide) (by decide)).trans h8))
        ((hBr 9#5 (by decide) (by decide)).trans ((hAr 9#5 (by decide) (by decide) (by decide)).trans h9))
        (by simpa [Nat.add_sub_cancel] using hB10)
        ((hBr 11#5 (by decide) (by decide)).trans ((hAr 11#5 (by decide) (by decide) (by decide)).trans h11))
        hB12
        ((hBr 20#5 (by decide) (by decide)).trans ((hAr 20#5 (by decide) (by decide) (by decide)).trans h20))
        ((hBr 24#5 (by decide) (by decide)).trans ((hAr 24#5 (by decide) (by decide) (by decide)).trans h24))
        ((hBr 25#5 (by decide) (by decide)).trans ((hAr 25#5 (by decide) (by decide) (by decide)).trans h25))
        ((hBr 26#5 (by decide) (by decide)).trans ((hAr 26#5 (by decide) (by decide) (by decide)).trans h26))
        ((hBr 27#5 (by decide) (by decide)).trans ((hAr 27#5 (by decide) (by decide) (by decide)).trans h27))
        hBd0 (by rw [hBd2, hAd9, hd9]) (hBd8.trans (hAd8.trans hd8)) (hBd9.trans (hAd9.trans hd9))
      have hBbeta : sB.readVReg64 1#5 = beta' := by rw [hBd1, hAd1]
      have hBprev : resM1 (π (i + 1 - 1)) = res' := by simp [resM1]
      dsimp only at hRec
      rw [hBbeta, hBprev] at hRec
      cases hfw : fwdSweep arr π (i + 1) (k + 1) beta' res' resM1 tmpM1 with
      | none =>
        rw [hfw] at hRec
        obtain ⟨sf, hSf, hpcF, hrunF⟩ := hRec
        exact ⟨sf, (hSA.trans hSB).trans hSf, hpcF, hrunF⟩
      | some out =>
        rcases out with ⟨bO, rO, resO, tmpO⟩
        rw [hfw] at hRec
        obtain ⟨sf, hSf, hpcF, hrunF, hspF, hldF, hldTF, hfmF, hmatF, h8F, h9F, h19F, hcalF, hd8F, hd9F⟩ := hRec
        exact ⟨sf, (hSA.trans hSB).trans hSf, hpcF, hrunF, hspF.trans (hspB.trans hspA), hldF, hldTF, hfmF, hmatF,
          h8F, h9F, h19F.trans ((hBr 19#5 (by decide) (by decide)).trans (hAr 19#5 (by decide) (by decide) (by decide))),
          fun j h1 h2 => (hcalF j h1 h2).trans ((hBr j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)).trans
            (hAr j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1))),
          hd8F, hd9F⟩

/-- Single iteration of original indirect backward loop (`0xa3ba28..0xa3ba58`). -/
private theorem orig_ind_bwd_step {Z : Word → Prop} {c : Code} {D : Dom} (dc : IndirectOrigDec c)
    (hD : ∀ a : Word, a.toNat ≥ 0xa3b968 → a.toNat < 0xa3ba64 → D.mem a)
    {s : State} {x22 x23 : Word} {p : IndirectPtrs} {lines L k : Nat}
    (hL : L ≥ 2) (_hlines : lines ≥ 4) (hn32 : lines * L < 2 ^ 32)
    (hk1 : 1 ≤ k) (hk2 : k + 1 < lines * L)
    (hpc : s.pc = 0xa3ba28#64) (hrun : s.status = .Running)
    (hload : c.LoadedA s.mem) (hloadT : solveIndirectTailCode.LoadedA s.mem)
    (hfm : IndirectFastMemOk Z x22 x23 p (lines * L) s.mem)
    (h8 : s.regs.read 8#5 = p.tmp) (h9 : s.regs.read 9#5 = p.rev)
    (h10 : s.regs.read 10#5 = BitVec.ofNat 64 k) (h20 : s.regs.read 20#5 = p.res)
    (hrevK : s.mem.read64 (p.rev + off8 k) = BitVec.ofNat 64 (transposePerm lines L k))
    (hrevK1 : s.mem.read64 (p.rev + off8 (k + 1)) = BitVec.ofNat 64 (transposePerm lines L (k + 1))) :
    let π := transposePerm lines L
    let tv := s.mem.read64 (p.tmp + off8 (k + 1))
    let rNext := s.mem.read64 (p.res + off8 (π (k + 1)))
    let rCur := s.mem.read64 (p.res + off8 (π k))
    let y := thomasBwdStep tv rNext rCur
    let m1 := s.mem.write64 (p.res + off8 (π k)) y
    ∃ s', Core.Steps HwS (InD D) s s' ∧ s'.status = .Running ∧
      s'.sp = s.sp ∧ s'.mem = m1 ∧ c.LoadedA s'.mem ∧ solveIndirectTailCode.LoadedA s'.mem ∧
      IndirectFastMemOk Z x22 x23 p (lines * L) s'.mem ∧
      s'.regs.read 10#5 = BitVec.ofNat 64 (k - 1) ∧
      (∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → s'.regs.read j = s.regs.read j) ∧
      s'.readVReg64 8#5 = s.readVReg64 8#5 ∧ s'.readVReg64 9#5 = s.readVReg64 9#5 ∧
      s'.pc = if k - 1 ≠ 0 then 0xa3ba28#64 else 0xa3ba58#64 := by
  let π := transposePerm lines L
  have hpiK : π k < lines * L := transposePerm_lt lines L k (by omega) (by omega)
  have hpiK1 : π (k + 1) < lines * L := transposePerm_lt lines L (k + 1) (by omega) hk2
  let tv := s.mem.read64 (p.tmp + off8 (k + 1))
  let rNext := s.mem.read64 (p.res + off8 (π (k + 1)))
  let rCur := s.mem.read64 (p.res + off8 (π k))
  let y := thomasBwdStep tv rNext rCur
  let m1 := s.mem.write64 (p.res + off8 (π k)) y
  -- c00: lsl x11, x10, #3
  let r1 := s.regs.write 11#5 (off8 k)
  let s1 : State := { s with pc := 0xa3ba2c#64, regs := r1 }
  have t0 : HwS s s1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ic00
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
    rw [exec_lsl3_64 s (by decide) (by decide), h10, lsl3_ofNat] at this
    simpa only [s1, r1, hpc, State.advancePC, setR, show (0xa3ba28#64 : Word) + 4#64 = 0xa3ba2c#64 by decide] using this
  -- c04: subs x10, x10, #1
  let ps2 := (AddWithCarry64 (BitVec.ofNat 64 k) (~~~1#64) true).2
  have hsubK : BitVec.ofNat 64 k - 1#64 = BitVec.ofNat 64 (k - 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have h1 : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
    have h2 : (k - 1) % 2 ^ 64 = k - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  let r2 := r1.write 10#5 (BitVec.ofNat 64 (k - 1))
  let s2 : State := { s1 with pc := 0xa3ba30#64, regs := r2, pstate := ps2 }
  have t1 : HwS s1 s2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ic04
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_sub_imm64_s s1 (by decide) (by decide) 1#12,
        show s1.regs.read 10#5 = BitVec.ofNat 64 k by simp [s1, r1, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 11#5), h10],
        show BitVec.zeroExtend 64 (1#12 : BitVec 12) = 1#64 by decide, hsubK] at this
    simpa only [s2, s1, r2, ps2, State.advancePC, setR, State.setPState, show (0xa3ba2c#64 : Word) + 4#64 = 0xa3ba30#64 by decide] using this
  -- c08: add x12, x9, x11
  let r3 := r2.write 12#5 (p.rev + off8 k)
  let s3 : State := { s2 with pc := 0xa3ba34#64, regs := r3 }
  have t2 : HwS s2 s3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ic08
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_add_shift s2 (by decide) (by decide) (by decide) 0,
        show s2.regs.read 9#5 = p.rev by simp [s2, r2, r1, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5), read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 11#5), h9],
        show s2.regs.read 11#5 = off8 k by simp [s2, r2, r1, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 10#5)],
        show off8 k <<< (0 % 64) = off8 k by simp] at this
    simpa only [s3, s2, r3, State.advancePC, setR, show (0xa3ba30#64 : Word) + 4#64 = 0xa3ba34#64 by decide] using this
  -- c0c: add x11, x8, x11
  let r4 := r3.write 11#5 (p.tmp + off8 k)
  let s4 : State := { s3 with pc := 0xa3ba38#64, regs := r4 }
  have t3 : HwS s3 s4 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ic0c
    have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_add_shift s3 (by decide) (by decide) (by decide) 0,
        show s3.regs.read 8#5 = p.tmp by simp [s3, r3, r2, r1, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 12#5), read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5), read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 11#5), h8],
        show s3.regs.read 11#5 = off8 k by simp [s3, r3, r2, r1, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 12#5), read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 10#5)],
        show off8 k <<< (0 % 64) = off8 k by simp] at this
    simpa only [s4, s3, r4, State.advancePC, setR, show (0xa3ba34#64 : Word) + 4#64 = 0xa3ba38#64 by decide] using this
  -- c10: ldp x13, x12, [x12]
  let r5 := (r4.write 13#5 (BitVec.ofNat 64 (π k))).write 12#5 (BitVec.ofNat 64 (π (k + 1)))
  let s5 : State := { s4 with pc := 0xa3ba3c#64, regs := r5 }
  have t4 : HwS s4 s5 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ic10
    have hr12 : s4.regs.read 12#5 = p.rev + off8 k := by simp [s4, r4, r3, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 11#5)]
    have hcr1 : s4.mem.canRead (s4.regs.read 12#5 + 0#64) 8 = true := by rw [hr12, BitVec.add_zero]; exact hfm.rdRev k (by omega)
    have hcr2 : s4.mem.canRead (s4.regs.read 12#5 + 0#64 + 8#64) 8 = true := by rw [hr12, BitVec.add_zero, add_off8_1]; exact hfm.rdRev (k + 1) hk2
    have := hwStep_of_fetch (s := s4) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_ldp64_off s4 (by decide) (by decide) (by decide) 0#64 hcr1 hcr2, hr12, BitVec.add_zero, add_off8_1,
        show s4.mem = s.mem from rfl, hrevK, hrevK1] at this
    simpa only [s5, s4, r5, State.advancePC, setR, show (0xa3ba38#64 : Word) + 4#64 = 0xa3ba3c#64 by decide] using this
  -- c14: ldr d2, [x11, #8]
  let v6 := s.vregs.write 2#5 (tv.zeroExtend 128)
  let s6 : State := { s5 with pc := 0xa3ba40#64, vregs := v6 }
  have t5 : HwS s5 s6 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ic14
    have hr11 : s5.regs.read 11#5 = p.tmp + off8 k := by
      simp [s5, r5, r4, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 12#5), read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 13#5)]
    have hcr : s5.mem.canRead (s5.regs.read 11#5 + 8#64) 8 = true := by rw [hr11, add_off8_1]; exact hfm.rdTmp (k + 1) (by omega) hk2
    have := hwStep_of_fetch (s := s5) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_ldr_d_off s5 2#5 (by decide) 8#64 hcr, hr11, add_off8_1] at this
    simpa only [s6, s5, v6, tv, State.advancePC, setD, show (0xa3ba3c#64 : Word) + 4#64 = 0xa3ba40#64 by decide] using this
  -- c18: lsl x13, x13, #3
  let r7 := r5.write 13#5 (off8 (π k))
  let s7 : State := { s6 with pc := 0xa3ba44#64, regs := r7 }
  have t6 : HwS s6 s7 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ic18
    have := hwStep_of_fetch (s := s6) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_lsl3_64 s6 (by decide) (by decide),
        show s6.regs.read 13#5 = BitVec.ofNat 64 (π k) by simp [s6, s5, r5, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 12#5)],
        lsl3_ofNat] at this
    simpa only [s7, s6, r7, State.advancePC, setR, show (0xa3ba40#64 : Word) + 4#64 = 0xa3ba44#64 by decide] using this
  have h7r : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → r7.read j = s.regs.read j := fun j a10 a11 a12 a13 => by
    simp [r7, r5, r4, r3, r2, r1, read_write_ne _ a13, read_write_ne _ a12, read_write_ne _ a11, read_write_ne _ a10]
  -- c1c: ldr d0, [x20, x12, lsl #3]
  let v8 := v6.write 0#5 (rNext.zeroExtend 128)
  let s8 : State := { s7 with pc := 0xa3ba48#64, vregs := v8 }
  have t7 : HwS s7 s8 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ic1c
    have hr20 : s7.regs.read 20#5 = p.res := (h7r 20#5 (by decide) (by decide) (by decide) (by decide)).trans h20
    have hr12 : s7.regs.read 12#5 = BitVec.ofNat 64 (π (k + 1)) := by
      simp [s7, r7, r5, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 13#5)]
    have hcr : s7.mem.canRead (s7.regs.read 20#5 + (s7.regs.read 12#5 <<< 3)) 8 = true := by
      rw [hr20, hr12, lsl3_ofNat]; exact hfm.rdRes (π (k + 1)) hpiK1
    have := hwStep_of_fetch (s := s7) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_ldr_d_reg_lsl3 s7 0#5 (by decide) (by decide) hcr, hr20, hr12, lsl3_ofNat] at this
    simpa only [s8, s7, v8, rNext, State.advancePC, setD, show (0xa3ba44#64 : Word) + 4#64 = 0xa3ba48#64 by decide] using this
  -- c20: ldr d1, [x20, x13]
  let v9 := v8.write 1#5 (rCur.zeroExtend 128)
  let s9 : State := { s8 with pc := 0xa3ba4c#64, vregs := v9 }
  have t8 : HwS s8 s9 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ic20
    have hr20 : s8.regs.read 20#5 = p.res := (h7r 20#5 (by decide) (by decide) (by decide) (by decide)).trans h20
    have hr13 : s8.regs.read 13#5 = off8 (π k) := by simp [s8, s7, r7]
    have hcr : s8.mem.canRead (s8.regs.read 20#5 + s8.regs.read 13#5) 8 = true := by
      rw [hr20, hr13]; exact hfm.rdRes (π k) hpiK
    have := hwStep_of_fetch (s := s8) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_ldr_d_reg s8 1#5 (by decide) (by decide) hcr, hr20, hr13] at this
    simpa only [s9, s8, v9, rCur, State.advancePC, setD, show (0xa3ba48#64 : Word) + 4#64 = 0xa3ba4c#64 by decide] using this
  -- c24: fmsub d0, d2, d0, d1
  let f10 := s.fpsr ||| evalFp3OpFlags64 false true tv rNext rCur
  let v10 := v9.write 0#5 (y.zeroExtend 128)
  let s10 : State := { s9 with pc := 0xa3ba50#64, vregs := v10, fpsr := f10 }
  have t9 : HwS s9 s10 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ic24
    have := hwStep_of_fetch (s := s9) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fmsub64 s9 0#5 2#5 0#5 1#5] at this
    have hd2 : s9.readVReg64 2#5 = tv := by
      simp [State.readVReg64, State.readVReg128, s9, v9, v8, v6,
        vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5), vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 0#5), vread64_write_eq]
    have hd0 : s9.readVReg64 0#5 = rNext := by
      simp [State.readVReg64, State.readVReg128, s9, v9, v8, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), vread64_write_eq]
    have hd1 : s9.readVReg64 1#5 = rCur := by simp [State.readVReg64, State.readVReg128, s9, v9, vread64_write_eq]
    rw [hd2, hd0, hd1] at this
    simpa only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, v10, f10, y, thomasBwdStep, State.advancePC, setD, State.orFpsr, show (0xa3ba4c#64 : Word) + 4#64 = 0xa3ba50#64 by decide] using this
  -- c28: str d0, [x20, x13]
  let s11 : State := { s10 with pc := 0xa3ba54#64, mem := m1 }
  have t10 : HwS s10 s11 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ic28
    have hr20 : s10.regs.read 20#5 = p.res := (h7r 20#5 (by decide) (by decide) (by decide) (by decide)).trans h20
    have hr13 : s10.regs.read 13#5 = off8 (π k) := by simp [s10, s9, s8, s7, r7]
    have hcw : s10.mem.canWrite (s10.regs.read 20#5 + s10.regs.read 13#5) 8 = true := by
      rw [hr20, hr13]; exact hfm.wrRes (π k) hpiK
    have := hwStep_of_fetch (s := s10) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_str_d_reg s10 0#5 (by decide) (by decide) hcw, hr20, hr13,
        show s10.readVReg64 0#5 = y by simp [State.readVReg64, State.readVReg128, s10, v10, vread64_write_eq]] at this
    simpa only [s11, s10, m1, State.advancePC, State.setMem, show (0xa3ba50#64 : Word) + 4#64 = 0xa3ba54#64 by decide] using this
  have hload1 : c.LoadedA m1 := loadedA_write64 (v := y) hload (hfm.wrRes (π k) hpiK)
  have hloadT1 : solveIndirectTailCode.LoadedA m1 := loadedA_write64 (v := y) hloadT (hfm.wrRes (π k) hpiK)
  have hfm1 : IndirectFastMemOk Z x22 x23 p (lines * L) m1 := hfm.writeRes hpiK y
  -- c2c: b.ne 0xa3ba28
  have hne : ConditionHolds .NE ps2 = decide (k - 1 ≠ 0) := by
    dsimp only [ps2]; rw [condNE_sub_eq]
    have hiff : BitVec.ofNat 64 k ≠ 1#64 ↔ k - 1 ≠ 0 := by
      constructor
      · intro h h0; apply h; apply BitVec.eq_of_toNat_eq; simp [show k = 1 by omega]
      · intro h heq; apply h; have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    by_cases h : k - 1 ≠ 0
    · simp [h, hiff.mpr h]
    · simp [h, show BitVec.ofNat 64 k = 1#64 from Classical.byContradiction (fun hn => h (hiff.mp hn))]
  let s12 : State := { s11 with pc := if k - 1 ≠ 0 then 0xa3ba28#64 else 0xa3ba58#64 }
  have t11 : HwS s11 s12 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ic2c
    by_cases h : k - 1 ≠ 0
    · have := hwStep_bCond_to (s := s11) (target := 0xa3ba28#64) hrun (fetchMem_of_loaded hload1 hf hd) (by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, hne, h]) (by simp only [s11]; decide)
      simpa only [s12, ite_eq_left h] using this
    · have := hwStep_bCond_fall (s := s11) (next := 0xa3ba58#64) hrun (fetchMem_of_loaded hload1 hf hd) (by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, hne, h]) (by simp only [s11]; decide)
      simpa only [s12, ite_eq_right h] using this
  have hS : Core.Steps HwS (InD D) s s12 :=
    .step ⟨hpc ▸ hD 0xa3ba28#64 (by decide) (by decide), hrun⟩ t0
    (.step ⟨hD 0xa3ba2c#64 (by decide) (by decide), hrun⟩ t1
    (.step ⟨hD 0xa3ba30#64 (by decide) (by decide), hrun⟩ t2
    (.step ⟨hD 0xa3ba34#64 (by decide) (by decide), hrun⟩ t3
    (.step ⟨hD 0xa3ba38#64 (by decide) (by decide), hrun⟩ t4
    (.step ⟨hD 0xa3ba3c#64 (by decide) (by decide), hrun⟩ t5
    (.step ⟨hD 0xa3ba40#64 (by decide) (by decide), hrun⟩ t6
    (.step ⟨hD 0xa3ba44#64 (by decide) (by decide), hrun⟩ t7
    (.step ⟨hD 0xa3ba48#64 (by decide) (by decide), hrun⟩ t8
    (.step ⟨hD 0xa3ba4c#64 (by decide) (by decide), hrun⟩ t9
    (.step ⟨hD 0xa3ba50#64 (by decide) (by decide), hrun⟩ t10
    (.step ⟨hD 0xa3ba54#64 (by decide) (by decide), hrun⟩ t11 (.refl _))))))))))))
  have hvOther : ∀ v : BitVec 5, v ≠ 0#5 → v ≠ 1#5 → v ≠ 2#5 → s12.readVReg64 v = s.readVReg64 v := fun v a0 a1 a2 => by
    simp [State.readVReg64, State.readVReg128, s12, s11, s10, v10, v9, v8, v6,
      vread64_write_ne _ a0, vread64_write_ne _ a1, vread64_write_ne _ a2]
  exact ⟨s12, hS, hrun, rfl, rfl, hload1, hloadT1, hfm1,
    by simp [s12, s11, s10, s9, s8, s7, r7, r5, r4, r3, r2,
         read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 13#5),
         read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 12#5),
         read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 11#5)],
    fun j a10 a11 a12 a13 => h7r j a10 a11 a12 a13,
    hvOther 8#5 (by decide) (by decide) (by decide),
    hvOther 9#5 (by decide) (by decide) (by decide), rfl⟩

/-- Induction over the original indirect backward loop (`0xa3ba28..0xa3ba58`) for `rem' + 1` steps (`k = rem' + 1` down to `1`). -/
private theorem orig_ind_bwd_loop {Z : Word → Prop} {c : Code} {D : Dom} (dc : IndirectOrigDec c)
    (hD : ∀ a : Word, a.toNat ≥ 0xa3b968 → a.toNat < 0xa3ba64 → D.mem a)
    {x22 x23 : Word} {p : IndirectPtrs} {lines L : Nat}
    (hL : L ≥ 2) (hlines : lines ≥ 4) (hn32 : lines * L < 2 ^ 32)
    (hg : indirectGuards p (lines * L) = true) (m0 : Memory) (tmpM : Nat → Word)
    (hrev0 : ∀ t < lines * L, m0.read64 (p.rev + off8 t) = BitVec.ofNat 64 (transposePerm lines L t))
    (hfm0 : IndirectFastMemOk Z x22 x23 p (lines * L) m0) :
    ∀ (rem' : Nat) (s : State) (resM : Nat → Word),
    rem' + 2 < lines * L →
    s.pc = 0xa3ba28#64 → s.status = .Running → c.LoadedA s.mem → solveIndirectTailCode.LoadedA s.mem →
    IndirectFastMemOk Z x22 x23 p (lines * L) s.mem →
    MemMatchesMaps Z p (lines * L) m0 s.mem resM tmpM →
    s.regs.read 8#5 = p.tmp → s.regs.read 9#5 = p.rev →
    s.regs.read 10#5 = BitVec.ofNat 64 (rem' + 1) → s.regs.read 20#5 = p.res →
    ∃ s', Core.Steps HwS (InD D) s s' ∧ s'.pc = 0xa3ba58#64 ∧ s'.status = .Running ∧
      s'.sp = s.sp ∧ c.LoadedA s'.mem ∧ solveIndirectTailCode.LoadedA s'.mem ∧
      IndirectFastMemOk Z x22 x23 p (lines * L) s'.mem ∧
      MemMatchesMaps Z p (lines * L) m0 s'.mem (bwdSweep (transposePerm lines L) tmpM (rem' + 2) (rem' + 1) resM) tmpM ∧
      s'.regs.read 8#5 = p.tmp ∧ s'.regs.read 9#5 = p.rev ∧ s'.regs.read 19#5 = s.regs.read 19#5 ∧
      (∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat ≤ 30 → s'.regs.read j = s.regs.read j) ∧
      s'.readVReg64 8#5 = s.readVReg64 8#5 ∧ s'.readVReg64 9#5 = s.readVReg64 9#5 := by
  have hn64 : 8 * (lines * L) < 2 ^ 64 := by omega
  have hg' := hg; unfold indirectGuards at hg'; simp only [Bool.and_eq_true] at hg'
  have hDisjRT := checkDisjoint_sound _ _ _ _ hg'.1.1.1.1.1.1.1.1.1.1
  let π := transposePerm lines L
  intro rem'
  induction rem' with
  | zero =>
    intro s resM hlt hpc hrun hload hloadT hfm hmat h8 h9 h10 h20
    have ⟨_, _, _, _, hrevS⟩ := arrOfMem_eq_of_scratch hn64 hg hfm0 hmat.frame
    obtain ⟨s1, hS1, hrun1, hsp1, hmem1, hload1, hloadT1, hfm1, _, h1r, hd8_1, hd9_1, hpc1⟩ :=
      orig_ind_bwd_step dc hD hL hlines hn32 (k := 1) (by omega) hlt hpc hrun hload hloadT hfm h8 h9 h10 h20
        ((hrevS 1 (by omega)).trans (hrev0 1 (by omega))) ((hrevS 2 (by omega)).trans (hrev0 2 (by omega)))
    have hpc1' : s1.pc = 0xa3ba58#64 := by simpa using hpc1
    have hpi1 : π 1 < lines * L := transposePerm_lt lines L 1 (by omega) (by omega)
    have hpi2 : π 2 < lines * L := transposePerm_lt lines L 2 (by omega) (by omega)
    have htv : s.mem.read64 (p.tmp + off8 2) = tmpM 2 := hmat.tmpEq 2 (by omega) (by omega)
    have hr2 : s.mem.read64 (p.res + off8 (π 2)) = resM (π 2) := hmat.resEq (π 2) hpi2
    have hr1 : s.mem.read64 (p.res + off8 (π 1)) = resM (π 1) := hmat.resEq (π 1) hpi1
    refine ⟨s1, hS1, hpc1', hrun1, hsp1, hload1, hloadT1, hfm1, ?_,
      (h1r 8#5 (by decide) (by decide) (by decide) (by decide)).trans h8,
      (h1r 9#5 (by decide) (by decide) (by decide) (by decide)).trans h9,
      h1r 19#5 (by decide) (by decide) (by decide) (by decide),
      fun j h1 h2 => h1r j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1),
      hd8_1, hd9_1⟩
    refine ⟨fun idx hidx => ?_, fun t ht1 ht2 => ?_, hmem1 ▸ memModScratch_writeRes hmat.frame hpi1 _⟩
    · simp only [bwdSweep]; rw [hmem1, htv, hr2, hr1]
      by_cases h1 : idx = π 1
      · subst h1; simp [read64_write64_eq, π]
      · rw [read64_write64_disjoint _ (elem8_same_disjoint hn64 hDisjRT.1 (Ne.symm h1) hpi1 hidx), hmat.resEq idx hidx]; simp [h1, π]
    · rw [hmem1, read64_write64_disjoint _ (elem8_disjoint_of_ranges hn64 hDisjRT hpi1 ht2)]; exact hmat.tmpEq t ht1 ht2
  | succ k ih =>
    intro s resM hlt hpc hrun hload hloadT hfm hmat h8 h9 h10 h20
    have ⟨_, _, _, _, hrevS⟩ := arrOfMem_eq_of_scratch hn64 hg hfm0 hmat.frame
    obtain ⟨s1, hS1, hrun1, hsp1, hmem1, hload1, hloadT1, hfm1, h1_10, h1r, hd8_1, hd9_1, hpc1⟩ :=
      orig_ind_bwd_step dc hD hL hlines hn32 (k := k + 2) (by omega) hlt hpc hrun hload hloadT hfm h8 h9 h10 h20
        ((hrevS (k + 2) (by omega)).trans (hrev0 (k + 2) (by omega)))
        ((hrevS (k + 3) (by omega)).trans (hrev0 (k + 3) (by omega)))
    have hpc1' : s1.pc = 0xa3ba28#64 := by simpa [show k + 2 - 1 ≠ 0 by omega] using hpc1
    have hpiK : π (k + 2) < lines * L := transposePerm_lt lines L (k + 2) (by omega) (by omega)
    have hpiK1 : π (k + 3) < lines * L := transposePerm_lt lines L (k + 3) (by omega) (by omega)
    have htv : s.mem.read64 (p.tmp + off8 (k + 3)) = tmpM (k + 3) := hmat.tmpEq (k + 3) (by omega) (by omega)
    have hrN : s.mem.read64 (p.res + off8 (π (k + 3))) = resM (π (k + 3)) := hmat.resEq (π (k + 3)) hpiK1
    have hrC : s.mem.read64 (p.res + off8 (π (k + 2))) = resM (π (k + 2)) := hmat.resEq (π (k + 2)) hpiK
    let resM1 := fun idx => if idx = π (k + 2) then thomasBwdStep (tmpM (k + 3)) (resM (π (k + 3))) (resM (π (k + 2))) else resM idx
    have hmat1 : MemMatchesMaps Z p (lines * L) m0 s1.mem resM1 tmpM := by
      refine ⟨fun idx hidx => ?_, fun t ht1 ht2 => ?_, hmem1 ▸ memModScratch_writeRes hmat.frame hpiK _⟩
      · rw [hmem1, htv, hrN, hrC]
        by_cases h1 : idx = π (k + 2)
        · subst h1; simp [resM1, read64_write64_eq, π]
        · rw [read64_write64_disjoint _ (elem8_same_disjoint hn64 hDisjRT.1 (Ne.symm h1) hpiK hidx), hmat.resEq idx hidx]; simp [resM1, h1]
      · rw [hmem1, read64_write64_disjoint _ (elem8_disjoint_of_ranges hn64 hDisjRT hpiK ht2)]; exact hmat.tmpEq t ht1 ht2
    obtain ⟨sf, hSf, hpcF, hrunF, hspF, hldF, hldTF, hfmF, hmatF, h8F, h9F, h19F, hcalF, hd8F, hd9F⟩ :=
      ih s1 resM1 (by omega) hpc1' hrun1 hload1 hloadT1 hfm1 hmat1
        ((h1r 8#5 (by decide) (by decide) (by decide) (by decide)).trans h8)
        ((h1r 9#5 (by decide) (by decide) (by decide) (by decide)).trans h9)
        (by simpa [Nat.add_sub_cancel] using h1_10)
        ((h1r 20#5 (by decide) (by decide) (by decide) (by decide)).trans h20)
    have hswEq : bwdSweep π tmpM (k + 2) (k + 1) resM1 = bwdSweep π tmpM (k + 1 + 2) (k + 1 + 1) resM := by
      symm; rw [show k + 1 + 2 = k + 3 by omega, bwdSweep]; simp only [show k + 3 - 1 = k + 2 by omega]; rfl
    rw [hswEq] at hmatF
    exact ⟨sf, hS1.trans hSf, hpcF, hrunF, hspF.trans hsp1, hldF, hldTF, hfmF, hmatF,
      h8F, h9F, h19F.trans (h1r 19#5 (by decide) (by decide) (by decide) (by decide)),
      fun j h1 h2 => (hcalF j h1 h2).trans (h1r j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)),
      hd8F.trans hd8_1, hd9F.trans hd9_1⟩

/-- Complete execution of original indirect solver (`0xa3b970..0xa3ba64` + tail `0xa3bd60..0xa3bd74`),
    parametric over `(c, D)` (`orig` on `DL` or `hook` on `DR`)! -/
private theorem orig_indirect_run {Z : Word → Prop} {c : Code} {D : Dom}
    (dc : IndirectOrigDec c)
    (hD : ∀ a : Word, a.toNat ≥ 0xa3b968 → a.toNat < 0xa3ba64 → D.mem a)
    (hDT : ∀ a : Word, a.toNat ≥ 0xa3bd60 → a.toNat < 0xa3bd74 → D.mem a)
    {s : State} {x22 x23 : Word} {p : IndirectPtrs} {lines L : Nat}
    (hL : L ≥ 2) (hlines : lines ≥ 4) (hn32 : lines * L < 2 ^ 32)
    (hg : indirectGuards p (lines * L) = true)
    (hrev : ∀ t < lines * L, s.mem.read64 (p.rev + off8 t) = BitVec.ofNat 64 (transposePerm lines L t))
    (hpc : s.pc = 0xa3b970#64) (hrun : s.status = .Running)
    (hload : c.LoadedA s.mem) (hloadT : solveIndirectTailCode.LoadedA s.mem)
    (hfm : IndirectFastMemOk Z x22 x23 p (lines * L) s.mem)
    (h9 : s.regs.read 9#5 = p.rev) (h10 : s.regs.read 10#5 = 0#64)
    (h20 : s.regs.read 20#5 = p.res) (h22 : s.regs.read 22#5 = x22) (h23 : s.regs.read 23#5 = x23)
    (h24 : s.regs.read 24#5 = BitVec.ofNat 64 (lines * L))
    (h25 : s.regs.read 25#5 = p.l) (h26 : s.regs.read 26#5 = p.d) (h27 : s.regs.read 27#5 = p.u) :
    let n := lines * L
    let π := transposePerm lines L
    let arr := arrOfMem (s.readVReg64 9#5) (s.readVReg64 8#5) p s.mem
    match seqFwd arr π n (fun _ => 0#64) (fun _ => 0#64) with
    | none =>
      ∃ s', Core.Steps HwS (InD D) s s' ∧ (s'.pc = 0xa3ba80#64 ∨ s'.pc = 0xa3be4c#64) ∧ s'.status = .Running
    | some (_, _, resF, tmpF) =>
      ∃ s', Core.Steps HwS (InD D) s s' ∧ s'.pc = 0xa3bd74#64 ∧ s'.status = .Running ∧
        s'.sp = s.sp ∧ MemMatchesMaps Z p n s.mem s'.mem (bwdSweep π tmpF (n - 1) (n - 1) resF) tmpF ∧
        (∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat ≤ 30 → s'.regs.read j = s.regs.read j) ∧
        s'.readVReg64 8#5 = s.readVReg64 8#5 ∧ s'.readVReg64 9#5 = s.readVReg64 9#5 := by
  have hn8 : 8 ≤ lines * L := by
    have : 4 * 2 ≤ lines * L := Nat.mul_le_mul hlines hL; omega
  have hn64 : 8 * (lines * L) < 2 ^ 64 := by omega
  have hg' := hg; unfold indirectGuards at hg'; simp only [Bool.and_eq_true] at hg'
  have hDisjRT := checkDisjoint_sound _ _ _ _ hg'.1.1.1.1.1.1.1.1.1.1
  let n := lines * L
  let π := transposePerm lines L
  let a := s.readVReg64 9#5; let b := s.readVReg64 8#5
  let arr := arrOfMem a b p s.mem
  have hpi0 : π 0 = 0 := by simp [π, transposePerm]
  have hpi1 : π 1 < n := transposePerm_lt lines L 1 (by omega) (by omega)
  let d0 := s.mem.read64 p.d
  let denom0 : Word := (fp3Op fpFormat64 false false a d0 b).1
  let ps0 := evalFpCmp64 false denom0 0#64
  -- b48..b54: ldr d0, [x26, x10, lsl #3]; fmadd d1, d9, d0, d8; fcmp d1, #0.0; b.eq 0xa3ba80
  let v1 := s.vregs.write 0#5 (d0.zeroExtend 128)
  let s1 : State := { s with pc := 0xa3b974#64, vregs := v1 }
  have t0 : HwS s s1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ib48
    have hcr : s.mem.canRead (s.regs.read 26#5 + (s.regs.read 10#5 <<< 3)) 8 = true := by
      rw [h26, h10, show (0#64 : Word) <<< 3 = 0#64 by decide, BitVec.add_zero]; simpa [off8] using hfm.rdD 0 (by omega)
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
    rw [exec_ldr_d_reg_lsl3 s 0#5 (by decide) (by decide) hcr, h26, h10, show (0#64 : Word) <<< 3 = 0#64 by decide, BitVec.add_zero] at this
    simpa only [s1, v1, d0, hpc, State.advancePC, setD, show (0xa3b970#64 : Word) + 4#64 = 0xa3b974#64 by decide] using this
  let f2 := s.fpsr ||| evalFp3OpFlags64 false false a d0 b
  let v2 := v1.write 1#5 (denom0.zeroExtend 128)
  let s2 : State := { s1 with pc := 0xa3b978#64, vregs := v2, fpsr := f2 }
  have t1 : HwS s1 s2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ib4c
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fmadd64 s1 1#5 9#5 0#5 8#5,
        show s1.readVReg64 0#5 = d0 by simp [State.readVReg64, State.readVReg128, s1, v1, vread64_write_eq],
        show s1.readVReg64 8#5 = b by simp [State.readVReg64, State.readVReg128, s1, v1, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5), b],
        show s1.readVReg64 9#5 = a by simp [State.readVReg64, State.readVReg128, s1, v1, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5), a]] at this
    simpa only [s2, s1, v2, f2, denom0, fpFma64_eq_fp3Op, State.advancePC, setD, State.orFpsr, show (0xa3b974#64 : Word) + 4#64 = 0xa3b978#64 by decide] using this
  let f3 := f2 ||| evalFpCmpFlags64 false denom0 0#64
  let s3 : State := { s2 with pc := 0xa3b97c#64, pstate := ps0, fpsr := f3 }
  have t2 : HwS s2 s3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ib50
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fcmp_zero64 s2 1#5, show s2.readVReg64 1#5 = denom0 by simp [State.readVReg64, State.readVReg128, s2, v2, vread64_write_eq]] at this
    simpa only [s3, s2, ps0, f3, State.advancePC, State.setPState, State.orFpsr, show (0xa3b978#64 : Word) + 4#64 = 0xa3b97c#64 by decide] using this
  have hS03 : Core.Steps HwS (InD D) s s3 :=
    .step ⟨hpc ▸ hD 0xa3b970#64 (by decide) (by decide), hrun⟩ t0
    (.step ⟨hD 0xa3b974#64 (by decide) (by decide), hrun⟩ t1
    (.step ⟨hD 0xa3b978#64 (by decide) (by decide), hrun⟩ t2 (.refl _)))
  dsimp only; rw [show seqFwd arr π n (fun _ => 0#64) (fun _ => 0#64) = seqFwd arr π ((n - 1) + 1) (fun _ => 0#64) (fun _ => 0#64) by congr 1; omega]
  simp only [seqFwd, thomasInit, hpi0, show arr.a = a from rfl, show arr.b = b from rfl,
    show arr.d 0 = d0 by simp [arr, arrOfMem, off8, d0]]
  by_cases hz0 : ps0.z = true
  · simp only [show (evalFpCmp64 false (fp3Op fpFormat64 false false a d0 b).1 0#64).z = true from hz0, ↓reduceIte]
    let sEx : State := { s3 with pc := 0xa3ba80#64 }
    have t3 : HwS s3 sEx := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ib54
      exact hwStep_bCond_to (s := s3) (target := 0xa3ba80#64) hrun (fetchMem_of_loaded hload hf hd) (by simp [ConditionHolds, s3, hz0]) (by simp only [s3]; decide)
    exact ⟨sEx, hS03.trans (.step ⟨hD 0xa3b97c#64 (by decide) (by decide), hrun⟩ t3 (.refl _)), .inl rfl, hrun⟩
  · have hz0f : ps0.z = false := Bool.eq_false_iff.mpr hz0
    simp only [show (evalFpCmp64 false (fp3Op fpFormat64 false false a d0 b).1 0#64).z = false from hz0f, Bool.false_eq_true, ↓reduceIte]
    -- b54..b8c: init & setup for fwd loop
    let b0 := fpDiv64 one64 denom0
    let r0 := s.mem.read64 p.r
    let y0 := fpMul64 b0 r0
    let m1 := s.mem.write64 p.res y0
    let s4 : State := { s3 with pc := 0xa3b980#64 }
    have t3 : HwS s3 s4 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ib54
      exact hwStep_bCond_fall (s := s3) (next := 0xa3b980#64) hrun (fetchMem_of_loaded hload hf hd) (by simp [ConditionHolds, s3, hz0f]) (by simp only [s3]; decide)
    -- b58: fmov d0, #1.0
    let v5 := v2.write 0#5 (one64.zeroExtend 128)
    let s5 : State := { s4 with pc := 0xa3b984#64, vregs := v5 }
    have t4 : HwS s4 s5 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ib58
      have := hwStep_of_fetch (s := s4) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_fmov_one64 s4 0#5] at this
      simpa only [s5, s4, s3, s2, v5, State.advancePC, setD, show (0xa3b980#64 : Word) + 4#64 = 0xa3b984#64 by decide] using this
    -- b5c: lsl x8, x10, #3 (= 0)
    let r6 := s.regs.write 8#5 0#64
    let s6 : State := { s5 with pc := 0xa3b988#64, regs := r6 }
    have t5 : HwS s5 s6 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ib5c
      have := hwStep_of_fetch (s := s5) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_lsl3_64 s5 (by decide) (by decide), show s5.regs.read 10#5 = 0#64 from h10, show (0#64 : Word) <<< 3 = 0#64 by decide] at this
      simpa only [s6, s5, s4, s3, s2, s1, r6, State.advancePC, setR, show (0xa3b984#64 : Word) + 4#64 = 0xa3b988#64 by decide] using this
    -- b60: ldr x11, [x23]
    let r7 := r6.write 11#5 p.r
    let s7 : State := { s6 with pc := 0xa3b98c#64, regs := r7 }
    have t6 : HwS s6 s7 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ib60
      have hr23 : s6.regs.read 23#5 = x23 := by simp [s6, r6, read_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 8#5), h23]
      have hcr : s6.mem.canRead (s6.regs.read 23#5 + 0#64) 8 = true := by rw [hr23, BitVec.add_zero]; exact hfm.rdPtrR
      have := hwStep_of_fetch (s := s6) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_ldr64_off s6 (by decide) (by decide) 0#64 hcr, hr23, BitVec.add_zero, show s6.mem = s.mem from rfl, hfm.valPtrR] at this
      simpa only [s7, s6, r7, State.advancePC, setR, show (0xa3b988#64 : Word) + 4#64 = 0xa3b98c#64 by decide] using this
    -- b64: add x19, x20, x8 (= p.res)
    let r8 := r7.write 19#5 p.res
    let s8 : State := { s7 with pc := 0xa3b990#64, regs := r8 }
    have t7 : HwS s7 s8 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ib64
      have := hwStep_of_fetch (s := s7) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_add_shift s7 (by decide) (by decide) (by decide) 0,
          show s7.regs.read 20#5 = p.res by simp [s7, r7, r6, read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 11#5), read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 8#5), h20],
          show s7.regs.read 8#5 = 0#64 by simp [s7, r7, r6, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 11#5)],
          show (0#64 : Word) <<< (0 % 64) = 0#64 by decide, BitVec.add_zero] at this
      simpa only [s8, s7, r8, State.advancePC, setR, show (0xa3b98c#64 : Word) + 4#64 = 0xa3b990#64 by decide] using this
    -- b68: cmp x24, #1
    let ps9 := (AddWithCarry64 (BitVec.ofNat 64 n) (~~~1#64) true).2
    let s9 : State := { s8 with pc := 0xa3b994#64, pstate := ps9 }
    have t8 : HwS s8 s9 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ib68
      have := hwStep_of_fetch (s := s8) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_cmp_imm64 s8 (by decide) 1#12,
          show s8.regs.read 24#5 = BitVec.ofNat 64 n by simp [s8, r8, r7, r6, read_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 19#5), read_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 11#5), read_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 8#5), h24, n],
          show BitVec.zeroExtend 64 (1#12 : BitVec 12) = 1#64 by decide] at this
      simpa only [s9, s8, ps9, State.advancePC, State.setPState, show (0xa3b990#64 : Word) + 4#64 = 0xa3b994#64 by decide] using this
    -- b6c: fdiv d1, d0, d1
    let f10 := f3 ||| evalFp2OpFlags64 1#4 one64 denom0
    let v10 := v5.write 1#5 (b0.zeroExtend 128)
    let s10 : State := { s9 with pc := 0xa3b998#64, vregs := v10, fpsr := f10 }
    have t9 : HwS s9 s10 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ib6c
      have := hwStep_of_fetch (s := s9) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_fdiv64 s9 1#5 0#5 1#5,
          show s9.readVReg64 0#5 = one64 by simp only [State.readVReg64, State.readVReg128, s9, s8, s7, s6, s5, v5, vread64_write_eq],
          show s9.readVReg64 1#5 = denom0 by simp [State.readVReg64, State.readVReg128, s9, s8, s7, s6, s5, v5, v2, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 0#5), vread64_write_eq]] at this
      simpa only [s10, s9, s8, s7, s6, s5, s4, s3, v10, f10, b0, State.advancePC, setD, State.orFpsr, show (0xa3b994#64 : Word) + 4#64 = 0xa3b998#64 by decide] using this
    -- b70: ldr d2, [x11, x8] (= r[0])
    let v11 := v10.write 2#5 (r0.zeroExtend 128)
    let s11 : State := { s10 with pc := 0xa3b99c#64, vregs := v11 }
    have t10 : HwS s10 s11 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ib70
      have hr11 : s10.regs.read 11#5 = p.r := by simp [s10, s9, s8, r8, r7, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 19#5)]
      have hr8 : s10.regs.read 8#5 = 0#64 := by simp [s10, s9, s8, r8, r7, r6, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 19#5), read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 11#5)]
      have hcr : s10.mem.canRead (s10.regs.read 11#5 + s10.regs.read 8#5) 8 = true := by
        rw [hr11, hr8, BitVec.add_zero]; simpa [off8] using hfm.rdR 0 (by omega)
      have := hwStep_of_fetch (s := s10) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_ldr_d_reg s10 2#5 (by decide) (by decide) hcr, hr11, hr8, BitVec.add_zero] at this
      simpa only [s11, s10, v11, r0, State.advancePC, setD, show (0xa3b998#64 : Word) + 4#64 = 0xa3b99c#64 by decide] using this
    -- b74: fmul d2, d1, d2
    let f12 := f10 ||| evalFp2OpFlags64 0#4 b0 r0
    let v12 := v11.write 2#5 (y0.zeroExtend 128)
    let s12 : State := { s11 with pc := 0xa3b9a0#64, vregs := v12, fpsr := f12 }
    have t11 : HwS s11 s12 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ib74
      have := hwStep_of_fetch (s := s11) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_fmul64 s11 2#5 1#5 2#5,
          show s11.readVReg64 1#5 = b0 by simp [State.readVReg64, State.readVReg128, s11, v11, v10, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5), vread64_write_eq],
          show s11.readVReg64 2#5 = r0 by simp [State.readVReg64, State.readVReg128, s11, v11, vread64_write_eq]] at this
      simpa only [s12, s11, s10, v12, f12, y0, State.advancePC, setD, State.orFpsr, show (0xa3b99c#64 : Word) + 4#64 = 0xa3b9a0#64 by decide] using this
    -- b78: str d2, [x19] (= res[0])
    let s13 : State := { s12 with pc := 0xa3b9a4#64, mem := m1 }
    have t12 : HwS s12 s13 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ib78
      have hr19 : s12.regs.read 19#5 = p.res := by simp [s12, s11, s10, s9, s8, r8]
      have hcw : s12.mem.canWrite (s12.regs.read 19#5 + 0#64) 8 = true := by
        rw [hr19, BitVec.add_zero]; simpa [off8] using hfm.wrRes 0 (by omega)
      have := hwStep_of_fetch (s := s12) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_str_d_off s12 2#5 (by decide) 0#64 hcw, hr19, BitVec.add_zero,
          show s12.readVReg64 2#5 = y0 by simp [State.readVReg64, State.readVReg128, s12, v12, vread64_write_eq]] at this
      simpa only [s13, s12, m1, State.advancePC, State.setMem, show (0xa3b9a0#64 : Word) + 4#64 = 0xa3b9a4#64 by decide] using this
    have hload1 : c.LoadedA m1 := loadedA_write64 (v := y0) hload (by simpa [off8] using hfm.wrRes 0 (by omega))
    have hloadT1 : solveIndirectTailCode.LoadedA m1 := loadedA_write64 (v := y0) hloadT (by simpa [off8] using hfm.wrRes 0 (by omega))
    have hfm1 : IndirectFastMemOk Z x22 x23 p n m1 := by simpa [off8] using hfm.writeRes (show 0 < n by omega) y0
    -- b7c: b.ls 0xa3ba20 (NOT taken since n ≥ 8 > 1)
    let s14 : State := { s13 with pc := 0xa3b9a8#64 }
    have t13 : HwS s13 s14 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ib7c
      have hls : ConditionHolds .LS ps9 = false := by
        dsimp only [ps9]; rw [condLS_sub_eq]; simp only [BitVec.le_def, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega)]; exact decide_eq_false (by omega)
      exact hwStep_bCond_fall (s := s13) (next := 0xa3b9a8#64) hrun (fetchMem_of_loaded hload1 hf hd) (by simp [s13, s12, s11, s10, s9, hls]) (by simp only [s13]; decide)
    -- b80: fneg d2, d9
    let v15 := v12.write 2#5 ((fpNeg fpFormat64 a : Word).zeroExtend 128)
    let s15 : State := { s14 with pc := 0xa3b9ac#64, vregs := v15 }
    have t14 : HwS s14 s15 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ib80
      have := hwStep_of_fetch (s := s14) hrun (fetchMem_of_loaded hload1 hf hd) (by intro h; cases h)
      rw [exec_fneg64 s14 2#5 9#5, show s14.readVReg64 9#5 = a by
        simp [State.readVReg64, State.readVReg128, s14, s13, s12, v12, v11, v10, v5, v2, v1,
          vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 2#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5),
          vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5), a]] at this
      exact this
    -- b84: ldr x8, [x22, #64] (= p.tmp)
    let r16 := r8.write 8#5 p.tmp
    let s16 : State := { s15 with pc := 0xa3b9b0#64, regs := r16 }
    have t15 : HwS s15 s16 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ib84
      have hr22 : s15.regs.read 22#5 = x22 := by
        simp [s15, s14, s13, s12, s11, s10, s9, s8, r8, r7, r6,
          read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 19#5), read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 11#5),
          read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 8#5), h22]
      have hcr : s15.mem.canRead (s15.regs.read 22#5 + 64#64) 8 = true := by rw [hr22]; exact hfm1.rdPtrTmp
      have := hwStep_of_fetch (s := s15) hrun (fetchMem_of_loaded hload1 hf hd) (by intro h; cases h)
      rw [exec_ldr64_off s15 (by decide) (by decide) 64#64 hcr, hr22, show s15.mem = m1 from rfl, hfm1.valPtrTmp] at this
      simpa only [s16, s15, s14, s13, s12, s11, s10, s9, s8, r16, State.advancePC, setR, show (0xa3b9ac#64 : Word) + 4#64 = 0xa3b9b0#64 by decide] using this
    -- b88: mov w12, #1
    let r17 := r16.write 12#5 1#64
    let s17 : State := { s16 with pc := 0xa3b9b4#64, regs := r17 }
    have t16 : HwS s16 s17 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ib88
      have := hwStep_of_fetch (s := s16) hrun (fetchMem_of_loaded hload1 hf hd) (by intro h; cases h)
      rw [exec_movz_imm32 s16 (by decide) 1#16] at this
      simpa only [s17, s16, r17, State.advancePC, setR, show BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (1#16 : BitVec 16)) = 1#64 by decide, show (0xa3b9b0#64 : Word) + 4#64 = 0xa3b9b4#64 by decide] using this
    have hS017 : Core.Steps HwS (InD D) s s17 :=
      hS03.trans (.step ⟨hD 0xa3b97c#64 (by decide) (by decide), hrun⟩ t3
      (.step ⟨hD 0xa3b980#64 (by decide) (by decide), hrun⟩ t4
      (.step ⟨hD 0xa3b984#64 (by decide) (by decide), hrun⟩ t5
      (.step ⟨hD 0xa3b988#64 (by decide) (by decide), hrun⟩ t6
      (.step ⟨hD 0xa3b98c#64 (by decide) (by decide), hrun⟩ t7
      (.step ⟨hD 0xa3b990#64 (by decide) (by decide), hrun⟩ t8
      (.step ⟨hD 0xa3b994#64 (by decide) (by decide), hrun⟩ t9
      (.step ⟨hD 0xa3b998#64 (by decide) (by decide), hrun⟩ t10
      (.step ⟨hD 0xa3b99c#64 (by decide) (by decide), hrun⟩ t11
      (.step ⟨hD 0xa3b9a0#64 (by decide) (by decide), hrun⟩ t12
      (.step ⟨hD 0xa3b9a4#64 (by decide) (by decide), hrun⟩ t13
      (.step ⟨hD 0xa3b9a8#64 (by decide) (by decide), hrun⟩ t14
      (.step ⟨hD 0xa3b9ac#64 (by decide) (by decide), hrun⟩ t15
      (.step ⟨hD 0xa3b9b0#64 (by decide) (by decide), hrun⟩ t16 (.refl _)))))))))))))))
    have h17r : ∀ j : BitVec 5, j ≠ 8#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 19#5 → r17.read j = s.regs.read j := fun j a8 a11 a12 a19 => by
      simp [r17, r16, r8, r7, r6, read_write_ne _ a12, read_write_ne _ a8, read_write_ne _ a19, read_write_ne _ a11]
    have h17d8 : s17.readVReg64 8#5 = b := by
      simp [State.readVReg64, State.readVReg128, s17, s16, s15, v15, v12, v11, v10, v5, v2, v1,
        vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 2#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5),
        vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5), b]
    have h17d9 : s17.readVReg64 9#5 = a := by
      simp [State.readVReg64, State.readVReg128, s17, s16, s15, v15, v12, v11, v10, v5, v2, v1,
        vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 2#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5),
        vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5), a]
    -- Run forward loop from `s17`!
    let resM0 := fun idx => if idx = 0 then y0 else 0#64
    have hFwd := orig_ind_fwd_loop dc hD hL hlines hn32 hg s.mem a b hrev hfm
      (n - 2) 1 s17 resM0 (fun _ => 0#64) (by omega) (by omega) rfl hrun hload1 hloadT1 hfm1
      (by simpa [off8] using memModScratch_writeRes (memModScratch_refl Z p n s.mem) (show 0 < n by omega) y0)
      (fun t ht => by have ht0 : t = 0 := (by omega); subst ht0; simp [s17, s16, s15, s14, s13, m1, hpi0, off8, resM0, read64_write64_eq, π])
      (fun t h1 h2 => by omega)
      (by simp [s17, r17, r16, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 12#5)])
      ((h17r 9#5 (by decide) (by decide) (by decide) (by decide)).trans h9)
      (by show s17.regs.read 10#5 = BitVec.ofNat 64 (transposePerm lines L 0); rw [show transposePerm lines L 0 = 0 from hpi0]; exact (h17r 10#5 (by decide) (by decide) (by decide) (by decide)).trans h10)
      (by simp [s17, r17, r16, r8, r7, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 12#5), read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 19#5)])
      (by simp [s17, r17])
      ((h17r 20#5 (by decide) (by decide) (by decide) (by decide)).trans h20)
      ((h17r 24#5 (by decide) (by decide) (by decide) (by decide)).trans h24)
      ((h17r 25#5 (by decide) (by decide) (by decide) (by decide)).trans h25)
      ((h17r 26#5 (by decide) (by decide) (by decide) (by decide)).trans h26)
      ((h17r 27#5 (by decide) (by decide) (by decide) (by decide)).trans h27)
      (by simp only [State.readVReg64, State.readVReg128, s17, s16, s15, v15, v12, v11, v10, v5, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), vread64_write_eq])
      (by change ((v12.write 2#5 ((fpNeg fpFormat64 a : Word).zeroExtend 128)).read 2#5).truncate 64 = (fpNeg fpFormat64 a : Word); exact vread64_write_eq v12 2#5 (fpNeg fpFormat64 a : Word))
      h17d8 h17d9
    have h17d1 : s17.readVReg64 1#5 = b0 := by
      simp [State.readVReg64, State.readVReg128, s17, s16, s15, v15, v12, v11, v10,
        vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5), vread64_write_eq]
    have h17r0 : resM0 (π 0) = y0 := by simp [resM0, hpi0]
    have hArrR0 : arr.r 0 = r0 := by simp [arr, arrOfMem, off8, r0]
    dsimp only at hFwd
    rw [h17d1, show resM0 (transposePerm lines L (1 - 1)) = y0 from h17r0, show n - 2 + 1 = n - 1 by omega] at hFwd
    rw [hArrR0]
    cases hfw : fwdSweep arr π 1 (n - 1) b0 y0 resM0 (fun _ => 0#64) with
    | none =>
      rw [hfw] at hFwd
      obtain ⟨sEx, hSEx, hpcEx, hrunEx⟩ := hFwd
      exact ⟨sEx, hS017.trans hSEx, .inr hpcEx, hrunEx⟩
    | some out =>
      rcases out with ⟨bF, rF, resF, tmpF⟩
      rw [hfw] at hFwd
      obtain ⟨sF, hSF, hpcF, hrunF, hspF, hldF, hldTF, hfmF, hmatF, hF8, hF9, hF19, hFcal, hFd8, hFd9⟩ := hFwd
      have h17_19 : s17.regs.read 19#5 = p.res := by
        simp [s17, r17, r16, r8, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 12#5), read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 8#5)]
      -- bec: subs x10, x24, #2; bf0: b.ne 0xa3ba28 (taken since n ≥ 8 ≠ 2)
      let psB0 := (AddWithCarry64 (BitVec.ofNat 64 n) (~~~2#64) true).2
      have hsubN2 : BitVec.ofNat 64 n - 2#64 = BitVec.ofNat 64 (n - 2) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      let sB0 : State := { sF with pc := 0xa3ba18#64, regs := sF.regs.write 10#5 (BitVec.ofNat 64 (n - 2)), pstate := psB0 }
      have tB0 : HwS sF sB0 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ibec
        have := hwStep_of_fetch (s := sF) hrunF (fetchMem_of_loaded hldF (hpcF ▸ hf) hd) (by intro h; cases h)
        rw [exec_sub_imm64_s sF (by decide) (by decide) 2#12,
            (hFcal 24#5 (by decide) (by decide)).trans ((h17r 24#5 (by decide) (by decide) (by decide) (by decide)).trans h24),
            show BitVec.zeroExtend 64 (2#12 : BitVec 12) = 2#64 by decide, hsubN2] at this
        simpa only [sB0, psB0, hpcF, State.advancePC, setR, State.setPState, show (0xa3ba14#64 : Word) + 4#64 = 0xa3ba18#64 by decide] using this
      let sB1 : State := { sB0 with pc := 0xa3ba28#64 }
      have tB1 : HwS sB0 sB1 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ibf0
        have hne2 : ConditionHolds .NE psB0 = true := by
          dsimp only [psB0]; rw [condNE_sub_eq, bne_iff_ne]
          exact fun heq => by have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        exact hwStep_bCond_to (s := sB0) (target := 0xa3ba28#64) hrunF (fetchMem_of_loaded hldF hf hd) (by simp [sB0, hne2]) (by simp only [sB0]; decide)
      -- Backward loop `0xa3ba28..0xa3ba58` for `n - 2` iterations (`rem' = n - 3`)!
      obtain ⟨sC, hSC, hpcC, hrunC, hspC, hldC, hldTC, hfmC, hmatC, hC8, hC9, hC19, hCcal, hCd8, hCd9⟩ :=
        orig_ind_bwd_loop dc hD hL hlines hn32 hg s.mem tmpF hrev hfm (n - 3) sB1 resF (by omega) rfl hrunF hldF hldTF hfmF hmatF
          (by simp [sB1, sB0, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5), hF8])
          (by simp [sB1, sB0, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5), hF9])
          (by simp [sB1, sB0, show n - 3 + 1 = n - 2 by omega])
          (by simp [sB1, sB0, read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 10#5), hFcal 20#5 (by decide) (by decide)]; exact (h17r 20#5 (by decide) (by decide) (by decide) (by decide)).trans h20)
      -- Final step: `0xa3ba58..0xa3ba64` + `0xa3bd60..0xa3bd74`!
      have ⟨_, _, _, _, hrevC⟩ := arrOfMem_eq_of_scratch hn64 hg hfm hmatC.frame
      have hC19' : sC.regs.read 19#5 = p.res := by
        rw [hC19]; simp [sB1, sB0, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 10#5), hF19, h17_19]
      -- c30: ldr x9, [x9, #8] (= π 1)
      let rT1 := sC.regs.write 9#5 (BitVec.ofNat 64 (π 1))
      let sT1 : State := { sC with pc := 0xa3ba5c#64, regs := rT1 }
      have tT0 : HwS sC sT1 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ic30
        have hcr : sC.mem.canRead (sC.regs.read 9#5 + 8#64) 8 = true := by rw [hC9]; simpa [off8] using hfmC.rdRev 1 (by omega)
        have := hwStep_of_fetch (s := sC) hrunC (fetchMem_of_loaded hldC (hpcC ▸ hf) hd) (by intro h; cases h)
        rw [exec_ldr64_off sC (by decide) (by decide) 8#64 hcr, hC9,
            show p.rev + 8#64 = p.rev + off8 1 by simp [off8], (hrevC 1 (by omega)).trans (hrev 1 (by omega))] at this
        simpa only [sT1, rT1, hpcC, State.advancePC, setR, show (0xa3ba58#64 : Word) + 4#64 = 0xa3ba5c#64 by decide] using this
      -- c34: add x9, x20, x9, lsl #3 (= p.res + off8 (π 1))
      let rT2 := rT1.write 9#5 (p.res + off8 (π 1))
      let sT2 : State := { sT1 with pc := 0xa3ba60#64, regs := rT2 }
      have tT1 : HwS sT1 sT2 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ic34
        have hr20 : sT1.regs.read 20#5 = p.res := by
          simp [sT1, rT1, read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 9#5), hCcal 20#5 (by decide) (by decide), sB1, sB0, read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 10#5), hFcal 20#5 (by decide) (by decide)]; exact (h17r 20#5 (by decide) (by decide) (by decide) (by decide)).trans h20
        have := hwStep_of_fetch (s := sT1) hrunC (fetchMem_of_loaded hldC hf hd) (by intro h; cases h)
        rw [exec_add_shift sT1 (by decide) (by decide) (by decide) 3, hr20, show sT1.regs.read 9#5 = BitVec.ofNat 64 (π 1) by simp [sT1, rT1], lsl3_shift, lsl3_ofNat] at this
        simpa only [sT2, sT1, rT2, State.advancePC, setR, show (0xa3ba5c#64 : Word) + 4#64 = 0xa3ba60#64 by decide] using this
      -- c38: b 0xa3bd60
      let sT3 : State := { sT2 with pc := 0xa3bd60#64 }
      have tT2 : HwS sT2 sT3 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ic38
        exact hwStep_b_to (s := sT2) (target := 0xa3bd60#64) hrunC (fetchMem_of_loaded hldC hf hd)
      -- Tail `0xa3bd60..0xa3bd74` (5 instructions in `solveIndirectTailCode`)!
      have it0 : (solveIndirectTailCode.fetch 0xa3bd60#64).bind Arm64.decode = some (.ldrSimd .D64 0#5 (.Offset (.gpr 8#5) 8#64)) := rfl
      have it1 : (solveIndirectTailCode.fetch 0xa3bd64#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.Offset (.gpr 9#5) 0#64)) := rfl
      have it2 : (solveIndirectTailCode.fetch 0xa3bd68#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.Offset (.gpr 19#5) 0#64)) := rfl
      have it3 : (solveIndirectTailCode.fetch 0xa3bd6c#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 1#5 true 2#5 0#5 0#5) := rfl
      have it4 : (solveIndirectTailCode.fetch 0xa3bd70#64).bind Arm64.decode = some (.strSimd .D64 0#5 (.Offset (.gpr 19#5) 0#64)) := rfl
      let resMid := bwdSweep π tmpF (n - 3 + 2) (n - 3 + 1) resF
      let tv1 := tmpF 1; let r1v := resMid (π 1); let r0v := resMid 0
      let yFin := thomasBwdStep tv1 r1v r0v
      let mFin := sC.mem.write64 p.res yFin
      have htv1 : sC.mem.read64 (p.tmp + 8#64) = tv1 := by
        simpa [off8] using hmatC.tmpEq 1 (by omega) (by omega)
      have hr1v : sC.mem.read64 (p.res + off8 (π 1)) = r1v := hmatC.resEq (π 1) hpi1
      have hr0v : sC.mem.read64 p.res = r0v := by simpa [off8] using hmatC.resEq 0 (by omega)
      let vT4 := sC.vregs.write 0#5 (tv1.zeroExtend 128)
      let sT4 : State := { sT3 with pc := 0xa3bd64#64, vregs := vT4 }
      have tT3 : HwS sT3 sT4 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp it0
        have hr8 : sT3.regs.read 8#5 = p.tmp := by simp [sT3, sT2, rT2, rT1, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5), hC8]
        have hcr : sT3.mem.canRead (sT3.regs.read 8#5 + 8#64) 8 = true := by rw [hr8]; simpa [off8] using hfmC.rdTmp 1 (by omega) (by omega)
        have := hwStep_of_fetch (s := sT3) hrunC (fetchMem_of_loaded hldTC hf hd) (by intro h; cases h)
        rw [exec_ldr_d_off sT3 0#5 (by decide) 8#64 hcr, hr8, show sT3.mem = sC.mem from rfl, htv1] at this
        simpa only [sT4, sT3, sT2, sT1, vT4, State.advancePC, setD, show (0xa3bd60#64 : Word) + 4#64 = 0xa3bd64#64 by decide] using this
      let vT5 := vT4.write 1#5 (r1v.zeroExtend 128)
      let sT5 : State := { sT4 with pc := 0xa3bd68#64, vregs := vT5 }
      have tT4 : HwS sT4 sT5 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp it1
        have hr9 : sT4.regs.read 9#5 = p.res + off8 (π 1) := by simp [sT4, sT3, sT2, rT2]
        have hcr : sT4.mem.canRead (sT4.regs.read 9#5 + 0#64) 8 = true := by rw [hr9, BitVec.add_zero]; exact hfmC.rdRes (π 1) hpi1
        have := hwStep_of_fetch (s := sT4) hrunC (fetchMem_of_loaded hldTC hf hd) (by intro h; cases h)
        rw [exec_ldr_d_off sT4 1#5 (by decide) 0#64 hcr, hr9, BitVec.add_zero, show sT4.mem = sC.mem from rfl, hr1v] at this
        simpa only [sT5, sT4, vT5, State.advancePC, setD, show (0xa3bd64#64 : Word) + 4#64 = 0xa3bd68#64 by decide] using this
      let vT6 := vT5.write 2#5 (r0v.zeroExtend 128)
      let sT6 : State := { sT5 with pc := 0xa3bd6c#64, vregs := vT6 }
      have tT5 : HwS sT5 sT6 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp it2
        have hr19 : sT5.regs.read 19#5 = p.res := by simp [sT5, sT4, sT3, sT2, rT2, rT1, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 9#5), hC19']
        have hcr : sT5.mem.canRead (sT5.regs.read 19#5 + 0#64) 8 = true := by rw [hr19, BitVec.add_zero]; simpa [off8] using hfmC.rdRes 0 (by omega)
        have := hwStep_of_fetch (s := sT5) hrunC (fetchMem_of_loaded hldTC hf hd) (by intro h; cases h)
        rw [exec_ldr_d_off sT5 2#5 (by decide) 0#64 hcr, hr19, BitVec.add_zero, show sT5.mem = sC.mem from rfl, hr0v] at this
        simpa only [sT6, sT5, vT6, State.advancePC, setD, show (0xa3bd68#64 : Word) + 4#64 = 0xa3bd6c#64 by decide] using this
      let fT7 := sC.fpsr ||| evalFp3OpFlags64 false true tv1 r1v r0v
      let vT7 := vT6.write 0#5 (yFin.zeroExtend 128)
      let sT7 : State := { sT6 with pc := 0xa3bd70#64, vregs := vT7, fpsr := fT7 }
      have tT6 : HwS sT6 sT7 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp it3
        have := hwStep_of_fetch (s := sT6) hrunC (fetchMem_of_loaded hldTC hf hd) (by intro h; cases h)
        rw [exec_fmsub64 sT6 0#5 0#5 1#5 2#5,
            show sT6.readVReg64 0#5 = tv1 by simp [State.readVReg64, State.readVReg128, sT6, vT6, vT5, vT4, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), vread64_write_eq],
            show sT6.readVReg64 1#5 = r1v by simp [State.readVReg64, State.readVReg128, sT6, vT6, vT5, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5), vread64_write_eq],
            show sT6.readVReg64 2#5 = r0v by simp [State.readVReg64, State.readVReg128, sT6, vT6, vread64_write_eq]] at this
        simpa only [sT7, sT6, sT5, sT4, sT3, sT2, sT1, vT7, fT7, yFin, thomasBwdStep, State.advancePC, setD, State.orFpsr, show (0xa3bd6c#64 : Word) + 4#64 = 0xa3bd70#64 by decide] using this
      let sT8 : State := { sT7 with pc := 0xa3bd74#64, mem := mFin }
      have tT7 : HwS sT7 sT8 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp it4
        have hr19 : sT7.regs.read 19#5 = p.res := by simp [sT7, sT6, sT5, sT4, sT3, sT2, rT2, rT1, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 9#5), hC19']
        have hcw : sT7.mem.canWrite (sT7.regs.read 19#5 + 0#64) 8 = true := by rw [hr19, BitVec.add_zero]; simpa [off8] using hfmC.wrRes 0 (by omega)
        have := hwStep_of_fetch (s := sT7) hrunC (fetchMem_of_loaded hldTC hf hd) (by intro h; cases h)
        rw [exec_str_d_off sT7 0#5 (by decide) 0#64 hcw, hr19, BitVec.add_zero,
            show sT7.readVReg64 0#5 = yFin by simp [State.readVReg64, State.readVReg128, sT7, vT7, vread64_write_eq]] at this
        simpa only [sT8, sT7, mFin, State.advancePC, State.setMem, show (0xa3bd70#64 : Word) + 4#64 = 0xa3bd74#64 by decide] using this
      have hSall : Core.Steps HwS (InD D) s sT8 :=
        ((((hS017.trans hSF).trans (.step ⟨hpcF ▸ hD 0xa3ba14#64 (by decide) (by decide), hrunF⟩ tB0
          (.step ⟨hD 0xa3ba18#64 (by decide) (by decide), hrunF⟩ tB1 (.refl _)))).trans hSC).trans
          (.step ⟨hpcC ▸ hD 0xa3ba58#64 (by decide) (by decide), hrunC⟩ tT0
          (.step ⟨hD 0xa3ba5c#64 (by decide) (by decide), hrunC⟩ tT1
          (.step ⟨hD 0xa3ba60#64 (by decide) (by decide), hrunC⟩ tT2
          (.step ⟨hDT 0xa3bd60#64 (by decide) (by decide), hrunC⟩ tT3
          (.step ⟨hDT 0xa3bd64#64 (by decide) (by decide), hrunC⟩ tT4
          (.step ⟨hDT 0xa3bd68#64 (by decide) (by decide), hrunC⟩ tT5
          (.step ⟨hDT 0xa3bd6c#64 (by decide) (by decide), hrunC⟩ tT6
          (.step ⟨hDT 0xa3bd70#64 (by decide) (by decide), hrunC⟩ tT7 (.refl _))))))))))
      have hBwdFin : bwdSweep π tmpF (n - 1) (n - 1) resF = fun idx => if idx = 0 then yFin else resMid idx := by
        rw [show bwdSweep π tmpF (n - 1) (n - 1) resF = bwdSweep π tmpF (n - 1) ((n - 3 + 1) + 1) resF by congr 1; omega]
        rw [bwdSweep_split, show bwdSweep π tmpF (n - 1) (n - 3 + 1) resF = resMid by dsimp only [resMid]; congr 1; omega]
        rw [show n - 1 - (n - 3 + 1) = 1 by omega, bwdSweep]; simp only [show (1 : Nat) - 1 = 0 by decide, hpi0, bwdSweep]; rfl
      refine ⟨sT8, hSall, rfl, hrunC, hspC.trans hspF, ?_, ?_, ?_, ?_⟩
      · rw [hBwdFin]
        refine ⟨fun idx hidx => ?_, fun t ht1 ht2 => ?_, by simpa [off8] using memModScratch_writeRes hmatC.frame (show 0 < n by omega) yFin⟩
        · by_cases h0 : idx = 0
          · subst h0; simp [sT8, mFin, off8, read64_write64_eq]
          · simp only [sT8, mFin, h0, ↓reduceIte]
            have hdis : Disjoint8 p.res (p.res + off8 idx) := by
              simpa [off8] using elem8_same_disjoint hn64 hDisjRT.1 (Ne.symm h0) (show 0 < n by omega) hidx
            rw [read64_write64_disjoint _ hdis]; exact hmatC.resEq idx hidx
        · have hdis : Disjoint8 p.res (p.tmp + off8 t) := by
            simpa [off8] using elem8_disjoint_of_ranges hn64 hDisjRT (show 0 < n by omega) ht2
          rw [show sT8.mem = mFin from rfl, read64_write64_disjoint _ hdis]; exact hmatC.tmpEq t ht1 ht2
      · intro j h1 h2
        have hne9 : j ≠ 9#5 := by intro h; subst h; simp at h1
        have hne10 : j ≠ 10#5 := by intro h; subst h; simp at h1
        have hne8 : j ≠ 8#5 := by intro h; subst h; simp at h1
        have hne11 : j ≠ 11#5 := by intro h; subst h; simp at h1
        have hne12 : j ≠ 12#5 := by intro h; subst h; simp at h1
        have hne19 : j ≠ 19#5 := by intro h; subst h; simp at h1
        simp only [sT8, sT7, sT6, sT5, sT4, sT3, sT2, rT2, rT1, read_write_ne _ hne9]
        rw [hCcal j h1 h2]; simp only [sB1, sB0, read_write_ne _ hne10]
        rw [hFcal j h1 h2]; exact h17r j hne8 hne11 hne12 hne19
      · simp only [State.readVReg64, State.readVReg128, sT8, sT7, vT7, vT6, vT5, vT4,
          vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 2#5),
          vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5)]
        exact hCd8.trans hFd8
      · simp only [State.readVReg64, State.readVReg128, sT8, sT7, vT7, vT6, vT5, vT4,
          vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 2#5),
          vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5)]
        exact hCd9.trans hFd9

/-! ## 3. Post-Write Fallback Overwrite Theorem (`orig_indirect_overwrites_scratch`) -/

/-- **Machine-Code Post-Write Fallback Theorem** for Indirect `TripleBandLinearOp::solve_splitting`:
    Once the 11 `CHECK_DISJOINT` guards and `rev = transposePerm lines L` bijection check pass,
    jumping to `.Lind_fb` (`0x1f01448: ldr x10, [x9]; b 0xa3b970`) from ANY intermediate memory
    state `MemModScratch Z p (lines * L) l2.mem rFb.mem` completely overwrites EVERY `result[0..n-1]`
    (via bijection `π`) and `temp_[1..n-1]`, producing bit-exact `ExitObs Z` on normal returns (`0xa3bd74`)! -/
theorem orig_indirect_overwrites_scratch {Z : Word → Prop} {x22 x23 : Word} {p : IndirectPtrs} {lines L : Nat}
    (hL : L ≥ 2) (hlines : lines ≥ 4) (hn32 : lines * L < 2 ^ 32)
    (hg : indirectGuards p (lines * L) = true)
    (l2 rFb f : State)
    (hrev : ∀ t < lines * L, l2.mem.read64 (p.rev + off8 t) = BitVec.ofNat 64 (transposePerm lines L t))
    (hpcL : l2.pc = 0xa3b970#64) (hpcR : rFb.pc = 0x1f01448#64)
    (hrunL : l2.status = .Running) (hrunR : rFb.status = .Running)
    (hspEq : l2.sp = rFb.sp)
    (hloadL : solveIndirectOrigCode.LoadedA l2.mem) (hloadTL : solveIndirectTailCode.LoadedA l2.mem)
    (hloadRH : solveIndirectHookCode.LoadedA rFb.mem) (hloadTR : solveIndirectTailCode.LoadedA rFb.mem)
    (hloadRO : solveIndirectOptCode.LoadedA rFb.mem)
    (hfmL : IndirectFastMemOk Z x22 x23 p (lines * L) l2.mem)
    (hfmR : IndirectFastMemOk Z x22 x23 p (lines * L) rFb.mem)
    (hscr : MemModScratch Z p (lines * L) l2.mem rFb.mem)
    (h9L : l2.regs.read 9#5 = p.rev) (h10L : l2.regs.read 10#5 = 0#64)
    (h20L : l2.regs.read 20#5 = p.res) (h22L : l2.regs.read 22#5 = x22) (h23L : l2.regs.read 23#5 = x23)
    (h24L : l2.regs.read 24#5 = BitVec.ofNat 64 (lines * L))
    (h25L : l2.regs.read 25#5 = p.l) (h26L : l2.regs.read 26#5 = p.d) (h27L : l2.regs.read 27#5 = p.u)
    (h9R : rFb.regs.read 9#5 = p.rev)
    (hregs : ∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat ≤ 30 → l2.regs.read j = rFb.regs.read j)
    (hd8Eq : l2.readVReg64 8#5 = rFb.readVReg64 8#5) (hd9Eq : l2.readVReg64 9#5 = rFb.readVReg64 9#5)
    (runL : Core.Run HwS (InD DL) l2 f) (hfExit : f.pc = 0xa3bd74#64) :
    ∃ g, Core.Run HwS (InD DR) rFb g ∧ ExitObs Z f g := by
  have hn64 : 8 * (lines * L) < 2 ^ 64 := by omega
  have hpi0 : transposePerm lines L 0 = 0 := by simp [transposePerm]
  have ⟨hrA, hlA, hdA, huA, hrevA⟩ := arrOfMem_eq_of_scratch hn64 hg hfmL hscr
  have hrevR : ∀ t < lines * L, rFb.mem.read64 (p.rev + off8 t) = BitVec.ofNat 64 (transposePerm lines L t) :=
    fun t ht => (hrevA t ht).trans (hrev t ht)
  -- Step `rFb` through `0x1f01448: ldr x10, [x9]; 0x1f0144c: b 0xa3b970`!
  have hf448 : (solveIndirectOptCode.fetch 0x1f01448#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 9#5) 0#64)) := rfl
  have hf44c : (solveIndirectOptCode.fetch 0x1f0144c#64).bind Arm64.decode = some (.b (0xa3b970#64 - 0x1f0144c#64)) := rfl
  let rA : State := { rFb with pc := 0x1f0144c#64, regs := rFb.regs.write 10#5 0#64 }
  let rB : State := { rA with pc := 0xa3b970#64 }
  have stA : HwS rFb rA := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hf448
    have hcr : rFb.mem.canRead (rFb.regs.read 9#5 + 0#64) 8 = true := by
      rw [h9R, BitVec.add_zero]; simpa [off8] using hfmR.rdRev 0 (by have : 4 * 2 ≤ lines * L := Nat.mul_le_mul hlines hL; omega)
    have := hwStep_of_fetch (s := rFb) hrunR (fetchMem_of_loaded hloadRO (hpcR ▸ hf) hd) (by intro h; cases h)
    rw [exec_ldr64_off rFb (by decide) (by decide) 0#64 hcr, h9R, BitVec.add_zero,
        show rFb.mem.read64 p.rev = 0#64 by simpa [off8, hpi0] using hrevR 0 (by have : 4 * 2 ≤ lines * L := Nat.mul_le_mul hlines hL; omega)] at this
    simpa only [rA, hpcR, State.advancePC, setR, show (0x1f01448#64 : Word) + 4#64 = 0x1f0144c#64 by decide] using this
  have stB : HwS rA rB := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hf44c
    exact hwStep_b_to (s := rA) (target := 0xa3b970#64) hrunR (fetchMem_of_loaded hloadRO hf hd)
  have hRunL := orig_indirect_run (D := DL) (c := solveIndirectOrigCode) origIndirect_dec
    (fun _ h1 h2 => memDL_orig h1 h2) (fun _ h1 h2 => memDL_tail h1 h2)
    hL hlines hn32 hg hrev hpcL hrunL hloadL hloadTL hfmL h9L h10L h20L h22L h23L h24L h25L h26L h27L
  have hRunR := orig_indirect_run (D := DR) (c := solveIndirectHookCode) hookIndirect_dec
    (fun _ h1 h2 => memDR_orig h1 h2) (fun _ h1 h2 => memDR_tail h1 h2)
    hL hlines hn32 hg hrevR (s := rB) rfl hrunR hloadRH hloadTR hfmR
    (by simp [rB, rA, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5), h9R]) (by simp [rB, rA])
    (by simp [rB, rA, read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 10#5), ← hregs 20#5 (by decide) (by decide), h20L])
    (by simp [rB, rA, read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 10#5), ← hregs 22#5 (by decide) (by decide), h22L])
    (by simp [rB, rA, read_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 10#5), ← hregs 23#5 (by decide) (by decide), h23L])
    (by simp [rB, rA, read_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 10#5), ← hregs 24#5 (by decide) (by decide), h24L])
    (by simp [rB, rA, read_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 10#5), ← hregs 25#5 (by decide) (by decide), h25L])
    (by simp [rB, rA, read_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 10#5), ← hregs 26#5 (by decide) (by decide), h26L])
    (by simp [rB, rA, read_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 10#5), ← hregs 27#5 (by decide) (by decide), h27L])
  have hSeqEq : seqFwd (arrOfMem (rB.readVReg64 9#5) (rB.readVReg64 8#5) p rB.mem) (transposePerm lines L) (lines * L) (fun _ => 0#64) (fun _ => 0#64) =
      seqFwd (arrOfMem (l2.readVReg64 9#5) (l2.readVReg64 8#5) p l2.mem) (transposePerm lines L) (lines * L) (fun _ => 0#64) (fun _ => 0#64) :=
    seqFwd_arr_congr _ _ (transposePerm lines L) (lines * L) _ _ hd9Eq.symm hd8Eq.symm
      (fun t ht => hrA _ (transposePerm_lt lines L t (by omega) ht))
      (fun t ht => hlA _ (transposePerm_lt lines L t (by omega) ht))
      (fun t ht => hdA _ (transposePerm_lt lines L t (by omega) ht))
      (fun t ht => huA _ (transposePerm_lt lines L t (by omega) ht))
  dsimp only at hRunL hRunR; rw [hSeqEq] at hRunR
  cases hsf : seqFwd (arrOfMem (l2.readVReg64 9#5) (l2.readVReg64 8#5) p l2.mem) (transposePerm lines L) (lines * L) (fun _ => 0#64) (fun _ => 0#64) with
  | none =>
    rw [hsf] at hRunL; obtain ⟨sEx, hSEx, hpcEx, _⟩ := hRunL
    have hRest := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) hSEx runL
    have hfEq : f = sEx := run_end_of_not_mem hRest (by rcases hpcEx with h | h <;> rw [h] <;> decide)
    rw [hfEq] at hfExit; rcases hpcEx with h | h <;> rw [h] at hfExit <;> cases hfExit
  | some out =>
    rcases out with ⟨_, _, resF, tmpF⟩
    rw [hsf] at hRunL hRunR
    obtain ⟨f', hSL, hpcL', hrunL', hspL', hmatL, hregL', hd8L', hd9L'⟩ := hRunL
    obtain ⟨g, hSR, hpcR', hrunR', hspR', hmatR, hregR', hd8R', hd9R'⟩ := hRunR
    have hRest := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) hSL runL
    have hfEq : f = f' := run_end_of_not_mem hRest (by rw [hpcL']; show ¬ DL.mem 0xa3bd74#64; decide)
    rw [hfEq]
    refine ⟨g, .step ⟨memDR_of (s := rFb) 0x1f01448#64 hpcR (by decide), hrunR⟩ stA
      (.step ⟨memDR_of (s := rA) 0x1f0144c#64 rfl (by decide), hrunR⟩ stB
      (steps_trans_run hSR (.done (fun h => absurd (hpcR' ▸ h.1) (by show ¬ DR.mem 0xa3bd74#64; decide))))),
      hpcL', hpcR', hrunL', hrunR', (hspL'.trans hspEq).trans hspR'.symm,
      memMatchesMaps_memZ hmatL hmatR hscr, fun j ⟨h1, h2⟩ => ?_,
      (hd8L'.trans hd8Eq).trans hd8R'.symm, (hd9L'.trans hd9Eq).trans hd9R'.symm⟩
    rw [hregL' j h1 h2, hregR' j h1 h2]
    simp only [rB, rA, read_write_ne rFb.regs (show j ≠ 10#5 by intro h; subst h; simp at h1)]
    exact hregs j h1 h2

/-! ## 4. Exact Pre-Write Fallback Lockstep (`0xa3b970..0xa3ba60` + `0xa3bd60..0xa3bd74`) -/

private structure IndirectTailDec (c : Code) : Prop where
  if38 : (c.fetch 0xa3bd60#64).bind Arm64.decode = some (.ldrSimd .D64 0#5 (.Offset (.gpr 8#5) 8#64))
  if3c : (c.fetch 0xa3bd64#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.Offset (.gpr 9#5) 0#64))
  if40 : (c.fetch 0xa3bd68#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.Offset (.gpr 19#5) 0#64))
  if44 : (c.fetch 0xa3bd6c#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 1#5 true 2#5 0#5 0#5)
  if48 : (c.fetch 0xa3bd70#64).bind Arm64.decode = some (.strSimd .D64 0#5 (.Offset (.gpr 19#5) 0#64))

private theorem origIndirectTail_dec : IndirectTailDec solveIndirectTailCode :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Memory address and byte-width accessed by original indirect Thomas code at `s.pc`. -/
def origIndirectMemAccess (s : State) : Option (Word × Nat) :=
  if s.pc = 0xa3b968#64 then some (s.regs.read 22#5 + 32#64, 8)
  else if s.pc = 0xa3b96c#64 then some (s.regs.read 9#5 + 0#64, 8)
  else if s.pc = 0xa3b970#64 then some (s.regs.read 26#5 + (s.regs.read 10#5 <<< 3), 8)
  else if s.pc = 0xa3b988#64 then some (s.regs.read 23#5 + 0#64, 8)
  else if s.pc = 0xa3b998#64 then some (s.regs.read 11#5 + s.regs.read 8#5, 8)
  else if s.pc = 0xa3b9a0#64 then some (s.regs.read 19#5 + 0#64, 8)
  else if s.pc = 0xa3b9ac#64 then some (s.regs.read 22#5 + 64#64, 8)
  else if s.pc = 0xa3b9b4#64 then some (s.regs.read 27#5 + (s.regs.read 10#5 <<< 3), 8)
  else if s.pc = 0xa3b9bc#64 then some (s.regs.read 9#5 + s.regs.read 15#5, 8)
  else if s.pc = 0xa3b9cc#64 then some (s.regs.read 8#5 + s.regs.read 15#5, 8)
  else if s.pc = 0xa3b9d0#64 then some (s.regs.read 26#5 + s.regs.read 14#5, 8)
  else if s.pc = 0xa3b9d4#64 then some (s.regs.read 25#5 + s.regs.read 14#5, 8)
  else if s.pc = 0xa3b9ec#64 then some (s.regs.read 11#5 + s.regs.read 14#5, 8)
  else if s.pc = 0xa3b9f0#64 then some (s.regs.read 20#5 + (s.regs.read 10#5 <<< 3), 8)
  else if s.pc = 0xa3ba0c#64 then some (s.regs.read 20#5 + s.regs.read 14#5, 8)
  else if s.pc = 0xa3ba24#64 then some (s.regs.read 22#5 + 64#64, 8)
  else if s.pc = 0xa3ba38#64 then some (s.regs.read 12#5 + 0#64, 16)
  else if s.pc = 0xa3ba3c#64 then some (s.regs.read 11#5 + 8#64, 8)
  else if s.pc = 0xa3ba44#64 then some (s.regs.read 20#5 + (s.regs.read 12#5 <<< 3), 8)
  else if s.pc = 0xa3ba48#64 then some (s.regs.read 20#5 + s.regs.read 13#5, 8)
  else if s.pc = 0xa3ba50#64 then some (s.regs.read 20#5 + s.regs.read 13#5, 8)
  else if s.pc = 0xa3ba58#64 then some (s.regs.read 9#5 + 8#64, 8)
  else if s.pc = 0xa3bd60#64 then some (s.regs.read 8#5 + 8#64, 8)
  else if s.pc = 0xa3bd64#64 then some (s.regs.read 9#5 + 0#64, 8)
  else if s.pc = 0xa3bd68#64 then some (s.regs.read 19#5 + 0#64, 8)
  else if s.pc = 0xa3bd70#64 then some (s.regs.read 19#5 + 0#64, 8)
  else none

private theorem canRead_of_ldr64_off_running {s : State} {rt rn : BitVec 5} {imm : Word}
    (hn : rn ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) imm)) s).status = .Running) :
    s.mem.canRead (s.regs.read rn + imm) 8 = true := by
  cases hcr : s.mem.canRead (s.regs.read rn + imm) 8 with
  | true => rfl
  | false =>
    simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, State.readReg64, MemWidth.bytes,
      hn, hcr, State.setStatus] at h

private theorem canRead_of_ldr64_reg_running {s : State} {rt rn rm : BitVec 5}
    (hn : rn ≠ 31#5) (hm : rm ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.ldr .W64 .X64 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s).status = .Running) :
    s.mem.canRead (s.regs.read rn + s.regs.read rm) 8 = true := by
  cases hcr : s.mem.canRead (s.regs.read rn + s.regs.read rm) 8 with
  | true => rfl
  | false =>
    simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, extendVal, State.readReg64, MemWidth.bytes,
      hn, hm, hcr, State.setStatus] at h

private theorem canRead_of_ldp64_off_running {s : State} {rt1 rt2 rn : BitVec 5} {imm : Word}
    (hn : rn ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.Offset (.gpr rn) imm)) s).status = .Running) :
    s.mem.canRead (s.regs.read rn + imm) 8 = true ∧ s.mem.canRead (s.regs.read rn + imm + 8#64) 8 = true := by
  cases h1 : s.mem.canRead (s.regs.read rn + imm) 8 with
  | false =>
    simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, State.readReg64, MemWidth.bytes,
      hn, h1, State.setStatus] at h
  | true =>
    cases h2 : s.mem.canRead (s.regs.read rn + imm + 8#64) 8 with
    | true => exact ⟨rfl, rfl⟩
    | false =>
      simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
        AddrMode.baseReg, evalAddrMode, State.readReg64, MemWidth.bytes,
        hn, h1, h2, State.setStatus] at h

private theorem canRead_of_ldrD_off_running {s : State} {vd rn : BitVec 5} {imm : Word}
    (hn : rn ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.ldrSimd .D64 vd (.Offset (.gpr rn) imm)) s).status = .Running) :
    s.mem.canRead (s.regs.read rn + imm) 8 = true := by
  cases hcr : s.mem.canRead (s.regs.read rn + imm) 8 with
  | true => rfl
  | false =>
    simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, State.readReg64, SimdMemSize.bytes,
      hn, hcr, State.setStatus] at h

private theorem canRead_of_ldrD_reg_running {s : State} {vd rn rm : BitVec 5}
    (hn : rn ≠ 31#5) (hm : rm ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.ldrSimd .D64 vd (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s).status = .Running) :
    s.mem.canRead (s.regs.read rn + s.regs.read rm) 8 = true := by
  cases hcr : s.mem.canRead (s.regs.read rn + s.regs.read rm) 8 with
  | true => rfl
  | false =>
    simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, extendVal, State.readReg64, SimdMemSize.bytes,
      hn, hm, hcr, State.setStatus] at h

private theorem canRead_of_ldrD_shl3_running {s : State} {vd rn rm : BitVec 5}
    (hn : rn ≠ 31#5) (hm : rm ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.ldrSimd .D64 vd (.RegOffset (.gpr rn) (.gpr rm) .UXTX 3)) s).status = .Running) :
    s.mem.canRead (s.regs.read rn + (s.regs.read rm <<< 3)) 8 = true := by
  cases hcr : s.mem.canRead (s.regs.read rn + (s.regs.read rm <<< 3)) 8 with
  | true => rfl
  | false =>
    simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, extendVal, State.readReg64, SimdMemSize.bytes,
      hn, hm, hcr, State.setStatus] at h

private theorem canWrite_of_strD_off_running {s : State} {vd rn : BitVec 5} {imm : Word}
    (hn : rn ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.strSimd .D64 vd (.Offset (.gpr rn) imm)) s).status = .Running) :
    s.mem.canWrite (s.regs.read rn + imm) 8 = true := by
  cases hcw : s.mem.canWrite (s.regs.read rn + imm) 8 with
  | true => rfl
  | false =>
    simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, State.readReg64, SimdMemSize.bytes,
      hn, hcw, State.setStatus] at h

private theorem canWrite_of_strD_reg_running {s : State} {vd rn rm : BitVec 5}
    (hn : rn ≠ 31#5) (hm : rm ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.strSimd .D64 vd (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s).status = .Running) :
    s.mem.canWrite (s.regs.read rn + s.regs.read rm) 8 = true := by
  cases hcw : s.mem.canWrite (s.regs.read rn + s.regs.read rm) 8 with
  | true => rfl
  | false =>
    simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, extendVal, State.readReg64, SimdMemSize.bytes,
      hn, hm, hcw, State.setStatus] at h

/-- Permission equality outside code zone `Z`. -/
def PermEqZ (Z : Word → Prop) (m1 m2 : Memory) : Prop :=
  ∀ a, ¬ Z a → m1.perm a = m2.perm a ∧ m1.isLazyFree a = m2.isLazyFree a

private theorem permEqZ_canRead {Z : Word → Prop} {m1 m2 : Memory} (hp : PermEqZ Z m1 m2)
    {a : Word} {k : Nat} (hz : ∀ i < k, ¬ Z (a + BitVec.ofNat 64 i)) :
    m1.canRead a k = m2.canRead a k := by
  have hallP : ∀ (p : Option Arm64.Perm → Bool) (b : Word) (n : Nat),
      (∀ i < n, ¬ Z (b + BitVec.ofNat 64 i)) → m1.allPerm p b n = m2.allPerm p b n := by
    intro p b n; induction n generalizing b with
    | zero => intro _; rfl
    | succ n ih =>
      intro hz'
      have h0 : m1.perm b = m2.perm b := (hp b (by simpa using hz' 0 (by omega))).1
      have hrest := ih (b + 1#64) (fun i hi => by
        have ha : b + 1#64 + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (i + 1) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [ha]; exact hz' (i + 1) (by omega))
      simp [Memory.allPerm, h0, hrest]
  have hallL : ∀ (b : Word) (n : Nat),
      (∀ i < n, ¬ Z (b + BitVec.ofNat 64 i)) → m1.allNoLazyFree b n = m2.allNoLazyFree b n := by
    intro b n; induction n generalizing b with
    | zero => intro _; rfl
    | succ n ih =>
      intro hz'
      have h0 : m1.isLazyFree b = m2.isLazyFree b := (hp b (by simpa using hz' 0 (by omega))).2
      have hrest := ih (b + 1#64) (fun i hi => by
        have ha : b + 1#64 + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (i + 1) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [ha]; exact hz' (i + 1) (by omega))
      simp [Memory.allNoLazyFree, h0, hrest]
  unfold Memory.canRead; rw [hallP _ a k hz, hallL a k hz]

private theorem permEqZ_canWrite {Z : Word → Prop} {m1 m2 : Memory} (hp : PermEqZ Z m1 m2)
    {a : Word} {k : Nat} (hz : ∀ i < k, ¬ Z (a + BitVec.ofNat 64 i)) :
    m1.canWrite a k = m2.canWrite a k := by
  have hallP : ∀ (p : Option Arm64.Perm → Bool) (b : Word) (n : Nat),
      (∀ i < n, ¬ Z (b + BitVec.ofNat 64 i)) → m1.allPerm p b n = m2.allPerm p b n := by
    intro p b n; induction n generalizing b with
    | zero => intro _; rfl
    | succ n ih =>
      intro hz'
      have h0 : m1.perm b = m2.perm b := (hp b (by simpa using hz' 0 (by omega))).1
      have hrest := ih (b + 1#64) (fun i hi => by
        have ha : b + 1#64 + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (i + 1) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [ha]; exact hz' (i + 1) (by omega))
      simp [Memory.allPerm, h0, hrest]
  unfold Memory.canWrite; exact hallP _ a k hz

private theorem permEqZ_write64 {Z : Word → Prop} {m1 m2 : Memory} (hp : PermEqZ Z m1 m2)
    (a v1 v2 : Word) : PermEqZ Z (m1.write64 a v1) (m2.write64 a v2) := by
  intro x hx
  simp only [Memory.write64, perm_write8, isLazyFree_write8, (hp x hx).1, (hp x hx).2, and_self]

private theorem read64_memZ {Z : Word → Prop} {m1 m2 : Memory} (hm : MemZ Z m1 m2) {a : Word}
    (hz : ∀ j < 8, ¬ Z (a + BitVec.ofNat 64 j)) : m1.read64 a = m2.read64 a := hm.read64 hz

private theorem write64_memZ {Z : Word → Prop} {m1 m2 : Memory} (hm : MemZ Z m1 m2) (a v : Word) :
    MemZ Z (m1.write64 a v) (m2.write64 a v) := by
  intro x hx; unfold Memory.write64
  by_cases h7 : x = a + 7#64
  · subst h7; simp [Memory.read8, Memory.write8]
  · simp only [Memory.read8, Memory.write8, h7, ↓reduceIte]
    by_cases h6 : x = a + 6#64
    · subst h6; simp
    · simp only [h6, ↓reduceIte]
      by_cases h5 : x = a + 5#64
      · subst h5; simp
      · simp only [h5, ↓reduceIte]
        by_cases h4 : x = a + 4#64
        · subst h4; simp
        · simp only [h4, ↓reduceIte]
          by_cases h3 : x = a + 3#64
          · subst h3; simp
          · simp only [h3, ↓reduceIte]
            by_cases h2 : x = a + 2#64
            · subst h2; simp
            · simp only [h2, ↓reduceIte]
              by_cases h1 : x = a + 1#64
              · subst h1; simp
              · simp only [h1, ↓reduceIte]
                by_cases h0 : x = a + 0#64
                · subst h0; simp
                · simp only [h0, ↓reduceIte]; exact hm x hx

private theorem readVReg64_setD_eq (s : State) (r : BitVec 5) (v : Word) :
    (setD s r v).readVReg64 r = v := by simp [State.readVReg64, State.readVReg128, vread64_write_eq]
private theorem setD_readVReg64_eq_of_eq (s1 s2 : State) (r : BitVec 5) (v1 v2 : Word) (h : v1 = v2) :
    (setD s1 r v1).readVReg64 r = (setD s2 r v2).readVReg64 r := by rw [readVReg64_setD_eq, readVReg64_setD_eq, h]
private theorem readVReg64_adv (s : State) (r : BitVec 5) : s.advancePC.readVReg64 r = s.readVReg64 r := rfl
private theorem readVReg64_fpsr (s : State) (f : BitVec 32) (r : BitVec 5) : (s.orFpsr f).readVReg64 r = s.readVReg64 r := rfl

private theorem run_step_of_inD {D : Dom} {s f : State}
    (h : Core.Run HwS (InD D) s f) (hin : InD D s) :
    ∃ s', HwS s s' ∧ Core.Run HwS (InD D) s' f := by
  cases h with
  | done hnot => exact absurd hin hnot
  | step _ hst rest => exact ⟨_, hst, rest⟩

private theorem run_next_running {D : Dom} {s f : State}
    (h : Core.Run HwS (InD D) s f) (hrunF : f.status = .Running) : s.status = .Running := by
  cases h with
  | done _ => exact hrunF
  | step hin _ _ => exact hin.2

/-- Exact live-register agreement across `[0xa3b970, 0xa3ba60] ∪ [0xa3bd60, 0xa3bd74]`. -/
private structure IndirectLive (pc : Word) (l r : State) : Prop where
  callee : ∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat ≤ 30 → l.regs.read j = r.regs.read j
  d8 : l.readVReg64 8#5 = r.readVReg64 8#5
  d9 : l.readVReg64 9#5 = r.readVReg64 9#5
  r9 : l.regs.read 9#5 = r.regs.read 9#5
  r19 : (0xa3b990 ≤ pc.toNat) → l.regs.read 19#5 = r.regs.read 19#5
  r8  : (0xa3b988 ≤ pc.toNat ∧ pc.toNat < 0xa3ba20 ∨ 0xa3ba28 ≤ pc.toNat) → l.regs.read 8#5 = r.regs.read 8#5
  r10 : (0xa3b970 ≤ pc.toNat ∧ pc.toNat < 0xa3ba20 ∨ 0xa3ba24 ≤ pc.toNat ∧ pc.toNat < 0xa3ba58) → l.regs.read 10#5 = r.regs.read 10#5
  r11 : (0xa3b98c ≤ pc.toNat ∧ pc.toNat < 0xa3ba14 ∨ 0xa3ba2c ≤ pc.toNat ∧ pc.toNat < 0xa3ba58) → l.regs.read 11#5 = r.regs.read 11#5
  r12 : (0xa3b9b4 ≤ pc.toNat ∧ pc.toNat < 0xa3ba14 ∨ 0xa3ba34 ≤ pc.toNat ∧ pc.toNat < 0xa3ba58) → l.regs.read 12#5 = r.regs.read 12#5
  r13 : (0xa3b9c0 ≤ pc.toNat ∧ pc.toNat < 0xa3ba14 ∨ 0xa3ba3c ≤ pc.toNat ∧ pc.toNat < 0xa3ba58) → l.regs.read 13#5 = r.regs.read 13#5
  r14 : (0xa3b9c8 ≤ pc.toNat ∧ pc.toNat < 0xa3ba14) → l.regs.read 14#5 = r.regs.read 14#5
  r15 : (0xa3b9bc ≤ pc.toNat ∧ pc.toNat < 0xa3ba14) → l.regs.read 15#5 = r.regs.read 15#5
  d0  : (0xa3b974 ≤ pc.toNat ∧ pc.toNat < 0xa3ba14 ∨ 0xa3ba48 ≤ pc.toNat ∧ pc.toNat < 0xa3ba58 ∨ 0xa3bd64 ≤ pc.toNat) → l.readVReg64 0#5 = r.readVReg64 0#5
  d1  : (0xa3b978 ≤ pc.toNat ∧ pc.toNat < 0xa3ba14 ∨ 0xa3ba4c ≤ pc.toNat ∧ pc.toNat < 0xa3ba58 ∨ 0xa3bd68 ≤ pc.toNat) → l.readVReg64 1#5 = r.readVReg64 1#5
  d2  : (0xa3b99c ≤ pc.toNat ∧ pc.toNat < 0xa3ba14 ∨ 0xa3ba40 ≤ pc.toNat ∧ pc.toNat < 0xa3ba58 ∨ 0xa3bd6c ≤ pc.toNat) → l.readVReg64 2#5 = r.readVReg64 2#5
  d3  : (0xa3b9b8 ≤ pc.toNat ∧ pc.toNat < 0xa3ba14) → l.readVReg64 3#5 = r.readVReg64 3#5
  d4  : (0xa3b9d4 ≤ pc.toNat ∧ pc.toNat < 0xa3ba14) → l.readVReg64 4#5 = r.readVReg64 4#5
  d5  : (0xa3b9f4 ≤ pc.toNat ∧ pc.toNat < 0xa3ba14) → l.readVReg64 5#5 = r.readVReg64 5#5
  ps  : (0xa3b97c = pc.toNat ∨ (0xa3b994 ≤ pc.toNat ∧ pc.toNat ≤ 0xa3b9a4) ∨ 0xa3b9e4 = pc.toNat ∨ (0xa3ba04 ≤ pc.toNat ∧ pc.toNat ≤ 0xa3ba10) ∨ 0xa3ba18 = pc.toNat ∨ (0xa3ba30 ≤ pc.toNat ∧ pc.toNat ≤ 0xa3ba54)) → l.pstate = r.pstate

/-- Full lockstep relation across `[0xa3b970, 0xa3ba60] ∪ [0xa3bd60, 0xa3bd74]`. -/
private structure IndirectLSRel (Z : Word → Prop) (l r : State) : Prop where
  pcEq : l.pc = r.pc
  pcDom : (0xa3b970 ≤ l.pc.toNat ∧ l.pc.toNat ≤ 0xa3ba60) ∨ (0xa3bd60 ≤ l.pc.toNat ∧ l.pc.toNat ≤ 0xa3bd74)
  pcAl : l.pc.toNat % 4 = 0
  liveL : l.status = .Running
  liveR : r.status = .Running
  spEq : l.sp = r.sp
  memZ : MemZ Z l.mem r.mem
  perm : PermEqZ Z l.mem r.mem
  loadL : solveIndirectOrigCode.LoadedA l.mem
  loadR : solveIndirectHookCode.LoadedA r.mem
  loadTL : solveIndirectTailCode.LoadedA l.mem
  loadTR : solveIndirectTailCode.LoadedA r.mem
  live : IndirectLive l.pc l r
  avoidsZ : ∀ s', Core.Steps HwS (InD DL) l s' →
    ∀ a k, origIndirectMemAccess s' = some (a, k) → ∀ j < k, ¬ Z (a + BitVec.ofNat 64 j)

private theorem avoidsZ_step {Z : Word → Prop} {l l' : State}
    (hin : InD DL l) (hst : HwS l l')
    (hav : ∀ s', Core.Steps HwS (InD DL) l s' → ∀ a k, origIndirectMemAccess s' = some (a, k) → ∀ j < k, ¬ Z (a + BitVec.ofNat 64 j)) :
    ∀ s', Core.Steps HwS (InD DL) l' s' → ∀ a k, origIndirectMemAccess s' = some (a, k) → ∀ j < k, ¬ Z (a + BitVec.ofNat 64 j) :=
  fun s' hs => hav s' (.step hin hst hs)

private theorem ind_ls_step_exec {Z : Word → Prop} {l l' r : State} {pc : Word} {i : Instr}
    (hr : IndirectLSRel Z l r) (hpc : l.pc = pc)
    (hdecL : (solveIndirectOrigCode.fetch pc).bind Arm64.decode = some i)
    (hdecR : (solveIndirectHookCode.fetch pc).bind Arm64.decode = some i)
    (hnsvc : i ≠ .system false 0#16)
    (hst : HwS l l') :
    l' = NoCompiler.ISA.AArch64.exec i l ∧ HwS r (NoCompiler.ISA.AArch64.exec i r) := by
  obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp hdecL
  obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp hdecR
  have h1 := hwStep_inv_fetch (fetchMem_of_loaded hr.loadL (hpc ▸ hfL) hdL) hnsvc hst
  have h2 := hwStep_of_fetch hr.liveR (fetchMem_of_loaded hr.loadR ((hr.pcEq ▸ hpc) ▸ hfR) hdR) hnsvc
  exact ⟨h1, h2⟩

private theorem ind_ls_step_exec_tail {Z : Word → Prop} {l l' r : State} {pc : Word} {i : Instr}
    (hr : IndirectLSRel Z l r) (hpc : l.pc = pc)
    (hdecL : (solveIndirectTailCode.fetch pc).bind Arm64.decode = some i)
    (hdecR : (solveIndirectTailCode.fetch pc).bind Arm64.decode = some i)
    (hnsvc : i ≠ .system false 0#16)
    (hst : HwS l l') :
    l' = NoCompiler.ISA.AArch64.exec i l ∧ HwS r (NoCompiler.ISA.AArch64.exec i r) := by
  obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp hdecL
  obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp hdecR
  have h1 := hwStep_inv_fetch (fetchMem_of_loaded hr.loadTL (hpc ▸ hfL) hdL) hnsvc hst
  have h2 := hwStep_of_fetch hr.liveR (fetchMem_of_loaded hr.loadTR ((hr.pcEq ▸ hpc) ▸ hfR) hdR) hnsvc
  exact ⟨h1, h2⟩

private theorem ind_ls_step_1 {Z : Word → Prop} {l l' r : State}
    (hr : IndirectLSRel Z l r) (hlive' : l'.status = .Running)
    (hin : InD DL l) (hst : HwS l l') (hhi : l.pc.toNat ≤ 0xa3b9b0) :
    ∃ r', HwS r r' ∧ (r'.pc = l'.pc ∧ ((l'.pc = 0xa3ba80#64 ∨ l'.pc = 0xa3be4c#64) ∨ IndirectLSRel Z l' r')) := by
  have hav' := avoidsZ_step hin hst hr.avoidsZ
  have hpcCases : l.pc = 0xa3b970#64 ∨ l.pc = 0xa3b974#64 ∨ l.pc = 0xa3b978#64 ∨ l.pc = 0xa3b97c#64 ∨ l.pc = 0xa3b980#64 ∨ l.pc = 0xa3b984#64 ∨ l.pc = 0xa3b988#64 ∨ l.pc = 0xa3b98c#64 ∨ l.pc = 0xa3b990#64 ∨ l.pc = 0xa3b994#64 ∨ l.pc = 0xa3b998#64 ∨ l.pc = 0xa3b99c#64 ∨ l.pc = 0xa3b9a0#64 ∨ l.pc = 0xa3b9a4#64 ∨ l.pc = 0xa3b9a8#64 ∨ l.pc = 0xa3b9ac#64 ∨ l.pc = 0xa3b9b0#64 := by
    have hdom := hr.pcDom; have hal := hr.pcAl
    have ht : l.pc.toNat = 0xa3b970 ∨ l.pc.toNat = 0xa3b974 ∨ l.pc.toNat = 0xa3b978 ∨ l.pc.toNat = 0xa3b97c ∨ l.pc.toNat = 0xa3b980 ∨ l.pc.toNat = 0xa3b984 ∨ l.pc.toNat = 0xa3b988 ∨ l.pc.toNat = 0xa3b98c ∨ l.pc.toNat = 0xa3b990 ∨ l.pc.toNat = 0xa3b994 ∨ l.pc.toNat = 0xa3b998 ∨ l.pc.toNat = 0xa3b99c ∨ l.pc.toNat = 0xa3b9a0 ∨ l.pc.toNat = 0xa3b9a4 ∨ l.pc.toNat = 0xa3b9a8 ∨ l.pc.toNat = 0xa3b9ac ∨ l.pc.toNat = 0xa3b9b0 := by omega
    rcases ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
    · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))))))))))))))))
  rcases hpcCases with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- b48
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ib48 hookIndirect_dec.ib48 (by intro h; cases h) hst
    have hcrL := canRead_of_ldrD_shl3_running (by decide) (by decide) (hl' ▸ hlive')
    have hrn := hr.live.callee 26#5 (by decide) (by decide); have hrm := hr.live.r10 (by rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 26#5 + (l.regs.read 10#5 <<< 3)) 8 (by simp [origIndirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 26#5 + (r.regs.read 10#5 <<< 3)) 8 = true := by rw [← hrn, ← hrm, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 26#5 + (l.regs.read 10#5 <<< 3)) = r.mem.read64 (r.regs.read 26#5 + (r.regs.read 10#5 <<< 3)) := by rw [← hrn, ← hrm]; exact read64_memZ hr.memZ hz
    rw [exec_ldr_d_reg_lsl3 l 0#5 (by decide) (by decide) hcrL] at hl'
    rw [exec_ldr_d_reg_lsl3 r 0#5 (by decide) (by decide) hcrR] at hr'
    have hpcL' : l'.pc = 0xa3b974#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d9,
      hr.live.r9,
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hvEq],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- b4c
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ib4c hookIndirect_dec.ib4c (by intro h; cases h) hst
    have hrn := hr.live.d9; have hrm := hr.live.d0 (by rw [hpc]; decide); have hra := hr.live.d8
    rw [exec_fmadd64] at hl' hr'
    have hpcL' : l'.pc = 0xa3b978#64 := by rw [hl']; simp only [State.advancePC, State.orFpsr, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.orFpsr, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.orFpsr, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d9,
      hr.live.r9,
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d0 (by rw [hpc]; decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_fpsr]; exact setD_readVReg64_eq_of_eq _ _ _ _ _ (by rw [hrn, hrm, hra]),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- b50
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ib50 hookIndirect_dec.ib50 (by intro h; cases h) hst
    have hrn := hr.live.d1 (by rw [hpc]; decide)
    rw [exec_fcmp_zero64] at hl' hr'
    have hpcL' : l'.pc = 0xa3b97c#64 := by rw [hl']; simp only [State.advancePC, State.orFpsr, State.setPState, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.orFpsr, State.setPState, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.orFpsr, State.setPState, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      hr.live.d8,
      hr.live.d9,
      hr.live.r9,
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.d0 (by rw [hpc]; decide),
      fun _ => hr.live.d1 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => by simp only [State.advancePC, State.orFpsr, State.setPState, hrn]⟩, hav'⟩⟩
  · -- b54
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ib54 hookIndirect_dec.ib54 (by intro h; cases h) hst
    rw [exec_bCond] at hl' hr'; subst hl'
    have hps := hr.live.ps (by rw [hpc]; decide)
    cases hcond : ConditionHolds .EQ l.pstate
    · simp only [hcond, ← hps, Bool.false_eq_true, ↓reduceIte] at hr' hav' ⊢
      have hpcL' : l.advancePC.pc = 0xa3b980#64 := by simp only [State.advancePC, hpc]; decide
      refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
        by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
        hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
        by rw [hpcL']; exact ⟨hr.live.callee,
      hr.live.d8,
      hr.live.d9,
      hr.live.r9,
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.d0 (by rw [hpc]; decide),
      fun _ => hr.live.d1 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
    · simp only [hcond, ← hps, ↓reduceIte] at hr' hav' ⊢
      have hpcT : l.pc + (0xa3ba80#64 - 0xa3b97c#64) = 0xa3ba80#64 := by rw [hpc, add_sub_cancel_bv]
      have hpcTR : r.pc + (0xa3ba80#64 - 0xa3b97c#64) = 0xa3ba80#64 := by rw [← hr.pcEq, hpcT]
      rw [hpcT] at hav' ⊢; rw [hpcTR] at hr'
      exact ⟨_, hr', rfl, .inl (Or.inl rfl)⟩
  · -- b58
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ib58 hookIndirect_dec.ib58 (by intro h; cases h) hst
    rw [exec_fmov_one64] at hl' hr'
    have hpcL' : l'.pc = 0xa3b984#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d9,
      hr.live.r9,
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq],
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d1 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- b5c
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ib5c hookIndirect_dec.ib5c (by intro h; cases h) hst
    have hrn := hr.live.r10 (by rw [hpc]; decide)
    rw [exec_lsl3_64 l (by decide) (by decide)] at hl'
    rw [exec_lsl3_64 r (by decide) (by decide)] at hr'
    have hpcL' : l'.pc = 0xa3b988#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨fun j h1 h2 => by simp only [State.advancePC, read_write_ne _ (show j ≠ 8#5 by intro h; subst h; simp at h1), hr.live.callee j h1 h2],
      hr.live.d8,
      hr.live.d9,
      by simp only [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5), hr.live.r9],
      fun h => absurd h (by decide),
      fun _ => by simp [State.advancePC, hrn],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 8#5), hr.live.r10 (by rw [hpc]; decide)],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.d0 (by rw [hpc]; decide),
      fun _ => hr.live.d1 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- b60
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ib60 hookIndirect_dec.ib60 (by intro h; cases h) hst
    have hcrL := canRead_of_ldr64_off_running (by decide) (hl' ▸ hlive')
    have hrn := hr.live.callee 23#5 (by decide) (by decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 23#5 + 0#64) 8 (by simp [origIndirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 23#5 + 0#64) 8 = true := by rw [← hrn, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 23#5 + 0#64) = r.mem.read64 (r.regs.read 23#5 + 0#64) := by rw [← hrn]; exact read64_memZ hr.memZ hz
    rw [exec_ldr64_off l (by decide) (by decide) 0#64 hcrL] at hl'
    rw [exec_ldr64_off r (by decide) (by decide) 0#64 hcrR] at hr'
    have hpcL' : l'.pc = 0xa3b98c#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨fun j h1 h2 => by simp only [State.advancePC, read_write_ne _ (show j ≠ 11#5 by intro h; subst h; simp at h1), hr.live.callee j h1 h2],
      hr.live.d8,
      hr.live.d9,
      by simp only [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 11#5), hr.live.r9],
      fun h => absurd h (by decide),
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 11#5), hr.live.r8 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 11#5), hr.live.r10 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_eq, hvEq],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.d0 (by rw [hpc]; decide),
      fun _ => hr.live.d1 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- b64
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ib64 hookIndirect_dec.ib64 (by intro h; cases h) hst
    have hrn := hr.live.callee 20#5 (by decide) (by decide); have hrm := hr.live.r8 (by rw [hpc]; decide)
    rw [exec_add_shift l (by decide) (by decide) (by decide) 0] at hl'
    rw [exec_add_shift r (by decide) (by decide) (by decide) 0] at hr'
    have hpcL' : l'.pc = 0xa3b990#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨fun j h1 h2 => by simp only [State.advancePC, read_write_ne _ (show j ≠ 19#5 by intro h; subst h; simp at h1), hr.live.callee j h1 h2],
      hr.live.d8,
      hr.live.d9,
      by simp only [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 19#5), hr.live.r9],
      fun _ => by simp [State.advancePC, hrn, hrm],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 19#5), hr.live.r8 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 19#5), hr.live.r10 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 19#5), hr.live.r11 (by rw [hpc]; decide)],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.d0 (by rw [hpc]; decide),
      fun _ => hr.live.d1 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- b68
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ib68 hookIndirect_dec.ib68 (by intro h; cases h) hst
    have hrn := hr.live.callee 24#5 (by decide) (by decide)
    rw [exec_cmp_imm64 l (by decide) 1#12] at hl'
    rw [exec_cmp_imm64 r (by decide) 1#12] at hr'
    have hpcL' : l'.pc = 0xa3b994#64 := by rw [hl']; simp only [State.advancePC, State.setPState, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.setPState, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.setPState, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      hr.live.d8,
      hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.d0 (by rw [hpc]; decide),
      fun _ => hr.live.d1 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => by simp [State.advancePC, State.setPState, hrn]⟩, hav'⟩⟩
  · -- b6c
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ib6c hookIndirect_dec.ib6c (by intro h; cases h) hst
    have hrn := hr.live.d0 (by rw [hpc]; decide); have hrm := hr.live.d1 (by rw [hpc]; decide)
    rw [exec_fdiv64] at hl' hr'
    have hpcL' : l'.pc = 0xa3b998#64 := by rw [hl']; simp only [State.advancePC, State.orFpsr, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.orFpsr, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.orFpsr, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d0 (by rw [hpc]; decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_fpsr, readVReg64_setD_eq, hrn, hrm],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.ps (by rw [hpc]; decide)⟩, hav'⟩⟩
  · -- b70
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ib70 hookIndirect_dec.ib70 (by intro h; cases h) hst
    have hcrL := canRead_of_ldrD_reg_running (by decide) (by decide) (hl' ▸ hlive')
    have hrn := hr.live.r11 (by rw [hpc]; decide); have hrm := hr.live.r8 (by rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 11#5 + l.regs.read 8#5) 8 (by simp [origIndirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 11#5 + r.regs.read 8#5) 8 = true := by rw [← hrn, ← hrm, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 11#5 + l.regs.read 8#5) = r.mem.read64 (r.regs.read 11#5 + r.regs.read 8#5) := by rw [← hrn, ← hrm]; exact read64_memZ hr.memZ hz
    rw [exec_ldr_d_reg l 2#5 (by decide) (by decide) hcrL] at hl'
    rw [exec_ldr_d_reg r 2#5 (by decide) (by decide) hcrR] at hr'
    have hpcL' : l'.pc = 0xa3b99c#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d0 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d1 (by rw [hpc]; decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hvEq],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.ps (by rw [hpc]; decide)⟩, hav'⟩⟩
  · -- b74
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ib74 hookIndirect_dec.ib74 (by intro h; cases h) hst
    have hrn := hr.live.d1 (by rw [hpc]; decide); have hrm := hr.live.d2 (by rw [hpc]; decide)
    rw [exec_fmul64] at hl' hr'
    have hpcL' : l'.pc = 0xa3b9a0#64 := by rw [hl']; simp only [State.advancePC, State.orFpsr, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.orFpsr, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.orFpsr, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d0 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d1 (by rw [hpc]; decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_fpsr, readVReg64_setD_eq, hrn, hrm],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.ps (by rw [hpc]; decide)⟩, hav'⟩⟩
  · -- b78
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ib78 hookIndirect_dec.ib78 (by intro h; cases h) hst
    have hcwL := canWrite_of_strD_off_running (by decide) (hl' ▸ hlive')
    have hrn := hr.live.r19 (by rw [hpc]; decide); have hvt := hr.live.d2 (by rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 19#5 + 0#64) 8 (by simp [origIndirectMemAccess, hpc])
    have hcwR : r.mem.canWrite (r.regs.read 19#5 + 0#64) 8 = true := by rw [← hrn, ← permEqZ_canWrite hr.perm hz]; exact hcwL
    rw [exec_str_d_off l 2#5 (by decide) 0#64 hcwL] at hl'
    rw [exec_str_d_off r 2#5 (by decide) 0#64 hcwR] at hr'
    have hpcL' : l'.pc = 0xa3b9a4#64 := by rw [hl']; simp only [State.advancePC, State.setMem, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.setMem, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.setMem, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, (by simp only [State.advancePC, State.setMem, ← hrn, ← hvt]; exact write64_memZ hr.memZ _ _), (by simp only [State.advancePC, State.setMem, ← hrn]; exact permEqZ_write64 hr.perm _ _ _), loadedA_write64 hr.loadL hcwL, loadedA_write64 hr.loadR hcwR, loadedA_write64 hr.loadTL hcwL, loadedA_write64 hr.loadTR hcwR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      hr.live.d8,
      hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.d0 (by rw [hpc]; decide),
      fun _ => hr.live.d1 (by rw [hpc]; decide),
      fun _ => hr.live.d2 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.ps (by rw [hpc]; decide)⟩, hav'⟩⟩
  · -- b7c
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ib7c hookIndirect_dec.ib7c (by intro h; cases h) hst
    rw [exec_bCond] at hl' hr'; subst hl'
    have hps := hr.live.ps (by rw [hpc]; decide)
    cases hcond : ConditionHolds .LS l.pstate
    · simp only [hcond, ← hps, Bool.false_eq_true, ↓reduceIte] at hr' hav' ⊢
      have hpcL' : l.advancePC.pc = 0xa3b9a8#64 := by simp only [State.advancePC, hpc]; decide
      refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
        by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
        hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
        by rw [hpcL']; exact ⟨hr.live.callee,
      hr.live.d8,
      hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.d0 (by rw [hpc]; decide),
      fun _ => hr.live.d1 (by rw [hpc]; decide),
      fun _ => hr.live.d2 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
    · simp only [hcond, ← hps, ↓reduceIte] at hr' hav' ⊢
      have hpcT : l.pc + (0xa3ba20#64 - 0xa3b9a4#64) = 0xa3ba20#64 := by rw [hpc, add_sub_cancel_bv]
      have hpcTR : r.pc + (0xa3ba20#64 - 0xa3b9a4#64) = 0xa3ba20#64 := by rw [← hr.pcEq, hpcT]
      rw [hpcT] at hav' ⊢; rw [hpcTR] at hr'
      refine ⟨_, hr', rfl, .inr ⟨rfl,
        by simp only [State.setPC]; exact Or.inl (by decide), by simp only [State.setPC]; decide,
        hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
        by simp only [State.setPC]; exact ⟨hr.live.callee,
      hr.live.d8,
      hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- b80
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ib80 hookIndirect_dec.ib80 (by intro h; cases h) hst
    have hrn := hr.live.d9
    rw [exec_fneg64] at hl' hr'
    have hpcL' : l'.pc = 0xa3b9ac#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d0 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d1 (by rw [hpc]; decide),
      fun _ => by simp only [readVReg64_adv]; exact setD_readVReg64_eq_of_eq _ _ _ _ _ (by rw [hrn]),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- b84
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ib84 hookIndirect_dec.ib84 (by intro h; cases h) hst
    have hcrL := canRead_of_ldr64_off_running (by decide) (hl' ▸ hlive')
    have hrn := hr.live.callee 22#5 (by decide) (by decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 22#5 + 64#64) 8 (by simp [origIndirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 22#5 + 64#64) 8 = true := by rw [← hrn, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 22#5 + 64#64) = r.mem.read64 (r.regs.read 22#5 + 64#64) := by rw [← hrn]; exact read64_memZ hr.memZ hz
    rw [exec_ldr64_off l (by decide) (by decide) 64#64 hcrL] at hl'
    rw [exec_ldr64_off r (by decide) (by decide) 64#64 hcrR] at hr'
    have hpcL' : l'.pc = 0xa3b9b0#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨fun j h1 h2 => by simp only [State.advancePC, read_write_ne _ (show j ≠ 8#5 by intro h; subst h; simp at h1), hr.live.callee j h1 h2],
      hr.live.d8,
      hr.live.d9,
      by simp only [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5), hr.live.r9],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 8#5), hr.live.r19 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_eq, hvEq],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 8#5), hr.live.r10 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 8#5), hr.live.r11 (by rw [hpc]; decide)],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.d0 (by rw [hpc]; decide),
      fun _ => hr.live.d1 (by rw [hpc]; decide),
      fun _ => hr.live.d2 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- b88
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ib88 hookIndirect_dec.ib88 (by intro h; cases h) hst
    rw [exec_movz_imm32 l (by decide) 1#16] at hl'
    rw [exec_movz_imm32 r (by decide) 1#16] at hr'
    have hpcL' : l'.pc = 0xa3b9b4#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨fun j h1 h2 => by simp only [State.advancePC, read_write_ne _ (show j ≠ 12#5 by intro h; subst h; simp at h1), hr.live.callee j h1 h2],
      hr.live.d8,
      hr.live.d9,
      by simp only [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 12#5), hr.live.r9],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 12#5), hr.live.r19 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 12#5), hr.live.r8 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 12#5), hr.live.r10 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 12#5), hr.live.r11 (by rw [hpc]; decide)],
      fun _ => by simp [State.advancePC],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.d0 (by rw [hpc]; decide),
      fun _ => hr.live.d1 (by rw [hpc]; decide),
      fun _ => hr.live.d2 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩

private theorem ind_ls_step_2 {Z : Word → Prop} {l l' r : State}
    (hr : IndirectLSRel Z l r) (hlive' : l'.status = .Running)
    (hin : InD DL l) (hst : HwS l l') (hlo : 0xa3b9b4 ≤ l.pc.toNat) (hhi : l.pc.toNat ≤ 0xa3ba10) :
    ∃ r', HwS r r' ∧ (r'.pc = l'.pc ∧ ((l'.pc = 0xa3ba80#64 ∨ l'.pc = 0xa3be4c#64) ∨ IndirectLSRel Z l' r')) := by
  have hav' := avoidsZ_step hin hst hr.avoidsZ
  have hpcCases : l.pc = 0xa3b9b4#64 ∨ l.pc = 0xa3b9b8#64 ∨ l.pc = 0xa3b9bc#64 ∨ l.pc = 0xa3b9c0#64 ∨ l.pc = 0xa3b9c4#64 ∨ l.pc = 0xa3b9c8#64 ∨ l.pc = 0xa3b9cc#64 ∨ l.pc = 0xa3b9d0#64 ∨ l.pc = 0xa3b9d4#64 ∨ l.pc = 0xa3b9d8#64 ∨ l.pc = 0xa3b9dc#64 ∨ l.pc = 0xa3b9e0#64 ∨ l.pc = 0xa3b9e4#64 ∨ l.pc = 0xa3b9e8#64 ∨ l.pc = 0xa3b9ec#64 ∨ l.pc = 0xa3b9f0#64 ∨ l.pc = 0xa3b9f4#64 ∨ l.pc = 0xa3b9f8#64 ∨ l.pc = 0xa3b9fc#64 ∨ l.pc = 0xa3ba00#64 ∨ l.pc = 0xa3ba04#64 ∨ l.pc = 0xa3ba08#64 ∨ l.pc = 0xa3ba0c#64 ∨ l.pc = 0xa3ba10#64 := by
    have hdom := hr.pcDom; have hal := hr.pcAl
    have ht : l.pc.toNat = 0xa3b9b4 ∨ l.pc.toNat = 0xa3b9b8 ∨ l.pc.toNat = 0xa3b9bc ∨ l.pc.toNat = 0xa3b9c0 ∨ l.pc.toNat = 0xa3b9c4 ∨ l.pc.toNat = 0xa3b9c8 ∨ l.pc.toNat = 0xa3b9cc ∨ l.pc.toNat = 0xa3b9d0 ∨ l.pc.toNat = 0xa3b9d4 ∨ l.pc.toNat = 0xa3b9d8 ∨ l.pc.toNat = 0xa3b9dc ∨ l.pc.toNat = 0xa3b9e0 ∨ l.pc.toNat = 0xa3b9e4 ∨ l.pc.toNat = 0xa3b9e8 ∨ l.pc.toNat = 0xa3b9ec ∨ l.pc.toNat = 0xa3b9f0 ∨ l.pc.toNat = 0xa3b9f4 ∨ l.pc.toNat = 0xa3b9f8 ∨ l.pc.toNat = 0xa3b9fc ∨ l.pc.toNat = 0xa3ba00 ∨ l.pc.toNat = 0xa3ba04 ∨ l.pc.toNat = 0xa3ba08 ∨ l.pc.toNat = 0xa3ba0c ∨ l.pc.toNat = 0xa3ba10 := by omega
    rcases ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
    · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))))))))))))))))))))))
  rcases hpcCases with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- b8c
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ib8c hookIndirect_dec.ib8c (by intro h; cases h) hst
    have hcrL := canRead_of_ldrD_shl3_running (by decide) (by decide) (hl' ▸ hlive')
    have hrn := hr.live.callee 27#5 (by decide) (by decide); have hrm := hr.live.r10 (by rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 27#5 + (l.regs.read 10#5 <<< 3)) 8 (by simp [origIndirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 27#5 + (r.regs.read 10#5 <<< 3)) 8 = true := by rw [← hrn, ← hrm, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 27#5 + (l.regs.read 10#5 <<< 3)) = r.mem.read64 (r.regs.read 27#5 + (r.regs.read 10#5 <<< 3)) := by rw [← hrn, ← hrm]; exact read64_memZ hr.memZ hz
    rw [exec_ldr_d_reg_lsl3 l 3#5 (by decide) (by decide) hcrL] at hl'
    rw [exec_ldr_d_reg_lsl3 r 3#5 (by decide) (by decide) hcrR] at hr'
    have hpcL' : l'.pc = 0xa3b9b8#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d0 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d1 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d2 (by rw [hpc]; decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hvEq],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- b90
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ib90 hookIndirect_dec.ib90 (by intro h; cases h) hst
    have hrn := hr.live.r12 (by rw [hpc]; decide)
    rw [exec_lsl3_64 l (by decide) (by decide)] at hl'
    rw [exec_lsl3_64 r (by decide) (by decide)] at hr'
    have hpcL' : l'.pc = 0xa3b9bc#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨fun j h1 h2 => by simp only [State.advancePC, read_write_ne _ (show j ≠ 15#5 by intro h; subst h; simp at h1), hr.live.callee j h1 h2],
      hr.live.d8,
      hr.live.d9,
      by simp only [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 15#5), hr.live.r9],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 15#5), hr.live.r19 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 15#5), hr.live.r8 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 15#5), hr.live.r10 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 15#5), hr.live.r11 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 15#5), hr.live.r12 (by rw [hpc]; decide)],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => by simp [State.advancePC, hrn],
      fun _ => hr.live.d0 (by rw [hpc]; decide),
      fun _ => hr.live.d1 (by rw [hpc]; decide),
      fun _ => hr.live.d2 (by rw [hpc]; decide),
      fun _ => hr.live.d3 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- b94
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ib94 hookIndirect_dec.ib94 (by intro h; cases h) hst
    have hcrL := canRead_of_ldr64_reg_running (by decide) (by decide) (hl' ▸ hlive')
    have hrn := hr.live.r9; have hrm := hr.live.r15 (by rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 9#5 + l.regs.read 15#5) 8 (by simp [origIndirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 9#5 + r.regs.read 15#5) 8 = true := by rw [← hrn, ← hrm, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 9#5 + l.regs.read 15#5) = r.mem.read64 (r.regs.read 9#5 + r.regs.read 15#5) := by rw [← hrn, ← hrm]; exact read64_memZ hr.memZ hz
    rw [exec_ldr64_reg l (by decide) (by decide) (by decide) hcrL] at hl'
    rw [exec_ldr64_reg r (by decide) (by decide) (by decide) hcrR] at hr'
    have hpcL' : l'.pc = 0xa3b9c0#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨fun j h1 h2 => by simp only [State.advancePC, read_write_ne _ (show j ≠ 13#5 by intro h; subst h; simp at h1), hr.live.callee j h1 h2],
      hr.live.d8,
      hr.live.d9,
      by simp only [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 13#5), hr.live.r9],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 13#5), hr.live.r19 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 13#5), hr.live.r8 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 13#5), hr.live.r10 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 13#5), hr.live.r11 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 13#5), hr.live.r12 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_eq, hvEq],
      fun h => absurd h (by decide),
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 13#5), hr.live.r15 (by rw [hpc]; decide)],
      fun _ => hr.live.d0 (by rw [hpc]; decide),
      fun _ => hr.live.d1 (by rw [hpc]; decide),
      fun _ => hr.live.d2 (by rw [hpc]; decide),
      fun _ => hr.live.d3 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- b98
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ib98 hookIndirect_dec.ib98 (by intro h; cases h) hst
    have hrn := hr.live.d3 (by rw [hpc]; decide); have hrm := hr.live.d9
    rw [exec_fmul64] at hl' hr'
    have hpcL' : l'.pc = 0xa3b9c4#64 := by rw [hl']; simp only [State.advancePC, State.orFpsr, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.orFpsr, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.orFpsr, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun _ => hr.live.r13 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.r15 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d0 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d1 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d2 (by rw [hpc]; decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_fpsr, readVReg64_setD_eq, hrn, hrm],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- b9c
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ib9c hookIndirect_dec.ib9c (by intro h; cases h) hst
    have hrn := hr.live.r13 (by rw [hpc]; decide)
    rw [exec_lsl3_64 l (by decide) (by decide)] at hl'
    rw [exec_lsl3_64 r (by decide) (by decide)] at hr'
    have hpcL' : l'.pc = 0xa3b9c8#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨fun j h1 h2 => by simp only [State.advancePC, read_write_ne _ (show j ≠ 14#5 by intro h; subst h; simp at h1), hr.live.callee j h1 h2],
      hr.live.d8,
      hr.live.d9,
      by simp only [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 14#5), hr.live.r9],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 14#5), hr.live.r19 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 14#5), hr.live.r8 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 14#5), hr.live.r10 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 14#5), hr.live.r11 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 14#5), hr.live.r12 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 14#5), hr.live.r13 (by rw [hpc]; decide)],
      fun _ => by simp [State.advancePC, hrn],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 14#5), hr.live.r15 (by rw [hpc]; decide)],
      fun _ => hr.live.d0 (by rw [hpc]; decide),
      fun _ => hr.live.d1 (by rw [hpc]; decide),
      fun _ => hr.live.d2 (by rw [hpc]; decide),
      fun _ => hr.live.d3 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- ba0
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.iba0 hookIndirect_dec.iba0 (by intro h; cases h) hst
    have hrn := hr.live.d1 (by rw [hpc]; decide); have hrm := hr.live.d3 (by rw [hpc]; decide)
    rw [exec_fmul64] at hl' hr'
    have hpcL' : l'.pc = 0xa3b9cc#64 := by rw [hl']; simp only [State.advancePC, State.orFpsr, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.orFpsr, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.orFpsr, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun _ => hr.live.r13 (by rw [hpc]; decide),
      fun _ => hr.live.r14 (by rw [hpc]; decide),
      fun _ => hr.live.r15 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d0 (by rw [hpc]; decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_fpsr, readVReg64_setD_eq, hrn, hrm],
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d2 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d3 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- ba4
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.iba4 hookIndirect_dec.iba4 (by intro h; cases h) hst
    have hcwL := canWrite_of_strD_reg_running (by decide) (by decide) (hl' ▸ hlive')
    have hrn := hr.live.r8 (by rw [hpc]; decide); have hrm := hr.live.r15 (by rw [hpc]; decide); have hvt := hr.live.d1 (by rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 8#5 + l.regs.read 15#5) 8 (by simp [origIndirectMemAccess, hpc])
    have hcwR : r.mem.canWrite (r.regs.read 8#5 + r.regs.read 15#5) 8 = true := by rw [← hrn, ← hrm, ← permEqZ_canWrite hr.perm hz]; exact hcwL
    rw [exec_str_d_reg l 1#5 (by decide) (by decide) hcwL] at hl'
    rw [exec_str_d_reg r 1#5 (by decide) (by decide) hcwR] at hr'
    have hpcL' : l'.pc = 0xa3b9d0#64 := by rw [hl']; simp only [State.advancePC, State.setMem, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.setMem, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.setMem, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, (by simp only [State.advancePC, State.setMem, ← hrn, ← hrm, ← hvt]; exact write64_memZ hr.memZ _ _), (by simp only [State.advancePC, State.setMem, ← hrn, ← hrm]; exact permEqZ_write64 hr.perm _ _ _), loadedA_write64 hr.loadL hcwL, loadedA_write64 hr.loadR hcwR, loadedA_write64 hr.loadTL hcwL, loadedA_write64 hr.loadTR hcwR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      hr.live.d8,
      hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun _ => hr.live.r13 (by rw [hpc]; decide),
      fun _ => hr.live.r14 (by rw [hpc]; decide),
      fun _ => hr.live.r15 (by rw [hpc]; decide),
      fun _ => hr.live.d0 (by rw [hpc]; decide),
      fun _ => hr.live.d1 (by rw [hpc]; decide),
      fun _ => hr.live.d2 (by rw [hpc]; decide),
      fun _ => hr.live.d3 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- ba8
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.iba8 hookIndirect_dec.iba8 (by intro h; cases h) hst
    have hcrL := canRead_of_ldrD_reg_running (by decide) (by decide) (hl' ▸ hlive')
    have hrn := hr.live.callee 26#5 (by decide) (by decide); have hrm := hr.live.r14 (by rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 26#5 + l.regs.read 14#5) 8 (by simp [origIndirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 26#5 + r.regs.read 14#5) 8 = true := by rw [← hrn, ← hrm, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 26#5 + l.regs.read 14#5) = r.mem.read64 (r.regs.read 26#5 + r.regs.read 14#5) := by rw [← hrn, ← hrm]; exact read64_memZ hr.memZ hz
    rw [exec_ldr_d_reg l 4#5 (by decide) (by decide) hcrL] at hl'
    rw [exec_ldr_d_reg r 4#5 (by decide) (by decide) hcrR] at hr'
    have hpcL' : l'.pc = 0xa3b9d4#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 4#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 4#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun _ => hr.live.r13 (by rw [hpc]; decide),
      fun _ => hr.live.r14 (by rw [hpc]; decide),
      fun _ => hr.live.r15 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 4#5)]; exact hr.live.d0 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 4#5)]; exact hr.live.d1 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 4#5)]; exact hr.live.d2 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 4#5)]; exact hr.live.d3 (by rw [hpc]; decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hvEq],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- bac
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ibac hookIndirect_dec.ibac (by intro h; cases h) hst
    have hcrL := canRead_of_ldrD_reg_running (by decide) (by decide) (hl' ▸ hlive')
    have hrn := hr.live.callee 25#5 (by decide) (by decide); have hrm := hr.live.r14 (by rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 25#5 + l.regs.read 14#5) 8 (by simp [origIndirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 25#5 + r.regs.read 14#5) 8 = true := by rw [← hrn, ← hrm, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 25#5 + l.regs.read 14#5) = r.mem.read64 (r.regs.read 25#5 + r.regs.read 14#5) := by rw [← hrn, ← hrm]; exact read64_memZ hr.memZ hz
    rw [exec_ldr_d_reg l 3#5 (by decide) (by decide) hcrL] at hl'
    rw [exec_ldr_d_reg r 3#5 (by decide) (by decide) hcrR] at hr'
    have hpcL' : l'.pc = 0xa3b9d8#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun _ => hr.live.r13 (by rw [hpc]; decide),
      fun _ => hr.live.r14 (by rw [hpc]; decide),
      fun _ => hr.live.r15 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d0 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d1 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d2 (by rw [hpc]; decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hvEq],
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d4 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- bb0
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ibb0 hookIndirect_dec.ibb0 (by intro h; cases h) hst
    have hrn := hr.live.d1 (by rw [hpc]; decide); have hrm := hr.live.d3 (by rw [hpc]; decide); have hra := hr.live.d4 (by rw [hpc]; decide)
    rw [exec_fmsub64] at hl' hr'
    have hpcL' : l'.pc = 0xa3b9dc#64 := by rw [hl']; simp only [State.advancePC, State.orFpsr, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.orFpsr, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.orFpsr, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun _ => hr.live.r13 (by rw [hpc]; decide),
      fun _ => hr.live.r14 (by rw [hpc]; decide),
      fun _ => hr.live.r15 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d0 (by rw [hpc]; decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_fpsr]; exact setD_readVReg64_eq_of_eq _ _ _ _ _ (by rw [hrn, hrm, hra]),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d2 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d3 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d4 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- bb4
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ibb4 hookIndirect_dec.ibb4 (by intro h; cases h) hst
    have hrn := hr.live.d9; have hrm := hr.live.d1 (by rw [hpc]; decide); have hra := hr.live.d8
    rw [exec_fmadd64] at hl' hr'
    have hpcL' : l'.pc = 0xa3b9e0#64 := by rw [hl']; simp only [State.advancePC, State.orFpsr, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.orFpsr, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.orFpsr, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun _ => hr.live.r13 (by rw [hpc]; decide),
      fun _ => hr.live.r14 (by rw [hpc]; decide),
      fun _ => hr.live.r15 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d0 (by rw [hpc]; decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_fpsr]; exact setD_readVReg64_eq_of_eq _ _ _ _ _ (by rw [hrn, hrm, hra]),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d2 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d3 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d4 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- bb8
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ibb8 hookIndirect_dec.ibb8 (by intro h; cases h) hst
    have hrn := hr.live.d1 (by rw [hpc]; decide)
    rw [exec_fcmp_zero64] at hl' hr'
    have hpcL' : l'.pc = 0xa3b9e4#64 := by rw [hl']; simp only [State.advancePC, State.orFpsr, State.setPState, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.orFpsr, State.setPState, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.orFpsr, State.setPState, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      hr.live.d8,
      hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun _ => hr.live.r13 (by rw [hpc]; decide),
      fun _ => hr.live.r14 (by rw [hpc]; decide),
      fun _ => hr.live.r15 (by rw [hpc]; decide),
      fun _ => hr.live.d0 (by rw [hpc]; decide),
      fun _ => hr.live.d1 (by rw [hpc]; decide),
      fun _ => hr.live.d2 (by rw [hpc]; decide),
      fun _ => hr.live.d3 (by rw [hpc]; decide),
      fun _ => hr.live.d4 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun _ => by simp only [State.advancePC, State.orFpsr, State.setPState, hrn]⟩, hav'⟩⟩
  · -- bbc
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ibbc hookIndirect_dec.ibbc (by intro h; cases h) hst
    rw [exec_bCond] at hl' hr'; subst hl'
    have hps := hr.live.ps (by rw [hpc]; decide)
    cases hcond : ConditionHolds .EQ l.pstate
    · simp only [hcond, ← hps, Bool.false_eq_true, ↓reduceIte] at hr' hav' ⊢
      have hpcL' : l.advancePC.pc = 0xa3b9e8#64 := by simp only [State.advancePC, hpc]; decide
      refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
        by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
        hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
        by rw [hpcL']; exact ⟨hr.live.callee,
      hr.live.d8,
      hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun _ => hr.live.r13 (by rw [hpc]; decide),
      fun _ => hr.live.r14 (by rw [hpc]; decide),
      fun _ => hr.live.r15 (by rw [hpc]; decide),
      fun _ => hr.live.d0 (by rw [hpc]; decide),
      fun _ => hr.live.d1 (by rw [hpc]; decide),
      fun _ => hr.live.d2 (by rw [hpc]; decide),
      fun _ => hr.live.d3 (by rw [hpc]; decide),
      fun _ => hr.live.d4 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
    · simp only [hcond, ← hps, ↓reduceIte] at hr' hav' ⊢
      have hpcT : l.pc + (0xa3be4c#64 - 0xa3b9e4#64) = 0xa3be4c#64 := by rw [hpc, add_sub_cancel_bv]
      have hpcTR : r.pc + (0xa3be4c#64 - 0xa3b9e4#64) = 0xa3be4c#64 := by rw [← hr.pcEq, hpcT]
      rw [hpcT] at hav' ⊢; rw [hpcTR] at hr'
      exact ⟨_, hr', rfl, .inl (Or.inr rfl)⟩
  · -- bc0
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ibc0 hookIndirect_dec.ibc0 (by intro h; cases h) hst
    have hrn := hr.live.d0 (by rw [hpc]; decide); have hrm := hr.live.d1 (by rw [hpc]; decide)
    rw [exec_fdiv64] at hl' hr'
    have hpcL' : l'.pc = 0xa3b9ec#64 := by rw [hl']; simp only [State.advancePC, State.orFpsr, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.orFpsr, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.orFpsr, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun _ => hr.live.r13 (by rw [hpc]; decide),
      fun _ => hr.live.r14 (by rw [hpc]; decide),
      fun _ => hr.live.r15 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d0 (by rw [hpc]; decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_fpsr, readVReg64_setD_eq, hrn, hrm],
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d2 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d3 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d4 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- bc4
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ibc4 hookIndirect_dec.ibc4 (by intro h; cases h) hst
    have hcrL := canRead_of_ldrD_reg_running (by decide) (by decide) (hl' ▸ hlive')
    have hrn := hr.live.r11 (by rw [hpc]; decide); have hrm := hr.live.r14 (by rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 11#5 + l.regs.read 14#5) 8 (by simp [origIndirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 11#5 + r.regs.read 14#5) 8 = true := by rw [← hrn, ← hrm, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 11#5 + l.regs.read 14#5) = r.mem.read64 (r.regs.read 11#5 + r.regs.read 14#5) := by rw [← hrn, ← hrm]; exact read64_memZ hr.memZ hz
    rw [exec_ldr_d_reg l 4#5 (by decide) (by decide) hcrL] at hl'
    rw [exec_ldr_d_reg r 4#5 (by decide) (by decide) hcrR] at hr'
    have hpcL' : l'.pc = 0xa3b9f0#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 4#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 4#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun _ => hr.live.r13 (by rw [hpc]; decide),
      fun _ => hr.live.r14 (by rw [hpc]; decide),
      fun _ => hr.live.r15 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 4#5)]; exact hr.live.d0 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 4#5)]; exact hr.live.d1 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 4#5)]; exact hr.live.d2 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 4#5)]; exact hr.live.d3 (by rw [hpc]; decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hvEq],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- bc8
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ibc8 hookIndirect_dec.ibc8 (by intro h; cases h) hst
    have hcrL := canRead_of_ldrD_shl3_running (by decide) (by decide) (hl' ▸ hlive')
    have hrn := hr.live.callee 20#5 (by decide) (by decide); have hrm := hr.live.r10 (by rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 20#5 + (l.regs.read 10#5 <<< 3)) 8 (by simp [origIndirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 20#5 + (r.regs.read 10#5 <<< 3)) 8 = true := by rw [← hrn, ← hrm, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 20#5 + (l.regs.read 10#5 <<< 3)) = r.mem.read64 (r.regs.read 20#5 + (r.regs.read 10#5 <<< 3)) := by rw [← hrn, ← hrm]; exact read64_memZ hr.memZ hz
    rw [exec_ldr_d_reg_lsl3 l 5#5 (by decide) (by decide) hcrL] at hl'
    rw [exec_ldr_d_reg_lsl3 r 5#5 (by decide) (by decide) hcrR] at hr'
    have hpcL' : l'.pc = 0xa3b9f4#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 5#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 5#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun _ => hr.live.r13 (by rw [hpc]; decide),
      fun _ => hr.live.r14 (by rw [hpc]; decide),
      fun _ => hr.live.r15 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 5#5)]; exact hr.live.d0 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 5#5)]; exact hr.live.d1 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 5#5)]; exact hr.live.d2 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 5#5)]; exact hr.live.d3 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 5#5)]; exact hr.live.d4 (by rw [hpc]; decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hvEq],
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- bcc
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ibcc hookIndirect_dec.ibcc (by intro h; cases h) hst
    have hrn := hr.live.d3 (by rw [hpc]; decide); have hrm := hr.live.d2 (by rw [hpc]; decide)
    rw [exec_fmul64] at hl' hr'
    have hpcL' : l'.pc = 0xa3b9f8#64 := by rw [hl']; simp only [State.advancePC, State.orFpsr, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.orFpsr, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.orFpsr, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun _ => hr.live.r13 (by rw [hpc]; decide),
      fun _ => hr.live.r14 (by rw [hpc]; decide),
      fun _ => hr.live.r15 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d0 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d1 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d2 (by rw [hpc]; decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_fpsr, readVReg64_setD_eq, hrn, hrm],
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d4 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d5 (by rw [hpc]; decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- bd0
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ibd0 hookIndirect_dec.ibd0 (by intro h; cases h) hst
    have hrn := hr.live.r12 (by rw [hpc]; decide)
    rw [exec_add_imm32 l (by decide) (by decide) 1#12] at hl'
    rw [exec_add_imm32 r (by decide) (by decide) 1#12] at hr'
    have hpcL' : l'.pc = 0xa3b9fc#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨fun j h1 h2 => by simp only [State.advancePC, read_write_ne _ (show j ≠ 12#5 by intro h; subst h; simp at h1), hr.live.callee j h1 h2],
      hr.live.d8,
      hr.live.d9,
      by simp only [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 12#5), hr.live.r9],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 12#5), hr.live.r19 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 12#5), hr.live.r8 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 12#5), hr.live.r10 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 12#5), hr.live.r11 (by rw [hpc]; decide)],
      fun _ => by simp [State.advancePC, hrn],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 12#5), hr.live.r13 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (14#5 : BitVec 5) ≠ 12#5), hr.live.r14 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 12#5), hr.live.r15 (by rw [hpc]; decide)],
      fun _ => hr.live.d0 (by rw [hpc]; decide),
      fun _ => hr.live.d1 (by rw [hpc]; decide),
      fun _ => hr.live.d2 (by rw [hpc]; decide),
      fun _ => hr.live.d3 (by rw [hpc]; decide),
      fun _ => hr.live.d4 (by rw [hpc]; decide),
      fun _ => hr.live.d5 (by rw [hpc]; decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- bd4
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ibd4 hookIndirect_dec.ibd4 (by intro h; cases h) hst
    have hrm := hr.live.r13 (by rw [hpc]; decide)
    rw [exec_mov64 l (by decide) (by decide)] at hl'
    rw [exec_mov64 r (by decide) (by decide)] at hr'
    have hpcL' : l'.pc = 0xa3ba00#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨fun j h1 h2 => by simp only [State.advancePC, read_write_ne _ (show j ≠ 10#5 by intro h; subst h; simp at h1), hr.live.callee j h1 h2],
      hr.live.d8,
      hr.live.d9,
      by simp only [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5), hr.live.r9],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 10#5), hr.live.r19 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5), hr.live.r8 (by rw [hpc]; decide)],
      fun _ => by simp [State.advancePC, hrm],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 10#5), hr.live.r11 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 10#5), hr.live.r12 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 10#5), hr.live.r13 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (14#5 : BitVec 5) ≠ 10#5), hr.live.r14 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 10#5), hr.live.r15 (by rw [hpc]; decide)],
      fun _ => hr.live.d0 (by rw [hpc]; decide),
      fun _ => hr.live.d1 (by rw [hpc]; decide),
      fun _ => hr.live.d2 (by rw [hpc]; decide),
      fun _ => hr.live.d3 (by rw [hpc]; decide),
      fun _ => hr.live.d4 (by rw [hpc]; decide),
      fun _ => hr.live.d5 (by rw [hpc]; decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- bd8
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ibd8 hookIndirect_dec.ibd8 (by intro h; cases h) hst
    have hrn := hr.live.callee 24#5 (by decide) (by decide); have hrm := hr.live.r12 (by rw [hpc]; decide)
    rw [exec_cmp_reg l (by decide) (by decide)] at hl'
    rw [exec_cmp_reg r (by decide) (by decide)] at hr'
    have hpcL' : l'.pc = 0xa3ba04#64 := by rw [hl']; simp only [State.advancePC, State.setPState, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.setPState, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.setPState, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      hr.live.d8,
      hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun _ => hr.live.r13 (by rw [hpc]; decide),
      fun _ => hr.live.r14 (by rw [hpc]; decide),
      fun _ => hr.live.r15 (by rw [hpc]; decide),
      fun _ => hr.live.d0 (by rw [hpc]; decide),
      fun _ => hr.live.d1 (by rw [hpc]; decide),
      fun _ => hr.live.d2 (by rw [hpc]; decide),
      fun _ => hr.live.d3 (by rw [hpc]; decide),
      fun _ => hr.live.d4 (by rw [hpc]; decide),
      fun _ => hr.live.d5 (by rw [hpc]; decide),
      fun _ => by simp [State.advancePC, State.setPState, hrn, hrm]⟩, hav'⟩⟩
  · -- bdc
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ibdc hookIndirect_dec.ibdc (by intro h; cases h) hst
    have hrn := hr.live.d3 (by rw [hpc]; decide); have hrm := hr.live.d5 (by rw [hpc]; decide); have hra := hr.live.d4 (by rw [hpc]; decide)
    rw [exec_fmadd64] at hl' hr'
    have hpcL' : l'.pc = 0xa3ba08#64 := by rw [hl']; simp only [State.advancePC, State.orFpsr, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.orFpsr, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.orFpsr, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun _ => hr.live.r13 (by rw [hpc]; decide),
      fun _ => hr.live.r14 (by rw [hpc]; decide),
      fun _ => hr.live.r15 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d0 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d1 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d2 (by rw [hpc]; decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_fpsr]; exact setD_readVReg64_eq_of_eq _ _ _ _ _ (by rw [hrn, hrm, hra]),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d4 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d5 (by rw [hpc]; decide),
      fun _ => hr.live.ps (by rw [hpc]; decide)⟩, hav'⟩⟩
  · -- be0
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ibe0 hookIndirect_dec.ibe0 (by intro h; cases h) hst
    have hrn := hr.live.d1 (by rw [hpc]; decide); have hrm := hr.live.d3 (by rw [hpc]; decide)
    rw [exec_fmul64] at hl' hr'
    have hpcL' : l'.pc = 0xa3ba0c#64 := by rw [hl']; simp only [State.advancePC, State.orFpsr, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.orFpsr, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.orFpsr, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun _ => hr.live.r13 (by rw [hpc]; decide),
      fun _ => hr.live.r14 (by rw [hpc]; decide),
      fun _ => hr.live.r15 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d0 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d1 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d2 (by rw [hpc]; decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_fpsr, readVReg64_setD_eq, hrn, hrm],
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d4 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d5 (by rw [hpc]; decide),
      fun _ => hr.live.ps (by rw [hpc]; decide)⟩, hav'⟩⟩
  · -- be4
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ibe4 hookIndirect_dec.ibe4 (by intro h; cases h) hst
    have hcwL := canWrite_of_strD_reg_running (by decide) (by decide) (hl' ▸ hlive')
    have hrn := hr.live.callee 20#5 (by decide) (by decide); have hrm := hr.live.r14 (by rw [hpc]; decide); have hvt := hr.live.d3 (by rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 20#5 + l.regs.read 14#5) 8 (by simp [origIndirectMemAccess, hpc])
    have hcwR : r.mem.canWrite (r.regs.read 20#5 + r.regs.read 14#5) 8 = true := by rw [← hrn, ← hrm, ← permEqZ_canWrite hr.perm hz]; exact hcwL
    rw [exec_str_d_reg l 3#5 (by decide) (by decide) hcwL] at hl'
    rw [exec_str_d_reg r 3#5 (by decide) (by decide) hcwR] at hr'
    have hpcL' : l'.pc = 0xa3ba10#64 := by rw [hl']; simp only [State.advancePC, State.setMem, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.setMem, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.setMem, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, (by simp only [State.advancePC, State.setMem, ← hrn, ← hrm, ← hvt]; exact write64_memZ hr.memZ _ _), (by simp only [State.advancePC, State.setMem, ← hrn, ← hrm]; exact permEqZ_write64 hr.perm _ _ _), loadedA_write64 hr.loadL hcwL, loadedA_write64 hr.loadR hcwR, loadedA_write64 hr.loadTL hcwL, loadedA_write64 hr.loadTR hcwR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      hr.live.d8,
      hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun _ => hr.live.r13 (by rw [hpc]; decide),
      fun _ => hr.live.r14 (by rw [hpc]; decide),
      fun _ => hr.live.r15 (by rw [hpc]; decide),
      fun _ => hr.live.d0 (by rw [hpc]; decide),
      fun _ => hr.live.d1 (by rw [hpc]; decide),
      fun _ => hr.live.d2 (by rw [hpc]; decide),
      fun _ => hr.live.d3 (by rw [hpc]; decide),
      fun _ => hr.live.d4 (by rw [hpc]; decide),
      fun _ => hr.live.d5 (by rw [hpc]; decide),
      fun _ => hr.live.ps (by rw [hpc]; decide)⟩, hav'⟩⟩
  · -- be8
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ibe8 hookIndirect_dec.ibe8 (by intro h; cases h) hst
    rw [exec_bCond] at hl' hr'; subst hl'
    have hps := hr.live.ps (by rw [hpc]; decide)
    cases hcond : ConditionHolds .HI l.pstate
    · simp only [hcond, ← hps, Bool.false_eq_true, ↓reduceIte] at hr' hav' ⊢
      have hpcL' : l.advancePC.pc = 0xa3ba14#64 := by simp only [State.advancePC, hpc]; decide
      refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
        by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
        hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
        by rw [hpcL']; exact ⟨hr.live.callee,
      hr.live.d8,
      hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
    · simp only [hcond, ← hps, ↓reduceIte] at hr' hav' ⊢
      have hpcT : l.pc + (0xa3b9b4#64 - 0xa3ba10#64) = 0xa3b9b4#64 := by rw [hpc, add_sub_cancel_bv]
      have hpcTR : r.pc + (0xa3b9b4#64 - 0xa3ba10#64) = 0xa3b9b4#64 := by rw [← hr.pcEq, hpcT]
      rw [hpcT] at hav' ⊢; rw [hpcTR] at hr'
      refine ⟨_, hr', rfl, .inr ⟨rfl,
        by simp only [State.setPC]; exact Or.inl (by decide), by simp only [State.setPC]; decide,
        hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
        by simp only [State.setPC]; exact ⟨hr.live.callee,
      hr.live.d8,
      hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.d0 (by rw [hpc]; decide),
      fun _ => hr.live.d1 (by rw [hpc]; decide),
      fun _ => hr.live.d2 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩

private theorem ind_ls_step_3 {Z : Word → Prop} {l l' r : State}
    (hr : IndirectLSRel Z l r) (hlive' : l'.status = .Running)
    (hin : InD DL l) (hst : HwS l l') (hdom3 : (0xa3ba14 ≤ l.pc.toNat ∧ l.pc.toNat ≤ 0xa3ba60) ∨ (0xa3bd60 ≤ l.pc.toNat ∧ l.pc.toNat ≤ 0xa3bd70)) :
    ∃ r', HwS r r' ∧ (r'.pc = l'.pc ∧ ((l'.pc = 0xa3ba80#64 ∨ l'.pc = 0xa3be4c#64) ∨ IndirectLSRel Z l' r')) := by
  have hav' := avoidsZ_step hin hst hr.avoidsZ
  have hpcCases : l.pc = 0xa3ba14#64 ∨ l.pc = 0xa3ba18#64 ∨ l.pc = 0xa3ba1c#64 ∨ l.pc = 0xa3ba20#64 ∨ l.pc = 0xa3ba24#64 ∨ l.pc = 0xa3ba28#64 ∨ l.pc = 0xa3ba2c#64 ∨ l.pc = 0xa3ba30#64 ∨ l.pc = 0xa3ba34#64 ∨ l.pc = 0xa3ba38#64 ∨ l.pc = 0xa3ba3c#64 ∨ l.pc = 0xa3ba40#64 ∨ l.pc = 0xa3ba44#64 ∨ l.pc = 0xa3ba48#64 ∨ l.pc = 0xa3ba4c#64 ∨ l.pc = 0xa3ba50#64 ∨ l.pc = 0xa3ba54#64 ∨ l.pc = 0xa3ba58#64 ∨ l.pc = 0xa3ba5c#64 ∨ l.pc = 0xa3ba60#64 ∨ l.pc = 0xa3bd60#64 ∨ l.pc = 0xa3bd64#64 ∨ l.pc = 0xa3bd68#64 ∨ l.pc = 0xa3bd6c#64 ∨ l.pc = 0xa3bd70#64 := by
    have hdom := hr.pcDom; have hal := hr.pcAl
    have ht : l.pc.toNat = 0xa3ba14 ∨ l.pc.toNat = 0xa3ba18 ∨ l.pc.toNat = 0xa3ba1c ∨ l.pc.toNat = 0xa3ba20 ∨ l.pc.toNat = 0xa3ba24 ∨ l.pc.toNat = 0xa3ba28 ∨ l.pc.toNat = 0xa3ba2c ∨ l.pc.toNat = 0xa3ba30 ∨ l.pc.toNat = 0xa3ba34 ∨ l.pc.toNat = 0xa3ba38 ∨ l.pc.toNat = 0xa3ba3c ∨ l.pc.toNat = 0xa3ba40 ∨ l.pc.toNat = 0xa3ba44 ∨ l.pc.toNat = 0xa3ba48 ∨ l.pc.toNat = 0xa3ba4c ∨ l.pc.toNat = 0xa3ba50 ∨ l.pc.toNat = 0xa3ba54 ∨ l.pc.toNat = 0xa3ba58 ∨ l.pc.toNat = 0xa3ba5c ∨ l.pc.toNat = 0xa3ba60 ∨ l.pc.toNat = 0xa3bd60 ∨ l.pc.toNat = 0xa3bd64 ∨ l.pc.toNat = 0xa3bd68 ∨ l.pc.toNat = 0xa3bd6c ∨ l.pc.toNat = 0xa3bd70 := by omega
    rcases ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
    · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))))))))))))))))))))))))
  rcases hpcCases with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- bec
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ibec hookIndirect_dec.ibec (by intro h; cases h) hst
    have hrn := hr.live.callee 24#5 (by decide) (by decide)
    rw [exec_sub_imm64_s l (by decide) (by decide) 2#12] at hl'
    rw [exec_sub_imm64_s r (by decide) (by decide) 2#12] at hr'
    have hpcL' : l'.pc = 0xa3ba18#64 := by rw [hl']; simp only [State.advancePC, State.setPState, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.setPState, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.setPState, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨fun j h1 h2 => by simp only [State.advancePC, State.setPState, read_write_ne _ (show j ≠ 10#5 by intro h; subst h; simp at h1), hr.live.callee j h1 h2],
      hr.live.d8,
      hr.live.d9,
      by simp only [State.advancePC, State.setPState, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5), hr.live.r9],
      fun _ => by simp only [State.advancePC, State.setPState, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 10#5), hr.live.r19 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, State.setPState, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5), hr.live.r8 (by rw [hpc]; decide)],
      fun _ => by simp [State.advancePC, State.setPState, hrn],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => by simp [State.advancePC, State.setPState, hrn]⟩, hav'⟩⟩
  · -- bf0
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ibf0 hookIndirect_dec.ibf0 (by intro h; cases h) hst
    rw [exec_bCond] at hl' hr'; subst hl'
    have hps := hr.live.ps (by rw [hpc]; decide)
    cases hcond : ConditionHolds .NE l.pstate
    · simp only [hcond, ← hps, Bool.false_eq_true, ↓reduceIte] at hr' hav' ⊢
      have hpcL' : l.advancePC.pc = 0xa3ba1c#64 := by simp only [State.advancePC, hpc]; decide
      refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
        by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
        hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
        by rw [hpcL']; exact ⟨hr.live.callee,
      hr.live.d8,
      hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
    · simp only [hcond, ← hps, ↓reduceIte] at hr' hav' ⊢
      have hpcT : l.pc + (0xa3ba28#64 - 0xa3ba18#64) = 0xa3ba28#64 := by rw [hpc, add_sub_cancel_bv]
      have hpcTR : r.pc + (0xa3ba28#64 - 0xa3ba18#64) = 0xa3ba28#64 := by rw [← hr.pcEq, hpcT]
      rw [hpcT] at hav' ⊢; rw [hpcTR] at hr'
      refine ⟨_, hr', rfl, .inr ⟨rfl,
        by simp only [State.setPC]; exact Or.inl (by decide), by simp only [State.setPC]; decide,
        hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
        by simp only [State.setPC]; exact ⟨hr.live.callee,
      hr.live.d8,
      hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- bf4
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ibf4 hookIndirect_dec.ibf4 (by intro h; cases h) hst
    rw [exec_b] at hl' hr'
    have hpcL' : l'.pc = 0xa3ba58#64 := by rw [hl']; simp only [State.setPC, hpc]; exact add_sub_cancel_bv _ _
    subst hl'
    refine ⟨_, hr', by simp only [State.setPC, hr.pcEq], .inr ⟨by simp only [State.setPC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      hr.live.d8,
      hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- bf8
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ibf8 hookIndirect_dec.ibf8 (by intro h; cases h) hst
    have hrn := hr.live.callee 24#5 (by decide) (by decide)
    rw [exec_sub_imm64 l (by decide) (by decide) 2#12] at hl'
    rw [exec_sub_imm64 r (by decide) (by decide) 2#12] at hr'
    have hpcL' : l'.pc = 0xa3ba24#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨fun j h1 h2 => by simp only [State.advancePC, read_write_ne _ (show j ≠ 10#5 by intro h; subst h; simp at h1), hr.live.callee j h1 h2],
      hr.live.d8,
      hr.live.d9,
      by simp only [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5), hr.live.r9],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 10#5), hr.live.r19 (by rw [hpc]; decide)],
      fun h => absurd h (by decide),
      fun _ => by simp [State.advancePC, hrn],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- bfc
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ibfc hookIndirect_dec.ibfc (by intro h; cases h) hst
    have hcrL := canRead_of_ldr64_off_running (by decide) (hl' ▸ hlive')
    have hrn := hr.live.callee 22#5 (by decide) (by decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 22#5 + 64#64) 8 (by simp [origIndirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 22#5 + 64#64) 8 = true := by rw [← hrn, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 22#5 + 64#64) = r.mem.read64 (r.regs.read 22#5 + 64#64) := by rw [← hrn]; exact read64_memZ hr.memZ hz
    rw [exec_ldr64_off l (by decide) (by decide) 64#64 hcrL] at hl'
    rw [exec_ldr64_off r (by decide) (by decide) 64#64 hcrR] at hr'
    have hpcL' : l'.pc = 0xa3ba28#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨fun j h1 h2 => by simp only [State.advancePC, read_write_ne _ (show j ≠ 8#5 by intro h; subst h; simp at h1), hr.live.callee j h1 h2],
      hr.live.d8,
      hr.live.d9,
      by simp only [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5), hr.live.r9],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 8#5), hr.live.r19 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_eq, hvEq],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 8#5), hr.live.r10 (by rw [hpc]; decide)],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- c00
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ic00 hookIndirect_dec.ic00 (by intro h; cases h) hst
    have hrn := hr.live.r10 (by rw [hpc]; decide)
    rw [exec_lsl3_64 l (by decide) (by decide)] at hl'
    rw [exec_lsl3_64 r (by decide) (by decide)] at hr'
    have hpcL' : l'.pc = 0xa3ba2c#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨fun j h1 h2 => by simp only [State.advancePC, read_write_ne _ (show j ≠ 11#5 by intro h; subst h; simp at h1), hr.live.callee j h1 h2],
      hr.live.d8,
      hr.live.d9,
      by simp only [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 11#5), hr.live.r9],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 11#5), hr.live.r19 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 11#5), hr.live.r8 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 11#5), hr.live.r10 (by rw [hpc]; decide)],
      fun _ => by simp [State.advancePC, hrn],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- c04
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ic04 hookIndirect_dec.ic04 (by intro h; cases h) hst
    have hrn := hr.live.r10 (by rw [hpc]; decide)
    rw [exec_sub_imm64_s l (by decide) (by decide) 1#12] at hl'
    rw [exec_sub_imm64_s r (by decide) (by decide) 1#12] at hr'
    have hpcL' : l'.pc = 0xa3ba30#64 := by rw [hl']; simp only [State.advancePC, State.setPState, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.setPState, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.setPState, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨fun j h1 h2 => by simp only [State.advancePC, State.setPState, read_write_ne _ (show j ≠ 10#5 by intro h; subst h; simp at h1), hr.live.callee j h1 h2],
      hr.live.d8,
      hr.live.d9,
      by simp only [State.advancePC, State.setPState, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5), hr.live.r9],
      fun _ => by simp only [State.advancePC, State.setPState, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 10#5), hr.live.r19 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, State.setPState, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5), hr.live.r8 (by rw [hpc]; decide)],
      fun _ => by simp [State.advancePC, State.setPState, hrn],
      fun _ => by simp only [State.advancePC, State.setPState, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 10#5), hr.live.r11 (by rw [hpc]; decide)],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => by simp [State.advancePC, State.setPState, hrn]⟩, hav'⟩⟩
  · -- c08
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ic08 hookIndirect_dec.ic08 (by intro h; cases h) hst
    have hrn := hr.live.r9; have hrm := hr.live.r11 (by rw [hpc]; decide)
    rw [exec_add_shift l (by decide) (by decide) (by decide) 0] at hl'
    rw [exec_add_shift r (by decide) (by decide) (by decide) 0] at hr'
    have hpcL' : l'.pc = 0xa3ba34#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨fun j h1 h2 => by simp only [State.advancePC, read_write_ne _ (show j ≠ 12#5 by intro h; subst h; simp at h1), hr.live.callee j h1 h2],
      hr.live.d8,
      hr.live.d9,
      by simp only [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 12#5), hr.live.r9],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 12#5), hr.live.r19 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 12#5), hr.live.r8 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 12#5), hr.live.r10 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 12#5), hr.live.r11 (by rw [hpc]; decide)],
      fun _ => by simp [State.advancePC, hrn, hrm],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.ps (by rw [hpc]; decide)⟩, hav'⟩⟩
  · -- c0c
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ic0c hookIndirect_dec.ic0c (by intro h; cases h) hst
    have hrn := hr.live.r8 (by rw [hpc]; decide); have hrm := hr.live.r11 (by rw [hpc]; decide)
    rw [exec_add_shift l (by decide) (by decide) (by decide) 0] at hl'
    rw [exec_add_shift r (by decide) (by decide) (by decide) 0] at hr'
    have hpcL' : l'.pc = 0xa3ba38#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨fun j h1 h2 => by simp only [State.advancePC, read_write_ne _ (show j ≠ 11#5 by intro h; subst h; simp at h1), hr.live.callee j h1 h2],
      hr.live.d8,
      hr.live.d9,
      by simp only [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 11#5), hr.live.r9],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 11#5), hr.live.r19 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 11#5), hr.live.r8 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 11#5), hr.live.r10 (by rw [hpc]; decide)],
      fun _ => by simp [State.advancePC, hrn, hrm],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 11#5), hr.live.r12 (by rw [hpc]; decide)],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.ps (by rw [hpc]; decide)⟩, hav'⟩⟩
  · -- c10
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ic10 hookIndirect_dec.ic10 (by intro h; cases h) hst
    have ⟨hcrL1, hcrL2⟩ := canRead_of_ldp64_off_running (by decide) (hl' ▸ hlive')
    have hrn := hr.live.r12 (by rw [hpc]; decide)
    have hz16 := hr.avoidsZ l (.refl _) (l.regs.read 12#5 + 0#64) 16 (by simp [origIndirectMemAccess, hpc])
    have hz1 : ∀ j < 8, ¬ Z (l.regs.read 12#5 + 0#64 + BitVec.ofNat 64 j) := fun j hj => hz16 j (by omega)
    have hz2 : ∀ j < 8, ¬ Z (l.regs.read 12#5 + 0#64 + 8#64 + BitVec.ofNat 64 j) := fun j hj => by
      have ha : l.regs.read 12#5 + 0#64 + 8#64 + BitVec.ofNat 64 j = l.regs.read 12#5 + 0#64 + BitVec.ofNat 64 (j + 8) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [ha]; exact hz16 (j + 8) (by omega)
    have hcrR1 : r.mem.canRead (r.regs.read 12#5 + 0#64) 8 = true := by rw [← hrn, ← permEqZ_canRead hr.perm hz1]; exact hcrL1
    have hcrR2 : r.mem.canRead (r.regs.read 12#5 + 0#64 + 8#64) 8 = true := by rw [← hrn, ← permEqZ_canRead hr.perm hz2]; exact hcrL2
    have hv1 : l.mem.read64 (l.regs.read 12#5 + 0#64) = r.mem.read64 (r.regs.read 12#5 + 0#64) := by rw [← hrn]; exact read64_memZ hr.memZ hz1
    have hv2 : l.mem.read64 (l.regs.read 12#5 + 0#64 + 8#64) = r.mem.read64 (r.regs.read 12#5 + 0#64 + 8#64) := by rw [← hrn]; exact read64_memZ hr.memZ hz2
    rw [exec_ldp64_off l (by decide) (by decide) (by decide) 0#64 hcrL1 hcrL2] at hl'
    rw [exec_ldp64_off r (by decide) (by decide) (by decide) 0#64 hcrR1 hcrR2] at hr'
    have hpcL' : l'.pc = 0xa3ba3c#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨fun j h1 h2 => by simp only [State.advancePC, read_write_ne _ (show j ≠ 12#5 by intro h; subst h; simp at h1), read_write_ne _ (show j ≠ 13#5 by intro h; subst h; simp at h1), hr.live.callee j h1 h2],
      hr.live.d8,
      hr.live.d9,
      by simp only [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 12#5), read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 13#5), hr.live.r9],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 12#5), read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 13#5), hr.live.r19 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 12#5), read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 13#5), hr.live.r8 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 12#5), read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 13#5), hr.live.r10 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 12#5), read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 13#5), hr.live.r11 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_eq, hv2],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 12#5), read_write_eq, hv1],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.ps (by rw [hpc]; decide)⟩, hav'⟩⟩
  · -- c14
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ic14 hookIndirect_dec.ic14 (by intro h; cases h) hst
    have hcrL := canRead_of_ldrD_off_running (by decide) (hl' ▸ hlive')
    have hrn := hr.live.r11 (by rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 11#5 + 8#64) 8 (by simp [origIndirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 11#5 + 8#64) 8 = true := by rw [← hrn, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 11#5 + 8#64) = r.mem.read64 (r.regs.read 11#5 + 8#64) := by rw [← hrn]; exact read64_memZ hr.memZ hz
    rw [exec_ldr_d_off l 2#5 (by decide) 8#64 hcrL] at hl'
    rw [exec_ldr_d_off r 2#5 (by decide) 8#64 hcrR] at hr'
    have hpcL' : l'.pc = 0xa3ba40#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun _ => hr.live.r13 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hvEq],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.ps (by rw [hpc]; decide)⟩, hav'⟩⟩
  · -- c18
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ic18 hookIndirect_dec.ic18 (by intro h; cases h) hst
    have hrn := hr.live.r13 (by rw [hpc]; decide)
    rw [exec_lsl3_64 l (by decide) (by decide)] at hl'
    rw [exec_lsl3_64 r (by decide) (by decide)] at hr'
    have hpcL' : l'.pc = 0xa3ba44#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨fun j h1 h2 => by simp only [State.advancePC, read_write_ne _ (show j ≠ 13#5 by intro h; subst h; simp at h1), hr.live.callee j h1 h2],
      hr.live.d8,
      hr.live.d9,
      by simp only [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 13#5), hr.live.r9],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 13#5), hr.live.r19 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 13#5), hr.live.r8 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 13#5), hr.live.r10 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 13#5), hr.live.r11 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 13#5), hr.live.r12 (by rw [hpc]; decide)],
      fun _ => by simp [State.advancePC, hrn],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.d2 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.ps (by rw [hpc]; decide)⟩, hav'⟩⟩
  · -- c1c
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ic1c hookIndirect_dec.ic1c (by intro h; cases h) hst
    have hcrL := canRead_of_ldrD_shl3_running (by decide) (by decide) (hl' ▸ hlive')
    have hrn := hr.live.callee 20#5 (by decide) (by decide); have hrm := hr.live.r12 (by rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 20#5 + (l.regs.read 12#5 <<< 3)) 8 (by simp [origIndirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 20#5 + (r.regs.read 12#5 <<< 3)) 8 = true := by rw [← hrn, ← hrm, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 20#5 + (l.regs.read 12#5 <<< 3)) = r.mem.read64 (r.regs.read 20#5 + (r.regs.read 12#5 <<< 3)) := by rw [← hrn, ← hrm]; exact read64_memZ hr.memZ hz
    rw [exec_ldr_d_reg_lsl3 l 0#5 (by decide) (by decide) hcrL] at hl'
    rw [exec_ldr_d_reg_lsl3 r 0#5 (by decide) (by decide) hcrR] at hr'
    have hpcL' : l'.pc = 0xa3ba48#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun _ => hr.live.r13 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hvEq],
      fun h => absurd h (by decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d2 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.ps (by rw [hpc]; decide)⟩, hav'⟩⟩
  · -- c20
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ic20 hookIndirect_dec.ic20 (by intro h; cases h) hst
    have hcrL := canRead_of_ldrD_reg_running (by decide) (by decide) (hl' ▸ hlive')
    have hrn := hr.live.callee 20#5 (by decide) (by decide); have hrm := hr.live.r13 (by rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 20#5 + l.regs.read 13#5) 8 (by simp [origIndirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 20#5 + r.regs.read 13#5) 8 = true := by rw [← hrn, ← hrm, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 20#5 + l.regs.read 13#5) = r.mem.read64 (r.regs.read 20#5 + r.regs.read 13#5) := by rw [← hrn, ← hrm]; exact read64_memZ hr.memZ hz
    rw [exec_ldr_d_reg l 1#5 (by decide) (by decide) hcrL] at hl'
    rw [exec_ldr_d_reg r 1#5 (by decide) (by decide) hcrR] at hr'
    have hpcL' : l'.pc = 0xa3ba4c#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun _ => hr.live.r13 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d0 (by rw [hpc]; decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hvEq],
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d2 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.ps (by rw [hpc]; decide)⟩, hav'⟩⟩
  · -- c24
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ic24 hookIndirect_dec.ic24 (by intro h; cases h) hst
    have hrn := hr.live.d2 (by rw [hpc]; decide); have hrm := hr.live.d0 (by rw [hpc]; decide); have hra := hr.live.d1 (by rw [hpc]; decide)
    rw [exec_fmsub64] at hl' hr'
    have hpcL' : l'.pc = 0xa3ba50#64 := by rw [hl']; simp only [State.advancePC, State.orFpsr, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.orFpsr, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.orFpsr, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun _ => hr.live.r13 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_fpsr]; exact setD_readVReg64_eq_of_eq _ _ _ _ _ (by rw [hrn, hrm, hra]),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d1 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d2 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.ps (by rw [hpc]; decide)⟩, hav'⟩⟩
  · -- c28
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ic28 hookIndirect_dec.ic28 (by intro h; cases h) hst
    have hcwL := canWrite_of_strD_reg_running (by decide) (by decide) (hl' ▸ hlive')
    have hrn := hr.live.callee 20#5 (by decide) (by decide); have hrm := hr.live.r13 (by rw [hpc]; decide); have hvt := hr.live.d0 (by rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 20#5 + l.regs.read 13#5) 8 (by simp [origIndirectMemAccess, hpc])
    have hcwR : r.mem.canWrite (r.regs.read 20#5 + r.regs.read 13#5) 8 = true := by rw [← hrn, ← hrm, ← permEqZ_canWrite hr.perm hz]; exact hcwL
    rw [exec_str_d_reg l 0#5 (by decide) (by decide) hcwL] at hl'
    rw [exec_str_d_reg r 0#5 (by decide) (by decide) hcwR] at hr'
    have hpcL' : l'.pc = 0xa3ba54#64 := by rw [hl']; simp only [State.advancePC, State.setMem, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.setMem, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.setMem, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, (by simp only [State.advancePC, State.setMem, ← hrn, ← hrm, ← hvt]; exact write64_memZ hr.memZ _ _), (by simp only [State.advancePC, State.setMem, ← hrn, ← hrm]; exact permEqZ_write64 hr.perm _ _ _), loadedA_write64 hr.loadL hcwL, loadedA_write64 hr.loadR hcwR, loadedA_write64 hr.loadTL hcwL, loadedA_write64 hr.loadTR hcwR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      hr.live.d8,
      hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun _ => hr.live.r11 (by rw [hpc]; decide),
      fun _ => hr.live.r12 (by rw [hpc]; decide),
      fun _ => hr.live.r13 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.d0 (by rw [hpc]; decide),
      fun _ => hr.live.d1 (by rw [hpc]; decide),
      fun _ => hr.live.d2 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.ps (by rw [hpc]; decide)⟩, hav'⟩⟩
  · -- c2c
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ic2c hookIndirect_dec.ic2c (by intro h; cases h) hst
    rw [exec_bCond] at hl' hr'; subst hl'
    have hps := hr.live.ps (by rw [hpc]; decide)
    cases hcond : ConditionHolds .NE l.pstate
    · simp only [hcond, ← hps, Bool.false_eq_true, ↓reduceIte] at hr' hav' ⊢
      have hpcL' : l.advancePC.pc = 0xa3ba58#64 := by simp only [State.advancePC, hpc]; decide
      refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
        by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
        hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
        by rw [hpcL']; exact ⟨hr.live.callee,
      hr.live.d8,
      hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
    · simp only [hcond, ← hps, ↓reduceIte] at hr' hav' ⊢
      have hpcT : l.pc + (0xa3ba28#64 - 0xa3ba54#64) = 0xa3ba28#64 := by rw [hpc, add_sub_cancel_bv]
      have hpcTR : r.pc + (0xa3ba28#64 - 0xa3ba54#64) = 0xa3ba28#64 := by rw [← hr.pcEq, hpcT]
      rw [hpcT] at hav' ⊢; rw [hpcTR] at hr'
      refine ⟨_, hr', rfl, .inr ⟨rfl,
        by simp only [State.setPC]; exact Or.inl (by decide), by simp only [State.setPC]; decide,
        hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
        by simp only [State.setPC]; exact ⟨hr.live.callee,
      hr.live.d8,
      hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun _ => hr.live.r10 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- c30
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ic30 hookIndirect_dec.ic30 (by intro h; cases h) hst
    have hcrL := canRead_of_ldr64_off_running (by decide) (hl' ▸ hlive')
    have hrn := hr.live.r9
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 9#5 + 8#64) 8 (by simp [origIndirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 9#5 + 8#64) 8 = true := by rw [← hrn, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 9#5 + 8#64) = r.mem.read64 (r.regs.read 9#5 + 8#64) := by rw [← hrn]; exact read64_memZ hr.memZ hz
    rw [exec_ldr64_off l (by decide) (by decide) 8#64 hcrL] at hl'
    rw [exec_ldr64_off r (by decide) (by decide) 8#64 hcrR] at hr'
    have hpcL' : l'.pc = 0xa3ba5c#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨fun j h1 h2 => by simp only [State.advancePC, read_write_ne _ (show j ≠ 9#5 by intro h; subst h; simp at h1), hr.live.callee j h1 h2],
      hr.live.d8,
      hr.live.d9,
      by simp only [State.advancePC, read_write_eq, hvEq],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 9#5), hr.live.r19 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5), hr.live.r8 (by rw [hpc]; decide)],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- c34
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ic34 hookIndirect_dec.ic34 (by intro h; cases h) hst
    have hrn := hr.live.callee 20#5 (by decide) (by decide); have hrm := hr.live.r9
    rw [exec_add_shift l (by decide) (by decide) (by decide) 3] at hl'
    rw [exec_add_shift r (by decide) (by decide) (by decide) 3] at hr'
    have hpcL' : l'.pc = 0xa3ba60#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inl (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨fun j h1 h2 => by simp only [State.advancePC, read_write_ne _ (show j ≠ 9#5 by intro h; subst h; simp at h1), hr.live.callee j h1 h2],
      hr.live.d8,
      hr.live.d9,
      by simp [State.advancePC, hrn, hrm],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 9#5), hr.live.r19 (by rw [hpc]; decide)],
      fun _ => by simp only [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5), hr.live.r8 (by rw [hpc]; decide)],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- c38
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec hr hpc origIndirect_dec.ic38 hookIndirect_dec.ic38 (by intro h; cases h) hst
    rw [exec_b] at hl' hr'
    have hpcL' : l'.pc = 0xa3bd60#64 := by rw [hl']; simp only [State.setPC, hpc]; exact add_sub_cancel_bv _ _
    subst hl'
    refine ⟨_, hr', by simp only [State.setPC, hr.pcEq], .inr ⟨by simp only [State.setPC, hr.pcEq],
      by rw [hpcL']; exact Or.inr (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      hr.live.d8,
      hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- f38
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec_tail hr hpc origIndirectTail_dec.if38 origIndirectTail_dec.if38 (by intro h; cases h) hst
    have hcrL := canRead_of_ldrD_off_running (by decide) (hl' ▸ hlive')
    have hrn := hr.live.r8 (by rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 8#5 + 8#64) 8 (by simp [origIndirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 8#5 + 8#64) 8 = true := by rw [← hrn, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 8#5 + 8#64) = r.mem.read64 (r.regs.read 8#5 + 8#64) := by rw [← hrn]; exact read64_memZ hr.memZ hz
    rw [exec_ldr_d_off l 0#5 (by decide) 8#64 hcrL] at hl'
    rw [exec_ldr_d_off r 0#5 (by decide) 8#64 hcrR] at hr'
    have hpcL' : l'.pc = 0xa3bd64#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inr (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hvEq],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- f3c
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec_tail hr hpc origIndirectTail_dec.if3c origIndirectTail_dec.if3c (by intro h; cases h) hst
    have hcrL := canRead_of_ldrD_off_running (by decide) (hl' ▸ hlive')
    have hrn := hr.live.r9
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 9#5 + 0#64) 8 (by simp [origIndirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 9#5 + 0#64) 8 = true := by rw [← hrn, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 9#5 + 0#64) = r.mem.read64 (r.regs.read 9#5 + 0#64) := by rw [← hrn]; exact read64_memZ hr.memZ hz
    rw [exec_ldr_d_off l 1#5 (by decide) 0#64 hcrL] at hl'
    rw [exec_ldr_d_off r 1#5 (by decide) 0#64 hcrR] at hr'
    have hpcL' : l'.pc = 0xa3bd68#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inr (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d0 (by rw [hpc]; decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hvEq],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- f40
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec_tail hr hpc origIndirectTail_dec.if40 origIndirectTail_dec.if40 (by intro h; cases h) hst
    have hcrL := canRead_of_ldrD_off_running (by decide) (hl' ▸ hlive')
    have hrn := hr.live.r19 (by rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 19#5 + 0#64) 8 (by simp [origIndirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 19#5 + 0#64) 8 = true := by rw [← hrn, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 19#5 + 0#64) = r.mem.read64 (r.regs.read 19#5 + 0#64) := by rw [← hrn]; exact read64_memZ hr.memZ hz
    rw [exec_ldr_d_off l 2#5 (by decide) 0#64 hcrL] at hl'
    rw [exec_ldr_d_off r 2#5 (by decide) 0#64 hcrR] at hr'
    have hpcL' : l'.pc = 0xa3bd6c#64 := by rw [hl']; simp only [State.advancePC, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, hr.pcEq], .inr ⟨by simp only [State.advancePC, hr.pcEq],
      by rw [hpcL']; exact Or.inr (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d0 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d1 (by rw [hpc]; decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hvEq],
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- f44
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec_tail hr hpc origIndirectTail_dec.if44 origIndirectTail_dec.if44 (by intro h; cases h) hst
    have hrn := hr.live.d0 (by rw [hpc]; decide); have hrm := hr.live.d1 (by rw [hpc]; decide); have hra := hr.live.d2 (by rw [hpc]; decide)
    rw [exec_fmsub64] at hl' hr'
    have hpcL' : l'.pc = 0xa3bd70#64 := by rw [hl']; simp only [State.advancePC, State.orFpsr, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.orFpsr, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.orFpsr, hr.pcEq],
      by rw [hpcL']; exact Or.inr (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, hr.loadTL, hr.loadTR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d8,
      by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => by simp only [readVReg64_adv, readVReg64_fpsr]; exact setD_readVReg64_eq_of_eq _ _ _ _ _ (by rw [hrn, hrm, hra]),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d1 (by rw [hpc]; decide),
      fun _ => by simp only [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d2 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩
  · -- f48
    obtain ⟨hl', hr'⟩ := ind_ls_step_exec_tail hr hpc origIndirectTail_dec.if48 origIndirectTail_dec.if48 (by intro h; cases h) hst
    have hcwL := canWrite_of_strD_off_running (by decide) (hl' ▸ hlive')
    have hrn := hr.live.r19 (by rw [hpc]; decide); have hvt := hr.live.d0 (by rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 19#5 + 0#64) 8 (by simp [origIndirectMemAccess, hpc])
    have hcwR : r.mem.canWrite (r.regs.read 19#5 + 0#64) 8 = true := by rw [← hrn, ← permEqZ_canWrite hr.perm hz]; exact hcwL
    rw [exec_str_d_off l 0#5 (by decide) 0#64 hcwL] at hl'
    rw [exec_str_d_off r 0#5 (by decide) 0#64 hcwR] at hr'
    have hpcL' : l'.pc = 0xa3bd74#64 := by rw [hl']; simp only [State.advancePC, State.setMem, hpc]; decide
    subst hl'
    refine ⟨_, hr', by simp only [State.advancePC, State.setMem, hr.pcEq], .inr ⟨by simp only [State.advancePC, State.setMem, hr.pcEq],
      by rw [hpcL']; exact Or.inr (by decide), by rw [hpcL']; decide,
      hr.liveL, hr.liveR, hr.spEq, (by simp only [State.advancePC, State.setMem, ← hrn, ← hvt]; exact write64_memZ hr.memZ _ _), (by simp only [State.advancePC, State.setMem, ← hrn]; exact permEqZ_write64 hr.perm _ _ _), loadedA_write64 hr.loadL hcwL, loadedA_write64 hr.loadR hcwR, loadedA_write64 hr.loadTL hcwL, loadedA_write64 hr.loadTR hcwR,
      by rw [hpcL']; exact ⟨hr.live.callee,
      hr.live.d8,
      hr.live.d9,
      hr.live.r9,
      fun _ => hr.live.r19 (by rw [hpc]; decide),
      fun _ => hr.live.r8 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun _ => hr.live.d0 (by rw [hpc]; decide),
      fun _ => hr.live.d1 (by rw [hpc]; decide),
      fun _ => hr.live.d2 (by rw [hpc]; decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, hav'⟩⟩

/-- Lockstep simulation on `[0xa3b970, 0xa3ba60] ∪ [0xa3bd60, 0xa3bd74]` ending at `0xa3bd74`. -/
private theorem lockstep_indirect {Z : Word → Prop} {l f : State}
    (runL : Core.Run HwS (InD DL) l f) :
    ∀ {r : State}, IndirectLSRel Z l r → f.pc = 0xa3bd74#64 → f.status = .Running →
      ∃ g, Core.Run HwS (InD DR) r g ∧ ExitObs Z f g := by
  induction runL with
  | done hnot =>
    intro r hr hpcF hrunF
    have hpcR : r.pc = 0xa3bd74#64 := hr.pcEq.symm.trans hpcF
    refine ⟨r, .done (fun h => absurd (hpcR ▸ h.1) (by show ¬ DR.mem 0xa3bd74#64; decide)),
      hpcF, hpcR, hrunF, hr.liveR, hr.spEq, hr.memZ,
      fun j ⟨h1, h2⟩ => hr.live.callee j h1 h2, hr.live.d8, hr.live.d9⟩
  | @step l l' f hin hst rest ih =>
    intro r hr hpcF hrunF
    have hlive' : l'.status = .Running := run_next_running rest hrunF
    have hneEnd : l.pc.toNat ≠ 0xa3bd74 := by
      intro heq
      have hpc : l.pc = 0xa3bd74#64 := BitVec.eq_of_toNat_eq heq
      exact absurd (hpc ▸ hin.1) (by show ¬ DL.mem 0xa3bd74#64; decide)
    have hstep : ∃ r', HwS r r' ∧ (r'.pc = l'.pc ∧ ((l'.pc = 0xa3ba80#64 ∨ l'.pc = 0xa3be4c#64) ∨ IndirectLSRel Z l' r')) := by
      have hAl := hr.pcAl
      rcases hr.pcDom with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · by_cases h1 : l.pc.toNat ≤ 0xa3b9b0
        · exact ind_ls_step_1 hr hlive' hin hst h1
        · by_cases h2 : l.pc.toNat ≤ 0xa3ba10
          · exact ind_ls_step_2 hr hlive' hin hst (by omega) h2
          · exact ind_ls_step_3 hr hlive' hin hst (Or.inl ⟨by omega, hhi⟩)
      · exact ind_ls_step_3 hr hlive' hin hst (Or.inr ⟨hlo, by omega⟩)
    obtain ⟨r', hstR, _, hExc | hr'⟩ := hstep
    · have hfEq : f = l' := run_end_of_not_mem rest (by rcases hExc with h | h <;> rw [h] <;> decide)
      rw [hfEq] at hpcF; rcases hExc with h | h <;> rw [h] at hpcF <;> cases hpcF
    · obtain ⟨g, runR', hObs⟩ := ih hr' hpcF hrunF
      have hinR : InD DR r := by
        refine ⟨?_, hr.liveR⟩
        rcases hr.pcDom with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
        · exact memDR_orig (hr.pcEq ▸ by omega) (hr.pcEq ▸ by omega)
        · exact memDR_tail (hr.pcEq ▸ by omega) (hr.pcEq ▸ by omega)
      exact ⟨g, .step hinR hstR runR', hObs⟩

/-- Universal pre-write fallback wrapper: from `r` at `.Lind_fb` (`0x1f01448`), executes
    `ldr x10, [x9]; b 0xa3b970` and runs `lockstep_indirect` to `0xa3bd74`. -/
private theorem prewrite_fallback {Z : Word → Prop} {l2 f rFb : State}
    (runL : Core.Run HwS (InD DL) l2 f)
    (hpcL : l2.pc = 0xa3b970#64) (hfExit : f.pc = 0xa3bd74#64) (hfRun : f.status = .Running)
    (hpcR : rFb.pc = 0x1f01448#64) (hrunR : rFb.status = .Running)
    (hspEq : l2.sp = rFb.sp) (hmemZ : MemZ Z l2.mem rFb.mem) (hperm : PermEqZ Z l2.mem rFb.mem)
    (hloadL : solveIndirectOrigCode.LoadedA l2.mem) (hloadTL : solveIndirectTailCode.LoadedA l2.mem)
    (hloadRH : solveIndirectHookCode.LoadedA rFb.mem) (hloadRO : solveIndirectOptCode.LoadedA rFb.mem)
    (hloadTR : solveIndirectTailCode.LoadedA rFb.mem)
    (h9Eq : l2.regs.read 9#5 = rFb.regs.read 9#5)
    (h10L : l2.regs.read 10#5 = l2.mem.read64 (l2.regs.read 9#5))
    (hcrR9 : rFb.mem.canRead (rFb.regs.read 9#5) 8 = true)
    (hzR9 : ∀ j < 8, ¬ Z (l2.regs.read 9#5 + BitVec.ofNat 64 j))
    (hcal : ∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat ≤ 30 → l2.regs.read j = rFb.regs.read j)
    (hd8 : l2.readVReg64 8#5 = rFb.readVReg64 8#5)
    (hd9 : l2.readVReg64 9#5 = rFb.readVReg64 9#5)
    (hav : ∀ s', Core.Steps HwS (InD DL) l2 s' →
      ∀ a k, origIndirectMemAccess s' = some (a, k) → ∀ j < k, ¬ Z (a + BitVec.ofNat 64 j)) :
    ∃ g, Core.Run HwS (InD DR) rFb g ∧ ExitObs Z f g := by
  have hrunL : l2.status = .Running := run_next_running runL hfRun
  let rA : State := { rFb with pc := 0x1f0144c#64, regs := rFb.regs.write 10#5 (rFb.mem.read64 (rFb.regs.read 9#5)) }
  have stA : HwS rFb rA := by
    have hdec : (solveIndirectOptCode.fetch 0x1f01448#64).bind Arm64.decode =
        some (.ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 9#5) 0#64)) := rfl
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hdec
    have hcr : rFb.mem.canRead (rFb.regs.read 9#5 + 0#64) 8 = true := by simpa [BitVec.add_zero] using hcrR9
    have := hwStep_of_fetch (s := rFb) hrunR (fetchMem_of_loaded hloadRO (hpcR ▸ hf) hd) (by intro h; cases h)
    rw [exec_ldr64_off rFb (by decide) (by decide) 0#64 hcr] at this
    simpa [rA, State.advancePC, setR, hpcR, BitVec.add_zero] using this
  let rB : State := { rA with pc := 0xa3b970#64 }
  have stB : HwS rA rB := by
    have hdec : (solveIndirectOptCode.fetch 0x1f0144c#64).bind Arm64.decode = some (.b (0xa3b970#64 - 0x1f0144c#64)) := rfl
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hdec
    exact hwStep_b_to (s := rA) hrunR (fetchMem_of_loaded hloadRO hf hd)
  have h10Eq : l2.regs.read 10#5 = rB.regs.read 10#5 := by
    simp only [rB, rA, read_write_eq, h10L, ← h9Eq]; exact read64_memZ hmemZ hzR9
  have hRel : IndirectLSRel Z l2 rB :=
    ⟨hpcL, Or.inl (by rw [hpcL]; decide), by rw [hpcL]; decide, hrunL, hrunR, hspEq, hmemZ, hperm,
     hloadL, hloadRH, hloadTL, hloadTR,
     ⟨fun j h1 h2 => by
        have hne : j ≠ 10#5 := by intro h; subst h; simp at h1
        simpa [rB, rA, read_write_ne _ hne] using hcal j h1 h2,
      hd8, hd9,
      by simpa [rB, rA, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5)] using h9Eq,
      fun h => absurd (hpcL ▸ h) (by decide),
      fun h => absurd (hpcL ▸ h) (by decide),
      fun _ => h10Eq,
      fun h => absurd (hpcL ▸ h) (by decide),
      fun h => absurd (hpcL ▸ h) (by decide),
      fun h => absurd (hpcL ▸ h) (by decide),
      fun h => absurd (hpcL ▸ h) (by decide),
      fun h => absurd (hpcL ▸ h) (by decide),
      fun h => absurd (hpcL ▸ h) (by decide),
      fun h => absurd (hpcL ▸ h) (by decide),
      fun h => absurd (hpcL ▸ h) (by decide),
      fun h => absurd (hpcL ▸ h) (by decide),
      fun h => absurd (hpcL ▸ h) (by decide),
      fun h => absurd (hpcL ▸ h) (by decide),
      fun h => absurd (hpcL ▸ h) (by decide)⟩,
     hav⟩
  obtain ⟨g, runR, hObs⟩ := lockstep_indirect runL hRel hfExit hfRun
  exact ⟨g, .step ⟨memDR_of (s := rFb) 0x1f01448#64 hpcR (by decide), hrunR⟩ stA
    (.step ⟨memDR_of (s := rA) 0x1f0144c#64 rfl (by decide), hrunR⟩ stB runR), hObs⟩

/-! ## 5. `nc_solve_indirect` Entry Checks, 11 Guards, Transpose `rev` Check, & Column-Boundary Check (`0x1f00ea4..0x1f01110`) -/

private theorem pc_add_eq (pc : Word) (a b : Nat) :
    pc + BitVec.ofNat 64 a + BitVec.ofNat 64 b = pc + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem ofNat_shl3 (k : Nat) (hk : 8 * k < 2 ^ 64) :
    BitVec.ofNat 64 k <<< 3 = off8 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [off8, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk]
  have : k * 2 ^ 3 = 8 * k := by omega
  rw [this, Nat.mod_eq_of_lt hk]

private theorem off8_add8 (i : Nat) : off8 i + 8#64 = off8 (i + 1) := by
  simp only [off8, show 8 * (i + 1) = 8 * i + 8 by omega, BitVec.ofNat_add]

private theorem notNegZero64_ne {x : Word} (h : notNegZero64 x = true) : x ≠ 0x8000000000000000#64 := by
  unfold notNegZero64 at h; bv_decide

private theorem addWithCarry_sub (a b : Word) :
    (AddWithCarry64 a (~~~b) true).1 = a - b := by
  unfold AddWithCarry64; dsimp only; bv_decide

private theorem tst_3_z_iff (x : Word) :
    ConditionHolds .NE { n := (x &&& 3#64).msb, z := (x &&& 3#64) == 0#64, c := false, v := false } =
      decide (x.toNat % 4 ≠ 0) := by
  have h1 : ConditionHolds .NE { n := (x &&& 3#64).msb, z := (x &&& 3#64) == 0#64, c := false, v := false } =
      !((x &&& 3#64) == 0#64) := by
    simp [ConditionHolds]
  rw [h1]
  have hmod : (x &&& 3#64).toNat = x.toNat % 4 := by
    rw [BitVec.toNat_and]; change x.toNat &&& 3 = x.toNat % 4
    rw [show (3 : Nat) = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  cases h : ((x &&& 3#64) == 0#64)
  · simp only [Bool.not_false]
    symm; rw [decide_eq_true_eq]
    intro h0; have : x &&& 3#64 = 0#64 := BitVec.eq_of_toNat_eq (by simp [hmod, h0])
    simp [this] at h
  · simp only [Bool.not_true]
    symm; rw [decide_eq_false_iff_not]
    have : x &&& 3#64 = 0#64 := by simpa using h
    have : (x &&& 3#64).toNat = 0 := by rw [this]; rfl
    omega

/-- Entry checks (`0x1f00ea4..0x1f00ec4`): `n ≥ 8`, `n < 2^32`, `isFinite64 d9`. -/
private theorem nc_ind_entry_checks {s : State}
    (hpc : s.pc = 0x1f00ea4#64) (hrun : s.status = .Running)
    (hload : solveIndirectOptCode.LoadedA s.mem) :
    let n := (s.regs.read 24#5).toNat
    let a := s.readVReg64 9#5
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.vregs = s.vregs ∧
      (∀ j : BitVec 5, j ≠ 0#5 → s'.regs.read j = s.regs.read j) ∧
      s'.pc = if 8 ≤ n ∧ n < 2 ^ 32 ∧ isFinite64 a = true then 0x1f00ec4#64 else 0x1f01448#64 := by
  have iea4 : (solveIndirectOptCode.fetch 0x1f00ea4#64).bind Arm64.decode = some (.addSubImm .W64 .SUBS .xzr (.gpr 24#5) 8#12 false) := rfl
  have iea8 : (solveIndirectOptCode.fetch 0x1f00ea8#64).bind Arm64.decode = some (.bCond .CC (0x1f01448#64 - 0x1f00ea8#64)) := rfl
  have ieac : (solveIndirectOptCode.fetch 0x1f00eac#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 24#5) 32 63) := rfl
  have ieb0 : (solveIndirectOptCode.fetch 0x1f00eb0#64).bind Arm64.decode = some (.cbz .W64 true (.gpr 0#5) (0x1f01448#64 - 0x1f00eb0#64)) := rfl
  have ieb4 : (solveIndirectOptCode.fetch 0x1f00eb4#64).bind Arm64.decode = some (.fmovGprVec true 1#2 0#2 6#3 9#5 0#5) := rfl
  have ieb8 : (solveIndirectOptCode.fetch 0x1f00eb8#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 0#5) 52 62) := rfl
  have iebc : (solveIndirectOptCode.fetch 0x1f00ebc#64).bind Arm64.decode = some (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0x7ff#12 false) := rfl
  have iec0 : (solveIndirectOptCode.fetch 0x1f00ec0#64).bind Arm64.decode = some (.bCond .EQ (0x1f01448#64 - 0x1f00ec0#64)) := rfl
  let x24 := s.regs.read 24#5
  let n := x24.toNat
  let a := s.readVReg64 9#5
  dsimp only
  change ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.vregs = s.vregs ∧
    (∀ j : BitVec 5, j ≠ 0#5 → s'.regs.read j = s.regs.read j) ∧
    s'.pc = if 8 ≤ n ∧ n < 2 ^ 32 ∧ isFinite64 a = true then 0x1f00ec4#64 else 0x1f01448#64
  let ps1 := (AddWithCarry64 x24 (~~~8#64) true).2
  let s1 : State := { s with pc := 0x1f00ea8#64, pstate := ps1 }
  have t0 : HwS s s1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp iea4
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
    rw [exec_cmp_imm64 s (by decide) 8#12] at this
    simpa only [s1, ps1, x24, hpc, State.advancePC, State.setPState, show (8#12 : BitVec 12).zeroExtend 64 = 8#64 by decide, show (0x1f00ea4#64 : Word) + 4#64 = 0x1f00ea8#64 by decide] using this
  by_cases hn8 : 8 ≤ n
  · have hcc : ConditionHolds .CC ps1 = false := by
      dsimp only [ps1]; rw [condCC_sub_eq]; simp only [BitVec.lt_def, BitVec.toNat_ofNat]; exact decide_eq_false (by omega)
    let s2 : State := { s1 with pc := 0x1f00eac#64 }
    have t1 : HwS s1 s2 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp iea8
      exact hwStep_bCond_fall (s := s1) (next := 0x1f00eac#64) hrun (fetchMem_of_loaded hload hf hd) hcc (by simp only [s1]; decide)
    let r3 := s.regs.write 0#5 (x24 >>> 32)
    let s3 : State := { s2 with pc := 0x1f00eb0#64, regs := r3 }
    have t2 : HwS s2 s3 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp ieac
      have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_lsr32_64 s2 (by decide) (by decide)] at this
      simpa only [s3, s2, s1, r3, x24, State.advancePC, setR, show (0x1f00eac#64 : Word) + 4#64 = 0x1f00eb0#64 by decide] using this
    by_cases hn32 : n < 2 ^ 32
    · have hhi0 : x24 >>> 32 = 0#64 := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hn32
      let s4 : State := { s3 with pc := 0x1f00eb4#64 }
      have t3 : HwS s3 s4 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp ieb0
        have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
        rw [exec_cbz64 s3 true (by decide) (0x1f01448#64 - 0x1f00eb0#64)] at this
        have hcond : (s3.regs.read 0#5 != 0#64) = false := by simp [s3, r3, hhi0]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at this
        simpa only [s4, s3, State.advancePC, show (0x1f00eb0#64 : Word) + 4#64 = 0x1f00eb4#64 by decide] using this
      have hFin := steps_check_finite (D := DR) (c := solveIndirectOptCode) (s := s4) (pc := 0x1f00eb4#64) (failPc := 0x1f01448#64)
        (dreg := 9#5) (tmp := 0#5) (by decide) rfl hrun hload
        (fun k hk => memDR_opt (by rw [BitVec.toNat_add]; simp [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_add]; simp [BitVec.toNat_ofNat]; omega))
        ieb4 ieb8 iebc iec0
      obtain ⟨vt, psF, hresF⟩ := hFin
      have hS04 : Core.Steps HwS (InD DR) s s4 :=
        .step ⟨memDR_of 0x1f00ea4#64 hpc (by decide), hrun⟩ t0
        (.step ⟨memDR_of 0x1f00ea8#64 rfl (by decide), hrun⟩ t1
        (.step ⟨memDR_of 0x1f00eac#64 rfl (by decide), hrun⟩ t2
        (.step ⟨memDR_of 0x1f00eb0#64 rfl (by decide), hrun⟩ t3 (.refl _))))
      have hs4a : s4.readVReg64 9#5 = a := rfl
      rw [hs4a] at hresF
      cases hfa : isFinite64 a <;> simp only [hfa, Bool.false_eq_true, hn8, hn32, and_self, and_false, ↓reduceIte] at hresF ⊢
      · exact ⟨_, hS04.trans hresF, hrun, rfl, rfl, rfl, fun j hj => by simp [s4, s3, r3, read_write_ne _ hj], rfl⟩
      · exact ⟨_, hS04.trans hresF, hrun, rfl, rfl, rfl, fun j hj => by simp [s4, s3, r3, read_write_ne _ hj], by show (0x1f00eb4#64 : Word) + 16#64 = 0x1f00ec4#64; decide⟩
    · have hhiNZ : (x24 >>> 32 != 0#64) = true := by
        simp only [bne_iff_ne]; intro heq
        have : (x24 >>> 32).toNat = 0 := by rw [heq]; rfl
        simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
        have := Nat.lt_of_div_eq_zero (by omega : 2 ^ 32 > 0) this; omega
      let sFb : State := { s3 with pc := 0x1f01448#64 }
      have t3 : HwS s3 sFb := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp ieb0
        have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
        rw [exec_cbz64 s3 true (by decide) (0x1f01448#64 - 0x1f00eb0#64)] at this
        have hcond : (s3.regs.read 0#5 != 0#64) = true := by simp [s3, r3, hhiNZ]
        simp only [hcond, ↓reduceIte] at this
        simpa only [sFb, s3, State.setPC, add_sub_cancel_bv] using this
      exact ⟨sFb, .step ⟨memDR_of 0x1f00ea4#64 hpc (by decide), hrun⟩ t0
        (.step ⟨memDR_of 0x1f00ea8#64 rfl (by decide), hrun⟩ t1
        (.step ⟨memDR_of 0x1f00eac#64 rfl (by decide), hrun⟩ t2
        (.step ⟨memDR_of 0x1f00eb0#64 rfl (by decide), hrun⟩ t3 (.refl _)))),
        hrun, rfl, rfl, rfl, fun j hj => by simp [sFb, s3, r3, read_write_ne _ hj], by simp only [sFb, hn32, and_false, false_and, ↓reduceIte]⟩
  · have hcc : ConditionHolds .CC ps1 = true := by
      dsimp only [ps1]; rw [condCC_sub_eq]; simp only [BitVec.lt_def, BitVec.toNat_ofNat]; exact decide_eq_true (by omega)
    let sFb : State := { s1 with pc := 0x1f01448#64 }
    have t1 : HwS s1 sFb := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp iea8
      exact hwStep_bCond_to (s := s1) hrun (fetchMem_of_loaded hload hf hd) hcc (by simp only [s1]; exact add_sub_cancel_bv _ _)
    exact ⟨sFb, .step ⟨memDR_of 0x1f00ea4#64 hpc (by decide), hrun⟩ t0
      (.step ⟨memDR_of 0x1f00ea8#64 rfl (by decide), hrun⟩ t1 (.refl _)),
      hrun, rfl, rfl, rfl, fun _ _ => rfl, by simp only [sFb, hn8, false_and, ↓reduceIte]⟩

/-- Decoded 8-word `CHECK_DISJOINT` block in `solveIndirectOptCode` (len in `x0`, scratch `x1`/`x2`, fail `0x1f01448`). -/
private structure IndGuardDec (pc : Word) (a b : BitVec 5) : Prop where
  i0 : (solveIndirectOptCode.fetch pc).bind Arm64.decode = some (.addSubShift .W64 .ADDS (.gpr 1#5) (.gpr a) (.gpr 0#5) .LSL 0)
  i1 : (solveIndirectOptCode.fetch (pc + 4#64)).bind Arm64.decode = some (.bCond .CS (0x1f01448#64 - (pc + 4#64)))
  i2 : (solveIndirectOptCode.fetch (pc + 8#64)).bind Arm64.decode = some (.addSubShift .W64 .ADDS (.gpr 2#5) (.gpr b) (.gpr 0#5) .LSL 0)
  i3 : (solveIndirectOptCode.fetch (pc + 12#64)).bind Arm64.decode = some (.bCond .CS (0x1f01448#64 - (pc + 12#64)))
  i4 : (solveIndirectOptCode.fetch (pc + 16#64)).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr b) .LSL 0)
  i5 : (solveIndirectOptCode.fetch (pc + 20#64)).bind Arm64.decode = some (.bCond .LS 12#64)
  i6 : (solveIndirectOptCode.fetch (pc + 24#64)).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr a) .LSL 0)
  i7 : (solveIndirectOptCode.fetch (pc + 28#64)).bind Arm64.decode = some (.bCond .HI (0x1f01448#64 - (pc + 28#64)))

private theorem run_1_ind_guard {s0 s : State} {pc : Word} {a b : BitVec 5}
    (ha : a ≠ 31#5) (hb : b ≠ 31#5)
    (hdisj : 1#5 ≠ a ∧ 1#5 ≠ 0#5 ∧ 1#5 ≠ b ∧ 2#5 ≠ a ∧ 2#5 ≠ 0#5 ∧ 2#5 ≠ b)
    (gd : IndGuardDec pc a b)
    (hD : ∀ k < 8, DR.mem (pc + BitVec.ofNat 64 (4 * k)))
    (hsteps : Core.Steps HwS (InD DR) s0 s) (hpc : s.pc = pc)
    (hrun : s.status = .Running) (hload : solveIndirectOptCode.LoadedA s.mem)
    (hmem : s.mem = s0.mem) (hsp : s.sp = s0.sp) (hvregs : s.vregs = s0.vregs)
    (hkeep : ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → s.regs.read j = s0.regs.read j) :
    if checkDisjointPasses (s0.regs.read a) (s0.regs.read 0#5) (s0.regs.read b) (s0.regs.read 0#5) then
      ∃ s', Core.Steps HwS (InD DR) s0 s' ∧ s'.pc = pc + 32#64 ∧ s'.status = .Running ∧
        s'.mem = s0.mem ∧ s'.sp = s0.sp ∧ s'.vregs = s0.vregs ∧
        ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → s'.regs.read j = s0.regs.read j
    else
      ∃ s', Core.Steps HwS (InD DR) s0 s' ∧ s'.pc = 0x1f01448#64 ∧ s'.status = .Running ∧
        s'.mem = s0.mem ∧ s'.sp = s0.sp ∧ s'.vregs = s0.vregs ∧
        ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → s'.regs.read j = s0.regs.read j := by
  have hst := steps_check_disjoint (D := DR) (c := solveIndirectOptCode) (s := s) (pc := pc) (failPc := 0x1f01448#64)
    (a := a) (alen := 0#5) (b := b) (blen := 0#5) (t1 := 1#5) (t2 := 2#5)
    ha (by decide) hb (by decide) (by decide) (by decide)
    ⟨hdisj.1, hdisj.2.1, hdisj.2.2.1, hdisj.2.1, hdisj.2.2.2.1, hdisj.2.2.2.2.1, hdisj.2.2.2.2.2, hdisj.2.2.2.2.1, by decide⟩
    hpc hrun hload hD gd.i0 gd.i1 gd.i2 gd.i3 gd.i4 gd.i5 gd.i6 gd.i7
  dsimp only at hst
  have hra : s.regs.read a = s0.regs.read a := hkeep a hdisj.1.symm hdisj.2.2.2.1.symm
  have hr0 : s.regs.read 0#5 = s0.regs.read 0#5 := hkeep 0#5 (by decide) (by decide)
  have hrb : s.regs.read b = s0.regs.read b := hkeep b hdisj.2.2.1.symm hdisj.2.2.2.2.2.symm
  rw [hra, hr0, hrb] at hst
  obtain ⟨v1, v2, ps, hres⟩ := hst
  cases hchk : checkDisjointPasses (s0.regs.read a) (s0.regs.read 0#5) (s0.regs.read b) (s0.regs.read 0#5) <;>
    simp only [hchk, Bool.false_eq_true, ↓reduceIte] at hres ⊢
  · exact ⟨_, Core.Steps.trans hsteps hres, rfl, hrun, hmem, hsp, hvregs,
      fun j h1 h2 => by simp [read_write_ne _ h2, read_write_ne _ h1, hkeep j h1 h2]⟩
  · exact ⟨_, Core.Steps.trans hsteps hres.2, rfl, hrun, hmem, hsp, hvregs,
      fun j h1 h2 => by simp [read_write_ne _ h2, read_write_ne _ h1, hkeep j h1 h2]⟩

private theorem indGuard1  : IndGuardDec 0x1f00ed0#64 20#5 8#5  := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem indGuard2  : IndGuardDec 0x1f00ef0#64 20#5 11#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem indGuard3  : IndGuardDec 0x1f00f10#64 20#5 25#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem indGuard4  : IndGuardDec 0x1f00f30#64 20#5 26#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem indGuard5  : IndGuardDec 0x1f00f50#64 20#5 27#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem indGuard6  : IndGuardDec 0x1f00f70#64 20#5 9#5  := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem indGuard7  : IndGuardDec 0x1f00f90#64 8#5 11#5  := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem indGuard8  : IndGuardDec 0x1f00fb0#64 8#5 25#5  := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem indGuard9  : IndGuardDec 0x1f00fd0#64 8#5 26#5  := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem indGuard10 : IndGuardDec 0x1f00ff0#64 8#5 27#5  := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem indGuard11 : IndGuardDec 0x1f01010#64 8#5 9#5   := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem run_11_guards {s0 : State} {p : IndirectPtrs} {n : Nat}
    (hpc : s0.pc = 0x1f00ed0#64) (hrun : s0.status = .Running) (hload : solveIndirectOptCode.LoadedA s0.mem)
    (h0 : s0.regs.read 0#5 = BitVec.ofNat 64 (8 * n))
    (h8 : s0.regs.read 8#5 = p.tmp) (h9 : s0.regs.read 9#5 = p.rev) (h11 : s0.regs.read 11#5 = p.r)
    (h20 : s0.regs.read 20#5 = p.res) (h25 : s0.regs.read 25#5 = p.l)
    (h26 : s0.regs.read 26#5 = p.d) (h27 : s0.regs.read 27#5 = p.u) :
    if indirectGuards p n then
      ∃ s', Core.Steps HwS (InD DR) s0 s' ∧ s'.pc = 0x1f01030#64 ∧ s'.status = .Running ∧
        s'.mem = s0.mem ∧ s'.sp = s0.sp ∧ s'.vregs = s0.vregs ∧
        ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → s'.regs.read j = s0.regs.read j
    else
      ∃ s', Core.Steps HwS (InD DR) s0 s' ∧ s'.pc = 0x1f01448#64 ∧ s'.status = .Running ∧
        s'.mem = s0.mem ∧ s'.sp = s0.sp ∧ s'.vregs = s0.vregs ∧
        ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → s'.regs.read j = s0.regs.read j := by
  have hd : ∀ pc : Word, 0x1f00ed0 ≤ pc.toNat → pc.toNat ≤ 0x1f01010 → ∀ k < 8, DR.mem (pc + BitVec.ofNat 64 (4 * k)) := by
    intro pc h1 h2 k hk
    apply memDR_opt <;> (rw [BitVec.toNat_add]; simp [BitVec.toNat_ofNat]; omega)
  unfold indirectGuards; dsimp only
  have hg1 := run_1_ind_guard (s0 := s0) (s := s0) (pc := 0x1f00ed0#64) (a := 20#5) (b := 8#5) (by decide) (by decide) (by decide) indGuard1 (hd 0x1f00ed0#64 (by decide) (by decide)) (.refl _) hpc hrun hload rfl rfl rfl (fun _ _ _ => rfl)
  rw [h20, h8, h0] at hg1
  by_cases c1 : checkDisjointPasses p.res (BitVec.ofNat 64 (8 * n)) p.tmp (BitVec.ofNat 64 (8 * n)) = true
  · simp only [c1, Bool.true_and, ↓reduceIte] at hg1 ⊢
    obtain ⟨s1, hs1, hpc1, hrun1, hmem1, hsp1, hv1, hk1⟩ := hg1
    have hg2 := run_1_ind_guard (pc := 0x1f00ef0#64) (a := 20#5) (b := 11#5) (by decide) (by decide) (by decide) indGuard2 (hd 0x1f00ef0#64 (by decide) (by decide)) hs1 (hpc1.trans (by decide)) hrun1 (hmem1 ▸ hload) hmem1 hsp1 hv1 hk1
    rw [h20, h11, h0] at hg2
    by_cases c2 : checkDisjointPasses p.res (BitVec.ofNat 64 (8 * n)) p.r (BitVec.ofNat 64 (8 * n)) = true
    · simp only [c2, Bool.true_and, ↓reduceIte] at hg2 ⊢
      obtain ⟨s2, hs2, hpc2, hrun2, hmem2, hsp2, hv2, hk2⟩ := hg2
      have hg3 := run_1_ind_guard (pc := 0x1f00f10#64) (a := 20#5) (b := 25#5) (by decide) (by decide) (by decide) indGuard3 (hd 0x1f00f10#64 (by decide) (by decide)) hs2 (hpc2.trans (by decide)) hrun2 (hmem2 ▸ hload) hmem2 hsp2 hv2 hk2
      rw [h20, h25, h0] at hg3
      by_cases c3 : checkDisjointPasses p.res (BitVec.ofNat 64 (8 * n)) p.l (BitVec.ofNat 64 (8 * n)) = true
      · simp only [c3, Bool.true_and, ↓reduceIte] at hg3 ⊢
        obtain ⟨s3, hs3, hpc3, hrun3, hmem3, hsp3, hv3, hk3⟩ := hg3
        have hg4 := run_1_ind_guard (pc := 0x1f00f30#64) (a := 20#5) (b := 26#5) (by decide) (by decide) (by decide) indGuard4 (hd 0x1f00f30#64 (by decide) (by decide)) hs3 (hpc3.trans (by decide)) hrun3 (hmem3 ▸ hload) hmem3 hsp3 hv3 hk3
        rw [h20, h26, h0] at hg4
        by_cases c4 : checkDisjointPasses p.res (BitVec.ofNat 64 (8 * n)) p.d (BitVec.ofNat 64 (8 * n)) = true
        · simp only [c4, Bool.true_and, ↓reduceIte] at hg4 ⊢
          obtain ⟨s4, hs4, hpc4, hrun4, hmem4, hsp4, hv4, hk4⟩ := hg4
          have hg5 := run_1_ind_guard (pc := 0x1f00f50#64) (a := 20#5) (b := 27#5) (by decide) (by decide) (by decide) indGuard5 (hd 0x1f00f50#64 (by decide) (by decide)) hs4 (hpc4.trans (by decide)) hrun4 (hmem4 ▸ hload) hmem4 hsp4 hv4 hk4
          rw [h20, h27, h0] at hg5
          by_cases c5 : checkDisjointPasses p.res (BitVec.ofNat 64 (8 * n)) p.u (BitVec.ofNat 64 (8 * n)) = true
          · simp only [c5, Bool.true_and, ↓reduceIte] at hg5 ⊢
            obtain ⟨s5, hs5, hpc5, hrun5, hmem5, hsp5, hv5, hk5⟩ := hg5
            have hg6 := run_1_ind_guard (pc := 0x1f00f70#64) (a := 20#5) (b := 9#5) (by decide) (by decide) (by decide) indGuard6 (hd 0x1f00f70#64 (by decide) (by decide)) hs5 (hpc5.trans (by decide)) hrun5 (hmem5 ▸ hload) hmem5 hsp5 hv5 hk5
            rw [h20, h9, h0] at hg6
            by_cases c6 : checkDisjointPasses p.res (BitVec.ofNat 64 (8 * n)) p.rev (BitVec.ofNat 64 (8 * n)) = true
            · simp only [c6, Bool.true_and, ↓reduceIte] at hg6 ⊢
              obtain ⟨s6, hs6, hpc6, hrun6, hmem6, hsp6, hv6, hk6⟩ := hg6
              have hg7 := run_1_ind_guard (pc := 0x1f00f90#64) (a := 8#5) (b := 11#5) (by decide) (by decide) (by decide) indGuard7 (hd 0x1f00f90#64 (by decide) (by decide)) hs6 (hpc6.trans (by decide)) hrun6 (hmem6 ▸ hload) hmem6 hsp6 hv6 hk6
              rw [h8, h11, h0] at hg7
              by_cases c7 : checkDisjointPasses p.tmp (BitVec.ofNat 64 (8 * n)) p.r (BitVec.ofNat 64 (8 * n)) = true
              · simp only [c7, Bool.true_and, ↓reduceIte] at hg7 ⊢
                obtain ⟨s7, hs7, hpc7, hrun7, hmem7, hsp7, hv7, hk7⟩ := hg7
                have hg8 := run_1_ind_guard (pc := 0x1f00fb0#64) (a := 8#5) (b := 25#5) (by decide) (by decide) (by decide) indGuard8 (hd 0x1f00fb0#64 (by decide) (by decide)) hs7 (hpc7.trans (by decide)) hrun7 (hmem7 ▸ hload) hmem7 hsp7 hv7 hk7
                rw [h8, h25, h0] at hg8
                by_cases c8 : checkDisjointPasses p.tmp (BitVec.ofNat 64 (8 * n)) p.l (BitVec.ofNat 64 (8 * n)) = true
                · simp only [c8, Bool.true_and, ↓reduceIte] at hg8 ⊢
                  obtain ⟨s8, hs8, hpc8, hrun8, hmem8, hsp8, hv8, hk8⟩ := hg8
                  have hg9 := run_1_ind_guard (pc := 0x1f00fd0#64) (a := 8#5) (b := 26#5) (by decide) (by decide) (by decide) indGuard9 (hd 0x1f00fd0#64 (by decide) (by decide)) hs8 (hpc8.trans (by decide)) hrun8 (hmem8 ▸ hload) hmem8 hsp8 hv8 hk8
                  rw [h8, h26, h0] at hg9
                  by_cases c9 : checkDisjointPasses p.tmp (BitVec.ofNat 64 (8 * n)) p.d (BitVec.ofNat 64 (8 * n)) = true
                  · simp only [c9, Bool.true_and, ↓reduceIte] at hg9 ⊢
                    obtain ⟨s9, hs9, hpc9, hrun9, hmem9, hsp9, hv9, hk9⟩ := hg9
                    have hg10 := run_1_ind_guard (pc := 0x1f00ff0#64) (a := 8#5) (b := 27#5) (by decide) (by decide) (by decide) indGuard10 (hd 0x1f00ff0#64 (by decide) (by decide)) hs9 (hpc9.trans (by decide)) hrun9 (hmem9 ▸ hload) hmem9 hsp9 hv9 hk9
                    rw [h8, h27, h0] at hg10
                    by_cases c10 : checkDisjointPasses p.tmp (BitVec.ofNat 64 (8 * n)) p.u (BitVec.ofNat 64 (8 * n)) = true
                    · simp only [c10, Bool.true_and, ↓reduceIte] at hg10 ⊢
                      obtain ⟨s10, hs10, hpc10, hrun10, hmem10, hsp10, hv10, hk10⟩ := hg10
                      have hg11 := run_1_ind_guard (pc := 0x1f01010#64) (a := 8#5) (b := 9#5) (by decide) (by decide) (by decide) indGuard11 (hd 0x1f01010#64 (by decide) (by decide)) hs10 (hpc10.trans (by decide)) hrun10 (hmem10 ▸ hload) hmem10 hsp10 hv10 hk10
                      rw [h8, h9, h0] at hg11
                      by_cases c11 : checkDisjointPasses p.tmp (BitVec.ofNat 64 (8 * n)) p.rev (BitVec.ofNat 64 (8 * n)) = true
                      · simp only [c11, ↓reduceIte] at hg11 ⊢
                        obtain ⟨s11, hs11, hpc11, hrest⟩ := hg11
                        exact ⟨s11, hs11, hpc11.trans (by decide), hrest⟩
                      · have c11f : checkDisjointPasses p.tmp (BitVec.ofNat 64 (8 * n)) p.rev (BitVec.ofNat 64 (8 * n)) = false := Bool.eq_false_iff.mpr c11
                        simp only [c11f, Bool.false_eq_true, ↓reduceIte] at hg11 ⊢; exact hg11
                    · have c10f : checkDisjointPasses p.tmp (BitVec.ofNat 64 (8 * n)) p.u (BitVec.ofNat 64 (8 * n)) = false := Bool.eq_false_iff.mpr c10
                      simp only [c10f, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hg10 ⊢; exact hg10
                  · have c9f : checkDisjointPasses p.tmp (BitVec.ofNat 64 (8 * n)) p.d (BitVec.ofNat 64 (8 * n)) = false := Bool.eq_false_iff.mpr c9
                    simp only [c9f, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hg9 ⊢; exact hg9
                · have c8f : checkDisjointPasses p.tmp (BitVec.ofNat 64 (8 * n)) p.l (BitVec.ofNat 64 (8 * n)) = false := Bool.eq_false_iff.mpr c8
                  simp only [c8f, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hg8 ⊢; exact hg8
              · have c7f : checkDisjointPasses p.tmp (BitVec.ofNat 64 (8 * n)) p.r (BitVec.ofNat 64 (8 * n)) = false := Bool.eq_false_iff.mpr c7
                simp only [c7f, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hg7 ⊢; exact hg7
            · have c6f : checkDisjointPasses p.res (BitVec.ofNat 64 (8 * n)) p.rev (BitVec.ofNat 64 (8 * n)) = false := Bool.eq_false_iff.mpr c6
              simp only [c6f, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hg6 ⊢; exact hg6
          · have c5f : checkDisjointPasses p.res (BitVec.ofNat 64 (8 * n)) p.u (BitVec.ofNat 64 (8 * n)) = false := Bool.eq_false_iff.mpr c5
            simp only [c5f, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hg5 ⊢; exact hg5
        · have c4f : checkDisjointPasses p.res (BitVec.ofNat 64 (8 * n)) p.d (BitVec.ofNat 64 (8 * n)) = false := Bool.eq_false_iff.mpr c4
          simp only [c4f, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hg4 ⊢; exact hg4
      · have c3f : checkDisjointPasses p.res (BitVec.ofNat 64 (8 * n)) p.l (BitVec.ofNat 64 (8 * n)) = false := Bool.eq_false_iff.mpr c3
        simp only [c3f, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hg3 ⊢; exact hg3
    · have c2f : checkDisjointPasses p.res (BitVec.ofNat 64 (8 * n)) p.r (BitVec.ofNat 64 (8 * n)) = false := Bool.eq_false_iff.mpr c2
      simp only [c2f, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hg2 ⊢; exact hg2
  · have c1f : checkDisjointPasses p.res (BitVec.ofNat 64 (8 * n)) p.tmp (BitVec.ofNat 64 (8 * n)) = false := Bool.eq_false_iff.mpr c1
    simp only [c1f, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hg1 ⊢; exact hg1

/-- Load `p.r` (`x11`), `p.tmp` (`x8`), `8*n` (`x0`) and execute all 11 `CHECK_DISJOINT` guards (`0x1f00ec4..0x1f01030`). -/
private theorem nc_ind_ptrs_and_guards {s : State} {n : Nat}
    (hpc : s.pc = 0x1f00ec4#64) (hrun : s.status = .Running)
    (hload : solveIndirectOptCode.LoadedA s.mem)
    (h24 : s.regs.read 24#5 = BitVec.ofNat 64 n) (hn32 : n < 2 ^ 32)
    (hcrR : s.mem.canRead (s.regs.read 23#5) 8 = true)
    (hcrT : s.mem.canRead (s.regs.read 22#5 + 64#64) 8 = true) :
    let p : IndirectPtrs := ⟨s.regs.read 20#5, s.mem.read64 (s.regs.read 22#5 + 64#64),
      s.mem.read64 (s.regs.read 23#5), s.regs.read 25#5, s.regs.read 26#5, s.regs.read 27#5, s.regs.read 9#5⟩
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.vregs = s.vregs ∧
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 8#5 → j ≠ 11#5 → s'.regs.read j = s.regs.read j) ∧
      if indirectGuards p n then
        s'.pc = 0x1f01030#64 ∧ s'.regs.read 8#5 = p.tmp ∧ s'.regs.read 11#5 = p.r
      else
        s'.pc = 0x1f01448#64 := by
  have iec4 : (solveIndirectOptCode.fetch 0x1f00ec4#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 23#5) 0#64)) := rfl
  have iec8 : (solveIndirectOptCode.fetch 0x1f00ec8#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 22#5) 64#64)) := rfl
  have iecc : (solveIndirectOptCode.fetch 0x1f00ecc#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 24#5) 61 60) := rfl
  let pR := s.mem.read64 (s.regs.read 23#5)
  let pT := s.mem.read64 (s.regs.read 22#5 + 64#64)
  let r1 := s.regs.write 11#5 pR
  let r2 := r1.write 8#5 pT
  let r3 := r2.write 0#5 (off8 n)
  let s1 : State := { s with pc := 0x1f00ec8#64, regs := r1 }
  let s2 : State := { s1 with pc := 0x1f00ecc#64, regs := r2 }
  let s3 : State := { s2 with pc := 0x1f00ed0#64, regs := r3 }
  have t0 : HwS s s1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp iec4
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
    rw [exec_ldr64_off s (by decide) (by decide) 0#64 (by simpa [BitVec.add_zero] using hcrR), BitVec.add_zero] at this
    simpa only [s1, r1, pR, hpc, State.advancePC, setR, show (0x1f00ec4#64 : Word) + 4#64 = 0x1f00ec8#64 by decide] using this
  have t1 : HwS s1 s2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp iec8
    have hr22 : s1.regs.read 22#5 = s.regs.read 22#5 := by simp [s1, r1, read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 11#5)]
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_ldr64_off s1 (by decide) (by decide) 64#64 (by rw [hr22]; exact hcrT), hr22] at this
    simpa only [s2, s1, r2, pT, State.advancePC, setR, show (0x1f00ec8#64 : Word) + 4#64 = 0x1f00ecc#64 by decide] using this
  have t2 : HwS s2 s3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp iecc
    have hr24 : s2.regs.read 24#5 = BitVec.ofNat 64 n := by
      simp [s2, r2, r1, read_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 11#5), h24]
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_lsl3_64 s2 (by decide) (by decide), hr24, ofNat_shl3 n (by omega)] at this
    simpa only [s3, s2, r3, State.advancePC, setR, show (0x1f00ecc#64 : Word) + 4#64 = 0x1f00ed0#64 by decide] using this
  have hS03 : Core.Steps HwS (InD DR) s s3 :=
    .step ⟨memDR_of 0x1f00ec4#64 hpc (by decide), hrun⟩ t0
    (.step ⟨memDR_of 0x1f00ec8#64 rfl (by decide), hrun⟩ t1
    (.step ⟨memDR_of 0x1f00ecc#64 rfl (by decide), hrun⟩ t2 (.refl _)))
  let p : IndirectPtrs := ⟨s.regs.read 20#5, pT, pR, s.regs.read 25#5, s.regs.read 26#5, s.regs.read 27#5, s.regs.read 9#5⟩
  have h3keep : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 8#5 → j ≠ 11#5 → s3.regs.read j = s.regs.read j := fun j h0 h8 h11 => by
    simp [s3, r3, r2, r1, read_write_ne _ h0, read_write_ne _ h8, read_write_ne _ h11]
  have hG := run_11_guards (s0 := s3) (p := p) (n := n) rfl hrun hload
    (by simp [s3, r3, off8])
    (by simp [s3, r3, r2, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5), p])
    (h3keep 9#5 (by decide) (by decide) (by decide))
    (by simp [s3, r3, r2, r1, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 8#5), p])
    (h3keep 20#5 (by decide) (by decide) (by decide))
    (h3keep 25#5 (by decide) (by decide) (by decide))
    (h3keep 26#5 (by decide) (by decide) (by decide))
    (h3keep 27#5 (by decide) (by decide) (by decide))
  dsimp only
  change ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.vregs = s.vregs ∧
    (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 8#5 → j ≠ 11#5 → s'.regs.read j = s.regs.read j) ∧
    if indirectGuards p n then s'.pc = 0x1f01030#64 ∧ s'.regs.read 8#5 = p.tmp ∧ s'.regs.read 11#5 = p.r else s'.pc = 0x1f01448#64
  cases hgi : indirectGuards p n <;> simp only [hgi, Bool.false_eq_true, ↓reduceIte] at hG ⊢
  · obtain ⟨s', hs', hpc', hrun', hmem', hsp', hv', hk'⟩ := hG
    exact ⟨s', hS03.trans hs', hrun', hmem', hsp', hv',
      fun j h0 h1 h2 h8 h11 => (hk' j h1 h2).trans (h3keep j h0 h8 h11), hpc'⟩
  · obtain ⟨s', hs', hpc', hrun', hmem', hsp', hv', hk'⟩ := hG
    exact ⟨s', hS03.trans hs', hrun', hmem', hsp', hv',
      fun j h0 h1 h2 h8 h11 => (hk' j h1 h2).trans (h3keep j h0 h8 h11), hpc',
      (hk' 8#5 (by decide) (by decide)).trans (by simp [s3, r3, r2, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5), p]),
      (hk' 11#5 (by decide) (by decide)).trans (by simp [s3, r3, r2, r1, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 8#5), p])⟩

/-- Inner loop of `rev` transpose verification (`0x1f01074..0x1f0108c`): verifies `rem` entries for column `col`. -/
private theorem nc_ind_rev_inner {Z : Word → Prop} {x22 x23 : Word} {p : IndirectPtrs} {lines L col : Nat}
    (hL : 2 ≤ L) (hlines : 4 ≤ lines) (hn32 : lines * L < 2 ^ 32) (hcol : col < lines)
    (hfm : IndirectFastMemOk Z x22 x23 p (lines * L) m0) :
    ∀ (rem row : Nat) (s : State),
    rem ≥ 1 → row + rem = L →
    s.pc = 0x1f01074#64 → s.status = .Running → s.mem = m0 → solveIndirectOptCode.LoadedA s.mem →
    s.regs.read 1#5 = p.rev + off8 (col * L + row) →
    s.regs.read 2#5 = BitVec.ofNat 64 (row * lines + col) →
    s.regs.read 3#5 = BitVec.ofNat 64 rem →
    s.regs.read 12#5 = BitVec.ofNat 64 lines →
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.mem = m0 ∧ s'.sp = s.sp ∧ s'.vregs = s.vregs ∧
      (∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 4#5 → s'.regs.read j = s.regs.read j) ∧
      (s'.pc = 0x1f01448#64 ∨
       (s'.pc = 0x1f0108c#64 ∧ s'.regs.read 1#5 = p.rev + off8 ((col + 1) * L) ∧
        ∀ r, row ≤ r → r < L → m0.read64 (p.rev + off8 (col * L + r)) = BitVec.ofNat 64 (r * lines + col))) := by
  have i074 : (solveIndirectOptCode.fetch 0x1f01074#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 4#5) (.PostIndex (.gpr 1#5) 8#64)) := rfl
  have i078 : (solveIndirectOptCode.fetch 0x1f01078#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 2#5) .LSL 0) := rfl
  have i07c : (solveIndirectOptCode.fetch 0x1f0107c#64).bind Arm64.decode = some (.bCond .NE (0x1f01448#64 - 0x1f0107c#64)) := rfl
  have i080 : (solveIndirectOptCode.fetch 0x1f01080#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 2#5) (.gpr 2#5) (.gpr 12#5) .LSL 0) := rfl
  have i084 : (solveIndirectOptCode.fetch 0x1f01084#64).bind Arm64.decode = some (.addSubImm .W64 .SUBS (.gpr 3#5) (.gpr 3#5) 1#12 false) := rfl
  have i088 : (solveIndirectOptCode.fetch 0x1f01088#64).bind Arm64.decode = some (.bCond .NE (0x1f01074#64 - 0x1f01088#64)) := rfl
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ k ih =>
    intro row s _ hsum hpc hrun hmem hload hr1 hr2 hr3 hr12
    have hidx : col * L + row < lines * L := by
      have h1 : col * L + row < (col + 1) * L := by rw [Nat.succ_mul]; omega
      have h2 : (col + 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega)
      omega
    have hcr : s.mem.canRead (s.regs.read 1#5) 8 = true := by rw [hmem, hr1]; exact hfm.rdRev (col * L + row) hidx
    have hLlt : L < 2 ^ 32 := by
      have : 4 * L ≤ lines * L := Nat.mul_le_mul_right L hlines; omega
    let v := m0.read64 (p.rev + off8 (col * L + row))
    let r1 := (s.regs.write 1#5 (p.rev + off8 (col * L + row + 1))).write 4#5 v
    let s1 : State := { s with pc := 0x1f01078#64, regs := r1 }
    have t0 : HwS s s1 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i074
      have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
      rw [exec_ldr64_post s (by decide) (by decide) 8#64 hcr, hr1, hmem, BitVec.add_assoc, off8_add8] at this
      simpa only [s1, r1, v, hpc, State.advancePC, setR, show (0x1f01074#64 : Word) + 4#64 = 0x1f01078#64 by decide] using this
    let expW : Word := BitVec.ofNat 64 (row * lines + col)
    let ps2 := (AddWithCarry64 v (~~~expW) true).2
    let s2 : State := { s1 with pc := 0x1f0107c#64, pstate := ps2 }
    have t1 : HwS s1 s2 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i078
      have h4 : s1.regs.read 4#5 = v := by simp [s1, r1]
      have h2 : s1.regs.read 2#5 = expW := by
        simp [s1, r1, read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 4#5), read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5), hr2, expW]
      have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_cmp_reg s1 (by decide) (by decide), h4, h2] at this
      simpa only [s2, s1, ps2, State.advancePC, State.setPState, show (0x1f01078#64 : Word) + 4#64 = 0x1f0107c#64 by decide] using this
    have hS02 : Core.Steps HwS (InD DR) s s2 :=
      .step ⟨memDR_of 0x1f01074#64 hpc (by decide), hrun⟩ t0
      (.step ⟨memDR_of 0x1f01078#64 rfl (by decide), hrun⟩ t1 (.refl _))
    by_cases hveq : v = expW
    · have hneF : ConditionHolds .NE ps2 = false := by dsimp only [ps2]; rw [condNE_sub_eq, hveq]; simp
      let s3 : State := { s2 with pc := 0x1f01080#64 }
      have t2 : HwS s2 s3 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i07c
        exact hwStep_bCond_fall (s := s2) (next := 0x1f01080#64) hrun (fetchMem_of_loaded hload hf hd) hneF (by simp only [s2]; decide)
      let r4 := r1.write 2#5 (BitVec.ofNat 64 ((row + 1) * lines + col))
      let s4 : State := { s3 with pc := 0x1f01084#64, regs := r4 }
      have t3 : HwS s3 s4 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i080
        have h2 : s3.regs.read 2#5 = expW := by
          simp [s3, s2, s1, r1, read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5), read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 4#5), hr2, expW]
        have h12 : s3.regs.read 12#5 = BitVec.ofNat 64 lines := by
          simp [s3, s2, s1, r1, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 1#5), read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 4#5), hr12]
        have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
        rw [exec_add_shift s3 (by decide) (by decide) (by decide) 0, h2, h12] at this
        have hadd : expW + (BitVec.ofNat 64 lines <<< (0 % 64)) = BitVec.ofNat 64 ((row + 1) * lines + col) := by
          simp only [expW, Nat.zero_mod, BitVec.shiftLeft_zero, ← BitVec.ofNat_add]
          congr 1; rw [Nat.succ_mul]; omega
        rw [hadd] at this
        simpa only [s4, s3, s2, s1, r4, State.advancePC, setR, show (0x1f01080#64 : Word) + 4#64 = 0x1f01084#64 by decide] using this
      let ps5 := (AddWithCarry64 (BitVec.ofNat 64 (k + 1)) (~~~1#64) true).2
      let r5 := r4.write 3#5 (BitVec.ofNat 64 k)
      let s5 : State := { s4 with pc := 0x1f01088#64, regs := r5, pstate := ps5 }
      have t4 : HwS s4 s5 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i084
        have h3 : s4.regs.read 3#5 = BitVec.ofNat 64 (k + 1) := by
          simp [s4, r4, r1, read_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 2#5), read_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 1#5), read_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 4#5), hr3]
        have := hwStep_of_fetch (s := s4) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
        rw [exec_sub_imm64_s s4 (by decide) (by decide) 1#12, h3] at this
        have hsub : BitVec.ofNat 64 (k + 1) - (1#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 k := by
          rw [show (1#12 : BitVec 12).zeroExtend 64 = 1#64 by decide]
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; omega
        rw [hsub] at this
        simpa only [s5, s4, r5, ps5, show (1#12 : BitVec 12).zeroExtend 64 = 1#64 by decide, State.advancePC, State.setPState, setR, show (0x1f01084#64 : Word) + 4#64 = 0x1f01088#64 by decide] using this
      have hS05 : Core.Steps HwS (InD DR) s s5 :=
        hS02.trans (.step ⟨memDR_of 0x1f0107c#64 rfl (by decide), hrun⟩ t2
        (.step ⟨memDR_of 0x1f01080#64 rfl (by decide), hrun⟩ t3
        (.step ⟨memDR_of 0x1f01084#64 rfl (by decide), hrun⟩ t4 (.refl _))))
      have h5keep : ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 4#5 → s5.regs.read j = s.regs.read j := fun j a1 a2 a3 a4 => by
        simp [s5, r5, r4, r1, read_write_ne _ a3, read_write_ne _ a2, read_write_ne _ a1, read_write_ne _ a4]
      cases k with
      | zero =>
        have hneZ : ConditionHolds .NE ps5 = false := by dsimp only [ps5]; rw [condNE_sub_eq]; decide
        let s6 : State := { s5 with pc := 0x1f0108c#64 }
        have t5 : HwS s5 s6 := by
          obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i088
          exact hwStep_bCond_fall (s := s5) (next := 0x1f0108c#64) hrun (fetchMem_of_loaded hload hf hd) hneZ (by simp only [s5]; decide)
        refine ⟨s6, hS05.trans (.step ⟨memDR_of 0x1f01088#64 rfl (by decide), hrun⟩ t5 (.refl _)),
          hrun, hmem, rfl, rfl, h5keep, .inr ⟨rfl, ?_, fun r hrLo hrHi => ?_⟩⟩
        · simp [s6, s5, r5, r4, r1, read_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5), read_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5), read_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 4#5), show col * L + row + 1 = (col + 1) * L by rw [Nat.succ_mul]; omega]
        · have : r = row := by omega
          subst this; exact hveq
      | succ k' =>
        have hneNZ : ConditionHolds .NE ps5 = true := by
          dsimp only [ps5]; rw [condNE_sub_eq]; simp only [bne_iff_ne]
          intro heq
          have : (BitVec.ofNat 64 (k' + 2)).toNat = (1#64 : Word).toNat := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega : k' + 2 < 2 ^ 64)] at this; omega
        let s6 : State := { s5 with pc := 0x1f01074#64 }
        have t5 : HwS s5 s6 := by
          obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i088
          exact hwStep_bCond_to (s := s5) hrun (fetchMem_of_loaded hload hf hd) hneNZ (by simp only [s5]; exact add_sub_cancel_bv _ _)
        obtain ⟨s', hSr, hrun', hmem', hsp', hv', hk', hres'⟩ := ih (row + 1) s6 (by omega) (by omega) rfl hrun hmem hload
          (by simp [s6, s5, r5, r4, r1, read_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5), read_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5), read_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 4#5), show col * L + (row + 1) = col * L + row + 1 by omega])
          (by simp [s6, s5, r5, r4, read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5)])
          (by simp [s6, s5, r5])
          ((h5keep 12#5 (by decide) (by decide) (by decide) (by decide)).trans hr12)
        refine ⟨s', hS05.trans (.step ⟨memDR_of 0x1f01088#64 rfl (by decide), hrun⟩ t5 hSr),
          hrun', hmem', hsp', hv', fun j a1 a2 a3 a4 => (hk' j a1 a2 a3 a4).trans (h5keep j a1 a2 a3 a4), ?_⟩
        rcases hres' with hfb | ⟨hpc', hr1', hall⟩
        · exact .inl hfb
        · refine .inr ⟨hpc', hr1', fun r hrLo hrHi => ?_⟩
          by_cases hrr : r = row
          · subst hrr; exact hveq
          · exact hall r (by omega) hrHi
    · have hneT : ConditionHolds .NE ps2 = true := by dsimp only [ps2]; rw [condNE_sub_eq]; simp [hveq]
      let sFb : State := { s2 with pc := 0x1f01448#64 }
      have t2 : HwS s2 sFb := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i07c
        exact hwStep_bCond_to (s := s2) hrun (fetchMem_of_loaded hload hf hd) hneT (by simp only [s2]; exact add_sub_cancel_bv _ _)
      exact ⟨sFb, hS02.trans (.step ⟨memDR_of 0x1f0107c#64 rfl (by decide), hrun⟩ t2 (.refl _)),
        hrun, hmem, rfl, rfl, fun j a1 _ _ a4 => by simp [sFb, s2, s1, r1, read_write_ne _ a1, read_write_ne _ a4], .inl rfl⟩

/-- Outer loop of `rev` transpose verification (`0x1f0106c..0x1f01098`): verifies `rem` columns starting at `col`. -/
private theorem nc_ind_rev_outer {Z : Word → Prop} {x22 x23 : Word} {p : IndirectPtrs} {lines L : Nat}
    (hL : 2 ≤ L) (hlines : 4 ≤ lines) (hn32 : lines * L < 2 ^ 32)
    (hfm : IndirectFastMemOk Z x22 x23 p (lines * L) m0) :
    ∀ (rem col : Nat) (s : State),
    rem ≥ 1 → col + rem = lines →
    s.pc = 0x1f0106c#64 → s.status = .Running → s.mem = m0 → solveIndirectOptCode.LoadedA s.mem →
    s.regs.read 0#5 = BitVec.ofNat 64 col →
    s.regs.read 1#5 = p.rev + off8 (col * L) →
    s.regs.read 12#5 = BitVec.ofNat 64 lines →
    s.regs.read 13#5 = BitVec.ofNat 64 L →
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.mem = m0 ∧ s'.sp = s.sp ∧ s'.vregs = s.vregs ∧
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 4#5 → s'.regs.read j = s.regs.read j) ∧
      (s'.pc = 0x1f01448#64 ∨
       (s'.pc = 0x1f01098#64 ∧
        ∀ c r, col ≤ c → c < lines → r < L → m0.read64 (p.rev + off8 (c * L + r)) = BitVec.ofNat 64 (r * lines + c))) := by
  have i06c : (solveIndirectOptCode.fetch 0x1f0106c#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 0#5) .LSL 0) := rfl
  have i070 : (solveIndirectOptCode.fetch 0x1f01070#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 13#5) .LSL 0) := rfl
  have i08c : (solveIndirectOptCode.fetch 0x1f0108c#64).bind Arm64.decode = some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false) := rfl
  have i090 : (solveIndirectOptCode.fetch 0x1f01090#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 12#5) .LSL 0) := rfl
  have i094 : (solveIndirectOptCode.fetch 0x1f01094#64).bind Arm64.decode = some (.bCond .CC (0x1f0106c#64 - 0x1f01094#64)) := rfl
  have hlinesLt : lines < 2 ^ 32 := by have : lines * 2 ≤ lines * L := Nat.mul_le_mul_left lines hL; omega
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ k ih =>
    intro col s _ hsum hpc hrun hmem hload hr0 hr1 hr12 hr13
    have hcolLt : col < lines := by omega
    let r1 := s.regs.write 2#5 (BitVec.ofNat 64 col)
    let r2 := r1.write 3#5 (BitVec.ofNat 64 L)
    let s1 : State := { s with pc := 0x1f01070#64, regs := r1 }
    let s2 : State := { s1 with pc := 0x1f01074#64, regs := r2 }
    have t0 : HwS s s1 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i06c
      have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
      rw [exec_mov64 s (by decide) (by decide), hr0] at this
      simpa only [s1, r1, hpc, State.advancePC, setR, show (0x1f0106c#64 : Word) + 4#64 = 0x1f01070#64 by decide] using this
    have t1 : HwS s1 s2 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i070
      have h13 : s1.regs.read 13#5 = BitVec.ofNat 64 L := by simp [s1, r1, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 2#5), hr13]
      have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_mov64 s1 (by decide) (by decide), h13] at this
      simpa only [s2, s1, r2, State.advancePC, setR, show (0x1f01070#64 : Word) + 4#64 = 0x1f01074#64 by decide] using this
    have hS02 : Core.Steps HwS (InD DR) s s2 :=
      .step ⟨memDR_of 0x1f0106c#64 hpc (by decide), hrun⟩ t0
      (.step ⟨memDR_of 0x1f01070#64 rfl (by decide), hrun⟩ t1 (.refl _))
    have h2keep : ∀ j : BitVec 5, j ≠ 2#5 → j ≠ 3#5 → s2.regs.read j = s.regs.read j := fun j a2 a3 => by
      simp [s2, r2, r1, read_write_ne _ a3, read_write_ne _ a2]
    obtain ⟨s3, hS23, hrun3, hmem3, hsp3, hv3, hk3, hres3⟩ :=
      nc_ind_rev_inner hL hlines hn32 hcolLt hfm L 0 s2 (by omega) (by omega) rfl hrun hmem hload
        (by rw [h2keep 1#5 (by decide) (by decide), hr1, Nat.add_zero])
        (by simp [s2, r2, r1, read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5)])
        (by simp [s2, r2])
        ((h2keep 12#5 (by decide) (by decide)).trans hr12)
    have h3keep : ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 4#5 → s3.regs.read j = s.regs.read j := fun j a1 a2 a3 a4 =>
      (hk3 j a1 a2 a3 a4).trans (h2keep j a2 a3)
    rcases hres3 with hfb | ⟨hpc3, hr1_3, hcolEq⟩
    · exact ⟨s3, hS02.trans hS23, hrun3, hmem3, hsp3, hv3, fun j _ a1 a2 a3 a4 => h3keep j a1 a2 a3 a4, .inl hfb⟩
    · let r4 := s3.regs.write 0#5 (BitVec.ofNat 64 (col + 1))
      let s4 : State := { s3 with pc := 0x1f01090#64, regs := r4 }
      have t3 : HwS s3 s4 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i08c
        have h0 : s3.regs.read 0#5 = BitVec.ofNat 64 col := (h3keep 0#5 (by decide) (by decide) (by decide) (by decide)).trans hr0
        have := hwStep_of_fetch (s := s3) hrun3 (fetchMem_of_loaded (hmem3 ▸ hmem ▸ hload) (hpc3 ▸ hf) hd) (by intro h; cases h)
        rw [exec_add_imm64 s3 (by decide) (by decide) 1#12, h0] at this
        have hadd : BitVec.ofNat 64 col + (1#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 (col + 1) := by
          rw [show (1#12 : BitVec 12).zeroExtend 64 = 1#64 by decide, ← BitVec.ofNat_add]
        rw [hadd] at this
        simpa only [s4, r4, hpc3, State.advancePC, setR, show (0x1f0108c#64 : Word) + 4#64 = 0x1f01090#64 by decide] using this
      let ps5 := (AddWithCarry64 (BitVec.ofNat 64 (col + 1)) (~~~(BitVec.ofNat 64 lines)) true).2
      let s5 : State := { s4 with pc := 0x1f01094#64, pstate := ps5 }
      have t4 : HwS s4 s5 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i090
        have h12 : s4.regs.read 12#5 = BitVec.ofNat 64 lines := by
          simp [s4, r4, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 0#5), h3keep 12#5 (by decide) (by decide) (by decide) (by decide), hr12]
        have := hwStep_of_fetch (s := s4) hrun3 (fetchMem_of_loaded (hmem3 ▸ hmem ▸ hload) hf hd) (by intro h; cases h)
        rw [exec_cmp_reg s4 (by decide) (by decide), show s4.regs.read 0#5 = BitVec.ofNat 64 (col + 1) by simp [s4, r4], h12] at this
        simpa only [s5, s4, ps5, State.advancePC, State.setPState, show (0x1f01090#64 : Word) + 4#64 = 0x1f01094#64 by decide] using this
      have hS05 : Core.Steps HwS (InD DR) s s5 :=
        (hS02.trans hS23).trans (.step ⟨memDR_of 0x1f0108c#64 hpc3 (by decide), hrun3⟩ t3
        (.step ⟨memDR_of 0x1f01090#64 rfl (by decide), hrun3⟩ t4 (.refl _)))
      have h5keep : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 4#5 → s5.regs.read j = s.regs.read j := fun j a0 a1 a2 a3 a4 => by
        simp [s5, s4, r4, read_write_ne _ a0, h3keep j a1 a2 a3 a4]
      cases k with
      | zero =>
        have hccF : ConditionHolds .CC ps5 = false := by
          dsimp only [ps5]; rw [condCC_sub_eq]; simp only [BitVec.lt_def, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : col + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : lines < 2 ^ 64)]
          exact decide_eq_false (by omega)
        let s6 : State := { s5 with pc := 0x1f01098#64 }
        have t5 : HwS s5 s6 := by
          obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i094
          exact hwStep_bCond_fall (s := s5) (next := 0x1f01098#64) hrun3 (fetchMem_of_loaded (hmem3 ▸ hmem ▸ hload) hf hd) hccF (by simp only [s5]; decide)
        refine ⟨s6, hS05.trans (.step ⟨memDR_of 0x1f01094#64 rfl (by decide), hrun3⟩ t5 (.refl _)),
          hrun3, hmem3, hsp3, hv3, h5keep, .inr ⟨rfl, fun c r hc1 hc2 hr2 => ?_⟩⟩
        have : c = col := by omega
        subst this; exact hcolEq r (by omega) hr2
      | succ k' =>
        have hccT : ConditionHolds .CC ps5 = true := by
          dsimp only [ps5]; rw [condCC_sub_eq]; simp only [BitVec.lt_def, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : col + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : lines < 2 ^ 64)]
          exact decide_eq_true (by omega)
        let s6 : State := { s5 with pc := 0x1f0106c#64 }
        have t5 : HwS s5 s6 := by
          obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i094
          exact hwStep_bCond_to (s := s5) hrun3 (fetchMem_of_loaded (hmem3 ▸ hmem ▸ hload) hf hd) hccT (by simp only [s5]; exact add_sub_cancel_bv _ _)
        obtain ⟨s', hSr, hrun', hmem', hsp', hv', hk', hres'⟩ := ih (col + 1) s6 (by omega) (by omega) rfl hrun3 hmem3 (hmem3 ▸ hmem ▸ hload)
          (by simp [s6, s5, s4, r4])
          (by simp [s6, s5, s4, r4, read_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 0#5), hr1_3])
          ((h5keep 12#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr12)
          ((h5keep 13#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr13)
        refine ⟨s', hS05.trans (.step ⟨memDR_of 0x1f01094#64 rfl (by decide), hrun3⟩ t5 hSr),
          hrun', hmem', hsp'.trans hsp3, hv'.trans hv3, fun j a0 a1 a2 a3 a4 => (hk' j a0 a1 a2 a3 a4).trans (h5keep j a0 a1 a2 a3 a4), ?_⟩
        rcases hres' with hfb | ⟨hpc', hall⟩
        · exact .inl hfb
        · refine .inr ⟨hpc', fun c r hc1 hc2 hr2 => ?_⟩
          by_cases hcc : c = col
          · subst hcc; exact hcolEq r (by omega) hr2
          · exact hall c r (by omega) hc2 hr2

/-- Full `rev` 2D transpose verification (`0x1f01030..0x1f01098`). -/
private theorem nc_ind_check_rev {Z : Word → Prop} {x22 x23 : Word} {p : IndirectPtrs} {n : Nat}
    {s : State} (hn8 : 8 ≤ n) (hn32 : n < 2 ^ 32)
    (hpc : s.pc = 0x1f01030#64) (hrun : s.status = .Running)
    (hload : solveIndirectOptCode.LoadedA s.mem)
    (hfm : IndirectFastMemOk Z x22 x23 p n s.mem)
    (h9 : s.regs.read 9#5 = p.rev) (h24 : s.regs.read 24#5 = BitVec.ofNat 64 n) :
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.vregs = s.vregs ∧
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 12#5 → j ≠ 13#5 → s'.regs.read j = s.regs.read j) ∧
      (s'.pc = 0x1f01448#64 ∨
       ∃ lines L : Nat, 4 ≤ lines ∧ lines % 4 = 0 ∧ 2 ≤ L ∧ lines * L = n ∧
         s'.pc = 0x1f01098#64 ∧ s'.regs.read 12#5 = BitVec.ofNat 64 lines ∧ s'.regs.read 13#5 = BitVec.ofNat 64 L ∧
         ∀ t < n, s.mem.read64 (p.rev + off8 t) = BitVec.ofNat 64 (transposePerm lines L t)) := by
  have i030 : (solveIndirectOptCode.fetch 0x1f01030#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 9#5) 0#64)) := rfl
  have i034 : (solveIndirectOptCode.fetch 0x1f01034#64).bind Arm64.decode = some (.cbz .W64 true (.gpr 0#5) (0x1f01448#64 - 0x1f01034#64)) := rfl
  have i038 : (solveIndirectOptCode.fetch 0x1f01038#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 9#5) 8#64)) := rfl
  have i03c : (solveIndirectOptCode.fetch 0x1f0103c#64).bind Arm64.decode = some (.addSubImm .W64 .SUBS .xzr (.gpr 12#5) 4#12 false) := rfl
  have i040 : (solveIndirectOptCode.fetch 0x1f01040#64).bind Arm64.decode = some (.bCond .CC (0x1f01448#64 - 0x1f01040#64)) := rfl
  have i044 : (solveIndirectOptCode.fetch 0x1f01044#64).bind Arm64.decode = some (.dataProc2 .W64 .UDIV (.gpr 13#5) (.gpr 24#5) (.gpr 12#5)) := rfl
  have i048 : (solveIndirectOptCode.fetch 0x1f01048#64).bind Arm64.decode = some (.addSubImm .W64 .SUBS .xzr (.gpr 13#5) 2#12 false) := rfl
  have i04c : (solveIndirectOptCode.fetch 0x1f0104c#64).bind Arm64.decode = some (.bCond .CC (0x1f01448#64 - 0x1f0104c#64)) := rfl
  have i050 : (solveIndirectOptCode.fetch 0x1f01050#64).bind Arm64.decode = some (.dataProc3 .W64 .MADD (.gpr 0#5) (.gpr 13#5) (.gpr 12#5) .xzr) := rfl
  have i054 : (solveIndirectOptCode.fetch 0x1f01054#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 24#5) .LSL 0) := rfl
  have i058 : (solveIndirectOptCode.fetch 0x1f01058#64).bind Arm64.decode = some (.bCond .NE (0x1f01448#64 - 0x1f01058#64)) := rfl
  have i05c : (solveIndirectOptCode.fetch 0x1f0105c#64).bind Arm64.decode = some (.logicalImm .W64 .ANDS .xzr (.gpr 12#5) 3#64) := rfl
  have i060 : (solveIndirectOptCode.fetch 0x1f01060#64).bind Arm64.decode = some (.bCond .NE (0x1f01448#64 - 0x1f01060#64)) := rfl
  have i064 : (solveIndirectOptCode.fetch 0x1f01064#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr .xzr .LSL 0) := rfl
  have i068 : (solveIndirectOptCode.fetch 0x1f01068#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 9#5) .LSL 0) := rfl
  -- 1030: ldr x0, [x9]
  let rev0 := s.mem.read64 p.rev
  let r1 := s.regs.write 0#5 rev0
  let s1 : State := { s with pc := 0x1f01034#64, regs := r1 }
  have t0 : HwS s s1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i030
    have hcr : s.mem.canRead (s.regs.read 9#5 + 0#64) 8 = true := by rw [h9, BitVec.add_zero]; simpa [off8] using hfm.rdRev 0 (by omega)
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
    rw [exec_ldr64_off s (by decide) (by decide) 0#64 hcr, h9, BitVec.add_zero] at this
    simpa only [s1, r1, rev0, hpc, State.advancePC, setR, show (0x1f01030#64 : Word) + 4#64 = 0x1f01034#64 by decide] using this
  by_cases hrev0 : rev0 = 0#64
  · let s2 : State := { s1 with pc := 0x1f01038#64 }
    have t1 : HwS s1 s2 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i034
      have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_cbz64 s1 true (by decide) (0x1f01448#64 - 0x1f01034#64)] at this
      have hcond : (s1.regs.read 0#5 != 0#64) = false := by simp [s1, r1, hrev0]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at this
      simpa only [s2, s1, State.advancePC, show (0x1f01034#64 : Word) + 4#64 = 0x1f01038#64 by decide] using this
    -- 1038: ldr x12, [x9, #8]
    let linesW := s.mem.read64 (p.rev + 8#64)
    let lines := linesW.toNat
    let r3 := r1.write 12#5 linesW
    let s3 : State := { s2 with pc := 0x1f0103c#64, regs := r3 }
    have t2 : HwS s2 s3 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i038
      have h9s2 : s2.regs.read 9#5 = p.rev := by simp [s2, s1, r1, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5), h9]
      have hcr : s2.mem.canRead (s2.regs.read 9#5 + 8#64) 8 = true := by rw [h9s2]; simpa [off8] using hfm.rdRev 1 (by omega)
      have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_ldr64_off s2 (by decide) (by decide) 8#64 hcr, h9s2] at this
      simpa only [s3, s2, s1, r3, linesW, State.advancePC, setR, show (0x1f01038#64 : Word) + 4#64 = 0x1f0103c#64 by decide] using this
    -- 103c: cmp x12, #4
    let ps4 := (AddWithCarry64 linesW (~~~4#64) true).2
    let s4 : State := { s3 with pc := 0x1f01040#64, pstate := ps4 }
    have t3 : HwS s3 s4 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i03c
      have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_cmp_imm64 s3 (by decide) 4#12, show s3.regs.read 12#5 = linesW by simp [s3, r3]] at this
      simpa only [s4, s3, ps4, show (4#12 : BitVec 12).zeroExtend 64 = 4#64 by decide, State.advancePC, State.setPState, show (0x1f0103c#64 : Word) + 4#64 = 0x1f01040#64 by decide] using this
    have hS04 : Core.Steps HwS (InD DR) s s4 :=
      .step ⟨memDR_of 0x1f01030#64 hpc (by decide), hrun⟩ t0
      (.step ⟨memDR_of 0x1f01034#64 rfl (by decide), hrun⟩ t1
      (.step ⟨memDR_of 0x1f01038#64 rfl (by decide), hrun⟩ t2
      (.step ⟨memDR_of 0x1f0103c#64 rfl (by decide), hrun⟩ t3 (.refl _))))
    by_cases hlines4 : 4 ≤ lines
    · have hcc4 : ConditionHolds .CC ps4 = false := by
        dsimp only [ps4]; rw [condCC_sub_eq]; simp only [BitVec.lt_def, BitVec.toNat_ofNat]; exact decide_eq_false (by omega)
      let s5 : State := { s4 with pc := 0x1f01044#64 }
      have t4 : HwS s4 s5 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i040
        exact hwStep_bCond_fall (s := s4) (next := 0x1f01044#64) hrun (fetchMem_of_loaded hload hf hd) hcc4 (by simp only [s4]; decide)
      -- 1044: udiv x13, x24, x12
      let L := n / lines
      let LW : Word := BitVec.ofNat 64 L
      let r6 := r3.write 13#5 LW
      let s6 : State := { s5 with pc := 0x1f01048#64, regs := r6 }
      have t5 : HwS s5 s6 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i044
        have h24s5 : s5.regs.read 24#5 = BitVec.ofNat 64 n := by
          simp [s5, s4, s3, r3, r1, read_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 12#5), read_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 0#5), h24]
        have h12s5 : s5.regs.read 12#5 = linesW := by simp [s5, s4, s3, r3]
        have := hwStep_of_fetch (s := s5) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
        rw [exec_udiv64 s5 (by decide) (by decide) (by decide), h24s5, h12s5] at this
        have hdiv : (if linesW == 0#64 then 0#64 else BitVec.ofNat 64 n / linesW) = LW := by
          have hnz : (linesW == 0#64) = false := by
            cases h : (linesW == 0#64)
            · rfl
            · have : linesW = 0#64 := by simpa using h
              have : lines = 0 := by simp [lines, this]
              omega
          simp only [hnz, Bool.false_eq_true, ↓reduceIte]
          apply BitVec.eq_of_toNat_eq; simp only [LW, L, lines, BitVec.toNat_udiv, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by have := Nat.div_le_self n linesW.toNat; omega)]
        rw [hdiv] at this
        simpa only [s6, s5, s4, s3, r6, State.advancePC, setR, show (0x1f01044#64 : Word) + 4#64 = 0x1f01048#64 by decide] using this
      -- 1048: cmp x13, #2
      let ps7 := (AddWithCarry64 LW (~~~2#64) true).2
      let s7 : State := { s6 with pc := 0x1f0104c#64, pstate := ps7 }
      have t6 : HwS s6 s7 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i048
        have := hwStep_of_fetch (s := s6) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
        rw [exec_cmp_imm64 s6 (by decide) 2#12, show s6.regs.read 13#5 = LW by simp [s6, r6]] at this
        simpa only [s7, s6, ps7, show (2#12 : BitVec 12).zeroExtend 64 = 2#64 by decide, State.advancePC, State.setPState, show (0x1f01048#64 : Word) + 4#64 = 0x1f0104c#64 by decide] using this
      have hS07 : Core.Steps HwS (InD DR) s s7 :=
        hS04.trans (.step ⟨memDR_of 0x1f01040#64 rfl (by decide), hrun⟩ t4
        (.step ⟨memDR_of 0x1f01044#64 rfl (by decide), hrun⟩ t5
        (.step ⟨memDR_of 0x1f01048#64 rfl (by decide), hrun⟩ t6 (.refl _))))
      by_cases hL2 : 2 ≤ L
      · have hlinesBound : lines ≤ n := by
          have h1 : 2 * lines ≤ L * lines := Nat.mul_le_mul_right lines hL2
          have h2 : L * lines ≤ n := Nat.div_mul_le_self n lines
          omega
        have hLBound : L ≤ n := Nat.div_le_self n lines
        have hcc2 : ConditionHolds .CC ps7 = false := by
          dsimp only [ps7]; rw [condCC_sub_eq]; simp only [LW, BitVec.lt_def, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : L < 2 ^ 64)]; exact decide_eq_false (by omega)
        let s8 : State := { s7 with pc := 0x1f01050#64 }
        have t7 : HwS s7 s8 := by
          obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i04c
          exact hwStep_bCond_fall (s := s7) (next := 0x1f01050#64) hrun (fetchMem_of_loaded hload hf hd) hcc2 (by simp only [s7]; decide)
        -- 1050: mul x0, x13, x12
        let prodW : Word := BitVec.ofNat 64 (L * lines)
        let r9 := r6.write 0#5 prodW
        let s9 : State := { s8 with pc := 0x1f01054#64, regs := r9 }
        have t8 : HwS s8 s9 := by
          obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i050
          have h13 : s8.regs.read 13#5 = LW := by simp [s8, s7, s6, r6]
          have h12 : s8.regs.read 12#5 = linesW := by simp [s8, s7, s6, r6, r3, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 13#5)]
          have := hwStep_of_fetch (s := s8) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
          rw [exec_mul64 s8 (by decide) (by decide) (by decide), h13, h12] at this
          have hmul : LW * linesW = prodW := by
            apply BitVec.eq_of_toNat_eq; simp only [LW, prodW, lines, BitVec.toNat_mul, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : L < 2 ^ 64)]
          rw [hmul] at this
          simpa only [s9, s8, s7, s6, r9, State.advancePC, setR, show (0x1f01050#64 : Word) + 4#64 = 0x1f01054#64 by decide] using this
        -- 1054: cmp x0, x24
        let ps10 := (AddWithCarry64 prodW (~~~(BitVec.ofNat 64 n)) true).2
        let s10 : State := { s9 with pc := 0x1f01058#64, pstate := ps10 }
        have t9 : HwS s9 s10 := by
          obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i054
          have h24s9 : s9.regs.read 24#5 = BitVec.ofNat 64 n := by
            simp [s9, r9, r6, r3, r1, read_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 13#5), read_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 12#5), h24]
          have := hwStep_of_fetch (s := s9) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
          rw [exec_cmp_reg s9 (by decide) (by decide), show s9.regs.read 0#5 = prodW by simp [s9, r9], h24s9] at this
          simpa only [s10, s9, ps10, State.advancePC, State.setPState, show (0x1f01054#64 : Word) + 4#64 = 0x1f01058#64 by decide] using this
        have hS010 : Core.Steps HwS (InD DR) s s10 :=
          hS07.trans (.step ⟨memDR_of 0x1f0104c#64 rfl (by decide), hrun⟩ t7
          (.step ⟨memDR_of 0x1f01050#64 rfl (by decide), hrun⟩ t8
          (.step ⟨memDR_of 0x1f01054#64 rfl (by decide), hrun⟩ t9 (.refl _))))
        by_cases hprod : L * lines = n
        · have hmulEq : lines * L = n := by rw [Nat.mul_comm]; exact hprod
          have hneP : ConditionHolds .NE ps10 = false := by dsimp only [ps10, prodW]; rw [condNE_sub_eq, hprod]; simp
          let s11 : State := { s10 with pc := 0x1f0105c#64 }
          have t10 : HwS s10 s11 := by
            obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i058
            exact hwStep_bCond_fall (s := s10) (next := 0x1f0105c#64) hrun (fetchMem_of_loaded hload hf hd) hneP (by simp only [s10]; decide)
          -- 105c: tst x12, #3
          let ps12 : PState := { n := (linesW &&& 3#64).msb, z := (linesW &&& 3#64) == 0#64, c := false, v := false }
          let s12 : State := { s11 with pc := 0x1f01060#64, pstate := ps12 }
          have t11 : HwS s11 s12 := by
            obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i05c
            have h12 : s11.regs.read 12#5 = linesW := by
              simp [s11, s10, s9, r9, r6, r3, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 13#5)]
            have := hwStep_of_fetch (s := s11) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
            rw [exec_tst_imm64 s11 (by decide) 3#64, h12] at this
            simpa only [s12, s11, ps12, State.advancePC, State.setPState, show (0x1f0105c#64 : Word) + 4#64 = 0x1f01060#64 by decide] using this
          have hS012 : Core.Steps HwS (InD DR) s s12 :=
            hS010.trans (.step ⟨memDR_of 0x1f01058#64 rfl (by decide), hrun⟩ t10
            (.step ⟨memDR_of 0x1f0105c#64 rfl (by decide), hrun⟩ t11 (.refl _)))
          by_cases hmod4 : lines % 4 = 0
          · have hneT : ConditionHolds .NE ps12 = false := by
              dsimp only [ps12]; rw [tst_3_z_iff]; exact decide_eq_false (by simp [lines, hmod4])
            let s13 : State := { s12 with pc := 0x1f01064#64 }
            have t12 : HwS s12 s13 := by
              obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i060
              exact hwStep_bCond_fall (s := s12) (next := 0x1f01064#64) hrun (fetchMem_of_loaded hload hf hd) hneT (by simp only [s12]; decide)
            let r14 := r9.write 0#5 0#64
            let r15 := r14.write 1#5 p.rev
            let s14 : State := { s13 with pc := 0x1f01068#64, regs := r14 }
            let s15 : State := { s14 with pc := 0x1f0106c#64, regs := r15 }
            have t13 : HwS s13 s14 := by
              obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i064
              have := hwStep_of_fetch (s := s13) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
              rw [exec_movz64_reg s13 (by decide)] at this
              simpa only [s14, s13, s12, s11, s10, s9, r14, State.advancePC, setR, show (0x1f01064#64 : Word) + 4#64 = 0x1f01068#64 by decide] using this
            have t14 : HwS s14 s15 := by
              obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i068
              have h9s14 : s14.regs.read 9#5 = p.rev := by
                simp [s14, r14, r9, r6, r3, r1, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 13#5), read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 12#5), h9]
              have := hwStep_of_fetch (s := s14) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
              rw [exec_mov64 s14 (by decide) (by decide), h9s14] at this
              simpa only [s15, s14, r15, State.advancePC, setR, show (0x1f01068#64 : Word) + 4#64 = 0x1f0106c#64 by decide] using this
            have hS015 : Core.Steps HwS (InD DR) s s15 :=
              hS012.trans (.step ⟨memDR_of 0x1f01060#64 rfl (by decide), hrun⟩ t12
              (.step ⟨memDR_of 0x1f01064#64 rfl (by decide), hrun⟩ t13
              (.step ⟨memDR_of 0x1f01068#64 rfl (by decide), hrun⟩ t14 (.refl _))))
            have h15keep : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 12#5 → j ≠ 13#5 → s15.regs.read j = s.regs.read j := fun j a0 a1 a12 a13 => by
              simp [s15, r15, r14, r9, r6, r3, r1, read_write_ne _ a1, read_write_ne _ a0, read_write_ne _ a13, read_write_ne _ a12]
            have hlinesW_eq : linesW = BitVec.ofNat 64 lines := BitVec.eq_of_toNat_eq (by simp [lines])
            have h15_12 : s15.regs.read 12#5 = BitVec.ofNat 64 lines := by
              rw [← hlinesW_eq]
              simp [s15, r15, r14, r9, r6, r3, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 1#5), read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 13#5)]
            have h15_13 : s15.regs.read 13#5 = BitVec.ofNat 64 L := by
              simp [s15, r15, r14, r9, r6, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 1#5), read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 0#5), LW]
            obtain ⟨s', hSr, hrun', hmem', hsp', hv', hk', hres'⟩ :=
              nc_ind_rev_outer hL2 hlines4 (by omega) (hmulEq.symm ▸ hfm) lines 0 s15 (by omega) (by omega) rfl hrun rfl hload
                (by simp [s15, r15, r14, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5)])
                (by simp [s15, r15, off8]) h15_12 h15_13
            refine ⟨s', hS015.trans hSr, hrun', hmem', hsp', hv',
              fun j a0 a1 a2 a3 a4 a12 a13 => (hk' j a0 a1 a2 a3 a4).trans (h15keep j a0 a1 a12 a13), ?_⟩
            rcases hres' with hfb | ⟨hpc', hall⟩
            · exact .inl hfb
            · refine .inr ⟨lines, L, hlines4, hmod4, hL2, hmulEq, hpc',
                (hk' 12#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h15_12,
                (hk' 13#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h15_13,
                fun t ht => ?_⟩
              have hc : t / L < lines := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hmulEq]; exact ht)
              have hr : t % L < L := Nat.mod_lt t (by omega)
              have hteq : (t / L) * L + t % L = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t L
              have hpeq : (t % L) * lines + t / L = transposePerm lines L t := rfl
              have hhall := hall (t / L) (t % L) (Nat.zero_le _) hc hr
              rw [hteq, hpeq] at hhall; exact hhall
          · have hneT : ConditionHolds .NE ps12 = true := by
              dsimp only [ps12]; rw [tst_3_z_iff]; exact decide_eq_true (by simp [lines, hmod4])
            let sFb : State := { s12 with pc := 0x1f01448#64 }
            have t12 : HwS s12 sFb := by
              obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i060
              exact hwStep_bCond_to (s := s12) hrun (fetchMem_of_loaded hload hf hd) hneT (by simp only [s12]; exact add_sub_cancel_bv _ _)
            exact ⟨sFb, hS012.trans (.step ⟨memDR_of 0x1f01060#64 rfl (by decide), hrun⟩ t12 (.refl _)),
              hrun, rfl, rfl, rfl, fun j a0 _ _ _ _ a12 a13 => by simp [sFb, s12, s11, s10, s9, r9, r6, r3, r1, read_write_ne _ a0, read_write_ne _ a13, read_write_ne _ a12], .inl rfl⟩
        · have hneP : ConditionHolds .NE ps10 = true := by
            dsimp only [ps10, prodW]; rw [condNE_sub_eq]; simp only [bne_iff_ne]
            intro heq
            have hle : L * lines ≤ n := Nat.div_mul_le_self n lines
            have : (BitVec.ofNat 64 (L * lines)).toNat = (BitVec.ofNat 64 n).toNat := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat] at this
            rw [Nat.mod_eq_of_lt (by omega : L * lines < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at this
            exact hprod this
          let sFb : State := { s10 with pc := 0x1f01448#64 }
          have t10 : HwS s10 sFb := by
            obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i058
            exact hwStep_bCond_to (s := s10) hrun (fetchMem_of_loaded hload hf hd) hneP (by simp only [s10]; exact add_sub_cancel_bv _ _)
          exact ⟨sFb, hS010.trans (.step ⟨memDR_of 0x1f01058#64 rfl (by decide), hrun⟩ t10 (.refl _)),
            hrun, rfl, rfl, rfl, fun j a0 _ _ _ _ a12 a13 => by simp [sFb, s10, s9, r9, r6, r3, r1, read_write_ne _ a0, read_write_ne _ a13, read_write_ne _ a12], .inl rfl⟩
      · have hcc2 : ConditionHolds .CC ps7 = true := by
          dsimp only [ps7]; rw [condCC_sub_eq]; simp only [LW, BitVec.lt_def, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by have := Nat.div_le_self n lines; omega)]; exact decide_eq_true (by omega)
        let sFb : State := { s7 with pc := 0x1f01448#64 }
        have t7 : HwS s7 sFb := by
          obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i04c
          exact hwStep_bCond_to (s := s7) hrun (fetchMem_of_loaded hload hf hd) hcc2 (by simp only [s7]; exact add_sub_cancel_bv _ _)
        exact ⟨sFb, hS07.trans (.step ⟨memDR_of 0x1f0104c#64 rfl (by decide), hrun⟩ t7 (.refl _)),
          hrun, rfl, rfl, rfl, fun j a0 _ _ _ _ a12 a13 => by simp [sFb, s7, s6, r6, r3, r1, read_write_ne _ a13, read_write_ne _ a12, read_write_ne _ a0], .inl rfl⟩
    · have hcc4 : ConditionHolds .CC ps4 = true := by
        dsimp only [ps4]; rw [condCC_sub_eq]; simp only [BitVec.lt_def, BitVec.toNat_ofNat]; exact decide_eq_true (by omega)
      let sFb : State := { s4 with pc := 0x1f01448#64 }
      have t4 : HwS s4 sFb := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i040
        exact hwStep_bCond_to (s := s4) hrun (fetchMem_of_loaded hload hf hd) hcc4 (by simp only [s4]; exact add_sub_cancel_bv _ _)
      exact ⟨sFb, hS04.trans (.step ⟨memDR_of 0x1f01040#64 rfl (by decide), hrun⟩ t4 (.refl _)),
        hrun, rfl, rfl, rfl, fun j a0 _ _ _ _ a12 _ => by simp [sFb, s4, s3, r3, r1, read_write_ne _ a12, read_write_ne _ a0], .inl rfl⟩
  · have hnz : (rev0 != 0#64) = true := by simp [hrev0]
    let sFb : State := { s1 with pc := 0x1f01448#64 }
    have t1 : HwS s1 sFb := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i034
      have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_cbz64 s1 true (by decide) (0x1f01448#64 - 0x1f01034#64)] at this
      simp only [s1, r1, read_write_eq, hnz, ↓reduceIte] at this
      simpa only [sFb, s1, State.setPC, add_sub_cancel_bv] using this
    exact ⟨sFb, .step ⟨memDR_of 0x1f01030#64 hpc (by decide), hrun⟩ t0
      (.step ⟨memDR_of 0x1f01034#64 rfl (by decide), hrun⟩ t1 (.refl _)),
      hrun, rfl, rfl, rfl, fun j a0 _ _ _ _ _ _ => by simp [sFb, s1, r1, read_write_ne _ a0], .inl rfl⟩

/-- Single iteration of column-boundary decoupling check (`0x1f010a4..0x1f01110`) for column `k` (`1 ≤ k < lines`). -/
private theorem nc_ind_dec_step {Z : Word → Prop} {x22 x23 : Word} {p : IndirectPtrs} {lines L k : Nat}
    {s : State} (hL : 2 ≤ L) (hlines : 4 ≤ lines) (hn32 : lines * L < 2 ^ 32) (hk1 : 1 ≤ k) (hk2 : k < lines)
    (hpc : s.pc = 0x1f010a4#64) (hrun : s.status = .Running)
    (hload : solveIndirectOptCode.LoadedA s.mem)
    (hfm : IndirectFastMemOk Z x22 x23 p (lines * L) s.mem)
    (h0 : s.regs.read 0#5 = BitVec.ofNat 64 k)
    (h11 : s.regs.read 11#5 = p.r) (h12 : s.regs.read 12#5 = BitVec.ofNat 64 lines)
    (h14 : s.regs.read 14#5 = BitVec.ofNat 64 ((L - 1) * lines))
    (h25 : s.regs.read 25#5 = p.l) (h26 : s.regs.read 26#5 = p.d) (h27 : s.regs.read 27#5 = p.u) :
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → s'.regs.read j = s.regs.read j) ∧
      (∀ v : BitVec 5, v ≠ 0#5 → s'.readVReg64 v = s.readVReg64 v) ∧
      (s'.pc = 0x1f01448#64 ∨
       (s'.pc = (if k + 1 < lines then 0x1f010a4#64 else 0x1f01110#64) ∧
        s'.regs.read 0#5 = BitVec.ofNat 64 (k + 1) ∧
        IndirectBoundaryOk (arrOfMem (s.readVReg64 9#5) (s.readVReg64 8#5) p s.mem) lines L k)) := by
  have i0a4 : (solveIndirectOptCode.fetch 0x1f010a4#64).bind Arm64.decode = some (.addSubImm .W64 .SUB (.gpr 1#5) (.gpr 0#5) 1#12 false) := rfl
  have i0a8 : (solveIndirectOptCode.fetch 0x1f010a8#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 1#5) (.gpr 14#5) .LSL 0) := rfl
  have i0ac : (solveIndirectOptCode.fetch 0x1f010ac#64).bind Arm64.decode = some (.ldrSimd .D64 0#5 (.RegOffset (.gpr 27#5) (.gpr 1#5) .UXTX 3)) := rfl
  have i0b0 : (solveIndirectOptCode.fetch 0x1f010b0#64).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 0#5 8#5) := rfl
  have i0b4 : (solveIndirectOptCode.fetch 0x1f010b4#64).bind Arm64.decode = some (.bCond .NE (0x1f01448#64 - 0x1f010b4#64)) := rfl
  have i0b8 : (solveIndirectOptCode.fetch 0x1f010b8#64).bind Arm64.decode = some (.ldrSimd .D64 0#5 (.RegOffset (.gpr 25#5) (.gpr 0#5) .UXTX 3)) := rfl
  have i0bc : (solveIndirectOptCode.fetch 0x1f010bc#64).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 0#5 8#5) := rfl
  have i0c0 : (solveIndirectOptCode.fetch 0x1f010c0#64).bind Arm64.decode = some (.bCond .NE (0x1f01448#64 - 0x1f010c0#64)) := rfl
  have i0c4 : (solveIndirectOptCode.fetch 0x1f010c4#64).bind Arm64.decode = some (.ldrSimd .D64 0#5 (.RegOffset (.gpr 26#5) (.gpr 0#5) .UXTX 3)) := rfl
  have i0c8 : (solveIndirectOptCode.fetch 0x1f010c8#64).bind Arm64.decode = some (.fmovGprVec true 1#2 0#2 6#3 0#5 2#5) := rfl
  have i0cc : (solveIndirectOptCode.fetch 0x1f010cc#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 2#5) (.gpr 2#5) 52 62) := rfl
  have i0d0 : (solveIndirectOptCode.fetch 0x1f010d0#64).bind Arm64.decode = some (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x7ff#12 false) := rfl
  have i0d4 : (solveIndirectOptCode.fetch 0x1f010d4#64).bind Arm64.decode = some (.bCond .EQ (0x1f01448#64 - 0x1f010d4#64)) := rfl
  have i0d8 : (solveIndirectOptCode.fetch 0x1f010d8#64).bind Arm64.decode = some (.fmovGprVec true 1#2 0#2 6#3 0#5 2#5) := rfl
  have i0dc : (solveIndirectOptCode.fetch 0x1f010dc#64).bind Arm64.decode = some (.logicalImm .W64 .EOR (.gpr 2#5) (.gpr 2#5) 0x8000000000000000#64) := rfl
  have i0e0 : (solveIndirectOptCode.fetch 0x1f010e0#64).bind Arm64.decode = some (.cbz .W64 false (.gpr 2#5) (0x1f01448#64 - 0x1f010e0#64)) := rfl
  have i0e4 : (solveIndirectOptCode.fetch 0x1f010e4#64).bind Arm64.decode = some (.ldrSimd .D64 0#5 (.RegOffset (.gpr 11#5) (.gpr 0#5) .UXTX 3)) := rfl
  have i0e8 : (solveIndirectOptCode.fetch 0x1f010e8#64).bind Arm64.decode = some (.fmovGprVec true 1#2 0#2 6#3 0#5 2#5) := rfl
  have i0ec : (solveIndirectOptCode.fetch 0x1f010ec#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 2#5) (.gpr 2#5) 52 62) := rfl
  have i0f0 : (solveIndirectOptCode.fetch 0x1f010f0#64).bind Arm64.decode = some (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x7ff#12 false) := rfl
  have i0f4 : (solveIndirectOptCode.fetch 0x1f010f4#64).bind Arm64.decode = some (.bCond .EQ (0x1f01448#64 - 0x1f010f4#64)) := rfl
  have i0f8 : (solveIndirectOptCode.fetch 0x1f010f8#64).bind Arm64.decode = some (.fmovGprVec true 1#2 0#2 6#3 0#5 2#5) := rfl
  have i0fc : (solveIndirectOptCode.fetch 0x1f010fc#64).bind Arm64.decode = some (.logicalImm .W64 .EOR (.gpr 2#5) (.gpr 2#5) 0x8000000000000000#64) := rfl
  have i100 : (solveIndirectOptCode.fetch 0x1f01100#64).bind Arm64.decode = some (.cbz .W64 false (.gpr 2#5) (0x1f01448#64 - 0x1f01100#64)) := rfl
  have i104 : (solveIndirectOptCode.fetch 0x1f01104#64).bind Arm64.decode = some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false) := rfl
  have i108 : (solveIndirectOptCode.fetch 0x1f01108#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 12#5) .LSL 0) := rfl
  have i10c : (solveIndirectOptCode.fetch 0x1f0110c#64).bind Arm64.decode = some (.bCond .CC (0x1f010a4#64 - 0x1f0110c#64)) := rfl
  have hkN : k < lines * L := by
    have : lines * 1 ≤ lines * L := Nat.mul_le_mul_left lines (by omega); omega
  have hlinesLt : lines < 2 ^ 32 := by have : lines * 2 ≤ lines * L := Nat.mul_le_mul_left lines hL; omega
  let uIdx := (L - 1) * lines + (k - 1)
  have huIdxLt : uIdx < lines * L := by
    have h1 : (L - 1) * lines + lines = L * lines := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    rw [Nat.mul_comm lines L]; omega
  -- Sub-block A: u[uIdx] == 0
  let r1 := s.regs.write 1#5 (BitVec.ofNat 64 (k - 1))
  let r2 := r1.write 1#5 (BitVec.ofNat 64 uIdx)
  let uV := s.mem.read64 (p.u + off8 uIdx)
  let v3 := s.vregs.write 0#5 (uV.zeroExtend 128)
  let psU := evalFpCmp64 false uV 0#64
  let f4 := s.fpsr ||| evalFpCmpFlags64 false uV 0#64
  let a1 : State := { s with pc := 0x1f010a8#64, regs := r1 }
  let a2 : State := { a1 with pc := 0x1f010ac#64, regs := r2 }
  let a3 : State := { a2 with pc := 0x1f010b0#64, vregs := v3 }
  let a4 : State := { a3 with pc := 0x1f010b4#64, pstate := psU, fpsr := f4 }
  have ta0 : HwS s a1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i0a4
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
    rw [exec_sub_imm64 s (by decide) (by decide) 1#12, h0] at this
    have hsub : BitVec.ofNat 64 k - (1#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 (k - 1) := by
      rw [show (1#12 : BitVec 12).zeroExtend 64 = 1#64 by decide]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k - 1 < 2 ^ 64)]; omega
    rw [hsub] at this
    simpa only [a1, r1, hpc, State.advancePC, setR, show (0x1f010a4#64 : Word) + 4#64 = 0x1f010a8#64 by decide] using this
  have ta1 : HwS a1 a2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i0a8
    have h14' : a1.regs.read 14#5 = BitVec.ofNat 64 ((L - 1) * lines) := by simp [a1, r1, read_write_ne _ (by decide : (14#5 : BitVec 5) ≠ 1#5), h14]
    have := hwStep_of_fetch (s := a1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_add_shift a1 (by decide) (by decide) (by decide) 0, show a1.regs.read 1#5 = BitVec.ofNat 64 (k - 1) by simp [a1, r1], h14'] at this
    have hadd : BitVec.ofNat 64 (k - 1) + (BitVec.ofNat 64 ((L - 1) * lines) <<< (0 % 64)) = BitVec.ofNat 64 uIdx := by
      simp only [uIdx, Nat.zero_mod, BitVec.shiftLeft_zero, ← BitVec.ofNat_add]; congr 1; omega
    rw [hadd] at this
    simpa only [a2, a1, r2, State.advancePC, setR, show (0x1f010a8#64 : Word) + 4#64 = 0x1f010ac#64 by decide] using this
  have ta2 : HwS a2 a3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i0ac
    have h27' : a2.regs.read 27#5 = p.u := by simp [a2, r2, r1, read_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 1#5), h27]
    have h1' : a2.regs.read 1#5 = BitVec.ofNat 64 uIdx := by simp [a2, r2]
    have hcr : a2.mem.canRead (a2.regs.read 27#5 + (a2.regs.read 1#5 <<< 3)) 8 = true := by
      rw [h27', h1', ofNat_shl3 uIdx (by omega)]; exact hfm.rdU uIdx huIdxLt
    have := hwStep_of_fetch (s := a2) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_ldr_d_reg_lsl3 a2 0#5 (by decide) (by decide) hcr, h27', h1', ofNat_shl3 uIdx (by omega)] at this
    simpa only [a3, a2, a1, v3, uV, State.advancePC, setD, show (0x1f010ac#64 : Word) + 4#64 = 0x1f010b0#64 by decide] using this
  have ta3 : HwS a3 a4 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i0b0
    have := hwStep_of_fetch (s := a3) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fcmp_zero64 a3 0#5, show a3.readVReg64 0#5 = uV by simp only [State.readVReg64, State.readVReg128, a3, v3, vread64_write_eq]] at this
    simpa only [a4, a3, psU, f4, State.advancePC, State.setPState, State.orFpsr, show (0x1f010b0#64 : Word) + 4#64 = 0x1f010b4#64 by decide] using this
  have hSa4 : Core.Steps HwS (InD DR) s a4 :=
    .step ⟨memDR_of 0x1f010a4#64 hpc (by decide), hrun⟩ ta0
    (.step ⟨memDR_of 0x1f010a8#64 rfl (by decide), hrun⟩ ta1
    (.step ⟨memDR_of 0x1f010ac#64 rfl (by decide), hrun⟩ ta2
    (.step ⟨memDR_of 0x1f010b0#64 rfl (by decide), hrun⟩ ta3 (.refl _))))
  cases huZ : psU.z
  · have hne : ConditionHolds .NE psU = true := by simp [ConditionHolds, huZ]
    let aFb : State := { a4 with pc := 0x1f01448#64 }
    have ta4 : HwS a4 aFb := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i0b4
      exact hwStep_bCond_to (s := a4) hrun (fetchMem_of_loaded hload hf hd) hne (by simp only [a4]; exact add_sub_cancel_bv _ _)
    exact ⟨aFb, hSa4.trans (.step ⟨memDR_of 0x1f010b4#64 rfl (by decide), hrun⟩ ta4 (.refl _)),
      hrun, rfl, rfl, fun j _ a1 _ => by simp [aFb, a4, a3, a2, r2, r1, read_write_ne _ a1],
      fun v hv => by simp [State.readVReg64, State.readVReg128, aFb, a4, a3, v3, vread64_write_ne _ hv], .inl rfl⟩
  · have hneU : ConditionHolds .NE psU = false := by simp [ConditionHolds, huZ]
    let a5 : State := { a4 with pc := 0x1f010b8#64 }
    have ta4 : HwS a4 a5 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i0b4
      exact hwStep_bCond_fall (s := a4) (next := 0x1f010b8#64) hrun (fetchMem_of_loaded hload hf hd) hneU (by simp only [a4]; decide)
    -- Sub-block B: l[k] == 0
    let lV := s.mem.read64 (p.l + off8 k)
    let v6 := v3.write 0#5 (lV.zeroExtend 128)
    let psL := evalFpCmp64 false lV 0#64
    let f7 := f4 ||| evalFpCmpFlags64 false lV 0#64
    let b1 : State := { a5 with pc := 0x1f010bc#64, vregs := v6 }
    let b2 : State := { b1 with pc := 0x1f010c0#64, pstate := psL, fpsr := f7 }
    have tb0 : HwS a5 b1 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i0b8
      have h25' : a5.regs.read 25#5 = p.l := by simp [a5, a4, a3, a2, r2, r1, read_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 1#5), h25]
      have h0' : a5.regs.read 0#5 = BitVec.ofNat 64 k := by simp [a5, a4, a3, a2, r2, r1, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), h0]
      have hcr : a5.mem.canRead (a5.regs.read 25#5 + (a5.regs.read 0#5 <<< 3)) 8 = true := by
        rw [h25', h0', ofNat_shl3 k (by omega)]; exact hfm.rdL k hkN
      have := hwStep_of_fetch (s := a5) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_ldr_d_reg_lsl3 a5 0#5 (by decide) (by decide) hcr, h25', h0', ofNat_shl3 k (by omega)] at this
      simpa only [b1, a5, a4, a3, v6, lV, State.advancePC, setD, show (0x1f010b8#64 : Word) + 4#64 = 0x1f010bc#64 by decide] using this
    have tb1 : HwS b1 b2 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i0bc
      have := hwStep_of_fetch (s := b1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_fcmp_zero64 b1 0#5, show b1.readVReg64 0#5 = lV by simp only [State.readVReg64, State.readVReg128, b1, v6, vread64_write_eq]] at this
      simpa only [b2, b1, psL, f7, State.advancePC, State.setPState, State.orFpsr, show (0x1f010bc#64 : Word) + 4#64 = 0x1f010c0#64 by decide] using this
    have hSb2 : Core.Steps HwS (InD DR) s b2 :=
      hSa4.trans (.step ⟨memDR_of 0x1f010b4#64 rfl (by decide), hrun⟩ ta4
      (.step ⟨memDR_of 0x1f010b8#64 rfl (by decide), hrun⟩ tb0
      (.step ⟨memDR_of 0x1f010bc#64 rfl (by decide), hrun⟩ tb1 (.refl _))))
    cases hlZ : psL.z
    · have hne : ConditionHolds .NE psL = true := by simp [ConditionHolds, hlZ]
      let bFb : State := { b2 with pc := 0x1f01448#64 }
      have tb2 : HwS b2 bFb := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i0c0
        exact hwStep_bCond_to (s := b2) hrun (fetchMem_of_loaded hload hf hd) hne (by simp only [b2]; exact add_sub_cancel_bv _ _)
      exact ⟨bFb, hSb2.trans (.step ⟨memDR_of 0x1f010c0#64 rfl (by decide), hrun⟩ tb2 (.refl _)),
        hrun, rfl, rfl, fun j _ a1 _ => by simp [bFb, b2, b1, a5, a4, a3, a2, r2, r1, read_write_ne _ a1],
        fun v hv => by simp [State.readVReg64, State.readVReg128, bFb, b2, b1, v6, v3, vread64_write_ne _ hv], .inl rfl⟩
    · have hneL : ConditionHolds .NE psL = false := by simp [ConditionHolds, hlZ]
      let b3 : State := { b2 with pc := 0x1f010c4#64 }
      have tb2 : HwS b2 b3 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i0c0
        exact hwStep_bCond_fall (s := b2) (next := 0x1f010c4#64) hrun (fetchMem_of_loaded hload hf hd) hneL (by simp only [b2]; decide)
      -- Sub-block C: d[k] finite & notNegZero
      let dV := s.mem.read64 (p.d + off8 k)
      let vC := v6.write 0#5 (dV.zeroExtend 128)
      let c1 : State := { b3 with pc := 0x1f010c8#64, vregs := vC }
      have tc0 : HwS b3 c1 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i0c4
        have h26' : b3.regs.read 26#5 = p.d := by simp [b3, b2, b1, a5, a4, a3, a2, r2, r1, read_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 1#5), h26]
        have h0' : b3.regs.read 0#5 = BitVec.ofNat 64 k := by simp [b3, b2, b1, a5, a4, a3, a2, r2, r1, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), h0]
        have hcr : b3.mem.canRead (b3.regs.read 26#5 + (b3.regs.read 0#5 <<< 3)) 8 = true := by
          rw [h26', h0', ofNat_shl3 k (by omega)]; exact hfm.rdD k hkN
        have := hwStep_of_fetch (s := b3) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
        rw [exec_ldr_d_reg_lsl3 b3 0#5 (by decide) (by decide) hcr, h26', h0', ofNat_shl3 k (by omega)] at this
        simpa only [c1, b3, b2, b1, vC, dV, State.advancePC, setD, show (0x1f010c4#64 : Word) + 4#64 = 0x1f010c8#64 by decide] using this
      have hSc1 : Core.Steps HwS (InD DR) s c1 :=
        hSb2.trans (.step ⟨memDR_of 0x1f010c0#64 rfl (by decide), hrun⟩ tb2
        (.step ⟨memDR_of 0x1f010c4#64 rfl (by decide), hrun⟩ tc0 (.refl _)))
      have hFinD := steps_check_finite (D := DR) (c := solveIndirectOptCode) (s := c1) (pc := 0x1f010c8#64) (failPc := 0x1f01448#64)
        (dreg := 0#5) (tmp := 2#5) (by decide) rfl hrun hload
        (fun j hj => memDR_opt (by rw [BitVec.toNat_add]; simp [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_add]; simp [BitVec.toNat_ofNat]; omega))
        i0c8 i0cc i0d0 i0d4
      obtain ⟨vtD, psD, hresD⟩ := hFinD
      have hc1v0 : c1.readVReg64 0#5 = dV := by simp only [State.readVReg64, State.readVReg128, c1, vC, vread64_write_eq]
      rw [hc1v0] at hresD
      cases hfd : isFinite64 dV
      · simp only [hfd, Bool.false_eq_true, ↓reduceIte] at hresD
        exact ⟨_, hSc1.trans hresD, hrun, rfl, rfl, fun j _ h1ne h2ne => by simp [c1, b3, b2, b1, a5, a4, a3, a2, r2, r1, read_write_ne _ h2ne, read_write_ne _ h1ne],
          fun v hv => by simp [State.readVReg64, State.readVReg128, c1, vC, v6, v3, vread64_write_ne _ hv], .inl rfl⟩
      · simp only [hfd, ↓reduceIte] at hresD
        let c2 : State := { c1 with pc := 0x1f010c8#64 + 16#64, pstate := psD, regs := c1.regs.write 2#5 vtD }
        have hSc2 : Core.Steps HwS (InD DR) s c2 := hSc1.trans hresD
        have hNzD := steps_check_not_negzero (D := DR) (c := solveIndirectOptCode) (s := c2) (pc := 0x1f010d8#64) (failPc := 0x1f01448#64)
          (dreg := 0#5) (tmp := 2#5) (by decide) (by show (0x1f010c8#64 : Word) + 16#64 = 0x1f010d8#64; decide) hrun hload
          (fun j hj => memDR_opt (by rw [BitVec.toNat_add]; simp [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_add]; simp [BitVec.toNat_ofNat]; omega))
          i0d8 i0dc i0e0
        obtain ⟨vtDn, hresDn⟩ := hNzD
        have hc2v0 : c2.readVReg64 0#5 = dV := hc1v0
        rw [hc2v0] at hresDn
        cases hnd : notNegZero64 dV
        · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hresDn
          exact ⟨_, hSc2.trans hresDn, hrun, rfl, rfl, fun j _ h1ne h2ne => by simp [c2, c1, b3, b2, b1, a5, a4, a3, a2, r2, r1, read_write_ne _ h2ne, read_write_ne _ h1ne],
            fun v hv => by simp [State.readVReg64, State.readVReg128, c2, c1, vC, v6, v3, vread64_write_ne _ hv], .inl rfl⟩
        · simp only [hnd, ↓reduceIte] at hresDn
          let c3 : State := { c2 with pc := 0x1f010d8#64 + 12#64, regs := c2.regs.write 2#5 vtDn }
          have hSc3 : Core.Steps HwS (InD DR) s c3 := hSc2.trans hresDn
          -- Sub-block D: r[k] finite & notNegZero
          let rV := s.mem.read64 (p.r + off8 k)
          let vD := vC.write 0#5 (rV.zeroExtend 128)
          let d1 : State := { c3 with pc := 0x1f010e8#64, vregs := vD }
          have td0 : HwS c3 d1 := by
            obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i0e4
            have h11' : c3.regs.read 11#5 = p.r := by
              simp [c3, c2, c1, b3, b2, b1, a5, a4, a3, a2, r2, r1, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 2#5), read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 1#5), h11]
            have h0' : c3.regs.read 0#5 = BitVec.ofNat 64 k := by
              simp [c3, c2, c1, b3, b2, b1, a5, a4, a3, a2, r2, r1, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5), read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), h0]
            have hcr : c3.mem.canRead (c3.regs.read 11#5 + (c3.regs.read 0#5 <<< 3)) 8 = true := by
              rw [h11', h0', ofNat_shl3 k (by omega)]; exact hfm.rdR k hkN
            have hpc3 : c3.pc = 0x1f010e4#64 := by show (0x1f010d8#64 : Word) + 12#64 = 0x1f010e4#64; decide
            have := hwStep_of_fetch (s := c3) hrun (fetchMem_of_loaded hload (hpc3 ▸ hf) hd) (by intro h; cases h)
            rw [exec_ldr_d_reg_lsl3 c3 0#5 (by decide) (by decide) hcr, h11', h0', ofNat_shl3 k (by omega)] at this
            simpa only [d1, c3, c2, c1, vD, rV, State.advancePC, setD, show (0x1f010d8#64 : Word) + 12#64 + 4#64 = 0x1f010e8#64 by decide] using this
          have hSd1 : Core.Steps HwS (InD DR) s d1 := hSc3.trans (.step ⟨memDR_of 0x1f010e4#64 (by show (0x1f010d8#64 : Word) + 12#64 = 0x1f010e4#64; decide) (by decide), hrun⟩ td0 (.refl _))
          have hFinR := steps_check_finite (D := DR) (c := solveIndirectOptCode) (s := d1) (pc := 0x1f010e8#64) (failPc := 0x1f01448#64)
            (dreg := 0#5) (tmp := 2#5) (by decide) rfl hrun hload
            (fun j hj => memDR_opt (by rw [BitVec.toNat_add]; simp [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_add]; simp [BitVec.toNat_ofNat]; omega))
            i0e8 i0ec i0f0 i0f4
          obtain ⟨vtR, psR, hresR⟩ := hFinR
          have hd1v0 : d1.readVReg64 0#5 = rV := by simp only [State.readVReg64, State.readVReg128, d1, vD, vread64_write_eq]
          rw [hd1v0] at hresR
          cases hfr : isFinite64 rV
          · simp only [hfr, Bool.false_eq_true, ↓reduceIte] at hresR
            exact ⟨_, hSd1.trans hresR, hrun, rfl, rfl, fun j _ h1ne h2ne => by simp [d1, c3, c2, c1, b3, b2, b1, a5, a4, a3, a2, r2, r1, read_write_ne _ h2ne, read_write_ne _ h1ne],
              fun v hv => by simp [State.readVReg64, State.readVReg128, d1, vD, vC, v6, v3, vread64_write_ne _ hv], .inl rfl⟩
          · simp only [hfr, ↓reduceIte] at hresR
            let d2 : State := { d1 with pc := 0x1f010e8#64 + 16#64, pstate := psR, regs := d1.regs.write 2#5 vtR }
            have hSd2 : Core.Steps HwS (InD DR) s d2 := hSd1.trans hresR
            have hNzR := steps_check_not_negzero (D := DR) (c := solveIndirectOptCode) (s := d2) (pc := 0x1f010f8#64) (failPc := 0x1f01448#64)
              (dreg := 0#5) (tmp := 2#5) (by decide) (by show (0x1f010e8#64 : Word) + 16#64 = 0x1f010f8#64; decide) hrun hload
              (fun j hj => memDR_opt (by rw [BitVec.toNat_add]; simp [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_add]; simp [BitVec.toNat_ofNat]; omega))
              i0f8 i0fc i100
            obtain ⟨vtRn, hresRn⟩ := hNzR
            have hd2v0 : d2.readVReg64 0#5 = rV := hd1v0
            rw [hd2v0] at hresRn
            cases hnr : notNegZero64 rV
            · simp only [hnr, Bool.false_eq_true, ↓reduceIte] at hresRn
              exact ⟨_, hSd2.trans hresRn, hrun, rfl, rfl, fun j _ h1ne h2ne => by simp [d2, d1, c3, c2, c1, b3, b2, b1, a5, a4, a3, a2, r2, r1, read_write_ne _ h2ne, read_write_ne _ h1ne],
                fun v hv => by simp [State.readVReg64, State.readVReg128, d2, d1, vD, vC, v6, v3, vread64_write_ne _ hv], .inl rfl⟩
            · simp only [hnr, ↓reduceIte] at hresRn
              let d3 : State := { d2 with pc := 0x1f010f8#64 + 12#64, regs := d2.regs.write 2#5 vtRn }
              let rE := d3.regs.write 0#5 (BitVec.ofNat 64 (k + 1))
              let e1 : State := { d3 with pc := 0x1f01108#64, regs := rE }
              let psE := (AddWithCarry64 (BitVec.ofNat 64 (k + 1)) (~~~(BitVec.ofNat 64 lines)) true).2
              let e2 : State := { e1 with pc := 0x1f0110c#64, pstate := psE }
              have te0 : HwS d3 e1 := by
                obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i104
                have h0' : d3.regs.read 0#5 = BitVec.ofNat 64 k := by
                  simp [d3, d2, d1, c3, c2, c1, b3, b2, b1, a5, a4, a3, a2, r2, r1, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5), read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), h0]
                have hpcD3 : d3.pc = 0x1f01104#64 := by show (0x1f010f8#64 : Word) + 12#64 = 0x1f01104#64; decide
                have := hwStep_of_fetch (s := d3) hrun (fetchMem_of_loaded hload (hpcD3 ▸ hf) hd) (by intro h; cases h)
                rw [exec_add_imm64 d3 (by decide) (by decide) 1#12, h0'] at this
                have hadd : BitVec.ofNat 64 k + (1#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 (k + 1) := by
                  rw [show (1#12 : BitVec 12).zeroExtend 64 = 1#64 by decide, ← BitVec.ofNat_add]
                rw [hadd] at this
                simpa only [e1, rE, State.advancePC, setR, show d3.pc + 4#64 = 0x1f01108#64 by rw [hpcD3]; decide] using this
              have te1 : HwS e1 e2 := by
                obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i108
                have h12' : e1.regs.read 12#5 = BitVec.ofNat 64 lines := by
                  simp [e1, rE, d3, d2, d1, c3, c2, c1, b3, b2, b1, a5, a4, a3, a2, r2, r1,
                    read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 2#5),
                    read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 1#5), h12]
                have := hwStep_of_fetch (s := e1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
                rw [exec_cmp_reg e1 (by decide) (by decide), show e1.regs.read 0#5 = BitVec.ofNat 64 (k + 1) by simp [e1, rE], h12'] at this
                simpa only [e2, e1, psE, State.advancePC, State.setPState, show (0x1f01108#64 : Word) + 4#64 = 0x1f0110c#64 by decide] using this
              have hSe2 : Core.Steps HwS (InD DR) s e2 :=
                (hSd2.trans hresRn).trans (.step ⟨memDR_of 0x1f01104#64 (by show (0x1f010f8#64 : Word) + 12#64 = 0x1f01104#64; decide) (by decide), hrun⟩ te0
                (.step ⟨memDR_of 0x1f01108#64 rfl (by decide), hrun⟩ te1 (.refl _)))
              have hBnd : IndirectBoundaryOk (arrOfMem (s.readVReg64 9#5) (s.readVReg64 8#5) p s.mem) lines L k :=
                ⟨huZ, hlZ, hfd, hnd, hfr, hnr⟩
              have he2keep : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → e2.regs.read j = s.regs.read j := fun j h0ne h1ne h2ne => by
                simp [e2, e1, rE, d3, d2, d1, c3, c2, c1, b3, b2, b1, a5, a4, a3, a2, r2, r1, read_write_ne _ h0ne, read_write_ne _ h2ne, read_write_ne _ h1ne]
              have he2v : ∀ v : BitVec 5, v ≠ 0#5 → e2.readVReg64 v = s.readVReg64 v := fun v hv => by
                simp [State.readVReg64, State.readVReg128, e2, e1, d3, d2, d1, vD, vC, v6, v3, vread64_write_ne _ hv]
              by_cases hkl : k + 1 < lines
              · have hccT : ConditionHolds .CC psE = true := by
                  dsimp only [psE]; rw [condCC_sub_eq]; simp only [BitVec.lt_def, BitVec.toNat_ofNat]
                  rw [Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : lines < 2 ^ 64)]
                  exact decide_eq_true hkl
                let e3 : State := { e2 with pc := 0x1f010a4#64 }
                have te2 : HwS e2 e3 := by
                  obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i10c
                  exact hwStep_bCond_to (s := e2) hrun (fetchMem_of_loaded hload hf hd) hccT (by simp only [e2]; exact add_sub_cancel_bv _ _)
                exact ⟨e3, hSe2.trans (.step ⟨memDR_of 0x1f0110c#64 rfl (by decide), hrun⟩ te2 (.refl _)),
                  hrun, rfl, rfl, he2keep, he2v, .inr ⟨by simp [hkl, e3], by simp [e3, e2, e1, rE], hBnd⟩⟩
              · have hccF : ConditionHolds .CC psE = false := by
                  dsimp only [psE]; rw [condCC_sub_eq]; simp only [BitVec.lt_def, BitVec.toNat_ofNat]
                  rw [Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : lines < 2 ^ 64)]
                  exact decide_eq_false hkl
                let e3 : State := { e2 with pc := 0x1f01110#64 }
                have te2 : HwS e2 e3 := by
                  obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i10c
                  exact hwStep_bCond_fall (s := e2) (next := 0x1f01110#64) hrun (fetchMem_of_loaded hload hf hd) hccF (by simp only [e2]; decide)
                exact ⟨e3, hSe2.trans (.step ⟨memDR_of 0x1f0110c#64 rfl (by decide), hrun⟩ te2 (.refl _)),
                  hrun, rfl, rfl, he2keep, he2v, .inr ⟨by simp [hkl, e3], by simp [e3, e2, e1, rE], hBnd⟩⟩

/-- Full column-boundary decoupling verification (`0x1f01098..0x1f01110`). -/
private theorem nc_ind_check_dec {Z : Word → Prop} {x22 x23 : Word} {p : IndirectPtrs} {lines L : Nat}
    {s : State} (hL : 2 ≤ L) (hlines : 4 ≤ lines) (hn32 : lines * L < 2 ^ 32)
    (hpc : s.pc = 0x1f01098#64) (hrun : s.status = .Running)
    (hload : solveIndirectOptCode.LoadedA s.mem)
    (hfm : IndirectFastMemOk Z x22 x23 p (lines * L) s.mem)
    (h11 : s.regs.read 11#5 = p.r) (h12 : s.regs.read 12#5 = BitVec.ofNat 64 lines)
    (h13 : s.regs.read 13#5 = BitVec.ofNat 64 L)
    (h25 : s.regs.read 25#5 = p.l) (h26 : s.regs.read 26#5 = p.d) (h27 : s.regs.read 27#5 = p.u) :
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 14#5 → s'.regs.read j = s.regs.read j) ∧
      (∀ v : BitVec 5, v ≠ 0#5 → s'.readVReg64 v = s.readVReg64 v) ∧
      (s'.pc = 0x1f01448#64 ∨
       (s'.pc = 0x1f01110#64 ∧ s'.regs.read 14#5 = BitVec.ofNat 64 ((L - 1) * lines) ∧
        ∀ k, 1 ≤ k → k < lines → IndirectBoundaryOk (arrOfMem (s.readVReg64 9#5) (s.readVReg64 8#5) p s.mem) lines L k)) := by
  have i098 : (solveIndirectOptCode.fetch 0x1f01098#64).bind Arm64.decode = some (.addSubImm .W64 .SUB (.gpr 14#5) (.gpr 13#5) 1#12 false) := rfl
  have i09c : (solveIndirectOptCode.fetch 0x1f0109c#64).bind Arm64.decode = some (.dataProc3 .W64 .MADD (.gpr 14#5) (.gpr 14#5) (.gpr 12#5) .xzr) := rfl
  have i0a0 : (solveIndirectOptCode.fetch 0x1f010a0#64).bind Arm64.decode = some (.moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0) := rfl
  let r1 := s.regs.write 14#5 (BitVec.ofNat 64 (L - 1))
  let r2 := r1.write 14#5 (BitVec.ofNat 64 ((L - 1) * lines))
  let r3 := r2.write 0#5 1#64
  let s1 : State := { s with pc := 0x1f0109c#64, regs := r1 }
  let s2 : State := { s1 with pc := 0x1f010a0#64, regs := r2 }
  let s3 : State := { s2 with pc := 0x1f010a4#64, regs := r3 }
  have t0 : HwS s s1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i098
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
    rw [exec_sub_imm64 s (by decide) (by decide) 1#12, h13] at this
    have hsub : BitVec.ofNat 64 L - (1#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 (L - 1) := by
      rw [show (1#12 : BitVec 12).zeroExtend 64 = 1#64 by decide]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
      have : L < lines * L := by
        have : 1 * L < 4 * L := by omega
        have : 4 * L ≤ lines * L := Nat.mul_le_mul_right L hlines; omega
      rw [Nat.mod_eq_of_lt (by omega : L < 2 ^ 64), Nat.mod_eq_of_lt (by omega : L - 1 < 2 ^ 64)]; omega
    rw [hsub] at this
    simpa only [s1, r1, hpc, State.advancePC, setR, show (0x1f01098#64 : Word) + 4#64 = 0x1f0109c#64 by decide] using this
  have t1 : HwS s1 s2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i09c
    have h12' : s1.regs.read 12#5 = BitVec.ofNat 64 lines := by simp [s1, r1, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 14#5), h12]
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_mul64 s1 (by decide) (by decide) (by decide), show s1.regs.read 14#5 = BitVec.ofNat 64 (L - 1) by simp [s1, r1], h12'] at this
    have hmul : BitVec.ofNat 64 (L - 1) * BitVec.ofNat 64 lines = BitVec.ofNat 64 ((L - 1) * lines) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
      have hLlt : L < 2 ^ 64 := by
        have : 4 * L ≤ lines * L := Nat.mul_le_mul_right L hlines; omega
      have hlinelt : lines < 2 ^ 64 := by
        have : lines * 2 ≤ lines * L := Nat.mul_le_mul_left lines hL; omega
      rw [Nat.mod_eq_of_lt (by omega : L - 1 < 2 ^ 64), Nat.mod_eq_of_lt hlinelt]
    rw [hmul] at this
    simpa only [s2, s1, r2, State.advancePC, setR, show (0x1f0109c#64 : Word) + 4#64 = 0x1f010a0#64 by decide] using this
  have t2 : HwS s2 s3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i0a0
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_movz_imm64 s2 (by decide) 1#16] at this
    simpa only [s3, s2, r3, State.advancePC, setR, show (1#16 : BitVec 16).zeroExtend 64 = 1#64 by decide, show (0x1f010a0#64 : Word) + 4#64 = 0x1f010a4#64 by decide] using this
  have hS03 : Core.Steps HwS (InD DR) s s3 :=
    .step ⟨memDR_of 0x1f01098#64 hpc (by decide), hrun⟩ t0
    (.step ⟨memDR_of 0x1f0109c#64 rfl (by decide), hrun⟩ t1
    (.step ⟨memDR_of 0x1f010a0#64 rfl (by decide), hrun⟩ t2 (.refl _)))
  have h3keep : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 14#5 → s3.regs.read j = s.regs.read j := fun j a0 a14 => by
    simp [s3, r3, r2, r1, read_write_ne _ a0, read_write_ne _ a14]
  have hloop : ∀ (rem k : Nat) (st : State),
      1 ≤ k → k + rem = lines → rem ≥ 1 →
      st.pc = 0x1f010a4#64 → st.status = .Running → st.mem = s.mem →
      st.regs.read 0#5 = BitVec.ofNat 64 k →
      st.regs.read 11#5 = p.r → st.regs.read 12#5 = BitVec.ofNat 64 lines →
      st.regs.read 14#5 = BitVec.ofNat 64 ((L - 1) * lines) →
      st.regs.read 25#5 = p.l → st.regs.read 26#5 = p.d → st.regs.read 27#5 = p.u →
      st.readVReg64 8#5 = s.readVReg64 8#5 → st.readVReg64 9#5 = s.readVReg64 9#5 →
      ∃ s', Core.Steps HwS (InD DR) st s' ∧ s'.status = .Running ∧
        s'.mem = s.mem ∧ s'.sp = st.sp ∧
        (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → s'.regs.read j = st.regs.read j) ∧
        (∀ v : BitVec 5, v ≠ 0#5 → s'.readVReg64 v = st.readVReg64 v) ∧
        (s'.pc = 0x1f01448#64 ∨
         (s'.pc = 0x1f01110#64 ∧
          ∀ j, k ≤ j → j < lines → IndirectBoundaryOk (arrOfMem (s.readVReg64 9#5) (s.readVReg64 8#5) p s.mem) lines L j)) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ h1; omega
    | succ r ih =>
      intro k st hk1 hsum _ hpcSt hrunSt hmemSt h0St h11St h12St h14St h25St h26St h27St hd8St hd9St
      obtain ⟨st1, hS1, hrun1, hmem1, hsp1, hk1r, hv1, hres1⟩ :=
        nc_ind_dec_step hL hlines hn32 hk1 (by omega) hpcSt hrunSt (hmemSt ▸ hload) (hmemSt ▸ hfm) h0St h11St h12St h14St h25St h26St h27St
      rcases hres1 with hfb | ⟨hpc1, h0_1, hBndK⟩
      · exact ⟨st1, hS1, hrun1, hmem1.trans hmemSt, hsp1, hk1r, hv1, .inl hfb⟩
      · have hBndK' : IndirectBoundaryOk (arrOfMem (s.readVReg64 9#5) (s.readVReg64 8#5) p s.mem) lines L k := by
          simpa only [hd8St, hd9St, hmemSt] using hBndK
        cases r with
        | zero =>
          have hpc1' : st1.pc = 0x1f01110#64 := by simpa [show ¬ (k + 1 < lines) by omega] using hpc1
          refine ⟨st1, hS1, hrun1, hmem1.trans hmemSt, hsp1, hk1r, hv1, .inr ⟨hpc1', fun j hj1 hj2 => ?_⟩⟩
          have : j = k := by omega
          subst this; exact hBndK'
        | succ r' =>
          have hpc1' : st1.pc = 0x1f010a4#64 := by simpa [show k + 1 < lines by omega] using hpc1
          obtain ⟨s', hS2, hrun2, hmem2, hsp2, hk2r, hv2, hres2⟩ :=
            ih (k + 1) st1 (by omega) (by omega) (by omega) hpc1' hrun1 (hmem1.trans hmemSt) h0_1
              ((hk1r 11#5 (by decide) (by decide) (by decide)).trans h11St)
              ((hk1r 12#5 (by decide) (by decide) (by decide)).trans h12St)
              ((hk1r 14#5 (by decide) (by decide) (by decide)).trans h14St)
              ((hk1r 25#5 (by decide) (by decide) (by decide)).trans h25St)
              ((hk1r 26#5 (by decide) (by decide) (by decide)).trans h26St)
              ((hk1r 27#5 (by decide) (by decide) (by decide)).trans h27St)
              ((hv1 8#5 (by decide)).trans hd8St)
              ((hv1 9#5 (by decide)).trans hd9St)
          refine ⟨s', hS1.trans hS2, hrun2, hmem2, hsp2.trans hsp1,
            fun j a0 a1 a2 => (hk2r j a0 a1 a2).trans (hk1r j a0 a1 a2),
            fun v hv => (hv2 v hv).trans (hv1 v hv), ?_⟩
          rcases hres2 with hfb | ⟨hpc2, hall⟩
          · exact .inl hfb
          · refine .inr ⟨hpc2, fun j hj1 hj2 => ?_⟩
            by_cases hjk : j = k
            · subst hjk; exact hBndK'
            · exact hall j (by omega) hj2
  obtain ⟨s', hSr, hrun', hmem', hsp', hk', hv', hres'⟩ :=
    hloop (lines - 1) 1 s3 (by omega) (by omega) (by omega) rfl hrun rfl
      (by simp [s3, r3])
      ((h3keep 11#5 (by decide) (by decide)).trans h11)
      ((h3keep 12#5 (by decide) (by decide)).trans h12)
      (by simp [s3, r3, r2, read_write_ne _ (by decide : (14#5 : BitVec 5) ≠ 0#5)])
      ((h3keep 25#5 (by decide) (by decide)).trans h25)
      ((h3keep 26#5 (by decide) (by decide)).trans h26)
      ((h3keep 27#5 (by decide) (by decide)).trans h27) rfl rfl
  refine ⟨s', hS03.trans hSr, hrun', hmem', hsp',
    fun j a0 a1 a2 a14 => (hk' j a0 a1 a2).trans (h3keep j a0 a14), hv', ?_⟩
  rcases hres' with hfb | ⟨hpc', hall⟩
  · exact .inl hfb
  · exact .inr ⟨hpc', (hk' 14#5 (by decide) (by decide) (by decide)).trans (by simp [s3, r3, r2, read_write_ne _ (by decide : (14#5 : BitVec 5) ≠ 0#5)]), hall⟩

/-! ## 6. 4-Column Batched Indirect Thomas Solver (`0x1f01110..0x1f01448`) -/

/-- Agreement of optimized memory with `(resM, tmpM)` on `res[0..n-1]` and `tmp[1..n-1]`. -/
private structure OptIndMapsAgree (p : IndirectPtrs) (n : Nat) (m : Memory) (resM tmpM : Nat → Word) : Prop where
  resEq : ∀ i < n, m.read64 (p.res + off8 i) = resM i
  tmpEq : ∀ i, 1 ≤ i → i < n → m.read64 (p.tmp + off8 i) = tmpM i

private theorem optIndMapsAgree_writeRes {p : IndirectPtrs} {n : Nat} {m : Memory} {resM tmpM : Nat → Word}
    (hn64 : 8 * n < 2 ^ 64) (hg : indirectGuards p n = true)
    {i : Nat} (hi : i < n) (h : OptIndMapsAgree p n m resM tmpM) (v : Word) :
    OptIndMapsAgree p n (m.write64 (p.res + off8 i) v) (fun j => if j = i then v else resM j) tmpM := by
  have hg' := hg; unfold indirectGuards at hg'; simp only [Bool.and_eq_true] at hg'
  have hd := checkDisjoint_sound _ _ _ _ hg'.1.1.1.1.1.1.1.1.1.1
  refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
  · by_cases hji : j = i
    · subst hji; simp [read64_write64_eq]
    · simp only [hji, ↓reduceIte]; rw [read64_write64_disjoint m (elem8_same_disjoint hn64 hd.1 (Ne.symm hji) hi hj), h.resEq j hj]
  · rw [read64_write64_disjoint m (elem8_disjoint_of_ranges hn64 hd hi hj2), h.tmpEq j hj1 hj2]

private theorem optIndMapsAgree_writeTmp {p : IndirectPtrs} {n : Nat} {m : Memory} {resM tmpM : Nat → Word}
    (hn64 : 8 * n < 2 ^ 64) (hg : indirectGuards p n = true)
    {i : Nat} (hi1 : 1 ≤ i) (hi2 : i < n) (h : OptIndMapsAgree p n m resM tmpM) (v : Word) :
    OptIndMapsAgree p n (m.write64 (p.tmp + off8 i) v) resM (fun j => if j = i then v else tmpM j) := by
  have hg' := hg; unfold indirectGuards at hg'; simp only [Bool.and_eq_true] at hg'
  have hd := checkDisjoint_sound _ _ _ _ hg'.1.1.1.1.1.1.1.1.1.1
  refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
  · rw [read64_write64_disjoint m (disjoint8_symm (elem8_disjoint_of_ranges hn64 hd hj hi2)), h.resEq j hj]
  · by_cases hji : j = i
    · subst hji; simp [read64_write64_eq]
    · simp only [hji, ↓reduceIte]; rw [read64_write64_disjoint m (elem8_same_disjoint hn64 hd.2.1 (Ne.symm hji) hi2 hj2), h.tmpEq j hj1 hj2]

private theorem off8_add_off8 (a b : Nat) : off8 a + off8 b = off8 (a + b) := by
  simp only [off8, show 8 * (a + b) = 8 * a + 8 * b by omega, BitVec.ofNat_add]

private theorem off8_sub_off8 {a b : Nat} (h : b ≤ a) : off8 a - off8 b = off8 (a - b) := by
  have h1 : off8 (a - b) + off8 b = off8 a := by rw [off8_add_off8, Nat.sub_add_cancel h]
  rw [← h1]; bv_decide

private theorem off8_sub8 {a : Nat} (h : 1 ≤ a) : off8 a + 0xfffffffffffffff8#64 = off8 (a - 1) := by
  have h1 : off8 (a - 1) + 8#64 = off8 a := by rw [off8_add8, Nat.sub_add_cancel h]
  rw [← h1]; bv_decide

private theorem off8_add16 (a : Nat) : off8 a + 16#64 = off8 (a + 2) := by
  simp only [off8, show 8 * (a + 2) = 8 * a + 16 by omega, BitVec.ofNat_add]

private theorem off8_add24 (a : Nat) : off8 a + 24#64 = off8 (a + 3) := by
  simp only [off8, show 8 * (a + 3) = 8 * a + 24 by omega, BitVec.ofNat_add]

/-- Decoded 4-word `CHECK_FINITE_D` block in `solveIndirectOptCode` (scratch `x1`, fail `0x1f01448`). -/
private structure IndFinDec (pc : Word) (dreg : BitVec 5) : Prop where
  i0 : (solveIndirectOptCode.fetch pc).bind Arm64.decode = some (.fmovGprVec true 1#2 0#2 6#3 dreg 1#5)
  i1 : (solveIndirectOptCode.fetch (pc + 4#64)).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 1#5) (.gpr 1#5) 52 62)
  i2 : (solveIndirectOptCode.fetch (pc + 8#64)).bind Arm64.decode = some (.addSubImm .W64 .SUBS .xzr (.gpr 1#5) 0x7ff#12 false)
  i3 : (solveIndirectOptCode.fetch (pc + 12#64)).bind Arm64.decode = some (.bCond .EQ (0x1f01448#64 - (pc + 12#64)))

/-- Decoded 3-word `CHECK_NOT_NEGZERO_D` block in `solveIndirectOptCode` (scratch `x1`, fail `0x1f01448`). -/
private structure IndNzDec (pc : Word) (dreg : BitVec 5) : Prop where
  i0 : (solveIndirectOptCode.fetch pc).bind Arm64.decode = some (.fmovGprVec true 1#2 0#2 6#3 dreg 1#5)
  i1 : (solveIndirectOptCode.fetch (pc + 4#64)).bind Arm64.decode = some (.logicalImm .W64 .EOR (.gpr 1#5) (.gpr 1#5) 0x8000000000000000#64)
  i2 : (solveIndirectOptCode.fetch (pc + 8#64)).bind Arm64.decode = some (.cbz .W64 false (.gpr 1#5) (0x1f01448#64 - (pc + 8#64)))

private theorem run_1_ind_fin {s : State} {pc next : Word} {dreg : BitVec 5} {v : Word}
    (fd : IndFinDec pc dreg) (hnext : pc + 16#64 = next)
    (hD : ∀ k < 4, DR.mem (pc + BitVec.ofNat 64 (4 * k)))
    (hpc : s.pc = pc) (hrun : s.status = .Running) (hload : solveIndirectOptCode.LoadedA s.mem)
    (hd : s.readVReg64 dreg = v) :
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.vregs = s.vregs ∧
      (∀ j : BitVec 5, j ≠ 1#5 → s'.regs.read j = s.regs.read j) ∧
      (s'.pc = 0x1f01448#64 ∨ (s'.pc = next ∧ isFinite64 v = true)) := by
  have hf := steps_check_finite (D := DR) (c := solveIndirectOptCode) (s := s) (pc := pc) (failPc := 0x1f01448#64)
    (dreg := dreg) (tmp := 1#5) (by decide) hpc hrun hload hD fd.i0 fd.i1 fd.i2 fd.i3
  obtain ⟨vt, ps, hres⟩ := hf
  rw [hd] at hres
  cases h : isFinite64 v
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hres
    exact ⟨_, hres, hrun, rfl, rfl, rfl, fun j hj => by simp [read_write_ne _ hj], .inl rfl⟩
  · simp only [h, ↓reduceIte] at hres
    exact ⟨_, hres, hrun, rfl, rfl, rfl, fun j hj => by simp [read_write_ne _ hj], .inr ⟨hnext, rfl⟩⟩

private theorem run_1_ind_nz {s : State} {pc next : Word} {dreg : BitVec 5} {v : Word}
    (nd : IndNzDec pc dreg) (hnext : pc + 12#64 = next)
    (hD : ∀ k < 3, DR.mem (pc + BitVec.ofNat 64 (4 * k)))
    (hpc : s.pc = pc) (hrun : s.status = .Running) (hload : solveIndirectOptCode.LoadedA s.mem)
    (hd : s.readVReg64 dreg = v) :
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.vregs = s.vregs ∧
      (∀ j : BitVec 5, j ≠ 1#5 → s'.regs.read j = s.regs.read j) ∧
      (s'.pc = 0x1f01448#64 ∨ (s'.pc = next ∧ v ≠ 0x8000000000000000#64)) := by
  have hn := steps_check_not_negzero (D := DR) (c := solveIndirectOptCode) (s := s) (pc := pc) (failPc := 0x1f01448#64)
    (dreg := dreg) (tmp := 1#5) (by decide) hpc hrun hload hD nd.i0 nd.i1 nd.i2
  obtain ⟨vt, hres⟩ := hn
  rw [hd] at hres
  cases h : notNegZero64 v
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hres
    exact ⟨_, hres, hrun, rfl, rfl, rfl, fun j hj => by simp [read_write_ne _ hj], .inl rfl⟩
  · simp only [h, ↓reduceIte] at hres
    exact ⟨_, hres, hrun, rfl, rfl, rfl, fun j hj => by simp [read_write_ne _ hj], .inr ⟨hnext, notNegZero64_ne h⟩⟩

/-- Batch prologue (`0x1f01110..0x1f0112c`, 7 instructions). -/
private theorem opt_ind_prologue {s : State} {p : IndirectPtrs} {lines L : Nat} {a : Word}
    (hL : 2 ≤ L) (hlines : 4 ≤ lines) (hn32 : lines * L < 2 ^ 32)
    (hpc : s.pc = 0x1f01110#64) (hrun : s.status = .Running)
    (hload : solveIndirectOptCode.LoadedA s.mem)
    (h8 : s.regs.read 8#5 = p.tmp) (h12 : s.regs.read 12#5 = BitVec.ofNat 64 lines)
    (h13 : s.regs.read 13#5 = BitVec.ofNat 64 L) (hd9 : s.readVReg64 9#5 = a) :
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.pc = 0x1f0112c#64 ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧
      (∀ j : BitVec 5, j ≠ 10#5 → j ≠ 15#5 → j ≠ 16#5 → j ≠ 17#5 → s'.regs.read j = s.regs.read j) ∧
      s'.regs.read 10#5 = 0#64 ∧ s'.regs.read 15#5 = off8 lines ∧
      s'.regs.read 16#5 = off8 L ∧ s'.regs.read 17#5 = p.tmp ∧
      (∀ v : BitVec 5, v ≠ 0#5 → v ≠ 1#5 → v ≠ 2#5 → s'.readVReg64 v = s.readVReg64 v) ∧
      s'.readVReg64 0#5 = one64 ∧ s'.readVReg64 1#5 = 0#64 ∧ s'.readVReg64 2#5 = fpNeg fpFormat64 a := by
  have i110 : (solveIndirectOptCode.fetch 0x1f01110#64).bind Arm64.decode = some (.fpImm 1#2 0x70#8 0#5) := rfl
  have i114 : (solveIndirectOptCode.fetch 0x1f01114#64).bind Arm64.decode = some (.fpDataProc1 1#2 2#6 9#5 2#5) := rfl
  have i118 : (solveIndirectOptCode.fetch 0x1f01118#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 15#5) (.gpr 12#5) 61 60) := rfl
  have i11c : (solveIndirectOptCode.fetch 0x1f0111c#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 16#5) (.gpr 13#5) 61 60) := rfl
  have i120 : (solveIndirectOptCode.fetch 0x1f01120#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 10#5) .xzr .xzr .LSL 0) := rfl
  have i124 : (solveIndirectOptCode.fetch 0x1f01124#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 17#5) .xzr (.gpr 8#5) .LSL 0) := rfl
  have i128 : (solveIndirectOptCode.fetch 0x1f01128#64).bind Arm64.decode = some (.fmovGprVec true 1#2 0#2 7#3 31#5 1#5) := rfl
  have hlinesLt : 8 * lines < 2 ^ 64 := by have : lines * 2 ≤ lines * L := Nat.mul_le_mul_left lines hL; omega
  have hLLt : 8 * L < 2 ^ 64 := by have : 4 * L ≤ lines * L := Nat.mul_le_mul_right L hlines; omega
  let v1 := s.vregs.write 0#5 (one64.zeroExtend 128)
  let v2 := v1.write 2#5 ((fpNeg fpFormat64 a : Word).zeroExtend 128)
  let r3 := s.regs.write 15#5 (off8 lines)
  let r4 := r3.write 16#5 (off8 L)
  let r5 := r4.write 10#5 0#64
  let r6 := r5.write 17#5 p.tmp
  let v7 := v2.write 1#5 ((0#64 : Word).zeroExtend 128)
  let s1 : State := { s with pc := 0x1f01114#64, vregs := v1 }
  let s2 : State := { s1 with pc := 0x1f01118#64, vregs := v2 }
  let s3 : State := { s2 with pc := 0x1f0111c#64, regs := r3 }
  let s4 : State := { s3 with pc := 0x1f01120#64, regs := r4 }
  let s5 : State := { s4 with pc := 0x1f01124#64, regs := r5 }
  let s6 : State := { s5 with pc := 0x1f01128#64, regs := r6 }
  let s7 : State := { s6 with pc := 0x1f0112c#64, vregs := v7 }
  have t0 : HwS s s1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i110
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
    rw [exec_fmov_one64] at this; simpa only [s1, v1, hpc, State.advancePC, setD, show (0x1f01110#64 : Word) + 4#64 = 0x1f01114#64 by decide] using this
  have t1 : HwS s1 s2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i114
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fneg64, show s1.readVReg64 9#5 = a by simp [State.readVReg64, State.readVReg128, s1, v1, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5)]; exact hd9] at this
    exact this
  have t2 : HwS s2 s3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i118
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_lsl3_64 s2 (by decide) (by decide), show s2.regs.read 12#5 = BitVec.ofNat 64 lines from h12, ofNat_shl3 lines hlinesLt] at this
    simpa only [s3, s2, r3, State.advancePC, setR, show (0x1f01118#64 : Word) + 4#64 = 0x1f0111c#64 by decide] using this
  have t3 : HwS s3 s4 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i11c
    have h13' : s3.regs.read 13#5 = BitVec.ofNat 64 L := by simp [s3, r3, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 15#5), h13]
    have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_lsl3_64 s3 (by decide) (by decide), h13', ofNat_shl3 L hLLt] at this
    simpa only [s4, s3, r4, State.advancePC, setR, show (0x1f0111c#64 : Word) + 4#64 = 0x1f01120#64 by decide] using this
  have t4 : HwS s4 s5 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i120
    have := hwStep_of_fetch (s := s4) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_movz64_reg s4 (by decide)] at this
    simpa only [s5, s4, r5, State.advancePC, setR, show (0x1f01120#64 : Word) + 4#64 = 0x1f01124#64 by decide] using this
  have t5 : HwS s5 s6 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i124
    have h8' : s5.regs.read 8#5 = p.tmp := by
      simp [s5, r5, r4, r3, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5), read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5), read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 15#5), h8]
    have := hwStep_of_fetch (s := s5) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_mov64 s5 (by decide) (by decide), h8'] at this
    simpa only [s6, s5, r6, State.advancePC, setR, show (0x1f01124#64 : Word) + 4#64 = 0x1f01128#64 by decide] using this
  have t6 : HwS s6 s7 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i128
    have := hwStep_of_fetch (s := s6) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fmov_d_xzr] at this
    simpa only [s7, s6, v7, State.advancePC, setD, show (0x1f01128#64 : Word) + 4#64 = 0x1f0112c#64 by decide] using this
  refine ⟨s7,
    .step ⟨memDR_of 0x1f01110#64 hpc (by decide), hrun⟩ t0
    (.step ⟨memDR_of 0x1f01114#64 rfl (by decide), hrun⟩ t1
    (.step ⟨memDR_of 0x1f01118#64 rfl (by decide), hrun⟩ t2
    (.step ⟨memDR_of 0x1f0111c#64 rfl (by decide), hrun⟩ t3
    (.step ⟨memDR_of 0x1f01120#64 rfl (by decide), hrun⟩ t4
    (.step ⟨memDR_of 0x1f01124#64 rfl (by decide), hrun⟩ t5
    (.step ⟨memDR_of 0x1f01128#64 rfl (by decide), hrun⟩ t6 (.refl _))))))),
    rfl, hrun, rfl, rfl,
    fun j a10 a15 a16 a17 => by simp [s7, s6, r6, r5, r4, r3, read_write_ne _ a17, read_write_ne _ a10, read_write_ne _ a16, read_write_ne _ a15],
    by simp [s7, s6, r6, r5, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 17#5)],
    by simp [s7, s6, r6, r5, r4, r3, read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 17#5), read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 10#5), read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 16#5)],
    by simp [s7, s6, r6, r5, r4, read_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 17#5), read_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 10#5)],
    by simp [s7, s6, r6],
    fun v a0 a1 a2 => by simp [State.readVReg64, State.readVReg128, s7, v7, v2, v1, vread64_write_ne _ a1, vread64_write_ne _ a2, vread64_write_ne _ a0],
    by simp only [State.readVReg64, State.readVReg128, s7, v7, v2, v1, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5), vread64_write_eq],
    by simp only [State.readVReg64, State.readVReg128, s7, v7, vread64_write_eq],
    by change (((v2.write 1#5 ((0#64 : Word).zeroExtend 128)).read 2#5).truncate 64) = _; rw [vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5)]; exact vread64_write_eq v1 2#5 (fpNeg fpFormat64 a : Word)⟩

/-- Boundary `tmp[col * L]` write when `col > 0` (`0x1f0112c..0x1f01148`). -/
private theorem opt_ind_bnd_write {Z : Word → Prop} {x22 x23 : Word} {p : IndirectPtrs} {lines L col : Nat}
    {s : State} {a prevB uB : Word}
    (hL : 2 ≤ L) (hlines : 4 ≤ lines) (hn32 : lines * L < 2 ^ 32) (hcol : col < lines)
    (hpc : s.pc = 0x1f0112c#64) (hrun : s.status = .Running)
    (hload : solveIndirectOptCode.LoadedA s.mem)
    (hfm : IndirectFastMemOk Z x22 x23 p (lines * L) s.mem)
    (h10 : s.regs.read 10#5 = BitVec.ofNat 64 col)
    (h14 : s.regs.read 14#5 = BitVec.ofNat 64 ((L - 1) * lines))
    (h17 : s.regs.read 17#5 = p.tmp + off8 (col * L))
    (h27 : s.regs.read 27#5 = p.u)
    (hd1 : s.readVReg64 1#5 = prevB) (hd9 : s.readVReg64 9#5 = a)
    (huB : col > 0 → s.mem.read64 (p.u + off8 ((L - 1) * lines + (col - 1))) = uB) :
    let m' := if col = 0 then s.mem else s.mem.write64 (p.tmp + off8 (col * L)) (fpMul64 prevB (fpMul64 uB a))
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.pc = 0x1f01148#64 ∧ s'.status = .Running ∧
      s'.mem = m' ∧ s'.sp = s.sp ∧
      (∀ j : BitVec 5, j ≠ 1#5 → s'.regs.read j = s.regs.read j) ∧
      (∀ v : BitVec 5, v ≠ 4#5 → s'.readVReg64 v = s.readVReg64 v) := by
  have i12c : (solveIndirectOptCode.fetch 0x1f0112c#64).bind Arm64.decode = some (.cbz .W64 false (.gpr 10#5) (0x1f01148#64 - 0x1f0112c#64)) := rfl
  have i130 : (solveIndirectOptCode.fetch 0x1f01130#64).bind Arm64.decode = some (.addSubImm .W64 .SUB (.gpr 1#5) (.gpr 10#5) 1#12 false) := rfl
  have i134 : (solveIndirectOptCode.fetch 0x1f01134#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 1#5) (.gpr 14#5) .LSL 0) := rfl
  have i138 : (solveIndirectOptCode.fetch 0x1f01138#64).bind Arm64.decode = some (.ldrSimd .D64 4#5 (.RegOffset (.gpr 27#5) (.gpr 1#5) .UXTX 3)) := rfl
  have i13c : (solveIndirectOptCode.fetch 0x1f0113c#64).bind Arm64.decode = some (.fpDataProc2 1#2 9#5 0#4 4#5 4#5) := rfl
  have i140 : (solveIndirectOptCode.fetch 0x1f01140#64).bind Arm64.decode = some (.fpDataProc2 1#2 4#5 0#4 1#5 4#5) := rfl
  have i144 : (solveIndirectOptCode.fetch 0x1f01144#64).bind Arm64.decode = some (.strSimd .D64 4#5 (.Offset (.gpr 17#5) 0#64)) := rfl
  by_cases hcol0 : col = 0
  · subst hcol0
    let s1 : State := { s with pc := 0x1f01148#64 }
    have t0 : HwS s s1 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i12c
      have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
      rw [exec_cbz64 s false (by decide) (0x1f01148#64 - 0x1f0112c#64), h10] at this
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hpc, add_sub_cancel_bv] at this
      simpa only [s1, State.setPC] using this
    exact ⟨s1, .step ⟨memDR_of 0x1f0112c#64 hpc (by decide), hrun⟩ t0 (.refl _), rfl, hrun, by simp [s1], rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · have hcolPos : 0 < col := by omega
    have hlinesLt : lines < 2 ^ 32 := by have : lines * 2 ≤ lines * L := Nat.mul_le_mul_left lines hL; omega
    let uIdx := (L - 1) * lines + (col - 1)
    have huIdxLt : uIdx < lines * L := by
      have h1 : (L - 1) * lines + lines = L * lines := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      rw [Nat.mul_comm lines L]; omega
    have hcolLLt : col * L < lines * L := Nat.mul_lt_mul_of_pos_right hcol (by omega)
    have hcolLGe1 : 1 ≤ col * L := by
      have : 1 * 2 ≤ col * L := Nat.mul_le_mul (by omega) hL; omega
    let s1 : State := { s with pc := 0x1f01130#64 }
    have t0 : HwS s s1 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i12c
      have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
      rw [exec_cbz64 s false (by decide) (0x1f01148#64 - 0x1f0112c#64)] at this
      have hcond : (s.regs.read 10#5 == 0#64) = false := by
        rw [h10]; cases h : (BitVec.ofNat 64 col == 0#64)
        · rfl
        · have : BitVec.ofNat 64 col = 0#64 := by simpa using h
          have := congrArg BitVec.toNat this
          simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega : col < 2 ^ 64)] at this; omega
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at this
      simpa only [s1, hpc, State.advancePC, show (0x1f0112c#64 : Word) + 4#64 = 0x1f01130#64 by decide] using this
    let r2 := s.regs.write 1#5 (BitVec.ofNat 64 (col - 1))
    let r3 := r2.write 1#5 (BitVec.ofNat 64 uIdx)
    let v4 := s.vregs.write 4#5 (uB.zeroExtend 128)
    let ua := fpMul64 uB a
    let f5 := s.fpsr ||| evalFp2OpFlags64 0#4 uB a
    let v5 := v4.write 4#5 (ua.zeroExtend 128)
    let tv := fpMul64 prevB ua
    let f6 := f5 ||| evalFp2OpFlags64 0#4 prevB ua
    let v6 := v5.write 4#5 (tv.zeroExtend 128)
    let m7 := s.mem.write64 (p.tmp + off8 (col * L)) tv
    let s2 : State := { s1 with pc := 0x1f01134#64, regs := r2 }
    let s3 : State := { s2 with pc := 0x1f01138#64, regs := r3 }
    let s4 : State := { s3 with pc := 0x1f0113c#64, vregs := v4 }
    let s5 : State := { s4 with pc := 0x1f01140#64, vregs := v5, fpsr := f5 }
    let s6 : State := { s5 with pc := 0x1f01144#64, vregs := v6, fpsr := f6 }
    let s7 : State := { s6 with pc := 0x1f01148#64, mem := m7 }
    have t1 : HwS s1 s2 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i130
      have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_sub_imm64 s1 (by decide) (by decide) 1#12, show s1.regs.read 10#5 = BitVec.ofNat 64 col from h10] at this
      have hsub : BitVec.ofNat 64 col - (1#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 (col - 1) := by
        rw [show (1#12 : BitVec 12).zeroExtend 64 = 1#64 by decide]
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : col < 2 ^ 64), Nat.mod_eq_of_lt (by omega : col - 1 < 2 ^ 64)]; omega
      rw [hsub] at this; simpa only [s2, s1, r2, State.advancePC, setR, show (0x1f01130#64 : Word) + 4#64 = 0x1f01134#64 by decide] using this
    have t2 : HwS s2 s3 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i134
      have h14' : s2.regs.read 14#5 = BitVec.ofNat 64 ((L - 1) * lines) := by simp [s2, r2, read_write_ne _ (by decide : (14#5 : BitVec 5) ≠ 1#5), h14]
      have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_add_shift s2 (by decide) (by decide) (by decide) 0, show s2.regs.read 1#5 = BitVec.ofNat 64 (col - 1) by simp [s2, r2], h14'] at this
      have hadd : BitVec.ofNat 64 (col - 1) + (BitVec.ofNat 64 ((L - 1) * lines) <<< (0 % 64)) = BitVec.ofNat 64 uIdx := by
        simp only [uIdx, Nat.zero_mod, BitVec.shiftLeft_zero, ← BitVec.ofNat_add]; congr 1; omega
      rw [hadd] at this; simpa only [s3, s2, r3, State.advancePC, setR, show (0x1f01134#64 : Word) + 4#64 = 0x1f01138#64 by decide] using this
    have t3 : HwS s3 s4 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i138
      have h27' : s3.regs.read 27#5 = p.u := by simp [s3, r3, r2, read_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 1#5), h27]
      have h1' : s3.regs.read 1#5 = BitVec.ofNat 64 uIdx := by simp [s3, r3]
      have hcr : s3.mem.canRead (s3.regs.read 27#5 + (s3.regs.read 1#5 <<< 3)) 8 = true := by
        rw [h27', h1', ofNat_shl3 uIdx (by omega)]; exact hfm.rdU uIdx huIdxLt
      have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_ldr_d_reg_lsl3 s3 4#5 (by decide) (by decide) hcr, h27', h1', ofNat_shl3 uIdx (by omega), show s3.mem = s.mem from rfl, huB hcolPos] at this
      simpa only [s4, s3, v4, State.advancePC, setD, show (0x1f01138#64 : Word) + 4#64 = 0x1f0113c#64 by decide] using this
    have t4 : HwS s4 s5 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i13c
      have := hwStep_of_fetch (s := s4) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_fmul64, show s4.readVReg64 4#5 = uB by simp [State.readVReg64, State.readVReg128, s4, v4, vread64_write_eq],
          show s4.readVReg64 9#5 = a by simp [State.readVReg64, State.readVReg128, s4, v4, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 4#5)]; exact hd9] at this
      simpa only [s5, s4, v5, f5, ua, State.advancePC, State.orFpsr, setD, show (0x1f0113c#64 : Word) + 4#64 = 0x1f01140#64 by decide] using this
    have t5 : HwS s5 s6 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i140
      have := hwStep_of_fetch (s := s5) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_fmul64, show s5.readVReg64 1#5 = prevB by simp [State.readVReg64, State.readVReg128, s5, v5, v4, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 4#5)]; exact hd1,
          show s5.readVReg64 4#5 = ua by simp [State.readVReg64, State.readVReg128, s5, v5, vread64_write_eq]] at this
      simpa only [s6, s5, v6, f6, tv, State.advancePC, State.orFpsr, setD, show (0x1f01140#64 : Word) + 4#64 = 0x1f01144#64 by decide] using this
    have t6 : HwS s6 s7 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i144
      have h17' : s6.regs.read 17#5 = p.tmp + off8 (col * L) := by simp [s6, s5, s4, s3, r3, r2, read_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 1#5), h17]
      have hcw : s6.mem.canWrite (s6.regs.read 17#5 + 0#64) 8 = true := by rw [h17', BitVec.add_zero]; exact hfm.wrTmp (col * L) hcolLGe1 hcolLLt
      have := hwStep_of_fetch (s := s6) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_str_d_off s6 4#5 (by decide) 0#64 hcw, h17', BitVec.add_zero, show s6.readVReg64 4#5 = tv by simp [State.readVReg64, State.readVReg128, s6, v6, vread64_write_eq]] at this
      simpa only [s7, s6, m7, State.advancePC, State.setMem, show (0x1f01144#64 : Word) + 4#64 = 0x1f01148#64 by decide] using this
    refine ⟨s7,
      .step ⟨memDR_of 0x1f0112c#64 hpc (by decide), hrun⟩ t0
      (.step ⟨memDR_of 0x1f01130#64 rfl (by decide), hrun⟩ t1
      (.step ⟨memDR_of 0x1f01134#64 rfl (by decide), hrun⟩ t2
      (.step ⟨memDR_of 0x1f01138#64 rfl (by decide), hrun⟩ t3
      (.step ⟨memDR_of 0x1f0113c#64 rfl (by decide), hrun⟩ t4
      (.step ⟨memDR_of 0x1f01140#64 rfl (by decide), hrun⟩ t5
      (.step ⟨memDR_of 0x1f01144#64 rfl (by decide), hrun⟩ t6 (.refl _))))))),
      rfl, hrun, by simp [s7, m7, tv, ua, hcol0], rfl,
      fun j hj => by simp [s7, s6, s5, s4, s3, r3, r2, read_write_ne _ hj],
      fun v hv => by simp [State.readVReg64, State.readVReg128, s7, s6, v6, v5, v4, vread64_write_ne _ hv]⟩

/-- 2-step helper for `fcmp dreg, #0.0; b.eq 0x1f01448`. -/
private theorem step_ind_fcmp_beq {s : State} {pc next : Word} {dreg : BitVec 5} {v : Word}
    (hnext : pc + 8#64 = next)
    (hD0 : DR.mem pc) (hD1 : DR.mem (pc + 4#64))
    (hi0 : (solveIndirectOptCode.fetch pc).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 dreg 8#5))
    (hi1 : (solveIndirectOptCode.fetch (pc + 4#64)).bind Arm64.decode = some (.bCond .EQ (0x1f01448#64 - (pc + 4#64))))
    (hpc : s.pc = pc) (hrun : s.status = .Running) (hload : solveIndirectOptCode.LoadedA s.mem)
    (hd : s.readVReg64 dreg = v) :
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.regs = s.regs ∧ s'.vregs = s.vregs ∧
      (s'.pc = 0x1f01448#64 ∨ (s'.pc = next ∧ (evalFpCmp64 false v 0#64).z = false)) := by
  let ps := evalFpCmp64 false v 0#64
  let s1 : State := { s with pc := pc + 4#64, pstate := ps, fpsr := s.fpsr ||| evalFpCmpFlags64 false v 0#64 }
  have t0 : HwS s s1 := by
    obtain ⟨_, hf, hdec⟩ := Option.bind_eq_some_iff.mp hi0
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hdec) (by intro h; cases h)
    rw [exec_fcmp_zero64, hd] at this
    simpa only [s1, ps, hpc, State.advancePC, State.setPState, State.orFpsr] using this
  obtain ⟨_, hf1, hdec1⟩ := Option.bind_eq_some_iff.mp hi1
  cases hz : ps.z
  · have heq : ConditionHolds .EQ ps = false := by simp [ConditionHolds, hz]
    let s2 : State := { s1 with pc := next }
    have t1 : HwS s1 s2 := hwStep_bCond_fall (s := s1) hrun (fetchMem_of_loaded hload hf1 hdec1) heq
      (by show pc + 4#64 + 4#64 = next; rw [BitVec.add_assoc, show (4#64 : Word) + 4#64 = 8#64 by decide]; exact hnext)
    exact ⟨s2, .step ⟨hpc ▸ hD0, hrun⟩ t0 (.step ⟨hD1, hrun⟩ t1 (.refl _)), hrun, rfl, rfl, rfl, rfl, .inr ⟨rfl, rfl⟩⟩
  · have heq : ConditionHolds .EQ ps = true := by simp [ConditionHolds, hz]
    let sFb : State := { s1 with pc := 0x1f01448#64 }
    have t1 : HwS s1 sFb := hwStep_bCond_to (s := s1) hrun (fetchMem_of_loaded hload hf1 hdec1) heq (add_sub_cancel_bv _ _)
    exact ⟨sFb, .step ⟨hpc ▸ hD0, hrun⟩ t0 (.step ⟨hD1, hrun⟩ t1 (.refl _)), hrun, rfl, rfl, rfl, rfl, .inl rfl⟩

/-- 3-step helper for `add x1, baseReg, x0; ldp dA, dB, [x1]; ldp dC, dD, [x1, #16]`. -/
private theorem step_ind_ldp4 {s : State} {pc next base : Word} {baseReg dA dB dC dD : BitVec 5} {idx : Nat}
    (hb : baseReg ≠ 31#5) (hnext : pc + 12#64 = next)
    (hD0 : DR.mem pc) (hD1 : DR.mem (pc + 4#64)) (hD2 : DR.mem (pc + 8#64))
    (hi0 : (solveIndirectOptCode.fetch pc).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr baseReg) (.gpr 0#5) .LSL 0))
    (hi1 : (solveIndirectOptCode.fetch (pc + 4#64)).bind Arm64.decode = some (.ldpSimd .D64 dA dB (.Offset (.gpr 1#5) 0#64)))
    (hi2 : (solveIndirectOptCode.fetch (pc + 8#64)).bind Arm64.decode = some (.ldpSimd .D64 dC dD (.Offset (.gpr 1#5) 16#64)))
    (hpc : s.pc = pc) (hrun : s.status = .Running) (hload : solveIndirectOptCode.LoadedA s.mem)
    (hBase : s.regs.read baseReg = base) (h0 : s.regs.read 0#5 = off8 idx)
    (hr0 : s.mem.canRead (base + off8 idx) 8 = true)
    (hr1 : s.mem.canRead (base + off8 (idx + 1)) 8 = true)
    (hr2 : s.mem.canRead (base + off8 (idx + 2)) 8 = true)
    (hr3 : s.mem.canRead (base + off8 (idx + 3)) 8 = true) :
    let v0 := s.mem.read64 (base + off8 idx)
    let v1 := s.mem.read64 (base + off8 (idx + 1))
    let v2 := s.mem.read64 (base + off8 (idx + 2))
    let v3 := s.mem.read64 (base + off8 (idx + 3))
    let vf := (((s.vregs.write dA (v0.zeroExtend 128)).write dB (v1.zeroExtend 128)).write dC (v2.zeroExtend 128)).write dD (v3.zeroExtend 128)
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.pc = next ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.regs = s.regs.write 1#5 (base + off8 idx) ∧ s'.vregs = vf := by
  let addr := base + off8 idx
  let r1 := s.regs.write 1#5 addr
  let v0 := s.mem.read64 (base + off8 idx)
  let v1 := s.mem.read64 (base + off8 (idx + 1))
  let v2 := s.mem.read64 (base + off8 (idx + 2))
  let v3 := s.mem.read64 (base + off8 (idx + 3))
  let vf1 := (s.vregs.write dA (v0.zeroExtend 128)).write dB (v1.zeroExtend 128)
  let vf2 := (vf1.write dC (v2.zeroExtend 128)).write dD (v3.zeroExtend 128)
  let s1 : State := { s with pc := pc + 4#64, regs := r1 }
  let s2 : State := { s1 with pc := pc + 8#64, vregs := vf1 }
  let s3 : State := { s2 with pc := next, vregs := vf2 }
  have ha1 : addr + 0#64 = base + off8 idx := by simp [addr]
  have ha2 : addr + 0#64 + 8#64 = base + off8 (idx + 1) := by rw [ha1, BitVec.add_assoc, off8_add8]
  have ha3 : addr + 16#64 = base + off8 (idx + 2) := by rw [BitVec.add_assoc, off8_add16]
  have ha4 : addr + 16#64 + 8#64 = base + off8 (idx + 3) := by rw [ha3, BitVec.add_assoc, off8_add8]
  have t0 : HwS s s1 := by
    obtain ⟨_, hf, hdec⟩ := Option.bind_eq_some_iff.mp hi0
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hdec) (by intro h; cases h)
    rw [exec_add_shift s (by decide) hb (by decide) 0, hBase, h0, show (0 % 64) = 0 from rfl, BitVec.shiftLeft_zero] at this
    simpa only [s1, r1, addr, hpc, State.advancePC, setR] using this
  have t1 : HwS s1 s2 := by
    obtain ⟨_, hf, hdec⟩ := Option.bind_eq_some_iff.mp hi1
    have h1 : s1.regs.read 1#5 = addr := by simp [s1, r1]
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hdec) (by intro h; cases h)
    rw [exec_ldp_d_off s1 dA dB (by decide) 0#64 (by rw [h1, ha1]; exact hr0) (by rw [h1, ha2]; exact hr1), h1, ha1, BitVec.add_assoc, off8_add8] at this
    simpa only [s2, s1, vf1, v0, v1, State.advancePC, setD, BitVec.add_assoc, show (4#64 : Word) + 4#64 = 8#64 by decide] using this
  have t2 : HwS s2 s3 := by
    obtain ⟨_, hf, hdec⟩ := Option.bind_eq_some_iff.mp hi2
    have h1 : s2.regs.read 1#5 = addr := by simp [s2, s1, r1]
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hload hf hdec) (by intro h; cases h)
    rw [exec_ldp_d_off s2 dC dD (by decide) 16#64 (by rw [h1, ha3]; exact hr2) (by rw [h1, ha4]; exact hr3), h1, ha3, BitVec.add_assoc, off8_add8] at this
    have hpc3 : pc + 8#64 + 4#64 = next := by rw [BitVec.add_assoc, show (8#64 : Word) + 4#64 = 12#64 by decide]; exact hnext
    simpa only [s3, s2, vf2, v2, v3, State.advancePC, setD, hpc3] using this
  exact ⟨s3, .step ⟨hpc ▸ hD0, hrun⟩ t0 (.step ⟨hD1, hrun⟩ t1 (.step ⟨hD2, hrun⟩ t2 (.refl _))), rfl, hrun, rfl, rfl, rfl, rfl⟩

/-- 3-step helper for `add x1, x20, x0; stp d20, d21, [x1]; stp d22, d23, [x1, #16]`. -/
private theorem step_ind_stp4_res {s : State} {pc next base v0 v1 v2 v3 : Word} {idx : Nat}
    (hnext : pc + 12#64 = next)
    (hD0 : DR.mem pc) (hD1 : DR.mem (pc + 4#64)) (hD2 : DR.mem (pc + 8#64))
    (hi0 : (solveIndirectOptCode.fetch pc).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 20#5) (.gpr 0#5) .LSL 0))
    (hi1 : (solveIndirectOptCode.fetch (pc + 4#64)).bind Arm64.decode = some (.stpSimd .D64 20#5 21#5 (.Offset (.gpr 1#5) 0#64)))
    (hi2 : (solveIndirectOptCode.fetch (pc + 8#64)).bind Arm64.decode = some (.stpSimd .D64 22#5 23#5 (.Offset (.gpr 1#5) 16#64)))
    (hpc : s.pc = pc) (hrun : s.status = .Running) (hload : solveIndirectOptCode.LoadedA s.mem)
    (h20 : s.regs.read 20#5 = base) (h0 : s.regs.read 0#5 = off8 idx)
    (hd20 : s.readVReg64 20#5 = v0) (hd21 : s.readVReg64 21#5 = v1)
    (hd22 : s.readVReg64 22#5 = v2) (hd23 : s.readVReg64 23#5 = v3)
    (hw0 : s.mem.canWrite (base + off8 idx) 8 = true)
    (hw1 : s.mem.canWrite (base + off8 (idx + 1)) 8 = true)
    (hw2 : s.mem.canWrite (base + off8 (idx + 2)) 8 = true)
    (hw3 : s.mem.canWrite (base + off8 (idx + 3)) 8 = true) :
    let m' := (((s.mem.write64 (base + off8 idx) v0).write64 (base + off8 (idx + 1)) v1).write64 (base + off8 (idx + 2)) v2).write64 (base + off8 (idx + 3)) v3
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.pc = next ∧ s'.status = .Running ∧
      s'.mem = m' ∧ s'.sp = s.sp ∧ s'.regs = s.regs.write 1#5 (base + off8 idx) ∧ s'.vregs = s.vregs := by
  let addr := base + off8 idx
  let r1 := s.regs.write 1#5 addr
  let m1 := (s.mem.write64 (base + off8 idx) v0).write64 (base + off8 (idx + 1)) v1
  let m2 := (m1.write64 (base + off8 (idx + 2)) v2).write64 (base + off8 (idx + 3)) v3
  let s1 : State := { s with pc := pc + 4#64, regs := r1 }
  let s2 : State := { s1 with pc := pc + 8#64, mem := m1 }
  let s3 : State := { s2 with pc := next, mem := m2 }
  have ha1 : addr + 0#64 = base + off8 idx := by simp [addr]
  have ha2 : addr + 0#64 + 8#64 = base + off8 (idx + 1) := by rw [ha1, BitVec.add_assoc, off8_add8]
  have ha3 : addr + 16#64 = base + off8 (idx + 2) := by rw [BitVec.add_assoc, off8_add16]
  have ha4 : addr + 16#64 + 8#64 = base + off8 (idx + 3) := by rw [ha3, BitVec.add_assoc, off8_add8]
  have hload1 : solveIndirectOptCode.LoadedA m1 := loadedA_write64 (loadedA_write64 hload hw0) (canWrite_write64 hw1)
  have t0 : HwS s s1 := by
    obtain ⟨_, hf, hdec⟩ := Option.bind_eq_some_iff.mp hi0
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hdec) (by intro h; cases h)
    rw [exec_add_shift s (by decide) (by decide) (by decide) 0, h20, h0, show (0 % 64) = 0 from rfl, BitVec.shiftLeft_zero] at this
    simpa only [s1, r1, addr, hpc, State.advancePC, setR] using this
  have t1 : HwS s1 s2 := by
    obtain ⟨_, hf, hdec⟩ := Option.bind_eq_some_iff.mp hi1
    have h1 : s1.regs.read 1#5 = addr := by simp [s1, r1]
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hdec) (by intro h; cases h)
    rw [exec_stp_d_off s1 20#5 21#5 (by decide) 0#64 (by rw [h1, ha1]; exact hw0) (by rw [h1, ha2]; exact hw1), h1, ha1, BitVec.add_assoc, off8_add8,
        show s1.readVReg64 20#5 = v0 from hd20, show s1.readVReg64 21#5 = v1 from hd21] at this
    simpa only [s2, s1, m1, State.advancePC, State.setMem, BitVec.add_assoc, show (4#64 : Word) + 4#64 = 8#64 by decide] using this
  have t2 : HwS s2 s3 := by
    obtain ⟨_, hf, hdec⟩ := Option.bind_eq_some_iff.mp hi2
    have h1 : s2.regs.read 1#5 = addr := by simp [s2, s1, r1]
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hload1 hf hdec) (by intro h; cases h)
    rw [exec_stp_d_off s2 22#5 23#5 (by decide) 16#64 (by rw [h1, ha3]; exact canWrite_write64 (canWrite_write64 hw2))
        (by rw [h1, ha4]; exact canWrite_write64 (canWrite_write64 hw3)), h1, ha3, BitVec.add_assoc, off8_add8,
        show s2.readVReg64 22#5 = v2 from hd22, show s2.readVReg64 23#5 = v3 from hd23] at this
    have hpc3 : pc + 8#64 + 4#64 = next := by rw [BitVec.add_assoc, show (8#64 : Word) + 4#64 = 12#64 by decide]; exact hnext
    simpa only [s3, s2, m2, State.advancePC, State.setMem, hpc3] using this
  exact ⟨s3, .step ⟨hpc ▸ hD0, hrun⟩ t0 (.step ⟨hD1, hrun⟩ t1 (.step ⟨hD2, hrun⟩ t2 (.refl _))), rfl, hrun, rfl, rfl, rfl, rfl⟩

/-- Row 0 init Part 1 (`0x1f01148..0x1f01188`): load `d[col..col+3]`, compute `denom0..3`, pivot check. -/
private theorem opt_ind_init_p1 {Z : Word → Prop} {x22 x23 : Word} {p : IndirectPtrs} {lines L col : Nat}
    {s : State} {a b d0 d1 d2 d3 : Word}
    (hL : 2 ≤ L) (hlines : 4 ≤ lines) (hn32 : lines * L < 2 ^ 32) (hcol : col + 3 < lines)
    (hpc : s.pc = 0x1f01148#64) (hrun : s.status = .Running)
    (hload : solveIndirectOptCode.LoadedA s.mem)
    (hfm : IndirectFastMemOk Z x22 x23 p (lines * L) s.mem)
    (h10 : s.regs.read 10#5 = BitVec.ofNat 64 col) (h26 : s.regs.read 26#5 = p.d)
    (hd8 : s.readVReg64 8#5 = b) (hd9 : s.readVReg64 9#5 = a)
    (hD0 : s.mem.read64 (p.d + off8 col) = d0) (hD1 : s.mem.read64 (p.d + off8 (col + 1)) = d1)
    (hD2 : s.mem.read64 (p.d + off8 (col + 2)) = d2) (hD3 : s.mem.read64 (p.d + off8 (col + 3)) = d3) :
    let den0 : Word := (fp3Op fpFormat64 false false a d0 b).1
    let den1 : Word := (fp3Op fpFormat64 false false a d1 b).1
    let den2 : Word := (fp3Op fpFormat64 false false a d2 b).1
    let den3 : Word := (fp3Op fpFormat64 false false a d3 b).1
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → s'.regs.read j = s.regs.read j) ∧
      (∀ v : BitVec 5, v ≠ 16#5 → v ≠ 17#5 → v ≠ 18#5 → v ≠ 19#5 → s'.readVReg64 v = s.readVReg64 v) ∧
      (s'.pc = 0x1f01448#64 ∨
       (s'.pc = 0x1f01188#64 ∧ s'.regs.read 0#5 = off8 col ∧
        s'.readVReg64 16#5 = den0 ∧ s'.readVReg64 17#5 = den1 ∧ s'.readVReg64 18#5 = den2 ∧ s'.readVReg64 19#5 = den3 ∧
        (evalFpCmp64 false den0 0#64).z = false ∧ (evalFpCmp64 false den1 0#64).z = false ∧
        (evalFpCmp64 false den2 0#64).z = false ∧ (evalFpCmp64 false den3 0#64).z = false)) := by
  have i148 : (solveIndirectOptCode.fetch 0x1f01148#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 10#5) 61 60) := rfl
  have i14c : (solveIndirectOptCode.fetch 0x1f0114c#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 26#5) (.gpr 0#5) .LSL 0) := rfl
  have i150 : (solveIndirectOptCode.fetch 0x1f01150#64).bind Arm64.decode = some (.ldpSimd .D64 16#5 17#5 (.Offset (.gpr 1#5) 0#64)) := rfl
  have i154 : (solveIndirectOptCode.fetch 0x1f01154#64).bind Arm64.decode = some (.ldpSimd .D64 18#5 19#5 (.Offset (.gpr 1#5) 16#64)) := rfl
  have i158 : (solveIndirectOptCode.fetch 0x1f01158#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 16#5 false 8#5 9#5 16#5) := rfl
  have i15c : (solveIndirectOptCode.fetch 0x1f0115c#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 17#5 false 8#5 9#5 17#5) := rfl
  have i160 : (solveIndirectOptCode.fetch 0x1f01160#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 18#5 false 8#5 9#5 18#5) := rfl
  have i164 : (solveIndirectOptCode.fetch 0x1f01164#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 19#5 false 8#5 9#5 19#5) := rfl
  have i168 : (solveIndirectOptCode.fetch 0x1f01168#64).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 16#5 8#5) := rfl
  have i16c : (solveIndirectOptCode.fetch 0x1f0116c#64).bind Arm64.decode = some (.bCond .EQ (0x1f01448#64 - 0x1f0116c#64)) := rfl
  have i170 : (solveIndirectOptCode.fetch 0x1f01170#64).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 17#5 8#5) := rfl
  have i174 : (solveIndirectOptCode.fetch 0x1f01174#64).bind Arm64.decode = some (.bCond .EQ (0x1f01448#64 - 0x1f01174#64)) := rfl
  have i178 : (solveIndirectOptCode.fetch 0x1f01178#64).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 18#5 8#5) := rfl
  have i17c : (solveIndirectOptCode.fetch 0x1f0117c#64).bind Arm64.decode = some (.bCond .EQ (0x1f01448#64 - 0x1f0117c#64)) := rfl
  have i180 : (solveIndirectOptCode.fetch 0x1f01180#64).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 19#5 8#5) := rfl
  have i184 : (solveIndirectOptCode.fetch 0x1f01184#64).bind Arm64.decode = some (.bCond .EQ (0x1f01448#64 - 0x1f01184#64)) := rfl
  have hlinesN : lines ≤ lines * L := by have : lines * 1 ≤ lines * L := Nat.mul_le_mul_left lines (by omega); omega
  let r1 := s.regs.write 0#5 (off8 col)
  let s1 : State := { s with pc := 0x1f0114c#64, regs := r1 }
  have t0 : HwS s s1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i148
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
    rw [exec_lsl3_64 s (by decide) (by decide), h10, ofNat_shl3 col (by omega)] at this
    simpa only [s1, r1, hpc, State.advancePC, setR, show (0x1f01148#64 : Word) + 4#64 = 0x1f0114c#64 by decide] using this
  obtain ⟨s2, hS12, hpc2, hrun2, hmem2, hsp2, hregs2, hv2⟩ :=
    step_ind_ldp4 (s := s1) (pc := 0x1f0114c#64) (next := 0x1f01158#64) (base := p.d) (baseReg := 26#5)
      (dA := 16#5) (dB := 17#5) (dC := 18#5) (dD := 19#5) (idx := col) (by decide) (by decide)
      (by decide) (by decide) (by decide) i14c i150 i154 rfl hrun hload
      (by simp [s1, r1, read_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 0#5), h26]) (by simp [s1, r1])
      (hfm.rdD col (by omega)) (hfm.rdD (col + 1) (by omega)) (hfm.rdD (col + 2) (by omega)) (hfm.rdD (col + 3) (by omega))
  let den0 : Word := (fp3Op fpFormat64 false false a d0 b).1
  let den1 : Word := (fp3Op fpFormat64 false false a d1 b).1
  let den2 : Word := (fp3Op fpFormat64 false false a d2 b).1
  let den3 : Word := (fp3Op fpFormat64 false false a d3 b).1
  have hs2v : ∀ v : BitVec 5, v ≠ 16#5 → v ≠ 17#5 → v ≠ 18#5 → v ≠ 19#5 → s2.readVReg64 v = s.readVReg64 v := fun v a16 a17 a18 a19 => by
    simp [State.readVReg64, State.readVReg128, hv2, s1, vread64_write_ne _ a19, vread64_write_ne _ a18, vread64_write_ne _ a17, vread64_write_ne _ a16]
  let f3 := s2.fpsr ||| evalFp3OpFlags64 false false a d0 b
  let v3 := s2.vregs.write 16#5 (den0.zeroExtend 128)
  let s3 : State := { s2 with pc := 0x1f0115c#64, vregs := v3, fpsr := f3 }
  let f4 := f3 ||| evalFp3OpFlags64 false false a d1 b
  let v4 := v3.write 17#5 (den1.zeroExtend 128)
  let s4 : State := { s3 with pc := 0x1f01160#64, vregs := v4, fpsr := f4 }
  let f5 := f4 ||| evalFp3OpFlags64 false false a d2 b
  let v5 := v4.write 18#5 (den2.zeroExtend 128)
  let s5 : State := { s4 with pc := 0x1f01164#64, vregs := v5, fpsr := f5 }
  let f6 := f5 ||| evalFp3OpFlags64 false false a d3 b
  let v6 := v5.write 19#5 (den3.zeroExtend 128)
  let s6 : State := { s5 with pc := 0x1f01168#64, vregs := v6, fpsr := f6 }
  have t2 : HwS s2 s3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i158
    have := hwStep_of_fetch (s := s2) hrun2 (fetchMem_of_loaded (hmem2 ▸ hload) (hpc2 ▸ hf) hd) (by intro h; cases h)
    rw [exec_fmadd64, hs2v 9#5 (by decide) (by decide) (by decide) (by decide), hd9,
        hs2v 8#5 (by decide) (by decide) (by decide) (by decide), hd8,
        show s2.readVReg64 16#5 = d0 by simp [State.readVReg64, State.readVReg128, hv2, s1, vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 17#5), vread64_write_eq, hD0],
        fpFma64_eq_fp3Op] at this
    simpa only [s3, v3, f3, den0, hpc2, State.advancePC, State.orFpsr, setD, show (0x1f01158#64 : Word) + 4#64 = 0x1f0115c#64 by decide] using this
  have t3 : HwS s3 s4 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i15c
    have := hwStep_of_fetch (s := s3) hrun2 (fetchMem_of_loaded (hmem2 ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_fmadd64,
        show s3.readVReg64 9#5 = a by simp [State.readVReg64, State.readVReg128, s3, v3, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 16#5)]; exact (hs2v 9#5 (by decide) (by decide) (by decide) (by decide)).trans hd9,
        show s3.readVReg64 8#5 = b by simp [State.readVReg64, State.readVReg128, s3, v3, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5)]; exact (hs2v 8#5 (by decide) (by decide) (by decide) (by decide)).trans hd8,
        show s3.readVReg64 17#5 = d1 by simp [State.readVReg64, State.readVReg128, s3, v3, hv2, s1, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 16#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 18#5), vread64_write_eq, hD1],
        fpFma64_eq_fp3Op] at this
    simpa only [s4, s3, v4, f4, den1, State.advancePC, State.orFpsr, setD, show (0x1f0115c#64 : Word) + 4#64 = 0x1f01160#64 by decide] using this
  have t4 : HwS s4 s5 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i160
    have := hwStep_of_fetch (s := s4) hrun2 (fetchMem_of_loaded (hmem2 ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_fmadd64,
        show s4.readVReg64 9#5 = a by simp [State.readVReg64, State.readVReg128, s4, v4, v3, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 16#5)]; exact (hs2v 9#5 (by decide) (by decide) (by decide) (by decide)).trans hd9,
        show s4.readVReg64 8#5 = b by simp [State.readVReg64, State.readVReg128, s4, v4, v3, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5)]; exact (hs2v 8#5 (by decide) (by decide) (by decide) (by decide)).trans hd8,
        show s4.readVReg64 18#5 = d2 by simp [State.readVReg64, State.readVReg128, s4, v4, v3, hv2, s1, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 16#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 19#5), vread64_write_eq, hD2],
        fpFma64_eq_fp3Op] at this
    simpa only [s5, s4, v5, f5, den2, State.advancePC, State.orFpsr, setD, show (0x1f01160#64 : Word) + 4#64 = 0x1f01164#64 by decide] using this
  have t5 : HwS s5 s6 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i164
    have := hwStep_of_fetch (s := s5) hrun2 (fetchMem_of_loaded (hmem2 ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_fmadd64,
        show s5.readVReg64 9#5 = a by simp [State.readVReg64, State.readVReg128, s5, v5, v4, v3, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 16#5)]; exact (hs2v 9#5 (by decide) (by decide) (by decide) (by decide)).trans hd9,
        show s5.readVReg64 8#5 = b by simp [State.readVReg64, State.readVReg128, s5, v5, v4, v3, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5)]; exact (hs2v 8#5 (by decide) (by decide) (by decide) (by decide)).trans hd8,
        show s5.readVReg64 19#5 = d3 by simp [State.readVReg64, State.readVReg128, s5, v5, v4, v3, hv2, s1, vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 16#5), vread64_write_eq, hD3],
        fpFma64_eq_fp3Op] at this
    simpa only [s6, s5, v6, f6, den3, State.advancePC, State.orFpsr, setD, show (0x1f01164#64 : Word) + 4#64 = 0x1f01168#64 by decide] using this
  have hS06 : Core.Steps HwS (InD DR) s s6 :=
    (Core.Steps.step ⟨memDR_of 0x1f01148#64 hpc (by decide), hrun⟩ t0 hS12).trans
    (.step ⟨memDR_of 0x1f01158#64 hpc2 (by decide), hrun2⟩ t2
    (.step ⟨memDR_of 0x1f0115c#64 rfl (by decide), hrun2⟩ t3
    (.step ⟨memDR_of 0x1f01160#64 rfl (by decide), hrun2⟩ t4
    (.step ⟨memDR_of 0x1f01164#64 rfl (by decide), hrun2⟩ t5 (.refl _)))))
  have hs6r : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → s6.regs.read j = s.regs.read j := fun j a0 a1 => by
    simp [s6, s5, s4, s3, hregs2, s1, r1, read_write_ne _ a1, read_write_ne _ a0]
  have hs6v : ∀ v : BitVec 5, v ≠ 16#5 → v ≠ 17#5 → v ≠ 18#5 → v ≠ 19#5 → s6.readVReg64 v = s.readVReg64 v := fun v a16 a17 a18 a19 => by
    simp [State.readVReg64, State.readVReg128, s6, v6, v5, v4, v3, vread64_write_ne _ a19, vread64_write_ne _ a18, vread64_write_ne _ a17, vread64_write_ne _ a16]
    exact hs2v v a16 a17 a18 a19
  have hs6d16 : s6.readVReg64 16#5 = den0 := by simp [State.readVReg64, State.readVReg128, s6, v6, v5, v4, v3, vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 17#5), vread64_write_eq]
  have hs6d17 : s6.readVReg64 17#5 = den1 := by simp [State.readVReg64, State.readVReg128, s6, v6, v5, v4, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 18#5), vread64_write_eq]
  have hs6d18 : s6.readVReg64 18#5 = den2 := by simp [State.readVReg64, State.readVReg128, s6, v6, v5, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 19#5), vread64_write_eq]
  have hs6d19 : s6.readVReg64 19#5 = den3 := by simp [State.readVReg64, State.readVReg128, s6, v6, vread64_write_eq]
  obtain ⟨c0, hSc0, hrc0, hmc0, hspc0, hrgc0, hvc0, hc0⟩ := step_ind_fcmp_beq (s := s6) (pc := 0x1f01168#64) (next := 0x1f01170#64) (by decide) (by decide) (by decide) i168 i16c rfl hrun2 (hmem2 ▸ hload) hs6d16
  rcases hc0 with hfb | ⟨hpcC0, hz0⟩
  · exact ⟨c0, hS06.trans hSc0, hrc0, hmc0.trans hmem2, hspc0.trans hsp2, fun j a0 a1 => by rw [hrgc0]; exact hs6r j a0 a1, fun v a16 a17 a18 a19 => by simp only [State.readVReg64, State.readVReg128, hvc0]; exact hs6v v a16 a17 a18 a19, .inl hfb⟩
  obtain ⟨c1, hSc1, hrc1, hmc1, hspc1, hrgc1, hvc1, hc1⟩ := step_ind_fcmp_beq (s := c0) (pc := 0x1f01170#64) (next := 0x1f01178#64) (by decide) (by decide) (by decide) i170 i174 hpcC0 hrc0 (hmc0 ▸ hmem2 ▸ hload) (by simp only [State.readVReg64, State.readVReg128, hvc0]; exact hs6d17)
  rcases hc1 with hfb | ⟨hpcC1, hz1⟩
  · exact ⟨c1, (hS06.trans hSc0).trans hSc1, hrc1, hmc1.trans (hmc0.trans hmem2), hspc1.trans (hspc0.trans hsp2), fun j a0 a1 => by rw [hrgc1, hrgc0]; exact hs6r j a0 a1, fun v a16 a17 a18 a19 => by simp only [State.readVReg64, State.readVReg128, hvc1, hvc0]; exact hs6v v a16 a17 a18 a19, .inl hfb⟩
  obtain ⟨c2, hSc2, hrc2, hmc2, hspc2, hrgc2, hvc2, hc2⟩ := step_ind_fcmp_beq (s := c1) (pc := 0x1f01178#64) (next := 0x1f01180#64) (by decide) (by decide) (by decide) i178 i17c hpcC1 hrc1 (hmc1 ▸ hmc0 ▸ hmem2 ▸ hload) (by simp only [State.readVReg64, State.readVReg128, hvc1, hvc0]; exact hs6d18)
  rcases hc2 with hfb | ⟨hpcC2, hz2⟩
  · exact ⟨c2, ((hS06.trans hSc0).trans hSc1).trans hSc2, hrc2, hmc2.trans (hmc1.trans (hmc0.trans hmem2)), hspc2.trans (hspc1.trans (hspc0.trans hsp2)), fun j a0 a1 => by rw [hrgc2, hrgc1, hrgc0]; exact hs6r j a0 a1, fun v a16 a17 a18 a19 => by simp only [State.readVReg64, State.readVReg128, hvc2, hvc1, hvc0]; exact hs6v v a16 a17 a18 a19, .inl hfb⟩
  obtain ⟨c3, hSc3, hrc3, hmc3, hspc3, hrgc3, hvc3, hc3⟩ := step_ind_fcmp_beq (s := c2) (pc := 0x1f01180#64) (next := 0x1f01188#64) (by decide) (by decide) (by decide) i180 i184 hpcC2 hrc2 (hmc2 ▸ hmc1 ▸ hmc0 ▸ hmem2 ▸ hload) (by simp only [State.readVReg64, State.readVReg128, hvc2, hvc1, hvc0]; exact hs6d19)
  rcases hc3 with hfb | ⟨hpcC3, hz3⟩
  · exact ⟨c3, (((hS06.trans hSc0).trans hSc1).trans hSc2).trans hSc3, hrc3, hmc3.trans (hmc2.trans (hmc1.trans (hmc0.trans hmem2))), hspc3.trans (hspc2.trans (hspc1.trans (hspc0.trans hsp2))), fun j a0 a1 => by rw [hrgc3, hrgc2, hrgc1, hrgc0]; exact hs6r j a0 a1, fun v a16 a17 a18 a19 => by simp only [State.readVReg64, State.readVReg128, hvc3, hvc2, hvc1, hvc0]; exact hs6v v a16 a17 a18 a19, .inl hfb⟩
  exact ⟨c3, (((hS06.trans hSc0).trans hSc1).trans hSc2).trans hSc3, hrc3,
    hmc3.trans (hmc2.trans (hmc1.trans (hmc0.trans hmem2))),
    hspc3.trans (hspc2.trans (hspc1.trans (hspc0.trans hsp2))),
    fun j a0 a1 => by rw [hrgc3, hrgc2, hrgc1, hrgc0]; exact hs6r j a0 a1,
    fun v a16 a17 a18 a19 => by simp only [State.readVReg64, State.readVReg128, hvc3, hvc2, hvc1, hvc0]; exact hs6v v a16 a17 a18 a19,
    .inr ⟨hpcC3,
      by rw [hrgc3, hrgc2, hrgc1, hrgc0]; simp [s6, s5, s4, s3, hregs2, s1, r1, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5)],
      by simp only [State.readVReg64, State.readVReg128, hvc3, hvc2, hvc1, hvc0]; exact hs6d16,
      by simp only [State.readVReg64, State.readVReg128, hvc3, hvc2, hvc1, hvc0]; exact hs6d17,
      by simp only [State.readVReg64, State.readVReg128, hvc3, hvc2, hvc1, hvc0]; exact hs6d18,
      by simp only [State.readVReg64, State.readVReg128, hvc3, hvc2, hvc1, hvc0]; exact hs6d19,
      hz0, hz1, hz2, hz3⟩⟩

/-- Row 0 init Part 2 (`0x1f01188..0x1f011d4`): reciprocals, `y0..y3`, store `res[col..col+3]`, setup `x4..x7`, `x3`. -/
private theorem opt_ind_init_p2 {Z : Word → Prop} {x22 x23 : Word} {p : IndirectPtrs} {lines L col : Nat}
    {s : State} {den0 den1 den2 den3 r0 r1 r2 r3 : Word}
    (hL : 2 ≤ L) (hlines : 4 ≤ lines) (hn32 : lines * L < 2 ^ 32) (hcol : col + 3 < lines)
    (hpc : s.pc = 0x1f01188#64) (hrun : s.status = .Running)
    (hload : solveIndirectOptCode.LoadedA s.mem)
    (hfm : IndirectFastMemOk Z x22 x23 p (lines * L) s.mem)
    (h0 : s.regs.read 0#5 = off8 col) (h11 : s.regs.read 11#5 = p.r)
    (h13 : s.regs.read 13#5 = BitVec.ofNat 64 L) (h16 : s.regs.read 16#5 = off8 L)
    (h17 : s.regs.read 17#5 = p.tmp + off8 (col * L)) (h20 : s.regs.read 20#5 = p.res)
    (hd0 : s.readVReg64 0#5 = one64)
    (hd16 : s.readVReg64 16#5 = den0) (hd17 : s.readVReg64 17#5 = den1)
    (hd18 : s.readVReg64 18#5 = den2) (hd19 : s.readVReg64 19#5 = den3)
    (hR0 : s.mem.read64 (p.r + off8 col) = r0) (hR1 : s.mem.read64 (p.r + off8 (col + 1)) = r1)
    (hR2 : s.mem.read64 (p.r + off8 (col + 2)) = r2) (hR3 : s.mem.read64 (p.r + off8 (col + 3)) = r3) :
    let b0 := fpDiv64 one64 den0; let b1 := fpDiv64 one64 den1
    let b2 := fpDiv64 one64 den2; let b3 := fpDiv64 one64 den3
    let y0 := fpMul64 b0 r0; let y1 := fpMul64 b1 r1
    let y2 := fpMul64 b2 r2; let y3 := fpMul64 b3 r3
    let m' := (((s.mem.write64 (p.res + off8 col) y0).write64 (p.res + off8 (col + 1)) y1).write64
        (p.res + off8 (col + 2)) y2).write64 (p.res + off8 (col + 3)) y3
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.pc = 0x1f011d4#64 ∧ s'.status = .Running ∧
      s'.mem = m' ∧ s'.sp = s.sp ∧
      (∀ j : BitVec 5, j ≠ 1#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 → j ≠ 7#5 → s'.regs.read j = s.regs.read j) ∧
      s'.regs.read 3#5 = BitVec.ofNat 64 (L - 1) ∧
      s'.regs.read 4#5 = p.tmp + off8 (col * L + 1) ∧
      s'.regs.read 5#5 = p.tmp + off8 ((col + 1) * L + 1) ∧
      s'.regs.read 6#5 = p.tmp + off8 ((col + 2) * L + 1) ∧
      s'.regs.read 7#5 = p.tmp + off8 ((col + 3) * L + 1) ∧
      (∀ v : BitVec 5, v ≠ 16#5 → v ≠ 17#5 → v ≠ 18#5 → v ≠ 19#5 →
        v ≠ 20#5 → v ≠ 21#5 → v ≠ 22#5 → v ≠ 23#5 → s'.readVReg64 v = s.readVReg64 v) ∧
      s'.readVReg64 16#5 = b0 ∧ s'.readVReg64 17#5 = b1 ∧ s'.readVReg64 18#5 = b2 ∧ s'.readVReg64 19#5 = b3 ∧
      s'.readVReg64 20#5 = y0 ∧ s'.readVReg64 21#5 = y1 ∧ s'.readVReg64 22#5 = y2 ∧ s'.readVReg64 23#5 = y3 := by
  have i188 : (solveIndirectOptCode.fetch 0x1f01188#64).bind Arm64.decode = some (.fpDataProc2 1#2 16#5 1#4 0#5 16#5) := rfl
  have i18c : (solveIndirectOptCode.fetch 0x1f0118c#64).bind Arm64.decode = some (.fpDataProc2 1#2 17#5 1#4 0#5 17#5) := rfl
  have i190 : (solveIndirectOptCode.fetch 0x1f01190#64).bind Arm64.decode = some (.fpDataProc2 1#2 18#5 1#4 0#5 18#5) := rfl
  have i194 : (solveIndirectOptCode.fetch 0x1f01194#64).bind Arm64.decode = some (.fpDataProc2 1#2 19#5 1#4 0#5 19#5) := rfl
  have i198 : (solveIndirectOptCode.fetch 0x1f01198#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 11#5) (.gpr 0#5) .LSL 0) := rfl
  have i19c : (solveIndirectOptCode.fetch 0x1f0119c#64).bind Arm64.decode = some (.ldpSimd .D64 20#5 21#5 (.Offset (.gpr 1#5) 0#64)) := rfl
  have i1a0 : (solveIndirectOptCode.fetch 0x1f011a0#64).bind Arm64.decode = some (.ldpSimd .D64 22#5 23#5 (.Offset (.gpr 1#5) 16#64)) := rfl
  have i1a4 : (solveIndirectOptCode.fetch 0x1f011a4#64).bind Arm64.decode = some (.fpDataProc2 1#2 20#5 0#4 16#5 20#5) := rfl
  have i1a8 : (solveIndirectOptCode.fetch 0x1f011a8#64).bind Arm64.decode = some (.fpDataProc2 1#2 21#5 0#4 17#5 21#5) := rfl
  have i1ac : (solveIndirectOptCode.fetch 0x1f011ac#64).bind Arm64.decode = some (.fpDataProc2 1#2 22#5 0#4 18#5 22#5) := rfl
  have i1b0 : (solveIndirectOptCode.fetch 0x1f011b0#64).bind Arm64.decode = some (.fpDataProc2 1#2 23#5 0#4 19#5 23#5) := rfl
  have i1b4 : (solveIndirectOptCode.fetch 0x1f011b4#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 20#5) (.gpr 0#5) .LSL 0) := rfl
  have i1b8 : (solveIndirectOptCode.fetch 0x1f011b8#64).bind Arm64.decode = some (.stpSimd .D64 20#5 21#5 (.Offset (.gpr 1#5) 0#64)) := rfl
  have i1bc : (solveIndirectOptCode.fetch 0x1f011bc#64).bind Arm64.decode = some (.stpSimd .D64 22#5 23#5 (.Offset (.gpr 1#5) 16#64)) := rfl
  have i1c0 : (solveIndirectOptCode.fetch 0x1f011c0#64).bind Arm64.decode = some (.addSubImm .W64 .ADD (.gpr 4#5) (.gpr 17#5) 8#12 false) := rfl
  have i1c4 : (solveIndirectOptCode.fetch 0x1f011c4#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 5#5) (.gpr 4#5) (.gpr 16#5) .LSL 0) := rfl
  have i1c8 : (solveIndirectOptCode.fetch 0x1f011c8#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 6#5) (.gpr 5#5) (.gpr 16#5) .LSL 0) := rfl
  have i1cc : (solveIndirectOptCode.fetch 0x1f011cc#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 7#5) (.gpr 6#5) (.gpr 16#5) .LSL 0) := rfl
  have i1d0 : (solveIndirectOptCode.fetch 0x1f011d0#64).bind Arm64.decode = some (.addSubImm .W64 .SUB (.gpr 3#5) (.gpr 13#5) 1#12 false) := rfl
  have hlinesN : lines ≤ lines * L := by have : lines * 1 ≤ lines * L := Nat.mul_le_mul_left lines (by omega); omega
  have hLLt : L < 2 ^ 32 := by have : 4 * L ≤ lines * L := Nat.mul_le_mul_right L hlines; omega
  let b0 := fpDiv64 one64 den0; let b1 := fpDiv64 one64 den1
  let b2 := fpDiv64 one64 den2; let b3 := fpDiv64 one64 den3
  let y0 := fpMul64 b0 r0; let y1 := fpMul64 b1 r1
  let y2 := fpMul64 b2 r2; let y3 := fpMul64 b3 r3
  -- 1188..1198: 4 fdivs
  let f1 := s.fpsr ||| evalFp2OpFlags64 1#4 one64 den0
  let v1 := s.vregs.write 16#5 (b0.zeroExtend 128)
  let s1 : State := { s with pc := 0x1f0118c#64, vregs := v1, fpsr := f1 }
  let f2 := f1 ||| evalFp2OpFlags64 1#4 one64 den1
  let v2 := v1.write 17#5 (b1.zeroExtend 128)
  let s2 : State := { s1 with pc := 0x1f01190#64, vregs := v2, fpsr := f2 }
  let f3 := f2 ||| evalFp2OpFlags64 1#4 one64 den2
  let v3 := v2.write 18#5 (b2.zeroExtend 128)
  let s3 : State := { s2 with pc := 0x1f01194#64, vregs := v3, fpsr := f3 }
  let f4 := f3 ||| evalFp2OpFlags64 1#4 one64 den3
  let v4 := v3.write 19#5 (b3.zeroExtend 128)
  let s4 : State := { s3 with pc := 0x1f01198#64, vregs := v4, fpsr := f4 }
  have t0 : HwS s s1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i188
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
    rw [exec_fdiv64, hd0, hd16] at this; simpa only [s1, v1, f1, b0, hpc, State.advancePC, State.orFpsr, setD, show (0x1f01188#64 : Word) + 4#64 = 0x1f0118c#64 by decide] using this
  have t1 : HwS s1 s2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i18c
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fdiv64, show s1.readVReg64 0#5 = one64 by simp [State.readVReg64, State.readVReg128, s1, v1, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 16#5)]; exact hd0,
        show s1.readVReg64 17#5 = den1 by simp [State.readVReg64, State.readVReg128, s1, v1, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 16#5)]; exact hd17] at this
    simpa only [s2, s1, v2, f2, b1, State.advancePC, State.orFpsr, setD, show (0x1f0118c#64 : Word) + 4#64 = 0x1f01190#64 by decide] using this
  have t2 : HwS s2 s3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i190
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fdiv64, show s2.readVReg64 0#5 = one64 by simp [State.readVReg64, State.readVReg128, s2, v2, v1, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 16#5)]; exact hd0,
        show s2.readVReg64 18#5 = den2 by simp [State.readVReg64, State.readVReg128, s2, v2, v1, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 16#5)]; exact hd18] at this
    simpa only [s3, s2, v3, f3, b2, State.advancePC, State.orFpsr, setD, show (0x1f01190#64 : Word) + 4#64 = 0x1f01194#64 by decide] using this
  have t3 : HwS s3 s4 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i194
    have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fdiv64, show s3.readVReg64 0#5 = one64 by simp [State.readVReg64, State.readVReg128, s3, v3, v2, v1, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 16#5)]; exact hd0,
        show s3.readVReg64 19#5 = den3 by simp [State.readVReg64, State.readVReg128, s3, v3, v2, v1, vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 16#5)]; exact hd19] at this
    simpa only [s4, s3, v4, f4, b3, State.advancePC, State.orFpsr, setD, show (0x1f01194#64 : Word) + 4#64 = 0x1f01198#64 by decide] using this
  -- 1198..11a4: ldp4 r[col..col+3] into d20..d23
  obtain ⟨s5, hS45, hpc5, hrun5, hmem5, hsp5, hregs5, hv5⟩ :=
    step_ind_ldp4 (s := s4) (pc := 0x1f01198#64) (next := 0x1f011a4#64) (base := p.r) (baseReg := 11#5)
      (dA := 20#5) (dB := 21#5) (dC := 22#5) (dD := 23#5) (idx := col) (by decide) (by decide)
      (by decide) (by decide) (by decide) i198 i19c i1a0 rfl hrun hload h11 h0
      (hfm.rdR col (by omega)) (hfm.rdR (col + 1) (by omega)) (hfm.rdR (col + 2) (by omega)) (hfm.rdR (col + 3) (by omega))
  have hs5b0 : s5.readVReg64 16#5 = b0 := by simp [State.readVReg64, State.readVReg128, hv5, s4, v4, v3, v2, v1, vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 20#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 17#5), vread64_write_eq]
  have hs5b1 : s5.readVReg64 17#5 = b1 := by simp [State.readVReg64, State.readVReg128, hv5, s4, v4, v3, v2, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 20#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 18#5), vread64_write_eq]
  have hs5b2 : s5.readVReg64 18#5 = b2 := by simp [State.readVReg64, State.readVReg128, hv5, s4, v4, v3, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 20#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 19#5), vread64_write_eq]
  have hs5b3 : s5.readVReg64 19#5 = b3 := by simp [State.readVReg64, State.readVReg128, hv5, s4, v4, vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 20#5), vread64_write_eq]
  -- 11a4..11b4: 4 fmuls
  let f6 := s5.fpsr ||| evalFp2OpFlags64 0#4 b0 r0
  let v6 := s5.vregs.write 20#5 (y0.zeroExtend 128)
  let s6 : State := { s5 with pc := 0x1f011a8#64, vregs := v6, fpsr := f6 }
  let f7 := f6 ||| evalFp2OpFlags64 0#4 b1 r1
  let v7 := v6.write 21#5 (y1.zeroExtend 128)
  let s7 : State := { s6 with pc := 0x1f011ac#64, vregs := v7, fpsr := f7 }
  let f8 := f7 ||| evalFp2OpFlags64 0#4 b2 r2
  let v8 := v7.write 22#5 (y2.zeroExtend 128)
  let s8 : State := { s7 with pc := 0x1f011b0#64, vregs := v8, fpsr := f8 }
  let f9 := f8 ||| evalFp2OpFlags64 0#4 b3 r3
  let v9 := v8.write 23#5 (y3.zeroExtend 128)
  let s9 : State := { s8 with pc := 0x1f011b4#64, vregs := v9, fpsr := f9 }
  have t5 : HwS s5 s6 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i1a4
    have := hwStep_of_fetch (s := s5) hrun5 (fetchMem_of_loaded (hmem5 ▸ hload) (hpc5 ▸ hf) hd) (by intro h; cases h)
    rw [exec_fmul64, hs5b0, show s5.readVReg64 20#5 = r0 by simp [State.readVReg64, State.readVReg128, hv5, s4, s3, s2, s1, vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 21#5), vread64_write_eq, hR0]] at this
    simpa only [s6, v6, f6, y0, hpc5, State.advancePC, State.orFpsr, setD, show (0x1f011a4#64 : Word) + 4#64 = 0x1f011a8#64 by decide] using this
  have t6 : HwS s6 s7 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i1a8
    have := hwStep_of_fetch (s := s6) hrun5 (fetchMem_of_loaded (hmem5 ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_fmul64, show s6.readVReg64 17#5 = b1 by simp [State.readVReg64, State.readVReg128, s6, v6, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 20#5)]; exact hs5b1,
        show s6.readVReg64 21#5 = r1 by simp [State.readVReg64, State.readVReg128, s6, v6, hv5, s4, s3, s2, s1, vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 20#5), vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 22#5), vread64_write_eq, hR1]] at this
    simpa only [s7, s6, v7, f7, y1, State.advancePC, State.orFpsr, setD, show (0x1f011a8#64 : Word) + 4#64 = 0x1f011ac#64 by decide] using this
  have t7 : HwS s7 s8 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i1ac
    have := hwStep_of_fetch (s := s7) hrun5 (fetchMem_of_loaded (hmem5 ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_fmul64, show s7.readVReg64 18#5 = b2 by simp [State.readVReg64, State.readVReg128, s7, v7, v6, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 20#5)]; exact hs5b2,
        show s7.readVReg64 22#5 = r2 by simp [State.readVReg64, State.readVReg128, s7, v7, v6, hv5, s4, s3, s2, s1, vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 20#5), vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 23#5), vread64_write_eq, hR2]] at this
    simpa only [s8, s7, v8, f8, y2, State.advancePC, State.orFpsr, setD, show (0x1f011ac#64 : Word) + 4#64 = 0x1f011b0#64 by decide] using this
  have t8 : HwS s8 s9 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i1b0
    have := hwStep_of_fetch (s := s8) hrun5 (fetchMem_of_loaded (hmem5 ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_fmul64, show s8.readVReg64 19#5 = b3 by simp [State.readVReg64, State.readVReg128, s8, v8, v7, v6, vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 20#5)]; exact hs5b3,
        show s8.readVReg64 23#5 = r3 by simp [State.readVReg64, State.readVReg128, s8, v8, v7, v6, hv5, s4, s3, s2, s1, vread64_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 20#5), vread64_write_eq, hR3]] at this
    simpa only [s9, s8, v9, f9, y3, State.advancePC, State.orFpsr, setD, show (0x1f011b0#64 : Word) + 4#64 = 0x1f011b4#64 by decide] using this
  -- 11b4..11c0: stp4 res[col..col+3]
  have hs9y0 : s9.readVReg64 20#5 = y0 := by simp [State.readVReg64, State.readVReg128, s9, v9, v8, v7, v6, vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 21#5), vread64_write_eq]
  have hs9y1 : s9.readVReg64 21#5 = y1 := by simp [State.readVReg64, State.readVReg128, s9, v9, v8, v7, vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 22#5), vread64_write_eq]
  have hs9y2 : s9.readVReg64 22#5 = y2 := by simp [State.readVReg64, State.readVReg128, s9, v9, v8, vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 23#5), vread64_write_eq]
  have hs9y3 : s9.readVReg64 23#5 = y3 := by simp [State.readVReg64, State.readVReg128, s9, v9, vread64_write_eq]
  obtain ⟨s10, hS910, hpc10, hrun10, hmem10, hsp10, hregs10, hv10⟩ :=
    step_ind_stp4_res (s := s9) (pc := 0x1f011b4#64) (next := 0x1f011c0#64) (base := p.res) (v0 := y0) (v1 := y1) (v2 := y2) (v3 := y3)
      (idx := col) (by decide) (by decide) (by decide) (by decide) i1b4 i1b8 i1bc rfl hrun5 (hmem5 ▸ hload)
      (by simp [s9, s8, s7, s6, hregs5, s4, s3, s2, s1, read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 1#5), h20])
      (by simp [s9, s8, s7, s6, hregs5, s4, s3, s2, s1, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), h0])
      hs9y0 hs9y1 hs9y2 hs9y3
      (hmem5 ▸ hfm.wrRes col (by omega)) (hmem5 ▸ hfm.wrRes (col + 1) (by omega))
      (hmem5 ▸ hfm.wrRes (col + 2) (by omega)) (hmem5 ▸ hfm.wrRes (col + 3) (by omega))
  have hload10 : solveIndirectOptCode.LoadedA s10.mem := by
    rw [hmem10, hmem5]
    exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64 hload (hfm.wrRes col (by omega)))
      (canWrite_write64 (hfm.wrRes (col + 1) (by omega))))
      (canWrite_write64 (canWrite_write64 (hfm.wrRes (col + 2) (by omega)))))
      (canWrite_write64 (canWrite_write64 (canWrite_write64 (hfm.wrRes (col + 3) (by omega)))))
  -- 11c0..11d4: x4..x7, x3
  have hs10r : ∀ j : BitVec 5, j ≠ 1#5 → s10.regs.read j = s.regs.read j := fun j hj => by
    simp [hregs10, s9, s8, s7, s6, hregs5, s4, s3, s2, s1, read_write_ne _ hj]
  let w4 := p.tmp + off8 (col * L + 1)
  let w5 := p.tmp + off8 ((col + 1) * L + 1)
  let w6 := p.tmp + off8 ((col + 2) * L + 1)
  let w7 := p.tmp + off8 ((col + 3) * L + 1)
  let r11 := s10.regs.write 4#5 w4
  let r12 := r11.write 5#5 w5
  let r13 := r12.write 6#5 w6
  let r14 := r13.write 7#5 w7
  let r15 := r14.write 3#5 (BitVec.ofNat 64 (L - 1))
  let s11 : State := { s10 with pc := 0x1f011c4#64, regs := r11 }
  let s12 : State := { s11 with pc := 0x1f011c8#64, regs := r12 }
  let s13 : State := { s12 with pc := 0x1f011cc#64, regs := r13 }
  let s14 : State := { s13 with pc := 0x1f011d0#64, regs := r14 }
  let s15 : State := { s14 with pc := 0x1f011d4#64, regs := r15 }
  have t10 : HwS s10 s11 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i1c0
    have := hwStep_of_fetch (s := s10) hrun10 (fetchMem_of_loaded hload10 (hpc10 ▸ hf) hd) (by intro h; cases h)
    rw [exec_add_imm64 s10 (by decide) (by decide) 8#12, hs10r 17#5 (by decide), h17,
        show (8#12 : BitVec 12).zeroExtend 64 = 8#64 by decide, BitVec.add_assoc, off8_add8] at this
    simpa only [s11, r11, w4, hpc10, State.advancePC, setR, show (0x1f011c0#64 : Word) + 4#64 = 0x1f011c4#64 by decide] using this
  have t11 : HwS s11 s12 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i1c4
    have h16' : s11.regs.read 16#5 = off8 L := by simp [s11, r11, read_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 4#5), hs10r 16#5 (by decide), h16]
    have := hwStep_of_fetch (s := s11) hrun10 (fetchMem_of_loaded hload10 hf hd) (by intro h; cases h)
    rw [exec_add_shift s11 (by decide) (by decide) (by decide) 0, show s11.regs.read 4#5 = w4 by simp [s11, r11], h16',
        show (0 % 64) = 0 from rfl, BitVec.shiftLeft_zero] at this
    have ha : w4 + off8 L = w5 := by
      dsimp only [w4, w5]; rw [BitVec.add_assoc, off8_add_off8]; congr 2; rw [Nat.succ_mul]; omega
    rw [ha] at this; simpa only [s12, s11, r12, State.advancePC, setR, show (0x1f011c4#64 : Word) + 4#64 = 0x1f011c8#64 by decide] using this
  have t12 : HwS s12 s13 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i1c8
    have h16' : s12.regs.read 16#5 = off8 L := by simp [s12, r12, r11, read_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 5#5), read_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 4#5), hs10r 16#5 (by decide), h16]
    have := hwStep_of_fetch (s := s12) hrun10 (fetchMem_of_loaded hload10 hf hd) (by intro h; cases h)
    rw [exec_add_shift s12 (by decide) (by decide) (by decide) 0, show s12.regs.read 5#5 = w5 by simp [s12, r12], h16',
        show (0 % 64) = 0 from rfl, BitVec.shiftLeft_zero] at this
    have ha : w5 + off8 L = w6 := by
      dsimp only [w5, w6]; rw [BitVec.add_assoc, off8_add_off8]; congr 2
      have : (col + 1) * L + L = (col + 2) * L := by rw [← Nat.succ_mul]
      omega
    rw [ha] at this; simpa only [s13, s12, r13, State.advancePC, setR, show (0x1f011c8#64 : Word) + 4#64 = 0x1f011cc#64 by decide] using this
  have t13 : HwS s13 s14 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i1cc
    have h16' : s13.regs.read 16#5 = off8 L := by simp [s13, r13, r12, r11, read_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 6#5), read_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 5#5), read_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 4#5), hs10r 16#5 (by decide), h16]
    have := hwStep_of_fetch (s := s13) hrun10 (fetchMem_of_loaded hload10 hf hd) (by intro h; cases h)
    rw [exec_add_shift s13 (by decide) (by decide) (by decide) 0, show s13.regs.read 6#5 = w6 by simp [s13, r13], h16',
        show (0 % 64) = 0 from rfl, BitVec.shiftLeft_zero] at this
    have ha : w6 + off8 L = w7 := by
      dsimp only [w6, w7]; rw [BitVec.add_assoc, off8_add_off8]; congr 2
      have : (col + 2) * L + L = (col + 3) * L := by rw [← Nat.succ_mul]
      omega
    rw [ha] at this; simpa only [s14, s13, r14, State.advancePC, setR, show (0x1f011cc#64 : Word) + 4#64 = 0x1f011d0#64 by decide] using this
  have t14 : HwS s14 s15 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i1d0
    have h13' : s14.regs.read 13#5 = BitVec.ofNat 64 L := by
      simp [s14, r14, r13, r12, r11, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 7#5), read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 6#5), read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 5#5), read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 4#5), hs10r 13#5 (by decide), h13]
    have := hwStep_of_fetch (s := s14) hrun10 (fetchMem_of_loaded hload10 hf hd) (by intro h; cases h)
    rw [exec_sub_imm64 s14 (by decide) (by decide) 1#12, h13'] at this
    have hsub : BitVec.ofNat 64 L - (1#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 (L - 1) := by
      rw [show (1#12 : BitVec 12).zeroExtend 64 = 1#64 by decide]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : L < 2 ^ 64), Nat.mod_eq_of_lt (by omega : L - 1 < 2 ^ 64)]; omega
    rw [hsub] at this; simpa only [s15, s14, r15, State.advancePC, setR, show (0x1f011d0#64 : Word) + 4#64 = 0x1f011d4#64 by decide] using this
  have hS015 : Core.Steps HwS (InD DR) s s15 :=
    (((Core.Steps.step ⟨memDR_of 0x1f01188#64 hpc (by decide), hrun⟩ t0
      (.step ⟨memDR_of 0x1f0118c#64 rfl (by decide), hrun⟩ t1
      (.step ⟨memDR_of 0x1f01190#64 rfl (by decide), hrun⟩ t2
      (.step ⟨memDR_of 0x1f01194#64 rfl (by decide), hrun⟩ t3 hS45)))).trans
      (.step ⟨memDR_of 0x1f011a4#64 hpc5 (by decide), hrun5⟩ t5
      (.step ⟨memDR_of 0x1f011a8#64 rfl (by decide), hrun5⟩ t6
      (.step ⟨memDR_of 0x1f011ac#64 rfl (by decide), hrun5⟩ t7
      (.step ⟨memDR_of 0x1f011b0#64 rfl (by decide), hrun5⟩ t8 hS910))))).trans
      (.step ⟨memDR_of 0x1f011c0#64 hpc10 (by decide), hrun10⟩ t10
      (.step ⟨memDR_of 0x1f011c4#64 rfl (by decide), hrun10⟩ t11
      (.step ⟨memDR_of 0x1f011c8#64 rfl (by decide), hrun10⟩ t12
      (.step ⟨memDR_of 0x1f011cc#64 rfl (by decide), hrun10⟩ t13
      (.step ⟨memDR_of 0x1f011d0#64 rfl (by decide), hrun10⟩ t14 (.refl _)))))))
  refine ⟨s15, hS015, rfl, hrun10, by rw [show s15.mem = s10.mem from rfl, hmem10, hmem5],
    by rw [show s15.sp = s10.sp from rfl, hsp10, hsp5],
    fun j a1 a3 a4 a5 a6 a7 => by simp [s15, r15, r14, r13, r12, r11, read_write_ne _ a3, read_write_ne _ a7, read_write_ne _ a6, read_write_ne _ a5, read_write_ne _ a4, hs10r j a1],
    by simp [s15, r15],
    by simp [s15, r15, r14, r13, r12, r11, read_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 3#5), read_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 7#5), read_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 6#5), read_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 5#5), w4],
    by simp [s15, r15, r14, r13, r12, read_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 3#5), read_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 7#5), read_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 6#5), w5],
    by simp [s15, r15, r14, r13, read_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 3#5), read_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 7#5), w6],
    by simp [s15, r15, r14, read_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 3#5), w7],
    fun v a16 a17 a18 a19 a20 a21 a22 a23 => by
      simp [State.readVReg64, State.readVReg128, s15, s14, s13, s12, s11, hv10, s9, v9, v8, v7, v6, hv5, s4, v4, v3, v2, v1,
        vread64_write_ne _ a23, vread64_write_ne _ a22, vread64_write_ne _ a21, vread64_write_ne _ a20,
        vread64_write_ne _ a19, vread64_write_ne _ a18, vread64_write_ne _ a17, vread64_write_ne _ a16],
    by simp [State.readVReg64, State.readVReg128, s15, s14, s13, s12, s11, hv10, s9, v9, v8, v7, v6, vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 20#5)]; exact hs5b0,
    by simp [State.readVReg64, State.readVReg128, s15, s14, s13, s12, s11, hv10, s9, v9, v8, v7, v6, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 20#5)]; exact hs5b1,
    by simp [State.readVReg64, State.readVReg128, s15, s14, s13, s12, s11, hv10, s9, v9, v8, v7, v6, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 20#5)]; exact hs5b2,
    by simp [State.readVReg64, State.readVReg128, s15, s14, s13, s12, s11, hv10, s9, v9, v8, v7, v6, vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 20#5)]; exact hs5b3,
    by simp only [State.readVReg64, State.readVReg128, s15, s14, s13, s12, s11, hv10]; exact hs9y0,
    by simp only [State.readVReg64, State.readVReg128, s15, s14, s13, s12, s11, hv10]; exact hs9y1,
    by simp only [State.readVReg64, State.readVReg128, s15, s14, s13, s12, s11, hv10]; exact hs9y2,
    by simp only [State.readVReg64, State.readVReg128, s15, s14, s13, s12, s11, hv10]; exact hs9y3⟩

/-- 4-way forward step Part 1a (`0x1f011d4..0x1f01214`): load `u`, advance `x0`, compute & store `tv0..tv3` into `tmp`. -/
private theorem opt_ind_fwd_p1a {Z : Word → Prop} {x22 x23 : Word} {p : IndirectPtrs} {lines L col row : Nat}
    {s : State} {a b0 b1 b2 b3 u0 u1 u2 u3 : Word}
    (_hL : 2 ≤ L) (_hlines : 4 ≤ lines) (_hn32 : lines * L < 2 ^ 32)
    (hcol : col + 3 < lines) (hrow1 : 1 ≤ row) (hrow2 : row < L)
    (hpc : s.pc = 0x1f011d4#64) (hrun : s.status = .Running)
    (hload : solveIndirectOptCode.LoadedA s.mem)
    (hfm : IndirectFastMemOk Z x22 x23 p (lines * L) s.mem)
    (h0 : s.regs.read 0#5 = off8 ((row - 1) * lines + col))
    (h4 : s.regs.read 4#5 = p.tmp + off8 (col * L + row))
    (h5 : s.regs.read 5#5 = p.tmp + off8 ((col + 1) * L + row))
    (h6 : s.regs.read 6#5 = p.tmp + off8 ((col + 2) * L + row))
    (h7 : s.regs.read 7#5 = p.tmp + off8 ((col + 3) * L + row))
    (h15 : s.regs.read 15#5 = off8 lines) (h27 : s.regs.read 27#5 = p.u)
    (hd9 : s.readVReg64 9#5 = a)
    (hd16 : s.readVReg64 16#5 = b0) (hd17 : s.readVReg64 17#5 = b1)
    (hd18 : s.readVReg64 18#5 = b2) (hd19 : s.readVReg64 19#5 = b3)
    (hU0 : s.mem.read64 (p.u + off8 ((row - 1) * lines + col)) = u0)
    (hU1 : s.mem.read64 (p.u + off8 ((row - 1) * lines + col + 1)) = u1)
    (hU2 : s.mem.read64 (p.u + off8 ((row - 1) * lines + col + 2)) = u2)
    (hU3 : s.mem.read64 (p.u + off8 ((row - 1) * lines + col + 3)) = u3) :
    let tv0 := fpMul64 b0 (fpMul64 u0 a); let tv1 := fpMul64 b1 (fpMul64 u1 a)
    let tv2 := fpMul64 b2 (fpMul64 u2 a); let tv3 := fpMul64 b3 (fpMul64 u3 a)
    let m' := (((s.mem.write64 (p.tmp + off8 (col * L + row)) tv0).write64
        (p.tmp + off8 ((col + 1) * L + row)) tv1).write64
        (p.tmp + off8 ((col + 2) * L + row)) tv2).write64
        (p.tmp + off8 ((col + 3) * L + row)) tv3
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.pc = 0x1f01214#64 ∧ s'.status = .Running ∧
      s'.mem = m' ∧ s'.sp = s.sp ∧
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 → j ≠ 7#5 → s'.regs.read j = s.regs.read j) ∧
      s'.regs.read 0#5 = off8 (row * lines + col) ∧
      s'.regs.read 4#5 = p.tmp + off8 (col * L + row + 1) ∧
      s'.regs.read 5#5 = p.tmp + off8 ((col + 1) * L + row + 1) ∧
      s'.regs.read 6#5 = p.tmp + off8 ((col + 2) * L + row + 1) ∧
      s'.regs.read 7#5 = p.tmp + off8 ((col + 3) * L + row + 1) ∧
      (∀ v : BitVec 5, v ≠ 4#5 → v ≠ 5#5 → v ≠ 6#5 → v ≠ 7#5 →
        v ≠ 16#5 → v ≠ 17#5 → v ≠ 18#5 → v ≠ 19#5 → s'.readVReg64 v = s.readVReg64 v) ∧
      s'.readVReg64 16#5 = tv0 ∧ s'.readVReg64 17#5 = tv1 ∧ s'.readVReg64 18#5 = tv2 ∧ s'.readVReg64 19#5 = tv3 := by
  have i1d4 : (solveIndirectOptCode.fetch 0x1f011d4#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 27#5) (.gpr 0#5) .LSL 0) := rfl
  have i1d8 : (solveIndirectOptCode.fetch 0x1f011d8#64).bind Arm64.decode = some (.ldpSimd .D64 4#5 5#5 (.Offset (.gpr 1#5) 0#64)) := rfl
  have i1dc : (solveIndirectOptCode.fetch 0x1f011dc#64).bind Arm64.decode = some (.ldpSimd .D64 6#5 7#5 (.Offset (.gpr 1#5) 16#64)) := rfl
  have i1e0 : (solveIndirectOptCode.fetch 0x1f011e0#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 15#5) .LSL 0) := rfl
  have i1e4 : (solveIndirectOptCode.fetch 0x1f011e4#64).bind Arm64.decode = some (.fpDataProc2 1#2 9#5 0#4 4#5 4#5) := rfl
  have i1e8 : (solveIndirectOptCode.fetch 0x1f011e8#64).bind Arm64.decode = some (.fpDataProc2 1#2 9#5 0#4 5#5 5#5) := rfl
  have i1ec : (solveIndirectOptCode.fetch 0x1f011ec#64).bind Arm64.decode = some (.fpDataProc2 1#2 9#5 0#4 6#5 6#5) := rfl
  have i1f0 : (solveIndirectOptCode.fetch 0x1f011f0#64).bind Arm64.decode = some (.fpDataProc2 1#2 9#5 0#4 7#5 7#5) := rfl
  have i1f4 : (solveIndirectOptCode.fetch 0x1f011f4#64).bind Arm64.decode = some (.fpDataProc2 1#2 4#5 0#4 16#5 16#5) := rfl
  have i1f8 : (solveIndirectOptCode.fetch 0x1f011f8#64).bind Arm64.decode = some (.fpDataProc2 1#2 5#5 0#4 17#5 17#5) := rfl
  have i1fc : (solveIndirectOptCode.fetch 0x1f011fc#64).bind Arm64.decode = some (.fpDataProc2 1#2 6#5 0#4 18#5 18#5) := rfl
  have i200 : (solveIndirectOptCode.fetch 0x1f01200#64).bind Arm64.decode = some (.fpDataProc2 1#2 7#5 0#4 19#5 19#5) := rfl
  have i204 : (solveIndirectOptCode.fetch 0x1f01204#64).bind Arm64.decode = some (.strSimd .D64 16#5 (.PostIndex (.gpr 4#5) 8#64)) := rfl
  have i208 : (solveIndirectOptCode.fetch 0x1f01208#64).bind Arm64.decode = some (.strSimd .D64 17#5 (.PostIndex (.gpr 5#5) 8#64)) := rfl
  have i20c : (solveIndirectOptCode.fetch 0x1f0120c#64).bind Arm64.decode = some (.strSimd .D64 18#5 (.PostIndex (.gpr 6#5) 8#64)) := rfl
  have i210 : (solveIndirectOptCode.fetch 0x1f01210#64).bind Arm64.decode = some (.strSimd .D64 19#5 (.PostIndex (.gpr 7#5) 8#64)) := rfl
  have hrowPrevLt : (row - 1) * lines + col + 3 < lines * L := by
    have h1 : (row - 1) * lines + lines = row * lines := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hrow1]
    have h2 : row * lines ≤ L * lines := Nat.mul_le_mul_right lines (by omega)
    rw [Nat.mul_comm lines L]; omega
  have htmpLt : ∀ k ≤ 3, (col + k) * L + row < lines * L := fun k hk => by
    have h1 : (col + k) * L + L = (col + k + 1) * L := by rw [Nat.succ_mul]
    have h2 : (col + k + 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega)
    omega
  obtain ⟨s1, hS01, hpc1, hrun1, hmem1, hsp1, hregs1, hv1⟩ :=
    step_ind_ldp4 (s := s) (pc := 0x1f011d4#64) (next := 0x1f011e0#64) (base := p.u) (baseReg := 27#5)
      (dA := 4#5) (dB := 5#5) (dC := 6#5) (dD := 7#5) (idx := (row - 1) * lines + col) (by decide) (by decide)
      (by decide) (by decide) (by decide) i1d4 i1d8 i1dc hpc hrun hload h27 h0
      (hfm.rdU _ (by omega)) (hfm.rdU _ (by omega)) (hfm.rdU _ (by omega)) (hfm.rdU _ (by omega))
  let r2 := s1.regs.write 0#5 (off8 (row * lines + col))
  let s2 : State := { s1 with pc := 0x1f011e4#64, regs := r2 }
  have t1 : HwS s1 s2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i1e0
    have h0' : s1.regs.read 0#5 = off8 ((row - 1) * lines + col) := by simp [hregs1, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), h0]
    have h15' : s1.regs.read 15#5 = off8 lines := by simp [hregs1, read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 1#5), h15]
    have := hwStep_of_fetch (s := s1) hrun1 (fetchMem_of_loaded (hmem1 ▸ hload) (hpc1 ▸ hf) hd) (by intro h; cases h)
    rw [exec_add_shift s1 (by decide) (by decide) (by decide) 0, h0', h15', show (0 % 64) = 0 from rfl, BitVec.shiftLeft_zero, off8_add_off8] at this
    have hidx : (row - 1) * lines + col + lines = row * lines + col := by
      have : (row - 1) * lines + lines = row * lines := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hrow1]
      omega
    rw [hidx] at this; simpa only [s2, r2, hpc1, State.advancePC, setR, show (0x1f011e0#64 : Word) + 4#64 = 0x1f011e4#64 by decide] using this
  let ua0 := fpMul64 u0 a; let ua1 := fpMul64 u1 a; let ua2 := fpMul64 u2 a; let ua3 := fpMul64 u3 a
  let tv0 := fpMul64 b0 ua0; let tv1 := fpMul64 b1 ua1; let tv2 := fpMul64 b2 ua2; let tv3 := fpMul64 b3 ua3
  have hs2v : ∀ v : BitVec 5, v ≠ 4#5 → v ≠ 5#5 → v ≠ 6#5 → v ≠ 7#5 → s2.readVReg64 v = s.readVReg64 v := fun v a4 a5 a6 a7 => by
    simp [State.readVReg64, State.readVReg128, s2, hv1, vread64_write_ne _ a7, vread64_write_ne _ a6, vread64_write_ne _ a5, vread64_write_ne _ a4]
  let f3 := s2.fpsr ||| evalFp2OpFlags64 0#4 u0 a; let v3 := s2.vregs.write 4#5 (ua0.zeroExtend 128)
  let s3 : State := { s2 with pc := 0x1f011e8#64, vregs := v3, fpsr := f3 }
  let f4 := f3 ||| evalFp2OpFlags64 0#4 u1 a; let v4 := v3.write 5#5 (ua1.zeroExtend 128)
  let s4 : State := { s3 with pc := 0x1f011ec#64, vregs := v4, fpsr := f4 }
  let f5 := f4 ||| evalFp2OpFlags64 0#4 u2 a; let v5 := v4.write 6#5 (ua2.zeroExtend 128)
  let s5 : State := { s4 with pc := 0x1f011f0#64, vregs := v5, fpsr := f5 }
  let f6 := f5 ||| evalFp2OpFlags64 0#4 u3 a; let v6 := v5.write 7#5 (ua3.zeroExtend 128)
  let s6 : State := { s5 with pc := 0x1f011f4#64, vregs := v6, fpsr := f6 }
  let f7 := f6 ||| evalFp2OpFlags64 0#4 b0 ua0; let v7 := v6.write 16#5 (tv0.zeroExtend 128)
  let s7 : State := { s6 with pc := 0x1f011f8#64, vregs := v7, fpsr := f7 }
  let f8 := f7 ||| evalFp2OpFlags64 0#4 b1 ua1; let v8 := v7.write 17#5 (tv1.zeroExtend 128)
  let s8 : State := { s7 with pc := 0x1f011fc#64, vregs := v8, fpsr := f8 }
  let f9 := f8 ||| evalFp2OpFlags64 0#4 b2 ua2; let v9 := v8.write 18#5 (tv2.zeroExtend 128)
  let s9 : State := { s8 with pc := 0x1f01200#64, vregs := v9, fpsr := f9 }
  let f10 := f9 ||| evalFp2OpFlags64 0#4 b3 ua3; let v10 := v9.write 19#5 (tv3.zeroExtend 128)
  let s10 : State := { s9 with pc := 0x1f01204#64, vregs := v10, fpsr := f10 }
  have t2 : HwS s2 s3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i1e4
    have := hwStep_of_fetch (s := s2) hrun1 (fetchMem_of_loaded (hmem1 ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_fmul64, show s2.readVReg64 4#5 = u0 by simp [State.readVReg64, State.readVReg128, s2, hv1, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 7#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 5#5), vread64_write_eq, hU0],
        hs2v 9#5 (by decide) (by decide) (by decide) (by decide), hd9] at this
    simpa only [s3, s2, v3, f3, ua0, State.advancePC, State.orFpsr, setD, show (0x1f011e4#64 : Word) + 4#64 = 0x1f011e8#64 by decide] using this
  have t3 : HwS s3 s4 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i1e8
    have := hwStep_of_fetch (s := s3) hrun1 (fetchMem_of_loaded (hmem1 ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_fmul64, show s3.readVReg64 5#5 = u1 by simp [State.readVReg64, State.readVReg128, s3, v3, s2, hv1, vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 4#5), vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 7#5), vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 6#5), vread64_write_eq, hU1],
        show s3.readVReg64 9#5 = a by simp [State.readVReg64, State.readVReg128, s3, v3, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 4#5)]; exact (hs2v 9#5 (by decide) (by decide) (by decide) (by decide)).trans hd9] at this
    simpa only [s4, s3, v4, f4, ua1, State.advancePC, State.orFpsr, setD, show (0x1f011e8#64 : Word) + 4#64 = 0x1f011ec#64 by decide] using this
  have t4 : HwS s4 s5 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i1ec
    have := hwStep_of_fetch (s := s4) hrun1 (fetchMem_of_loaded (hmem1 ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_fmul64, show s4.readVReg64 6#5 = u2 by simp [State.readVReg64, State.readVReg128, s4, v4, v3, s2, hv1, vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 4#5), vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 7#5), vread64_write_eq, hU2],
        show s4.readVReg64 9#5 = a by simp [State.readVReg64, State.readVReg128, s4, v4, v3, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 4#5)]; exact (hs2v 9#5 (by decide) (by decide) (by decide) (by decide)).trans hd9] at this
    simpa only [s5, s4, v5, f5, ua2, State.advancePC, State.orFpsr, setD, show (0x1f011ec#64 : Word) + 4#64 = 0x1f011f0#64 by decide] using this
  have t5 : HwS s5 s6 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i1f0
    have := hwStep_of_fetch (s := s5) hrun1 (fetchMem_of_loaded (hmem1 ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_fmul64, show s5.readVReg64 7#5 = u3 by simp [State.readVReg64, State.readVReg128, s5, v5, v4, v3, s2, hv1, vread64_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 4#5), vread64_write_eq, hU3],
        show s5.readVReg64 9#5 = a by simp [State.readVReg64, State.readVReg128, s5, v5, v4, v3, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 4#5)]; exact (hs2v 9#5 (by decide) (by decide) (by decide) (by decide)).trans hd9] at this
    simpa only [s6, s5, v6, f6, ua3, State.advancePC, State.orFpsr, setD, show (0x1f011f0#64 : Word) + 4#64 = 0x1f011f4#64 by decide] using this
  have hs6v : ∀ v : BitVec 5, v ≠ 4#5 → v ≠ 5#5 → v ≠ 6#5 → v ≠ 7#5 → s6.readVReg64 v = s.readVReg64 v := fun v a4 a5 a6 a7 => by
    simp [State.readVReg64, State.readVReg128, s6, v6, v5, v4, v3, vread64_write_ne _ a7, vread64_write_ne _ a6, vread64_write_ne _ a5, vread64_write_ne _ a4]; exact hs2v v a4 a5 a6 a7
  have t6 : HwS s6 s7 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i1f4
    have := hwStep_of_fetch (s := s6) hrun1 (fetchMem_of_loaded (hmem1 ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_fmul64, hs6v 16#5 (by decide) (by decide) (by decide) (by decide), hd16,
        show s6.readVReg64 4#5 = ua0 by simp [State.readVReg64, State.readVReg128, s6, v6, v5, v4, v3, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 7#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 5#5), vread64_write_eq]] at this
    simpa only [s7, s6, v7, f7, tv0, State.advancePC, State.orFpsr, setD, show (0x1f011f4#64 : Word) + 4#64 = 0x1f011f8#64 by decide] using this
  have t7 : HwS s7 s8 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i1f8
    have := hwStep_of_fetch (s := s7) hrun1 (fetchMem_of_loaded (hmem1 ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_fmul64, show s7.readVReg64 17#5 = b1 by simp [State.readVReg64, State.readVReg128, s7, v7, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 16#5)]; exact (hs6v 17#5 (by decide) (by decide) (by decide) (by decide)).trans hd17,
        show s7.readVReg64 5#5 = ua1 by simp [State.readVReg64, State.readVReg128, s7, v7, v6, v5, v4, vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 16#5), vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 7#5), vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 6#5), vread64_write_eq]] at this
    simpa only [s8, s7, v8, f8, tv1, State.advancePC, State.orFpsr, setD, show (0x1f011f8#64 : Word) + 4#64 = 0x1f011fc#64 by decide] using this
  have t8 : HwS s8 s9 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i1fc
    have := hwStep_of_fetch (s := s8) hrun1 (fetchMem_of_loaded (hmem1 ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_fmul64, show s8.readVReg64 18#5 = b2 by simp [State.readVReg64, State.readVReg128, s8, v8, v7, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 16#5)]; exact (hs6v 18#5 (by decide) (by decide) (by decide) (by decide)).trans hd18,
        show s8.readVReg64 6#5 = ua2 by simp [State.readVReg64, State.readVReg128, s8, v8, v7, v6, v5, vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 16#5), vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 7#5), vread64_write_eq]] at this
    simpa only [s9, s8, v9, f9, tv2, State.advancePC, State.orFpsr, setD, show (0x1f011fc#64 : Word) + 4#64 = 0x1f01200#64 by decide] using this
  have t9 : HwS s9 s10 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i200
    have := hwStep_of_fetch (s := s9) hrun1 (fetchMem_of_loaded (hmem1 ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_fmul64, show s9.readVReg64 19#5 = b3 by simp [State.readVReg64, State.readVReg128, s9, v9, v8, v7, vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 16#5)]; exact (hs6v 19#5 (by decide) (by decide) (by decide) (by decide)).trans hd19,
        show s9.readVReg64 7#5 = ua3 by simp [State.readVReg64, State.readVReg128, s9, v9, v8, v7, v6, vread64_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 16#5), vread64_write_eq]] at this
    simpa only [s10, s9, v10, f10, tv3, State.advancePC, State.orFpsr, setD, show (0x1f01200#64 : Word) + 4#64 = 0x1f01204#64 by decide] using this
  -- 1204..1214: 4 post-indexed stores into tmp
  let m1 := s.mem.write64 (p.tmp + off8 (col * L + row)) tv0
  let m2 := m1.write64 (p.tmp + off8 ((col + 1) * L + row)) tv1
  let m3 := m2.write64 (p.tmp + off8 ((col + 2) * L + row)) tv2
  let m4 := m3.write64 (p.tmp + off8 ((col + 3) * L + row)) tv3
  let r11 := r2.write 4#5 (p.tmp + off8 (col * L + row + 1))
  let r12 := r11.write 5#5 (p.tmp + off8 ((col + 1) * L + row + 1))
  let r13 := r12.write 6#5 (p.tmp + off8 ((col + 2) * L + row + 1))
  let r14 := r13.write 7#5 (p.tmp + off8 ((col + 3) * L + row + 1))
  let s11 : State := { s10 with pc := 0x1f01208#64, regs := r11, mem := m1 }
  let s12 : State := { s11 with pc := 0x1f0120c#64, regs := r12, mem := m2 }
  let s13 : State := { s12 with pc := 0x1f01210#64, regs := r13, mem := m3 }
  let s14 : State := { s13 with pc := 0x1f01214#64, regs := r14, mem := m4 }
  have hcw0 : s.mem.canWrite (p.tmp + off8 (col * L + row)) 8 = true := hfm.wrTmp _ (by omega) (htmpLt 0 (by omega))
  have hcw1 : m1.canWrite (p.tmp + off8 ((col + 1) * L + row)) 8 = true := canWrite_write64 (hfm.wrTmp _ (by omega) (htmpLt 1 (by omega)))
  have hcw2 : m2.canWrite (p.tmp + off8 ((col + 2) * L + row)) 8 = true := canWrite_write64 (canWrite_write64 (hfm.wrTmp _ (by omega) (htmpLt 2 (by omega))))
  have hcw3 : m3.canWrite (p.tmp + off8 ((col + 3) * L + row)) 8 = true := canWrite_write64 (canWrite_write64 (canWrite_write64 (hfm.wrTmp _ (by omega) (htmpLt 3 (by omega)))))
  have hld1 : solveIndirectOptCode.LoadedA m1 := loadedA_write64 hload hcw0
  have hld2 : solveIndirectOptCode.LoadedA m2 := loadedA_write64 hld1 hcw1
  have hld3 : solveIndirectOptCode.LoadedA m3 := loadedA_write64 hld2 hcw2
  have hs10r : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → s10.regs.read j = s.regs.read j := fun j a0 a1 => by
    simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, r2, hregs1, read_write_ne _ a0, read_write_ne _ a1]
  have hs10d16 : s10.readVReg64 16#5 = tv0 := by simp [State.readVReg64, State.readVReg128, s10, v10, v9, v8, v7, vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 17#5), vread64_write_eq]
  have hs10d17 : s10.readVReg64 17#5 = tv1 := by simp [State.readVReg64, State.readVReg128, s10, v10, v9, v8, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 18#5), vread64_write_eq]
  have hs10d18 : s10.readVReg64 18#5 = tv2 := by simp [State.readVReg64, State.readVReg128, s10, v10, v9, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 19#5), vread64_write_eq]
  have hs10d19 : s10.readVReg64 19#5 = tv3 := by simp [State.readVReg64, State.readVReg128, s10, v10, vread64_write_eq]
  have t10 : HwS s10 s11 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i204
    have hr4 : s10.regs.read 4#5 = p.tmp + off8 (col * L + row) := (hs10r 4#5 (by decide) (by decide)).trans h4
    have := hwStep_of_fetch (s := s10) hrun1 (fetchMem_of_loaded (hmem1 ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_str_d_post s10 16#5 (by decide) 8#64 (by rw [hr4, show s10.mem = s.mem from hmem1]; exact hcw0), hr4, hs10d16, show s10.mem = s.mem from hmem1, BitVec.add_assoc, off8_add8] at this
    simpa only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, r11, m1, State.advancePC, State.setMem, setR, show (0x1f01204#64 : Word) + 4#64 = 0x1f01208#64 by decide] using this
  have t11 : HwS s11 s12 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i208
    have hr5 : s11.regs.read 5#5 = p.tmp + off8 ((col + 1) * L + row) := by simp [s11, r11, read_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 4#5)]; exact (hs10r 5#5 (by decide) (by decide)).trans h5
    have := hwStep_of_fetch (s := s11) hrun1 (fetchMem_of_loaded hld1 hf hd) (by intro h; cases h)
    rw [exec_str_d_post s11 17#5 (by decide) 8#64 (by rw [hr5]; exact hcw1), hr5, show s11.readVReg64 17#5 = tv1 from hs10d17, BitVec.add_assoc, off8_add8] at this
    simpa only [s12, s11, r12, m2, State.advancePC, State.setMem, setR, show (0x1f01208#64 : Word) + 4#64 = 0x1f0120c#64 by decide] using this
  have t12 : HwS s12 s13 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i20c
    have hr6 : s12.regs.read 6#5 = p.tmp + off8 ((col + 2) * L + row) := by simp [s12, r12, r11, read_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 5#5), read_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 4#5)]; exact (hs10r 6#5 (by decide) (by decide)).trans h6
    have := hwStep_of_fetch (s := s12) hrun1 (fetchMem_of_loaded hld2 hf hd) (by intro h; cases h)
    rw [exec_str_d_post s12 18#5 (by decide) 8#64 (by rw [hr6]; exact hcw2), hr6, show s12.readVReg64 18#5 = tv2 from hs10d18, BitVec.add_assoc, off8_add8] at this
    simpa only [s13, s12, r13, m3, State.advancePC, State.setMem, setR, show (0x1f0120c#64 : Word) + 4#64 = 0x1f01210#64 by decide] using this
  have t13 : HwS s13 s14 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i210
    have hr7 : s13.regs.read 7#5 = p.tmp + off8 ((col + 3) * L + row) := by simp [s13, r13, r12, r11, read_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 6#5), read_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 5#5), read_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 4#5)]; exact (hs10r 7#5 (by decide) (by decide)).trans h7
    have := hwStep_of_fetch (s := s13) hrun1 (fetchMem_of_loaded hld3 hf hd) (by intro h; cases h)
    rw [exec_str_d_post s13 19#5 (by decide) 8#64 (by rw [hr7]; exact hcw3), hr7, show s13.readVReg64 19#5 = tv3 from hs10d19, BitVec.add_assoc, off8_add8] at this
    simpa only [s14, s13, r14, m4, State.advancePC, State.setMem, setR, show (0x1f01210#64 : Word) + 4#64 = 0x1f01214#64 by decide] using this
  have hS014 : Core.Steps HwS (InD DR) s s14 :=
    hS01.trans (.step ⟨memDR_of 0x1f011e0#64 hpc1 (by decide), hrun1⟩ t1
    (.step ⟨memDR_of 0x1f011e4#64 rfl (by decide), hrun1⟩ t2
    (.step ⟨memDR_of 0x1f011e8#64 rfl (by decide), hrun1⟩ t3
    (.step ⟨memDR_of 0x1f011ec#64 rfl (by decide), hrun1⟩ t4
    (.step ⟨memDR_of 0x1f011f0#64 rfl (by decide), hrun1⟩ t5
    (.step ⟨memDR_of 0x1f011f4#64 rfl (by decide), hrun1⟩ t6
    (.step ⟨memDR_of 0x1f011f8#64 rfl (by decide), hrun1⟩ t7
    (.step ⟨memDR_of 0x1f011fc#64 rfl (by decide), hrun1⟩ t8
    (.step ⟨memDR_of 0x1f01200#64 rfl (by decide), hrun1⟩ t9
    (.step ⟨memDR_of 0x1f01204#64 rfl (by decide), hrun1⟩ t10
    (.step ⟨memDR_of 0x1f01208#64 rfl (by decide), hrun1⟩ t11
    (.step ⟨memDR_of 0x1f0120c#64 rfl (by decide), hrun1⟩ t12
    (.step ⟨memDR_of 0x1f01210#64 rfl (by decide), hrun1⟩ t13 (.refl _))))))))))))))
  refine ⟨s14, hS014, rfl, hrun1, rfl, hsp1,
    fun j a0 a1 a4 a5 a6 a7 => by simp [s14, r14, r13, r12, r11, read_write_ne _ a7, read_write_ne _ a6, read_write_ne _ a5, read_write_ne _ a4]; exact hs10r j a0 a1,
    by simp [s14, r14, r13, r12, r11, r2, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 7#5), read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 6#5), read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 5#5), read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 4#5)],
    by simp [s14, r14, r13, r12, r11, read_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 7#5), read_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 6#5), read_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 5#5)],
    by simp [s14, r14, r13, r12, read_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 7#5), read_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 6#5)],
    by simp [s14, r14, r13, read_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 7#5)],
    by simp [s14, r14],
    fun v a4 a5 a6 a7 a16 a17 a18 a19 => by
      simp [State.readVReg64, State.readVReg128, s14, s13, s12, s11, s10, v10, v9, v8, v7, vread64_write_ne _ a19, vread64_write_ne _ a18, vread64_write_ne _ a17, vread64_write_ne _ a16]
      exact hs6v v a4 a5 a6 a7,
    hs10d16, hs10d17, hs10d18, hs10d19⟩

/-- 4-way forward step Part 1b (`0x1f01214..0x1f0124c`): load `d` and `l`, compute `sub0..3` and `den0..3`. -/
private theorem opt_ind_fwd_p1b {Z : Word → Prop} {x22 x23 : Word} {p : IndirectPtrs} {lines L col row : Nat}
    {s : State} {a b tv0 tv1 tv2 tv3 d0 d1 d2 d3 l0 l1 l2 l3 : Word}
    (_hL : 2 ≤ L) (_hlines : 4 ≤ lines) (_hn32 : lines * L < 2 ^ 32)
    (hcol : col + 3 < lines) (hrow : row < L)
    (hpc : s.pc = 0x1f01214#64) (hrun : s.status = .Running)
    (hload : solveIndirectOptCode.LoadedA s.mem)
    (hfm : IndirectFastMemOk Z x22 x23 p (lines * L) s.mem)
    (h0 : s.regs.read 0#5 = off8 (row * lines + col))
    (h25 : s.regs.read 25#5 = p.l) (h26 : s.regs.read 26#5 = p.d)
    (hd8 : s.readVReg64 8#5 = b) (hd9 : s.readVReg64 9#5 = a)
    (hd16 : s.readVReg64 16#5 = tv0) (hd17 : s.readVReg64 17#5 = tv1)
    (hd18 : s.readVReg64 18#5 = tv2) (hd19 : s.readVReg64 19#5 = tv3)
    (hD0 : s.mem.read64 (p.d + off8 (row * lines + col)) = d0)
    (hD1 : s.mem.read64 (p.d + off8 (row * lines + col + 1)) = d1)
    (hD2 : s.mem.read64 (p.d + off8 (row * lines + col + 2)) = d2)
    (hD3 : s.mem.read64 (p.d + off8 (row * lines + col + 3)) = d3)
    (hL0 : s.mem.read64 (p.l + off8 (row * lines + col)) = l0)
    (hL1 : s.mem.read64 (p.l + off8 (row * lines + col + 1)) = l1)
    (hL2 : s.mem.read64 (p.l + off8 (row * lines + col + 2)) = l2)
    (hL3 : s.mem.read64 (p.l + off8 (row * lines + col + 3)) = l3) :
    let den0 : Word := (fp3Op fpFormat64 false false a (fp3Op fpFormat64 false true tv0 l0 d0).1 b).1
    let den1 : Word := (fp3Op fpFormat64 false false a (fp3Op fpFormat64 false true tv1 l1 d1).1 b).1
    let den2 : Word := (fp3Op fpFormat64 false false a (fp3Op fpFormat64 false true tv2 l2 d2).1 b).1
    let den3 : Word := (fp3Op fpFormat64 false false a (fp3Op fpFormat64 false true tv3 l3 d3).1 b).1
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.pc = 0x1f0124c#64 ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧
      (∀ j : BitVec 5, j ≠ 1#5 → s'.regs.read j = s.regs.read j) ∧
      (∀ v : BitVec 5, v ≠ 16#5 → v ≠ 17#5 → v ≠ 18#5 → v ≠ 19#5 →
        v ≠ 24#5 → v ≠ 25#5 → v ≠ 26#5 → v ≠ 27#5 →
        v ≠ 28#5 → v ≠ 29#5 → v ≠ 30#5 → v ≠ 31#5 → s'.readVReg64 v = s.readVReg64 v) ∧
      s'.readVReg64 16#5 = den0 ∧ s'.readVReg64 17#5 = den1 ∧ s'.readVReg64 18#5 = den2 ∧ s'.readVReg64 19#5 = den3 ∧
      s'.readVReg64 28#5 = l0 ∧ s'.readVReg64 29#5 = l1 ∧ s'.readVReg64 30#5 = l2 ∧ s'.readVReg64 31#5 = l3 := by
  have i214 : (solveIndirectOptCode.fetch 0x1f01214#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 26#5) (.gpr 0#5) .LSL 0) := rfl
  have i218 : (solveIndirectOptCode.fetch 0x1f01218#64).bind Arm64.decode = some (.ldpSimd .D64 24#5 25#5 (.Offset (.gpr 1#5) 0#64)) := rfl
  have i21c : (solveIndirectOptCode.fetch 0x1f0121c#64).bind Arm64.decode = some (.ldpSimd .D64 26#5 27#5 (.Offset (.gpr 1#5) 16#64)) := rfl
  have i220 : (solveIndirectOptCode.fetch 0x1f01220#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 25#5) (.gpr 0#5) .LSL 0) := rfl
  have i224 : (solveIndirectOptCode.fetch 0x1f01224#64).bind Arm64.decode = some (.ldpSimd .D64 28#5 29#5 (.Offset (.gpr 1#5) 0#64)) := rfl
  have i228 : (solveIndirectOptCode.fetch 0x1f01228#64).bind Arm64.decode = some (.ldpSimd .D64 30#5 31#5 (.Offset (.gpr 1#5) 16#64)) := rfl
  have i22c : (solveIndirectOptCode.fetch 0x1f0122c#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 28#5 true 24#5 16#5 16#5) := rfl
  have i230 : (solveIndirectOptCode.fetch 0x1f01230#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 29#5 true 25#5 17#5 17#5) := rfl
  have i234 : (solveIndirectOptCode.fetch 0x1f01234#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 30#5 true 26#5 18#5 18#5) := rfl
  have i238 : (solveIndirectOptCode.fetch 0x1f01238#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 31#5 true 27#5 19#5 19#5) := rfl
  have i23c : (solveIndirectOptCode.fetch 0x1f0123c#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 16#5 false 8#5 9#5 16#5) := rfl
  have i240 : (solveIndirectOptCode.fetch 0x1f01240#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 17#5 false 8#5 9#5 17#5) := rfl
  have i244 : (solveIndirectOptCode.fetch 0x1f01244#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 18#5 false 8#5 9#5 18#5) := rfl
  have i248 : (solveIndirectOptCode.fetch 0x1f01248#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 19#5 false 8#5 9#5 19#5) := rfl
  have hrowLt : row * lines + col + 3 < lines * L := by
    have h1 : row * lines + lines = (row + 1) * lines := by rw [Nat.succ_mul]
    have h2 : (row + 1) * lines ≤ L * lines := Nat.mul_le_mul_right lines (by omega)
    rw [Nat.mul_comm lines L]; omega
  obtain ⟨s1, hS01, hpc1, hrun1, hmem1, hsp1, hregs1, hv1⟩ :=
    step_ind_ldp4 (s := s) (pc := 0x1f01214#64) (next := 0x1f01220#64) (base := p.d) (baseReg := 26#5)
      (dA := 24#5) (dB := 25#5) (dC := 26#5) (dD := 27#5) (idx := row * lines + col) (by decide) (by decide)
      (by decide) (by decide) (by decide) i214 i218 i21c hpc hrun hload h26 h0
      (hfm.rdD _ (by omega)) (hfm.rdD _ (by omega)) (hfm.rdD _ (by omega)) (hfm.rdD _ (by omega))
  obtain ⟨s2, hS12, hpc2, hrun2, hmem2, hsp2, hregs2, hv2⟩ :=
    step_ind_ldp4 (s := s1) (pc := 0x1f01220#64) (next := 0x1f0122c#64) (base := p.l) (baseReg := 25#5)
      (dA := 28#5) (dB := 29#5) (dC := 30#5) (dD := 31#5) (idx := row * lines + col) (by decide) (by decide)
      (by decide) (by decide) (by decide) i220 i224 i228 hpc1 hrun1 (hmem1 ▸ hload)
      (by simp [hregs1, read_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 1#5), h25])
      (by simp [hregs1, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), h0])
      (hmem1 ▸ hfm.rdL _ (by omega)) (hmem1 ▸ hfm.rdL _ (by omega)) (hmem1 ▸ hfm.rdL _ (by omega)) (hmem1 ▸ hfm.rdL _ (by omega))
  have hs2v : ∀ v : BitVec 5, v ≠ 24#5 → v ≠ 25#5 → v ≠ 26#5 → v ≠ 27#5 →
      v ≠ 28#5 → v ≠ 29#5 → v ≠ 30#5 → v ≠ 31#5 → s2.readVReg64 v = s.readVReg64 v := fun v a24 a25 a26 a27 a28 a29 a30 a31 => by
    simp [State.readVReg64, State.readVReg128, hv2, hv1,
      vread64_write_ne _ a31, vread64_write_ne _ a30, vread64_write_ne _ a29, vread64_write_ne _ a28,
      vread64_write_ne _ a27, vread64_write_ne _ a26, vread64_write_ne _ a25, vread64_write_ne _ a24]
  have hs2l0 : s2.readVReg64 28#5 = l0 := by simp [State.readVReg64, State.readVReg128, hv2, hmem1, vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 29#5), vread64_write_eq, hL0]
  have hs2l1 : s2.readVReg64 29#5 = l1 := by simp [State.readVReg64, State.readVReg128, hv2, hmem1, vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 30#5), vread64_write_eq, hL1]
  have hs2l2 : s2.readVReg64 30#5 = l2 := by simp [State.readVReg64, State.readVReg128, hv2, hmem1, vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 31#5), vread64_write_eq, hL2]
  have hs2l3 : s2.readVReg64 31#5 = l3 := by simp [State.readVReg64, State.readVReg128, hv2, hmem1, vread64_write_eq, hL3]
  have hs2d0 : s2.readVReg64 24#5 = d0 := by simp [State.readVReg64, State.readVReg128, hv2, hv1, vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 28#5), vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 27#5), vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 26#5), vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 25#5), vread64_write_eq, hD0]
  have hs2d1 : s2.readVReg64 25#5 = d1 := by simp [State.readVReg64, State.readVReg128, hv2, hv1, vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 28#5), vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 27#5), vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 26#5), vread64_write_eq, hD1]
  have hs2d2 : s2.readVReg64 26#5 = d2 := by simp [State.readVReg64, State.readVReg128, hv2, hv1, vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 28#5), vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 27#5), vread64_write_eq, hD2]
  have hs2d3 : s2.readVReg64 27#5 = d3 := by simp [State.readVReg64, State.readVReg128, hv2, hv1, vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 28#5), vread64_write_eq, hD3]
  let sub0 : Word := (fp3Op fpFormat64 false true tv0 l0 d0).1
  let sub1 : Word := (fp3Op fpFormat64 false true tv1 l1 d1).1
  let sub2 : Word := (fp3Op fpFormat64 false true tv2 l2 d2).1
  let sub3 : Word := (fp3Op fpFormat64 false true tv3 l3 d3).1
  let den0 : Word := (fp3Op fpFormat64 false false a sub0 b).1
  let den1 : Word := (fp3Op fpFormat64 false false a sub1 b).1
  let den2 : Word := (fp3Op fpFormat64 false false a sub2 b).1
  let den3 : Word := (fp3Op fpFormat64 false false a sub3 b).1
  let f3 := s2.fpsr ||| evalFp3OpFlags64 false true tv0 l0 d0; let v3 := s2.vregs.write 16#5 (sub0.zeroExtend 128)
  let s3 : State := { s2 with pc := 0x1f01230#64, vregs := v3, fpsr := f3 }
  let f4 := f3 ||| evalFp3OpFlags64 false true tv1 l1 d1; let v4 := v3.write 17#5 (sub1.zeroExtend 128)
  let s4 : State := { s3 with pc := 0x1f01234#64, vregs := v4, fpsr := f4 }
  let f5 := f4 ||| evalFp3OpFlags64 false true tv2 l2 d2; let v5 := v4.write 18#5 (sub2.zeroExtend 128)
  let s5 : State := { s4 with pc := 0x1f01238#64, vregs := v5, fpsr := f5 }
  let f6 := f5 ||| evalFp3OpFlags64 false true tv3 l3 d3; let v6 := v5.write 19#5 (sub3.zeroExtend 128)
  let s6 : State := { s5 with pc := 0x1f0123c#64, vregs := v6, fpsr := f6 }
  let f7 := f6 ||| evalFp3OpFlags64 false false a sub0 b; let v7 := v6.write 16#5 (den0.zeroExtend 128)
  let s7 : State := { s6 with pc := 0x1f01240#64, vregs := v7, fpsr := f7 }
  let f8 := f7 ||| evalFp3OpFlags64 false false a sub1 b; let v8 := v7.write 17#5 (den1.zeroExtend 128)
  let s8 : State := { s7 with pc := 0x1f01244#64, vregs := v8, fpsr := f8 }
  let f9 := f8 ||| evalFp3OpFlags64 false false a sub2 b; let v9 := v8.write 18#5 (den2.zeroExtend 128)
  let s9 : State := { s8 with pc := 0x1f01248#64, vregs := v9, fpsr := f9 }
  let f10 := f9 ||| evalFp3OpFlags64 false false a sub3 b; let v10 := v9.write 19#5 (den3.zeroExtend 128)
  let s10 : State := { s9 with pc := 0x1f0124c#64, vregs := v10, fpsr := f10 }
  have hld2 : solveIndirectOptCode.LoadedA s2.mem := hmem2 ▸ hmem1 ▸ hload
  have t2 : HwS s2 s3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i22c
    have := hwStep_of_fetch (s := s2) hrun2 (fetchMem_of_loaded hld2 (hpc2 ▸ hf) hd) (by intro h; cases h)
    rw [exec_fmsub64, hs2v 16#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hd16, hs2l0, hs2d0] at this
    simpa only [s3, v3, f3, sub0, hpc2, State.advancePC, State.orFpsr, setD, show (0x1f0122c#64 : Word) + 4#64 = 0x1f01230#64 by decide] using this
  have t3 : HwS s3 s4 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i230
    have := hwStep_of_fetch (s := s3) hrun2 (fetchMem_of_loaded hld2 hf hd) (by intro h; cases h)
    rw [exec_fmsub64,
        show s3.readVReg64 17#5 = tv1 by simp [State.readVReg64, State.readVReg128, s3, v3, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 16#5)]; exact (hs2v 17#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd17,
        show s3.readVReg64 29#5 = l1 by simp [State.readVReg64, State.readVReg128, s3, v3, vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 16#5)]; exact hs2l1,
        show s3.readVReg64 25#5 = d1 by simp [State.readVReg64, State.readVReg128, s3, v3, vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 16#5)]; exact hs2d1] at this
    simpa only [s4, s3, v4, f4, sub1, State.advancePC, State.orFpsr, setD, show (0x1f01230#64 : Word) + 4#64 = 0x1f01234#64 by decide] using this
  have t4 : HwS s4 s5 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i234
    have := hwStep_of_fetch (s := s4) hrun2 (fetchMem_of_loaded hld2 hf hd) (by intro h; cases h)
    rw [exec_fmsub64,
        show s4.readVReg64 18#5 = tv2 by simp [State.readVReg64, State.readVReg128, s4, v4, v3, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 16#5)]; exact (hs2v 18#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd18,
        show s4.readVReg64 30#5 = l2 by simp [State.readVReg64, State.readVReg128, s4, v4, v3, vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 16#5)]; exact hs2l2,
        show s4.readVReg64 26#5 = d2 by simp [State.readVReg64, State.readVReg128, s4, v4, v3, vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 16#5)]; exact hs2d2] at this
    simpa only [s5, s4, v5, f5, sub2, State.advancePC, State.orFpsr, setD, show (0x1f01234#64 : Word) + 4#64 = 0x1f01238#64 by decide] using this
  have t5 : HwS s5 s6 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i238
    have := hwStep_of_fetch (s := s5) hrun2 (fetchMem_of_loaded hld2 hf hd) (by intro h; cases h)
    rw [exec_fmsub64,
        show s5.readVReg64 19#5 = tv3 by simp [State.readVReg64, State.readVReg128, s5, v5, v4, v3, vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 16#5)]; exact (hs2v 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd19,
        show s5.readVReg64 31#5 = l3 by simp [State.readVReg64, State.readVReg128, s5, v5, v4, v3, vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 16#5)]; exact hs2l3,
        show s5.readVReg64 27#5 = d3 by simp [State.readVReg64, State.readVReg128, s5, v5, v4, v3, vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 16#5)]; exact hs2d3] at this
    simpa only [s6, s5, v6, f6, sub3, State.advancePC, State.orFpsr, setD, show (0x1f01238#64 : Word) + 4#64 = 0x1f0123c#64 by decide] using this
  have hs6a : s6.readVReg64 9#5 = a := by simp [State.readVReg64, State.readVReg128, s6, v6, v5, v4, v3, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 16#5)]; exact (hs2v 9#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd9
  have hs6b : s6.readVReg64 8#5 = b := by simp [State.readVReg64, State.readVReg128, s6, v6, v5, v4, v3, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5)]; exact (hs2v 8#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd8
  have t6 : HwS s6 s7 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i23c
    have := hwStep_of_fetch (s := s6) hrun2 (fetchMem_of_loaded hld2 hf hd) (by intro h; cases h)
    rw [exec_fmadd64, hs6a, hs6b,
        show s6.readVReg64 16#5 = sub0 by simp [State.readVReg64, State.readVReg128, s6, v6, v5, v4, v3, vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 17#5), vread64_write_eq],
        fpFma64_eq_fp3Op] at this
    simpa only [s7, s6, v7, f7, den0, State.advancePC, State.orFpsr, setD, show (0x1f0123c#64 : Word) + 4#64 = 0x1f01240#64 by decide] using this
  have t7 : HwS s7 s8 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i240
    have := hwStep_of_fetch (s := s7) hrun2 (fetchMem_of_loaded hld2 hf hd) (by intro h; cases h)
    rw [exec_fmadd64,
        show s7.readVReg64 9#5 = a by simp [State.readVReg64, State.readVReg128, s7, v7, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 16#5)]; exact hs6a,
        show s7.readVReg64 8#5 = b by simp [State.readVReg64, State.readVReg128, s7, v7, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5)]; exact hs6b,
        show s7.readVReg64 17#5 = sub1 by simp [State.readVReg64, State.readVReg128, s7, v7, v6, v5, v4, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 16#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 18#5), vread64_write_eq],
        fpFma64_eq_fp3Op] at this
    simpa only [s8, s7, v8, f8, den1, State.advancePC, State.orFpsr, setD, show (0x1f01240#64 : Word) + 4#64 = 0x1f01244#64 by decide] using this
  have t8 : HwS s8 s9 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i244
    have := hwStep_of_fetch (s := s8) hrun2 (fetchMem_of_loaded hld2 hf hd) (by intro h; cases h)
    rw [exec_fmadd64,
        show s8.readVReg64 9#5 = a by simp [State.readVReg64, State.readVReg128, s8, v8, v7, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 16#5)]; exact hs6a,
        show s8.readVReg64 8#5 = b by simp [State.readVReg64, State.readVReg128, s8, v8, v7, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5)]; exact hs6b,
        show s8.readVReg64 18#5 = sub2 by simp [State.readVReg64, State.readVReg128, s8, v8, v7, v6, v5, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 16#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 19#5), vread64_write_eq],
        fpFma64_eq_fp3Op] at this
    simpa only [s9, s8, v9, f9, den2, State.advancePC, State.orFpsr, setD, show (0x1f01244#64 : Word) + 4#64 = 0x1f01248#64 by decide] using this
  have t9 : HwS s9 s10 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i248
    have := hwStep_of_fetch (s := s9) hrun2 (fetchMem_of_loaded hld2 hf hd) (by intro h; cases h)
    rw [exec_fmadd64,
        show s9.readVReg64 9#5 = a by simp [State.readVReg64, State.readVReg128, s9, v9, v8, v7, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 16#5)]; exact hs6a,
        show s9.readVReg64 8#5 = b by simp [State.readVReg64, State.readVReg128, s9, v9, v8, v7, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5)]; exact hs6b,
        show s9.readVReg64 19#5 = sub3 by simp [State.readVReg64, State.readVReg128, s9, v9, v8, v7, v6, vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 16#5), vread64_write_eq],
        fpFma64_eq_fp3Op] at this
    simpa only [s10, s9, v10, f10, den3, State.advancePC, State.orFpsr, setD, show (0x1f01248#64 : Word) + 4#64 = 0x1f0124c#64 by decide] using this
  have hS010 : Core.Steps HwS (InD DR) s s10 :=
    (hS01.trans hS12).trans
    (.step ⟨memDR_of 0x1f0122c#64 hpc2 (by decide), hrun2⟩ t2
    (.step ⟨memDR_of 0x1f01230#64 rfl (by decide), hrun2⟩ t3
    (.step ⟨memDR_of 0x1f01234#64 rfl (by decide), hrun2⟩ t4
    (.step ⟨memDR_of 0x1f01238#64 rfl (by decide), hrun2⟩ t5
    (.step ⟨memDR_of 0x1f0123c#64 rfl (by decide), hrun2⟩ t6
    (.step ⟨memDR_of 0x1f01240#64 rfl (by decide), hrun2⟩ t7
    (.step ⟨memDR_of 0x1f01244#64 rfl (by decide), hrun2⟩ t8
    (.step ⟨memDR_of 0x1f01248#64 rfl (by decide), hrun2⟩ t9 (.refl _)))))))))
  refine ⟨s10, hS010, rfl, hrun2, hmem2.trans hmem1, hsp2.trans hsp1,
    fun j hj => by simp [s10, s9, s8, s7, s6, s5, s4, s3, hregs2, hregs1, read_write_ne _ hj],
    fun v a16 a17 a18 a19 a24 a25 a26 a27 a28 a29 a30 a31 => by
      simp [State.readVReg64, State.readVReg128, s10, v10, v9, v8, v7, v6, v5, v4, v3,
        vread64_write_ne _ a19, vread64_write_ne _ a18, vread64_write_ne _ a17, vread64_write_ne _ a16]
      exact hs2v v a24 a25 a26 a27 a28 a29 a30 a31,
    by simp only [State.readVReg64, State.readVReg128, s10, v10, v9, v8, v7, den0, vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 17#5), sub0]; exact vread64_write_eq _ _ _,
    by simp only [State.readVReg64, State.readVReg128, s10, v10, v9, v8, den1, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 18#5), sub1]; exact vread64_write_eq _ _ _,
    by simp only [State.readVReg64, State.readVReg128, s10, v10, v9, den2, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 19#5), sub2]; exact vread64_write_eq _ _ _,
    by simp only [State.readVReg64, State.readVReg128, s10, v10, den3, sub3]; exact vread64_write_eq _ _ _,
    by simp [State.readVReg64, State.readVReg128, s10, v10, v9, v8, v7, v6, v5, v4, v3, vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 16#5)]; exact hs2l0,
    by simp [State.readVReg64, State.readVReg128, s10, v10, v9, v8, v7, v6, v5, v4, v3, vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 16#5)]; exact hs2l1,
    by simp [State.readVReg64, State.readVReg128, s10, v10, v9, v8, v7, v6, v5, v4, v3, vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 16#5)]; exact hs2l2,
    by simp [State.readVReg64, State.readVReg128, s10, v10, v9, v8, v7, v6, v5, v4, v3, vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 16#5)]; exact hs2l3⟩

/-- 4-way forward step Part 2 (`0x1f0124c..0x1f0127c`): 4 pivot checks + 4 reciprocals. -/
private theorem opt_ind_fwd_p2 {s : State} {den0 den1 den2 den3 : Word}
    (hpc : s.pc = 0x1f0124c#64) (hrun : s.status = .Running)
    (hload : solveIndirectOptCode.LoadedA s.mem)
    (hd0 : s.readVReg64 0#5 = one64)
    (hd16 : s.readVReg64 16#5 = den0) (hd17 : s.readVReg64 17#5 = den1)
    (hd18 : s.readVReg64 18#5 = den2) (hd19 : s.readVReg64 19#5 = den3) :
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.regs = s.regs ∧
      (∀ v : BitVec 5, v ≠ 16#5 → v ≠ 17#5 → v ≠ 18#5 → v ≠ 19#5 → s'.readVReg64 v = s.readVReg64 v) ∧
      (s'.pc = 0x1f01448#64 ∨
       (s'.pc = 0x1f0127c#64 ∧
        (evalFpCmp64 false den0 0#64).z = false ∧ (evalFpCmp64 false den1 0#64).z = false ∧
        (evalFpCmp64 false den2 0#64).z = false ∧ (evalFpCmp64 false den3 0#64).z = false ∧
        s'.readVReg64 16#5 = fpDiv64 one64 den0 ∧ s'.readVReg64 17#5 = fpDiv64 one64 den1 ∧
        s'.readVReg64 18#5 = fpDiv64 one64 den2 ∧ s'.readVReg64 19#5 = fpDiv64 one64 den3)) := by
  have i24c : (solveIndirectOptCode.fetch 0x1f0124c#64).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 16#5 8#5) := rfl
  have i250 : (solveIndirectOptCode.fetch 0x1f01250#64).bind Arm64.decode = some (.bCond .EQ (0x1f01448#64 - 0x1f01250#64)) := rfl
  have i254 : (solveIndirectOptCode.fetch 0x1f01254#64).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 17#5 8#5) := rfl
  have i258 : (solveIndirectOptCode.fetch 0x1f01258#64).bind Arm64.decode = some (.bCond .EQ (0x1f01448#64 - 0x1f01258#64)) := rfl
  have i25c : (solveIndirectOptCode.fetch 0x1f0125c#64).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 18#5 8#5) := rfl
  have i260 : (solveIndirectOptCode.fetch 0x1f01260#64).bind Arm64.decode = some (.bCond .EQ (0x1f01448#64 - 0x1f01260#64)) := rfl
  have i264 : (solveIndirectOptCode.fetch 0x1f01264#64).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 19#5 8#5) := rfl
  have i268 : (solveIndirectOptCode.fetch 0x1f01268#64).bind Arm64.decode = some (.bCond .EQ (0x1f01448#64 - 0x1f01268#64)) := rfl
  have i26c : (solveIndirectOptCode.fetch 0x1f0126c#64).bind Arm64.decode = some (.fpDataProc2 1#2 16#5 1#4 0#5 16#5) := rfl
  have i270 : (solveIndirectOptCode.fetch 0x1f01270#64).bind Arm64.decode = some (.fpDataProc2 1#2 17#5 1#4 0#5 17#5) := rfl
  have i274 : (solveIndirectOptCode.fetch 0x1f01274#64).bind Arm64.decode = some (.fpDataProc2 1#2 18#5 1#4 0#5 18#5) := rfl
  have i278 : (solveIndirectOptCode.fetch 0x1f01278#64).bind Arm64.decode = some (.fpDataProc2 1#2 19#5 1#4 0#5 19#5) := rfl
  obtain ⟨c0, hSc0, hrc0, hmc0, hspc0, hrgc0, hvc0, hc0⟩ := step_ind_fcmp_beq (next := 0x1f01254#64) (by decide) (by decide) (by decide) i24c i250 hpc hrun hload hd16
  rcases hc0 with hfb | ⟨hpcC0, hz0⟩
  · exact ⟨c0, hSc0, hrc0, hmc0, hspc0, hrgc0, fun v _ _ _ _ => by simp only [State.readVReg64, State.readVReg128, hvc0], .inl hfb⟩
  obtain ⟨c1, hSc1, hrc1, hmc1, hspc1, hrgc1, hvc1, hc1⟩ := step_ind_fcmp_beq (next := 0x1f0125c#64) (by decide) (by decide) (by decide) i254 i258 hpcC0 hrc0 (hmc0 ▸ hload) (by simp only [State.readVReg64, State.readVReg128, hvc0]; exact hd17)
  rcases hc1 with hfb | ⟨hpcC1, hz1⟩
  · exact ⟨c1, hSc0.trans hSc1, hrc1, hmc1.trans hmc0, hspc1.trans hspc0, hrgc1.trans hrgc0, fun v _ _ _ _ => by simp only [State.readVReg64, State.readVReg128, hvc1, hvc0], .inl hfb⟩
  obtain ⟨c2, hSc2, hrc2, hmc2, hspc2, hrgc2, hvc2, hc2⟩ := step_ind_fcmp_beq (next := 0x1f01264#64) (by decide) (by decide) (by decide) i25c i260 hpcC1 hrc1 (hmc1 ▸ hmc0 ▸ hload) (by simp only [State.readVReg64, State.readVReg128, hvc1, hvc0]; exact hd18)
  rcases hc2 with hfb | ⟨hpcC2, hz2⟩
  · exact ⟨c2, (hSc0.trans hSc1).trans hSc2, hrc2, hmc2.trans (hmc1.trans hmc0), hspc2.trans (hspc1.trans hspc0), hrgc2.trans (hrgc1.trans hrgc0), fun v _ _ _ _ => by simp only [State.readVReg64, State.readVReg128, hvc2, hvc1, hvc0], .inl hfb⟩
  obtain ⟨c3, hSc3, hrc3, hmc3, hspc3, hrgc3, hvc3, hc3⟩ := step_ind_fcmp_beq (next := 0x1f0126c#64) (by decide) (by decide) (by decide) i264 i268 hpcC2 hrc2 (hmc2 ▸ hmc1 ▸ hmc0 ▸ hload) (by simp only [State.readVReg64, State.readVReg128, hvc2, hvc1, hvc0]; exact hd19)
  rcases hc3 with hfb | ⟨hpcC3, hz3⟩
  · exact ⟨c3, ((hSc0.trans hSc1).trans hSc2).trans hSc3, hrc3, hmc3.trans (hmc2.trans (hmc1.trans hmc0)), hspc3.trans (hspc2.trans (hspc1.trans hspc0)), hrgc3.trans (hrgc2.trans (hrgc1.trans hrgc0)), fun v _ _ _ _ => by simp only [State.readVReg64, State.readVReg128, hvc3, hvc2, hvc1, hvc0], .inl hfb⟩
  have hmc : c3.mem = s.mem := hmc3.trans (hmc2.trans (hmc1.trans hmc0))
  have hvc : c3.vregs = s.vregs := hvc3.trans (hvc2.trans (hvc1.trans hvc0))
  let b0 := fpDiv64 one64 den0; let b1 := fpDiv64 one64 den1
  let b2 := fpDiv64 one64 den2; let b3 := fpDiv64 one64 den3
  let f1 := c3.fpsr ||| evalFp2OpFlags64 1#4 one64 den0; let v1 := c3.vregs.write 16#5 (b0.zeroExtend 128)
  let s1 : State := { c3 with pc := 0x1f01270#64, vregs := v1, fpsr := f1 }
  let f2 := f1 ||| evalFp2OpFlags64 1#4 one64 den1; let v2 := v1.write 17#5 (b1.zeroExtend 128)
  let s2 : State := { s1 with pc := 0x1f01274#64, vregs := v2, fpsr := f2 }
  let f3 := f2 ||| evalFp2OpFlags64 1#4 one64 den2; let v3 := v2.write 18#5 (b2.zeroExtend 128)
  let s3 : State := { s2 with pc := 0x1f01278#64, vregs := v3, fpsr := f3 }
  let f4 := f3 ||| evalFp2OpFlags64 1#4 one64 den3; let v4 := v3.write 19#5 (b3.zeroExtend 128)
  let s4 : State := { s3 with pc := 0x1f0127c#64, vregs := v4, fpsr := f4 }
  have t0 : HwS c3 s1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i26c
    have := hwStep_of_fetch (s := c3) hrc3 (fetchMem_of_loaded (hmc ▸ hload) (hpcC3 ▸ hf) hd) (by intro h; cases h)
    rw [exec_fdiv64, show c3.readVReg64 0#5 = one64 by simp only [State.readVReg64, State.readVReg128, hvc]; exact hd0,
        show c3.readVReg64 16#5 = den0 by simp only [State.readVReg64, State.readVReg128, hvc]; exact hd16] at this
    simpa only [s1, v1, f1, b0, hpcC3, State.advancePC, State.orFpsr, setD, show (0x1f0126c#64 : Word) + 4#64 = 0x1f01270#64 by decide] using this
  have t1 : HwS s1 s2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i270
    have := hwStep_of_fetch (s := s1) hrc3 (fetchMem_of_loaded (hmc ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_fdiv64, show s1.readVReg64 0#5 = one64 by simp [State.readVReg64, State.readVReg128, s1, v1, hvc, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 16#5)]; exact hd0,
        show s1.readVReg64 17#5 = den1 by simp [State.readVReg64, State.readVReg128, s1, v1, hvc, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 16#5)]; exact hd17] at this
    simpa only [s2, s1, v2, f2, b1, State.advancePC, State.orFpsr, setD, show (0x1f01270#64 : Word) + 4#64 = 0x1f01274#64 by decide] using this
  have t2 : HwS s2 s3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i274
    have := hwStep_of_fetch (s := s2) hrc3 (fetchMem_of_loaded (hmc ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_fdiv64, show s2.readVReg64 0#5 = one64 by simp [State.readVReg64, State.readVReg128, s2, v2, v1, hvc, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 16#5)]; exact hd0,
        show s2.readVReg64 18#5 = den2 by simp [State.readVReg64, State.readVReg128, s2, v2, v1, hvc, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 16#5)]; exact hd18] at this
    simpa only [s3, s2, v3, f3, b2, State.advancePC, State.orFpsr, setD, show (0x1f01274#64 : Word) + 4#64 = 0x1f01278#64 by decide] using this
  have t3 : HwS s3 s4 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i278
    have := hwStep_of_fetch (s := s3) hrc3 (fetchMem_of_loaded (hmc ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_fdiv64, show s3.readVReg64 0#5 = one64 by simp [State.readVReg64, State.readVReg128, s3, v3, v2, v1, hvc, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 16#5)]; exact hd0,
        show s3.readVReg64 19#5 = den3 by simp [State.readVReg64, State.readVReg128, s3, v3, v2, v1, hvc, vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 16#5)]; exact hd19] at this
    simpa only [s4, s3, v4, f4, b3, State.advancePC, State.orFpsr, setD, show (0x1f01278#64 : Word) + 4#64 = 0x1f0127c#64 by decide] using this
  refine ⟨s4, ((((hSc0.trans hSc1).trans hSc2).trans hSc3).trans
    (.step ⟨memDR_of 0x1f0126c#64 hpcC3 (by decide), hrc3⟩ t0
    (.step ⟨memDR_of 0x1f01270#64 rfl (by decide), hrc3⟩ t1
    (.step ⟨memDR_of 0x1f01274#64 rfl (by decide), hrc3⟩ t2
    (.step ⟨memDR_of 0x1f01278#64 rfl (by decide), hrc3⟩ t3 (.refl _)))))),
    hrc3, hmc, hspc3.trans (hspc2.trans (hspc1.trans hspc0)), hrgc3.trans (hrgc2.trans (hrgc1.trans hrgc0)),
    fun v a16 a17 a18 a19 => by simp [State.readVReg64, State.readVReg128, s4, v4, v3, v2, v1, hvc, vread64_write_ne _ a19, vread64_write_ne _ a18, vread64_write_ne _ a17, vread64_write_ne _ a16],
    .inr ⟨rfl, hz0, hz1, hz2, hz3,
      by simp [State.readVReg64, State.readVReg128, s4, v4, v3, v2, v1, b0, vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 17#5), vread64_write_eq],
      by simp [State.readVReg64, State.readVReg128, s4, v4, v3, v2, b1, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 18#5), vread64_write_eq],
      by simp [State.readVReg64, State.readVReg128, s4, v4, v3, b2, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 19#5), vread64_write_eq],
      by simp [State.readVReg64, State.readVReg128, s4, v4, b3, vread64_write_eq]⟩⟩

/-- 4-way forward step Part 3 (`0x1f0127c..0x1f012cc`): load `r`, compute & store `y0'..y3'`, dec `x3`, branch. -/
private theorem opt_ind_fwd_p3 {Z : Word → Prop} {x22 x23 : Word} {p : IndirectPtrs} {lines L col row rem' : Nat}
    {s : State} {a b0 b1 b2 b3 p0 p1 p2 p3 l0 l1 l2 l3 r0 r1 r2 r3 : Word}
    (hL : 2 ≤ L) (hlines : 4 ≤ lines) (hn32 : lines * L < 2 ^ 32)
    (hcol : col + 3 < lines) (hrow : row < L) (hrem : rem' + 1 < L)
    (hpc : s.pc = 0x1f0127c#64) (hrun : s.status = .Running)
    (hload : solveIndirectOptCode.LoadedA s.mem)
    (hfm : IndirectFastMemOk Z x22 x23 p (lines * L) s.mem)
    (h0 : s.regs.read 0#5 = off8 (row * lines + col))
    (h3 : s.regs.read 3#5 = BitVec.ofNat 64 (rem' + 1))
    (h11 : s.regs.read 11#5 = p.r) (h20 : s.regs.read 20#5 = p.res)
    (hd2 : s.readVReg64 2#5 = fpNeg fpFormat64 a)
    (hd16 : s.readVReg64 16#5 = b0) (hd17 : s.readVReg64 17#5 = b1)
    (hd18 : s.readVReg64 18#5 = b2) (hd19 : s.readVReg64 19#5 = b3)
    (hd20 : s.readVReg64 20#5 = p0) (hd21 : s.readVReg64 21#5 = p1)
    (hd22 : s.readVReg64 22#5 = p2) (hd23 : s.readVReg64 23#5 = p3)
    (hd28 : s.readVReg64 28#5 = l0) (hd29 : s.readVReg64 29#5 = l1)
    (hd30 : s.readVReg64 30#5 = l2) (hd31 : s.readVReg64 31#5 = l3)
    (hR0 : s.mem.read64 (p.r + off8 (row * lines + col)) = r0)
    (hR1 : s.mem.read64 (p.r + off8 (row * lines + col + 1)) = r1)
    (hR2 : s.mem.read64 (p.r + off8 (row * lines + col + 2)) = r2)
    (hR3 : s.mem.read64 (p.r + off8 (row * lines + col + 3)) = r3) :
    let y0 := fpMul64 b0 (fp3Op fpFormat64 false false (fpMul64 l0 (fpNeg fpFormat64 a)) p0 r0).1
    let y1 := fpMul64 b1 (fp3Op fpFormat64 false false (fpMul64 l1 (fpNeg fpFormat64 a)) p1 r1).1
    let y2 := fpMul64 b2 (fp3Op fpFormat64 false false (fpMul64 l2 (fpNeg fpFormat64 a)) p2 r2).1
    let y3 := fpMul64 b3 (fp3Op fpFormat64 false false (fpMul64 l3 (fpNeg fpFormat64 a)) p3 r3).1
    let m' := (((s.mem.write64 (p.res + off8 (row * lines + col)) y0).write64
        (p.res + off8 (row * lines + col + 1)) y1).write64
        (p.res + off8 (row * lines + col + 2)) y2).write64
        (p.res + off8 (row * lines + col + 3)) y3
    ∃ s', Core.Steps HwS (InD DR) s s' ∧
      s'.pc = (if rem' = 0 then 0x1f012cc#64 else 0x1f011d4#64) ∧ s'.status = .Running ∧
      s'.mem = m' ∧ s'.sp = s.sp ∧
      (∀ j : BitVec 5, j ≠ 1#5 → j ≠ 3#5 → s'.regs.read j = s.regs.read j) ∧
      s'.regs.read 3#5 = BitVec.ofNat 64 rem' ∧
      (∀ v : BitVec 5, v ≠ 20#5 → v ≠ 21#5 → v ≠ 22#5 → v ≠ 23#5 →
        v ≠ 24#5 → v ≠ 25#5 → v ≠ 26#5 → v ≠ 27#5 →
        v ≠ 28#5 → v ≠ 29#5 → v ≠ 30#5 → v ≠ 31#5 → s'.readVReg64 v = s.readVReg64 v) ∧
      s'.readVReg64 20#5 = y0 ∧ s'.readVReg64 21#5 = y1 ∧ s'.readVReg64 22#5 = y2 ∧ s'.readVReg64 23#5 = y3 := by
  have i27c : (solveIndirectOptCode.fetch 0x1f0127c#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 11#5) (.gpr 0#5) .LSL 0) := rfl
  have i280 : (solveIndirectOptCode.fetch 0x1f01280#64).bind Arm64.decode = some (.ldpSimd .D64 24#5 25#5 (.Offset (.gpr 1#5) 0#64)) := rfl
  have i284 : (solveIndirectOptCode.fetch 0x1f01284#64).bind Arm64.decode = some (.ldpSimd .D64 26#5 27#5 (.Offset (.gpr 1#5) 16#64)) := rfl
  have i288 : (solveIndirectOptCode.fetch 0x1f01288#64).bind Arm64.decode = some (.fpDataProc2 1#2 2#5 0#4 28#5 28#5) := rfl
  have i28c : (solveIndirectOptCode.fetch 0x1f0128c#64).bind Arm64.decode = some (.fpDataProc2 1#2 2#5 0#4 29#5 29#5) := rfl
  have i290 : (solveIndirectOptCode.fetch 0x1f01290#64).bind Arm64.decode = some (.fpDataProc2 1#2 2#5 0#4 30#5 30#5) := rfl
  have i294 : (solveIndirectOptCode.fetch 0x1f01294#64).bind Arm64.decode = some (.fpDataProc2 1#2 2#5 0#4 31#5 31#5) := rfl
  have i298 : (solveIndirectOptCode.fetch 0x1f01298#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 20#5 false 24#5 28#5 28#5) := rfl
  have i29c : (solveIndirectOptCode.fetch 0x1f0129c#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 21#5 false 25#5 29#5 29#5) := rfl
  have i2a0 : (solveIndirectOptCode.fetch 0x1f012a0#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 22#5 false 26#5 30#5 30#5) := rfl
  have i2a4 : (solveIndirectOptCode.fetch 0x1f012a4#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 23#5 false 27#5 31#5 31#5) := rfl
  have i2a8 : (solveIndirectOptCode.fetch 0x1f012a8#64).bind Arm64.decode = some (.fpDataProc2 1#2 28#5 0#4 16#5 20#5) := rfl
  have i2ac : (solveIndirectOptCode.fetch 0x1f012ac#64).bind Arm64.decode = some (.fpDataProc2 1#2 29#5 0#4 17#5 21#5) := rfl
  have i2b0 : (solveIndirectOptCode.fetch 0x1f012b0#64).bind Arm64.decode = some (.fpDataProc2 1#2 30#5 0#4 18#5 22#5) := rfl
  have i2b4 : (solveIndirectOptCode.fetch 0x1f012b4#64).bind Arm64.decode = some (.fpDataProc2 1#2 31#5 0#4 19#5 23#5) := rfl
  have i2b8 : (solveIndirectOptCode.fetch 0x1f012b8#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 20#5) (.gpr 0#5) .LSL 0) := rfl
  have i2bc : (solveIndirectOptCode.fetch 0x1f012bc#64).bind Arm64.decode = some (.stpSimd .D64 20#5 21#5 (.Offset (.gpr 1#5) 0#64)) := rfl
  have i2c0 : (solveIndirectOptCode.fetch 0x1f012c0#64).bind Arm64.decode = some (.stpSimd .D64 22#5 23#5 (.Offset (.gpr 1#5) 16#64)) := rfl
  have i2c4 : (solveIndirectOptCode.fetch 0x1f012c4#64).bind Arm64.decode = some (.addSubImm .W64 .SUBS (.gpr 3#5) (.gpr 3#5) 1#12 false) := rfl
  have i2c8 : (solveIndirectOptCode.fetch 0x1f012c8#64).bind Arm64.decode = some (.bCond .NE (0x1f011d4#64 - 0x1f012c8#64)) := rfl
  have hLLt : L < 2 ^ 32 := by have : 4 * L ≤ lines * L := Nat.mul_le_mul_right L hlines; omega
  have hrowLt : row * lines + col + 3 < lines * L := by
    have h1 : row * lines + lines = (row + 1) * lines := by rw [Nat.succ_mul]
    have h2 : (row + 1) * lines ≤ L * lines := Nat.mul_le_mul_right lines (by omega)
    rw [Nat.mul_comm lines L]; omega
  obtain ⟨s1, hS01, hpc1, hrun1, hmem1, hsp1, hregs1, hv1⟩ :=
    step_ind_ldp4 (s := s) (pc := 0x1f0127c#64) (next := 0x1f01288#64) (base := p.r) (baseReg := 11#5)
      (dA := 24#5) (dB := 25#5) (dC := 26#5) (dD := 27#5) (idx := row * lines + col) (by decide) (by decide)
      (by decide) (by decide) (by decide) i27c i280 i284 hpc hrun hload h11 h0
      (hfm.rdR _ (by omega)) (hfm.rdR _ (by omega)) (hfm.rdR _ (by omega)) (hfm.rdR _ (by omega))
  have hs1v : ∀ v : BitVec 5, v ≠ 24#5 → v ≠ 25#5 → v ≠ 26#5 → v ≠ 27#5 → s1.readVReg64 v = s.readVReg64 v := fun v a24 a25 a26 a27 => by
    simp [State.readVReg64, State.readVReg128, hv1, vread64_write_ne _ a27, vread64_write_ne _ a26, vread64_write_ne _ a25, vread64_write_ne _ a24]
  have hs1r0 : s1.readVReg64 24#5 = r0 := by simp [State.readVReg64, State.readVReg128, hv1, vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 27#5), vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 26#5), vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 25#5), vread64_write_eq, hR0]
  have hs1r1 : s1.readVReg64 25#5 = r1 := by simp [State.readVReg64, State.readVReg128, hv1, vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 27#5), vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 26#5), vread64_write_eq, hR1]
  have hs1r2 : s1.readVReg64 26#5 = r2 := by simp [State.readVReg64, State.readVReg128, hv1, vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 27#5), vread64_write_eq, hR2]
  have hs1r3 : s1.readVReg64 27#5 = r3 := by simp [State.readVReg64, State.readVReg128, hv1, vread64_write_eq, hR3]
  let na : Word := fpNeg fpFormat64 a
  let nl0 := fpMul64 l0 na; let nl1 := fpMul64 l1 na; let nl2 := fpMul64 l2 na; let nl3 := fpMul64 l3 na
  let rh0 : Word := (fp3Op fpFormat64 false false nl0 p0 r0).1
  let rh1 : Word := (fp3Op fpFormat64 false false nl1 p1 r1).1
  let rh2 : Word := (fp3Op fpFormat64 false false nl2 p2 r2).1
  let rh3 : Word := (fp3Op fpFormat64 false false nl3 p3 r3).1
  let y0 := fpMul64 b0 rh0; let y1 := fpMul64 b1 rh1; let y2 := fpMul64 b2 rh2; let y3 := fpMul64 b3 rh3
  let f2 := s1.fpsr ||| evalFp2OpFlags64 0#4 l0 na; let v2 := s1.vregs.write 28#5 (nl0.zeroExtend 128)
  let s2 : State := { s1 with pc := 0x1f0128c#64, vregs := v2, fpsr := f2 }
  let f3 := f2 ||| evalFp2OpFlags64 0#4 l1 na; let v3 := v2.write 29#5 (nl1.zeroExtend 128)
  let s3 : State := { s2 with pc := 0x1f01290#64, vregs := v3, fpsr := f3 }
  let f4 := f3 ||| evalFp2OpFlags64 0#4 l2 na; let v4 := v3.write 30#5 (nl2.zeroExtend 128)
  let s4 : State := { s3 with pc := 0x1f01294#64, vregs := v4, fpsr := f4 }
  let f5 := f4 ||| evalFp2OpFlags64 0#4 l3 na; let v5 := v4.write 31#5 (nl3.zeroExtend 128)
  let s5 : State := { s4 with pc := 0x1f01298#64, vregs := v5, fpsr := f5 }
  let f6 := f5 ||| evalFp3OpFlags64 false false nl0 p0 r0; let v6 := v5.write 28#5 (rh0.zeroExtend 128)
  let s6 : State := { s5 with pc := 0x1f0129c#64, vregs := v6, fpsr := f6 }
  let f7 := f6 ||| evalFp3OpFlags64 false false nl1 p1 r1; let v7 := v6.write 29#5 (rh1.zeroExtend 128)
  let s7 : State := { s6 with pc := 0x1f012a0#64, vregs := v7, fpsr := f7 }
  let f8 := f7 ||| evalFp3OpFlags64 false false nl2 p2 r2; let v8 := v7.write 30#5 (rh2.zeroExtend 128)
  let s8 : State := { s7 with pc := 0x1f012a4#64, vregs := v8, fpsr := f8 }
  let f9 := f8 ||| evalFp3OpFlags64 false false nl3 p3 r3; let v9 := v8.write 31#5 (rh3.zeroExtend 128)
  let s9 : State := { s8 with pc := 0x1f012a8#64, vregs := v9, fpsr := f9 }
  let f10 := f9 ||| evalFp2OpFlags64 0#4 b0 rh0; let v10 := v9.write 20#5 (y0.zeroExtend 128)
  let s10 : State := { s9 with pc := 0x1f012ac#64, vregs := v10, fpsr := f10 }
  let f11 := f10 ||| evalFp2OpFlags64 0#4 b1 rh1; let v11 := v10.write 21#5 (y1.zeroExtend 128)
  let s11 : State := { s10 with pc := 0x1f012b0#64, vregs := v11, fpsr := f11 }
  let f12 := f11 ||| evalFp2OpFlags64 0#4 b2 rh2; let v12 := v11.write 22#5 (y2.zeroExtend 128)
  let s12 : State := { s11 with pc := 0x1f012b4#64, vregs := v12, fpsr := f12 }
  let f13 := f12 ||| evalFp2OpFlags64 0#4 b3 rh3; let v13 := v12.write 23#5 (y3.zeroExtend 128)
  let s13 : State := { s12 with pc := 0x1f012b8#64, vregs := v13, fpsr := f13 }
  have hld1 : solveIndirectOptCode.LoadedA s1.mem := hmem1 ▸ hload
  have t1 : HwS s1 s2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i288
    have := hwStep_of_fetch (s := s1) hrun1 (fetchMem_of_loaded hld1 (hpc1 ▸ hf) hd) (by intro h; cases h)
    rw [exec_fmul64, hs1v 28#5 (by decide) (by decide) (by decide) (by decide), hd28, hs1v 2#5 (by decide) (by decide) (by decide) (by decide), hd2] at this
    simpa only [s2, v2, f2, nl0, na, hpc1, State.advancePC, State.orFpsr, setD, show (0x1f01288#64 : Word) + 4#64 = 0x1f0128c#64 by decide] using this
  have t2 : HwS s2 s3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i28c
    have := hwStep_of_fetch (s := s2) hrun1 (fetchMem_of_loaded hld1 hf hd) (by intro h; cases h)
    rw [exec_fmul64, show s2.readVReg64 29#5 = l1 by simp [State.readVReg64, State.readVReg128, s2, v2, vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 28#5)]; exact (hs1v 29#5 (by decide) (by decide) (by decide) (by decide)).trans hd29,
        show s2.readVReg64 2#5 = na by simp [State.readVReg64, State.readVReg128, s2, v2, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 28#5)]; exact (hs1v 2#5 (by decide) (by decide) (by decide) (by decide)).trans hd2] at this
    simpa only [s3, s2, v3, f3, nl1, State.advancePC, State.orFpsr, setD, show (0x1f0128c#64 : Word) + 4#64 = 0x1f01290#64 by decide] using this
  have t3 : HwS s3 s4 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i290
    have := hwStep_of_fetch (s := s3) hrun1 (fetchMem_of_loaded hld1 hf hd) (by intro h; cases h)
    rw [exec_fmul64, show s3.readVReg64 30#5 = l2 by simp [State.readVReg64, State.readVReg128, s3, v3, v2, vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 28#5)]; exact (hs1v 30#5 (by decide) (by decide) (by decide) (by decide)).trans hd30,
        show s3.readVReg64 2#5 = na by simp [State.readVReg64, State.readVReg128, s3, v3, v2, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 28#5)]; exact (hs1v 2#5 (by decide) (by decide) (by decide) (by decide)).trans hd2] at this
    simpa only [s4, s3, v4, f4, nl2, State.advancePC, State.orFpsr, setD, show (0x1f01290#64 : Word) + 4#64 = 0x1f01294#64 by decide] using this
  have t4 : HwS s4 s5 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i294
    have := hwStep_of_fetch (s := s4) hrun1 (fetchMem_of_loaded hld1 hf hd) (by intro h; cases h)
    rw [exec_fmul64, show s4.readVReg64 31#5 = l3 by simp [State.readVReg64, State.readVReg128, s4, v4, v3, v2, vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 28#5)]; exact (hs1v 31#5 (by decide) (by decide) (by decide) (by decide)).trans hd31,
        show s4.readVReg64 2#5 = na by simp [State.readVReg64, State.readVReg128, s4, v4, v3, v2, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 28#5)]; exact (hs1v 2#5 (by decide) (by decide) (by decide) (by decide)).trans hd2] at this
    simpa only [s5, s4, v5, f5, nl3, State.advancePC, State.orFpsr, setD, show (0x1f01294#64 : Word) + 4#64 = 0x1f01298#64 by decide] using this
  have hs5v : ∀ v : BitVec 5, v ≠ 28#5 → v ≠ 29#5 → v ≠ 30#5 → v ≠ 31#5 → s5.readVReg64 v = s1.readVReg64 v := fun v a28 a29 a30 a31 => by
    simp [State.readVReg64, State.readVReg128, s5, v5, v4, v3, v2, vread64_write_ne _ a31, vread64_write_ne _ a30, vread64_write_ne _ a29, vread64_write_ne _ a28]
  have t5 : HwS s5 s6 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i298
    have := hwStep_of_fetch (s := s5) hrun1 (fetchMem_of_loaded hld1 hf hd) (by intro h; cases h)
    rw [exec_fmadd64,
        show s5.readVReg64 28#5 = nl0 by simp [State.readVReg64, State.readVReg128, s5, v5, v4, v3, v2, vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 29#5), vread64_write_eq],
        hs5v 20#5 (by decide) (by decide) (by decide) (by decide), hs1v 20#5 (by decide) (by decide) (by decide) (by decide), hd20,
        hs5v 24#5 (by decide) (by decide) (by decide) (by decide), hs1r0, fpFma64_eq_fp3Op] at this
    simpa only [s6, s5, v6, f6, rh0, State.advancePC, State.orFpsr, setD, show (0x1f01298#64 : Word) + 4#64 = 0x1f0129c#64 by decide] using this
  have t6 : HwS s6 s7 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i29c
    have := hwStep_of_fetch (s := s6) hrun1 (fetchMem_of_loaded hld1 hf hd) (by intro h; cases h)
    rw [exec_fmadd64,
        show s6.readVReg64 29#5 = nl1 by simp [State.readVReg64, State.readVReg128, s6, v6, v5, v4, v3, vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 28#5), vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 30#5), vread64_write_eq],
        show s6.readVReg64 21#5 = p1 by simp [State.readVReg64, State.readVReg128, s6, v6, vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 28#5)]; exact (hs5v 21#5 (by decide) (by decide) (by decide) (by decide)).trans ((hs1v 21#5 (by decide) (by decide) (by decide) (by decide)).trans hd21),
        show s6.readVReg64 25#5 = r1 by simp [State.readVReg64, State.readVReg128, s6, v6, vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 28#5)]; exact (hs5v 25#5 (by decide) (by decide) (by decide) (by decide)).trans hs1r1,
        fpFma64_eq_fp3Op] at this
    simpa only [s7, s6, v7, f7, rh1, State.advancePC, State.orFpsr, setD, show (0x1f0129c#64 : Word) + 4#64 = 0x1f012a0#64 by decide] using this
  have t7 : HwS s7 s8 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i2a0
    have := hwStep_of_fetch (s := s7) hrun1 (fetchMem_of_loaded hld1 hf hd) (by intro h; cases h)
    rw [exec_fmadd64,
        show s7.readVReg64 30#5 = nl2 by simp [State.readVReg64, State.readVReg128, s7, v7, v6, v5, v4, vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 28#5), vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 31#5), vread64_write_eq],
        show s7.readVReg64 22#5 = p2 by simp [State.readVReg64, State.readVReg128, s7, v7, v6, vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 28#5)]; exact (hs5v 22#5 (by decide) (by decide) (by decide) (by decide)).trans ((hs1v 22#5 (by decide) (by decide) (by decide) (by decide)).trans hd22),
        show s7.readVReg64 26#5 = r2 by simp [State.readVReg64, State.readVReg128, s7, v7, v6, vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 28#5)]; exact (hs5v 26#5 (by decide) (by decide) (by decide) (by decide)).trans hs1r2,
        fpFma64_eq_fp3Op] at this
    simpa only [s8, s7, v8, f8, rh2, State.advancePC, State.orFpsr, setD, show (0x1f012a0#64 : Word) + 4#64 = 0x1f012a4#64 by decide] using this
  have t8 : HwS s8 s9 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i2a4
    have := hwStep_of_fetch (s := s8) hrun1 (fetchMem_of_loaded hld1 hf hd) (by intro h; cases h)
    rw [exec_fmadd64,
        show s8.readVReg64 31#5 = nl3 by simp [State.readVReg64, State.readVReg128, s8, v8, v7, v6, v5, vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 28#5), vread64_write_eq],
        show s8.readVReg64 23#5 = p3 by simp [State.readVReg64, State.readVReg128, s8, v8, v7, v6, vread64_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 28#5)]; exact (hs5v 23#5 (by decide) (by decide) (by decide) (by decide)).trans ((hs1v 23#5 (by decide) (by decide) (by decide) (by decide)).trans hd23),
        show s8.readVReg64 27#5 = r3 by simp [State.readVReg64, State.readVReg128, s8, v8, v7, v6, vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 28#5)]; exact (hs5v 27#5 (by decide) (by decide) (by decide) (by decide)).trans hs1r3,
        fpFma64_eq_fp3Op] at this
    simpa only [s9, s8, v9, f9, rh3, State.advancePC, State.orFpsr, setD, show (0x1f012a4#64 : Word) + 4#64 = 0x1f012a8#64 by decide] using this
  have hs9v : ∀ v : BitVec 5, v ≠ 28#5 → v ≠ 29#5 → v ≠ 30#5 → v ≠ 31#5 → s9.readVReg64 v = s1.readVReg64 v := fun v a28 a29 a30 a31 => by
    simp [State.readVReg64, State.readVReg128, s9, v9, v8, v7, v6, vread64_write_ne _ a31, vread64_write_ne _ a30, vread64_write_ne _ a29, vread64_write_ne _ a28]; exact hs5v v a28 a29 a30 a31
  have t9 : HwS s9 s10 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i2a8
    have := hwStep_of_fetch (s := s9) hrun1 (fetchMem_of_loaded hld1 hf hd) (by intro h; cases h)
    rw [exec_fmul64, hs9v 16#5 (by decide) (by decide) (by decide) (by decide), hs1v 16#5 (by decide) (by decide) (by decide) (by decide), hd16,
        show s9.readVReg64 28#5 = rh0 by simp [State.readVReg64, State.readVReg128, s9, v9, v8, v7, v6, vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 29#5), vread64_write_eq]] at this
    simpa only [s10, s9, v10, f10, y0, State.advancePC, State.orFpsr, setD, show (0x1f012a8#64 : Word) + 4#64 = 0x1f012ac#64 by decide] using this
  have t10 : HwS s10 s11 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i2ac
    have := hwStep_of_fetch (s := s10) hrun1 (fetchMem_of_loaded hld1 hf hd) (by intro h; cases h)
    rw [exec_fmul64, show s10.readVReg64 17#5 = b1 by simp [State.readVReg64, State.readVReg128, s10, v10, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 20#5)]; exact (hs9v 17#5 (by decide) (by decide) (by decide) (by decide)).trans ((hs1v 17#5 (by decide) (by decide) (by decide) (by decide)).trans hd17),
        show s10.readVReg64 29#5 = rh1 by simp [State.readVReg64, State.readVReg128, s10, v10, v9, v8, v7, vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 20#5), vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 30#5), vread64_write_eq]] at this
    simpa only [s11, s10, v11, f11, y1, State.advancePC, State.orFpsr, setD, show (0x1f012ac#64 : Word) + 4#64 = 0x1f012b0#64 by decide] using this
  have t11 : HwS s11 s12 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i2b0
    have := hwStep_of_fetch (s := s11) hrun1 (fetchMem_of_loaded hld1 hf hd) (by intro h; cases h)
    rw [exec_fmul64, show s11.readVReg64 18#5 = b2 by simp [State.readVReg64, State.readVReg128, s11, v11, v10, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 20#5)]; exact (hs9v 18#5 (by decide) (by decide) (by decide) (by decide)).trans ((hs1v 18#5 (by decide) (by decide) (by decide) (by decide)).trans hd18),
        show s11.readVReg64 30#5 = rh2 by simp [State.readVReg64, State.readVReg128, s11, v11, v10, v9, v8, vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 20#5), vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 31#5), vread64_write_eq]] at this
    simpa only [s12, s11, v12, f12, y2, State.advancePC, State.orFpsr, setD, show (0x1f012b0#64 : Word) + 4#64 = 0x1f012b4#64 by decide] using this
  have t12 : HwS s12 s13 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i2b4
    have := hwStep_of_fetch (s := s12) hrun1 (fetchMem_of_loaded hld1 hf hd) (by intro h; cases h)
    rw [exec_fmul64, show s12.readVReg64 19#5 = b3 by simp [State.readVReg64, State.readVReg128, s12, v12, v11, v10, vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 20#5)]; exact (hs9v 19#5 (by decide) (by decide) (by decide) (by decide)).trans ((hs1v 19#5 (by decide) (by decide) (by decide) (by decide)).trans hd19),
        show s12.readVReg64 31#5 = rh3 by simp [State.readVReg64, State.readVReg128, s12, v12, v11, v10, v9, vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 20#5), vread64_write_eq]] at this
    simpa only [s13, s12, v13, f13, y3, State.advancePC, State.orFpsr, setD, show (0x1f012b4#64 : Word) + 4#64 = 0x1f012b8#64 by decide] using this
  have hs13y0 : s13.readVReg64 20#5 = y0 := by simp [State.readVReg64, State.readVReg128, s13, v13, v12, v11, v10, vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 21#5), vread64_write_eq]
  have hs13y1 : s13.readVReg64 21#5 = y1 := by simp [State.readVReg64, State.readVReg128, s13, v13, v12, v11, vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 22#5), vread64_write_eq]
  have hs13y2 : s13.readVReg64 22#5 = y2 := by simp [State.readVReg64, State.readVReg128, s13, v13, v12, vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 23#5), vread64_write_eq]
  have hs13y3 : s13.readVReg64 23#5 = y3 := by simp [State.readVReg64, State.readVReg128, s13, v13, vread64_write_eq]
  obtain ⟨s14, hS1314, hpc14, hrun14, hmem14, hsp14, hregs14, hv14⟩ :=
    step_ind_stp4_res (s := s13) (pc := 0x1f012b8#64) (next := 0x1f012c4#64) (base := p.res) (v0 := y0) (v1 := y1) (v2 := y2) (v3 := y3)
      (idx := row * lines + col) (by decide) (by decide) (by decide) (by decide) i2b8 i2bc i2c0 rfl hrun1 hld1
      (by simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, hregs1, read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 1#5), h20])
      (by simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, hregs1, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), h0])
      hs13y0 hs13y1 hs13y2 hs13y3
      (hmem1 ▸ hfm.wrRes _ (by omega)) (hmem1 ▸ hfm.wrRes _ (by omega)) (hmem1 ▸ hfm.wrRes _ (by omega)) (hmem1 ▸ hfm.wrRes _ (by omega))
  have hld14 : solveIndirectOptCode.LoadedA s14.mem := by
    rw [hmem14, hmem1]
    exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64 hload (hfm.wrRes _ (by omega)))
      (canWrite_write64 (hfm.wrRes _ (by omega))))
      (canWrite_write64 (canWrite_write64 (hfm.wrRes _ (by omega)))))
      (canWrite_write64 (canWrite_write64 (canWrite_write64 (hfm.wrRes _ (by omega)))))
  -- 12c4: subs x3, x3, #1; 12c8: b.ne 0x1f011d4
  let ps15 := (AddWithCarry64 (BitVec.ofNat 64 (rem' + 1)) (~~~1#64) true).2
  let r15 := s14.regs.write 3#5 (BitVec.ofNat 64 rem')
  let s15 : State := { s14 with pc := 0x1f012c8#64, regs := r15, pstate := ps15 }
  have t14 : HwS s14 s15 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i2c4
    have h3' : s14.regs.read 3#5 = BitVec.ofNat 64 (rem' + 1) := by
      simp [hregs14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, hregs1, read_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 1#5), h3]
    have := hwStep_of_fetch (s := s14) hrun14 (fetchMem_of_loaded hld14 (hpc14 ▸ hf) hd) (by intro h; cases h)
    rw [exec_sub_imm64_s s14 (by decide) (by decide) 1#12, h3'] at this
    have hsub : BitVec.ofNat 64 (rem' + 1) - (1#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 rem' := by
      rw [show (1#12 : BitVec 12).zeroExtend 64 = 1#64 by decide]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : rem' < 2 ^ 64)]; omega
    rw [hsub] at this
    simpa only [s15, r15, ps15, hpc14, show (1#12 : BitVec 12).zeroExtend 64 = 1#64 by decide, State.advancePC, State.setPState, setR, show (0x1f012c4#64 : Word) + 4#64 = 0x1f012c8#64 by decide] using this
  have hS015 : Core.Steps HwS (InD DR) s s15 :=
    ((hS01.trans
    (.step ⟨memDR_of 0x1f01288#64 hpc1 (by decide), hrun1⟩ t1
    (.step ⟨memDR_of 0x1f0128c#64 rfl (by decide), hrun1⟩ t2
    (.step ⟨memDR_of 0x1f01290#64 rfl (by decide), hrun1⟩ t3
    (.step ⟨memDR_of 0x1f01294#64 rfl (by decide), hrun1⟩ t4
    (.step ⟨memDR_of 0x1f01298#64 rfl (by decide), hrun1⟩ t5
    (.step ⟨memDR_of 0x1f0129c#64 rfl (by decide), hrun1⟩ t6
    (.step ⟨memDR_of 0x1f012a0#64 rfl (by decide), hrun1⟩ t7
    (.step ⟨memDR_of 0x1f012a4#64 rfl (by decide), hrun1⟩ t8
    (.step ⟨memDR_of 0x1f012a8#64 rfl (by decide), hrun1⟩ t9
    (.step ⟨memDR_of 0x1f012ac#64 rfl (by decide), hrun1⟩ t10
    (.step ⟨memDR_of 0x1f012b0#64 rfl (by decide), hrun1⟩ t11
    (.step ⟨memDR_of 0x1f012b4#64 rfl (by decide), hrun1⟩ t12 hS1314))))))))))))).trans
    (.step ⟨memDR_of 0x1f012c4#64 hpc14 (by decide), hrun14⟩ t14 (.refl _)))
  have hs15r : ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 3#5 → s15.regs.read j = s.regs.read j := fun j a1 a3 => by
    simp [s15, r15, hregs14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, hregs1, read_write_ne _ a3, read_write_ne _ a1]
  have hs15v : ∀ v : BitVec 5, v ≠ 20#5 → v ≠ 21#5 → v ≠ 22#5 → v ≠ 23#5 →
      v ≠ 24#5 → v ≠ 25#5 → v ≠ 26#5 → v ≠ 27#5 →
      v ≠ 28#5 → v ≠ 29#5 → v ≠ 30#5 → v ≠ 31#5 → s15.readVReg64 v = s.readVReg64 v := fun v a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 => by
    simp [State.readVReg64, State.readVReg128, s15, hv14, s13, v13, v12, v11, v10, vread64_write_ne _ a23, vread64_write_ne _ a22, vread64_write_ne _ a21, vread64_write_ne _ a20]
    exact (hs9v v a28 a29 a30 a31).trans (hs1v v a24 a25 a26 a27)
  obtain ⟨_, hf2c8, hd2c8⟩ := Option.bind_eq_some_iff.mp i2c8
  by_cases hrz : rem' = 0
  · subst hrz
    have hneF : ConditionHolds .NE ps15 = false := by dsimp only [ps15]; rw [condNE_sub_eq]; decide
    let s16 : State := { s15 with pc := 0x1f012cc#64 }
    have t15 : HwS s15 s16 := hwStep_bCond_fall (s := s15) (next := 0x1f012cc#64) hrun14 (fetchMem_of_loaded hld14 hf2c8 hd2c8) hneF (by simp only [s15]; decide)
    exact ⟨s16, hS015.trans (.step ⟨memDR_of 0x1f012c8#64 rfl (by decide), hrun14⟩ t15 (.refl _)),
      rfl, hrun14, by change s14.mem = _; rw [hmem14]; simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, hmem1]; rfl, hsp14.trans hsp1, hs15r, by simp [s16, s15, r15], hs15v,
      by simp only [State.readVReg64, State.readVReg128, s16, s15, hv14]; exact hs13y0,
      by simp only [State.readVReg64, State.readVReg128, s16, s15, hv14]; exact hs13y1,
      by simp only [State.readVReg64, State.readVReg128, s16, s15, hv14]; exact hs13y2,
      by simp only [State.readVReg64, State.readVReg128, s16, s15, hv14]; exact hs13y3⟩
  · have hneT : ConditionHolds .NE ps15 = true := by
      dsimp only [ps15]; rw [condNE_sub_eq]; simp only [bne_iff_ne]; intro heq
      have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64)] at this; omega
    let s16 : State := { s15 with pc := 0x1f011d4#64 }
    have t15 : HwS s15 s16 := hwStep_bCond_to (s := s15) hrun14 (fetchMem_of_loaded hld14 hf2c8 hd2c8) hneT (by simp only [s15]; exact add_sub_cancel_bv _ _)
    exact ⟨s16, hS015.trans (.step ⟨memDR_of 0x1f012c8#64 rfl (by decide), hrun14⟩ t15 (.refl _)),
      by simp [s16, hrz], hrun14, by change s14.mem = _; rw [hmem14]; simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, hmem1]; rfl, hsp14.trans hsp1, hs15r, by simp [s16, s15, r15], hs15v,
      by simp only [State.readVReg64, State.readVReg128, s16, s15, hv14]; exact hs13y0,
      by simp only [State.readVReg64, State.readVReg128, s16, s15, hv14]; exact hs13y1,
      by simp only [State.readVReg64, State.readVReg128, s16, s15, hv14]; exact hs13y2,
      by simp only [State.readVReg64, State.readVReg128, s16, s15, hv14]; exact hs13y3⟩

open Classical
set_option maxHeartbeats 16000000
/-- 4-way forward loop (`0x1f011d4..0x1f012cc`) across `rem' + 1` rows starting at `row` for columns `col..col+3`. -/
private theorem opt_ind_fwd_loop {Z : Word → Prop} {x22 x23 : Word} {p : IndirectPtrs} {lines L col : Nat}
    (hL : 2 ≤ L) (hlines : 4 ≤ lines) (hn32 : lines * L < 2 ^ 32)
    (hcol : col + 3 < lines) (hg : indirectGuards p (lines * L) = true)
    (m0 : Memory) (a b : Word) (hfm0 : IndirectFastMemOk Z x22 x23 p (lines * L) m0) :
    ∀ (rem' row : Nat) (s : State) (b0 b1 b2 b3 p0 p1 p2 p3 : Word) (resM tmpM : Nat → Word),
    1 ≤ row → row + rem' + 1 = L →
    s.pc = 0x1f011d4#64 → s.status = .Running →
    solveIndirectOptCode.LoadedA s.mem → solveIndirectHookCode.LoadedA s.mem → solveIndirectTailCode.LoadedA s.mem →
    IndirectFastMemOk Z x22 x23 p (lines * L) s.mem →
    MemModScratch Z p (lines * L) m0 s.mem →
    OptIndMapsAgree p (lines * L) s.mem resM tmpM →
    s.regs.read 0#5 = off8 ((row - 1) * lines + col) →
    s.regs.read 3#5 = BitVec.ofNat 64 (rem' + 1) →
    s.regs.read 4#5 = p.tmp + off8 (col * L + row) →
    s.regs.read 5#5 = p.tmp + off8 ((col + 1) * L + row) →
    s.regs.read 6#5 = p.tmp + off8 ((col + 2) * L + row) →
    s.regs.read 7#5 = p.tmp + off8 ((col + 3) * L + row) →
    s.regs.read 11#5 = p.r → s.regs.read 15#5 = off8 lines →
    s.regs.read 20#5 = p.res → s.regs.read 25#5 = p.l → s.regs.read 26#5 = p.d → s.regs.read 27#5 = p.u →
    s.readVReg64 0#5 = one64 → s.readVReg64 2#5 = fpNeg fpFormat64 a →
    s.readVReg64 8#5 = b → s.readVReg64 9#5 = a →
    s.readVReg64 16#5 = b0 → s.readVReg64 17#5 = b1 → s.readVReg64 18#5 = b2 → s.readVReg64 19#5 = b3 →
    s.readVReg64 20#5 = p0 → s.readVReg64 21#5 = p1 → s.readVReg64 22#5 = p2 → s.readVReg64 23#5 = p3 →
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧ s'.sp = s.sp ∧
      solveIndirectOptCode.LoadedA s'.mem ∧ solveIndirectHookCode.LoadedA s'.mem ∧ solveIndirectTailCode.LoadedA s'.mem ∧
      IndirectFastMemOk Z x22 x23 p (lines * L) s'.mem ∧
      MemModScratch Z p (lines * L) m0 s'.mem ∧
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 → j ≠ 7#5 → s'.regs.read j = s.regs.read j) ∧
      (∀ v : BitVec 5, v = 0#5 ∨ v = 1#5 ∨ v = 2#5 ∨ v = 8#5 ∨ v = 9#5 → s'.readVReg64 v = s.readVReg64 v) ∧
      (s'.pc = 0x1f01448#64 ∨
       (s'.pc = 0x1f012cc#64 ∧
        s'.regs.read 0#5 = off8 ((L - 1) * lines + col) ∧
        s'.regs.read 4#5 = p.tmp + off8 ((col + 1) * L) ∧
        s'.regs.read 5#5 = p.tmp + off8 ((col + 2) * L) ∧
        s'.regs.read 6#5 = p.tmp + off8 ((col + 3) * L) ∧
        s'.regs.read 7#5 = p.tmp + off8 ((col + 4) * L) ∧
        ∃ bo0 bo1 bo2 bo3 ro0 ro1 ro2 ro3 resOut tmpOut,
          s'.readVReg64 16#5 = bo0 ∧ s'.readVReg64 17#5 = bo1 ∧ s'.readVReg64 18#5 = bo2 ∧ s'.readVReg64 19#5 = bo3 ∧
          s'.readVReg64 20#5 = ro0 ∧ s'.readVReg64 21#5 = ro1 ∧ s'.readVReg64 22#5 = ro2 ∧ s'.readVReg64 23#5 = ro3 ∧
          OptIndMapsAgree p (lines * L) s'.mem resOut tmpOut ∧
          let arr := arrOfMem a b p m0
          let π := transposePerm lines L
          fwdSweep arr π (col * L + row) (rem' + 1) b0 p0 resM tmpM =
            some (bo0, ro0, fun i => if ∃ r, row ≤ r ∧ r < L ∧ i = r * lines + col then resOut i else resM i,
                            fun t => if col * L + row ≤ t ∧ t < (col + 1) * L then tmpOut t else tmpM t) ∧
          fwdSweep arr π ((col + 1) * L + row) (rem' + 1) b1 p1 resM tmpM =
            some (bo1, ro1, fun i => if ∃ r, row ≤ r ∧ r < L ∧ i = r * lines + (col + 1) then resOut i else resM i,
                            fun t => if (col + 1) * L + row ≤ t ∧ t < (col + 2) * L then tmpOut t else tmpM t) ∧
          fwdSweep arr π ((col + 2) * L + row) (rem' + 1) b2 p2 resM tmpM =
            some (bo2, ro2, fun i => if ∃ r, row ≤ r ∧ r < L ∧ i = r * lines + (col + 2) then resOut i else resM i,
                            fun t => if (col + 2) * L + row ≤ t ∧ t < (col + 3) * L then tmpOut t else tmpM t) ∧
          fwdSweep arr π ((col + 3) * L + row) (rem' + 1) b3 p3 resM tmpM =
            some (bo3, ro3, fun i => if ∃ r, row ≤ r ∧ r < L ∧ i = r * lines + (col + 3) then resOut i else resM i,
                            fun t => if (col + 3) * L + row ≤ t ∧ t < (col + 4) * L then tmpOut t else tmpM t) ∧
          (∀ i, (∀ r, row ≤ r → r < L → ∀ k ≤ 3, i ≠ r * lines + (col + k)) → resOut i = resM i) ∧
          (∀ t, (∀ k ≤ 3, ¬ ((col + k) * L + row ≤ t ∧ t < (col + k + 1) * L)) → tmpOut t = tmpM t))) := by
  have hn64 : 8 * (lines * L) < 2 ^ 64 := by omega
  let arr := arrOfMem a b p m0
  let π := transposePerm lines L
  have hpi : ∀ k ≤ 3, ∀ r < L, π ((col + k) * L + r) = r * lines + (col + k) :=
    fun k _ r hr => transposePerm_eq lines L (col + k) r hr
  have htmpLt : ∀ k ≤ 3, ∀ r < L, (col + k) * L + r < lines * L := fun k hk r hr => by
    have h1 : (col + k) * L + L = (col + k + 1) * L := by rw [Nat.succ_mul]
    have h2 : (col + k + 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega)
    omega
  have hrowLt : ∀ r < L, r * lines + col + 3 < lines * L := fun r hr => by
    have h1 : r * lines + lines = (r + 1) * lines := by rw [Nat.succ_mul]
    have h2 : (r + 1) * lines ≤ L * lines := Nat.mul_le_mul_right lines (by omega)
    rw [Nat.mul_comm lines L]; omega
  intro rem'
  induction rem' with
  | zero =>
    intro row s b0 b1 b2 b3 p0 p1 p2 p3 resM tmpM hrow1 hsum hpc hrun hldO hldH hldT hfm hscr hagr
      h0 h3 h4 h5 h6 h7 h11 h15 h20 h25 h26 h27 hd0 hd2 hd8 hd9 hd16 hd17 hd18 hd19 hd20 hd21 hd22 hd23
    have hrow2 : row < L := by omega
    have hrowEq : row = L - 1 := by omega
    have ⟨hrS, hlS, hdS, huS, _⟩ := arrOfMem_eq_of_scratch hn64 hg hfm0 hscr
    have hPrevLt : (row - 1) * lines + col + 3 < lines * L := hrowLt (row - 1) (by omega)
    have hCurLt : row * lines + col + 3 < lines * L := hrowLt row hrow2
    obtain ⟨sA, hSA, hpcA, hrunA, hmemA, hspA, hAr, hA0, hA4, hA5, hA6, hA7, hAv, hAd16, hAd17, hAd18, hAd19⟩ :=
      opt_ind_fwd_p1a hL hlines hn32 hcol hrow1 hrow2 hpc hrun hldO hfm h0 h4 h5 h6 h7 h15 h27 hd9 hd16 hd17 hd18 hd19
        (huS _ (by omega)) (huS _ (by omega)) (huS _ (by omega)) (huS _ (by omega))
    let tv0 := fpMul64 b0 (fpMul64 (arr.u ((row - 1) * lines + col)) a)
    let tv1 := fpMul64 b1 (fpMul64 (arr.u ((row - 1) * lines + col + 1)) a)
    let tv2 := fpMul64 b2 (fpMul64 (arr.u ((row - 1) * lines + col + 2)) a)
    let tv3 := fpMul64 b3 (fpMul64 (arr.u ((row - 1) * lines + col + 3)) a)
    have hfmA : IndirectFastMemOk Z x22 x23 p (lines * L) sA.mem := by
      rw [hmemA]; exact (((hfm.writeTmp (htmpLt 0 (by omega) row hrow2) tv0).writeTmp (htmpLt 1 (by omega) row hrow2) tv1).writeTmp (htmpLt 2 (by omega) row hrow2) tv2).writeTmp (htmpLt 3 (by omega) row hrow2) tv3
    have hldOA : solveIndirectOptCode.LoadedA sA.mem := by
      rw [hmemA]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64 hldO (hfm.wrTmp _ (by omega) (htmpLt 0 (by omega) row hrow2))) (canWrite_write64 (hfm.wrTmp _ (by omega) (htmpLt 1 (by omega) row hrow2)))) (canWrite_write64 (canWrite_write64 (hfm.wrTmp _ (by omega) (htmpLt 2 (by omega) row hrow2))))) (canWrite_write64 (canWrite_write64 (canWrite_write64 (hfm.wrTmp _ (by omega) (htmpLt 3 (by omega) row hrow2)))))
    have hldHA : solveIndirectHookCode.LoadedA sA.mem := by
      rw [hmemA]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64 hldH (hfm.wrTmp _ (by omega) (htmpLt 0 (by omega) row hrow2))) (canWrite_write64 (hfm.wrTmp _ (by omega) (htmpLt 1 (by omega) row hrow2)))) (canWrite_write64 (canWrite_write64 (hfm.wrTmp _ (by omega) (htmpLt 2 (by omega) row hrow2))))) (canWrite_write64 (canWrite_write64 (canWrite_write64 (hfm.wrTmp _ (by omega) (htmpLt 3 (by omega) row hrow2)))))
    have hldTA : solveIndirectTailCode.LoadedA sA.mem := by
      rw [hmemA]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64 hldT (hfm.wrTmp _ (by omega) (htmpLt 0 (by omega) row hrow2))) (canWrite_write64 (hfm.wrTmp _ (by omega) (htmpLt 1 (by omega) row hrow2)))) (canWrite_write64 (canWrite_write64 (hfm.wrTmp _ (by omega) (htmpLt 2 (by omega) row hrow2))))) (canWrite_write64 (canWrite_write64 (canWrite_write64 (hfm.wrTmp _ (by omega) (htmpLt 3 (by omega) row hrow2)))))
    have hscrA : MemModScratch Z p (lines * L) m0 sA.mem := by
      rw [hmemA]; exact memModScratch_writeTmp (memModScratch_writeTmp (memModScratch_writeTmp (memModScratch_writeTmp hscr (by omega) (htmpLt 0 (by omega) row hrow2) _) (by omega) (htmpLt 1 (by omega) row hrow2) _) (by omega) (htmpLt 2 (by omega) row hrow2) _) (by omega) (htmpLt 3 (by omega) row hrow2) _
    have ⟨hrA, hlA, hdA, _, _⟩ := arrOfMem_eq_of_scratch hn64 hg hfm0 hscrA
    obtain ⟨sB, hSB, hpcB, hrunB, hmemB, hspB, hBr, hBv, hBd16, hBd17, hBd18, hBd19, hBd28, hBd29, hBd30, hBd31⟩ :=
      opt_ind_fwd_p1b hL hlines hn32 hcol hrow2 hpcA hrunA hldOA hfmA hA0
        ((hAr 25#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h25)
        ((hAr 26#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h26)
        ((hAv 8#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd8)
        ((hAv 9#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd9)
        hAd16 hAd17 hAd18 hAd19
        (hdA _ (by omega)) (hdA _ (by omega)) (hdA _ (by omega)) (hdA _ (by omega))
        (hlA _ (by omega)) (hlA _ (by omega)) (hlA _ (by omega)) (hlA _ (by omega))
    obtain ⟨sC, hSC, hrunC, hmemC, hspC, hCr, hCv, hresC⟩ :=
      opt_ind_fwd_p2 hpcB hrunB (hmemB ▸ hldOA)
        ((hBv 0#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hAv 0#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd0))
        hBd16 hBd17 hBd18 hBd19
    have hSAC := (hSA.trans hSB).trans hSC
    have hmAC : sC.mem = sA.mem := hmemC.trans hmemB
    have hspAC : sC.sp = s.sp := (hspC.trans hspB).trans hspA
    have hCrKeep : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 → j ≠ 7#5 → sC.regs.read j = s.regs.read j :=
      fun j a0 a1 a3 a4 a5 a6 a7 => by rw [hCr]; exact (hBr j a1).trans (hAr j a0 a1 a4 a5 a6 a7)
    have hCvKeep : ∀ v : BitVec 5, v = 0#5 ∨ v = 1#5 ∨ v = 2#5 ∨ v = 8#5 ∨ v = 9#5 → sC.readVReg64 v = s.readVReg64 v := fun v hv => by
      rcases hv with rfl | rfl | rfl | rfl | rfl <;>
        exact (hCv _ (by decide) (by decide) (by decide) (by decide)).trans
          ((hBv _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            (hAv _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
    rcases hresC with hfb | ⟨hpcC, hz0, hz1, hz2, hz3, hCd16, hCd17, hCd18, hCd19⟩
    · exact ⟨sC, hSAC, hrunC, hspAC, hmAC ▸ hldOA, hmAC ▸ hldHA, hmAC ▸ hldTA, hmAC ▸ hfmA, hmAC ▸ hscrA, hCrKeep, hCvKeep, .inl hfb⟩
    obtain ⟨sD, hSD, hpcD, hrunD, hmemD, hspD, hDr, hD3, hDv, hDy0, hDy1, hDy2, hDy3⟩ :=
      opt_ind_fwd_p3 (r0 := arr.r (row * lines + col)) (r1 := arr.r (row * lines + col + 1)) (r2 := arr.r (row * lines + col + 2)) (r3 := arr.r (row * lines + col + 3)) (rem' := 0) hL hlines hn32 hcol hrow2 (by omega) hpcC hrunC (hmAC ▸ hldOA) (hmAC ▸ hfmA)
        (by rw [hCr, hBr 0#5 (by decide)]; exact hA0) (by rw [hCr, hBr 3#5 (by decide), hAr 3#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3)
        ((hCrKeep 11#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h11)
        ((hCrKeep 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20)
        ((hCvKeep 2#5 (by decide)).trans hd2) hCd16 hCd17 hCd18 hCd19
        ((hCv 20#5 (by decide) (by decide) (by decide) (by decide)).trans ((hBv 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hAv 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd20)))
        ((hCv 21#5 (by decide) (by decide) (by decide) (by decide)).trans ((hBv 21#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hAv 21#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd21)))
        ((hCv 22#5 (by decide) (by decide) (by decide) (by decide)).trans ((hBv 22#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hAv 22#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd22)))
        ((hCv 23#5 (by decide) (by decide) (by decide) (by decide)).trans ((hBv 23#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hAv 23#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd23)))
        ((hCv 28#5 (by decide) (by decide) (by decide) (by decide)).trans hBd28)
        ((hCv 29#5 (by decide) (by decide) (by decide) (by decide)).trans hBd29)
        ((hCv 30#5 (by decide) (by decide) (by decide) (by decide)).trans hBd30)
        ((hCv 31#5 (by decide) (by decide) (by decide) (by decide)).trans hBd31)
        (by rw [hmAC]; exact hrA _ (by omega)) (by rw [hmAC]; exact hrA _ (by omega)) (by rw [hmAC]; exact hrA _ (by omega)) (by rw [hmAC]; exact hrA _ (by omega))
    let b0' := fpDiv64 one64 (fp3Op fpFormat64 false false a (fp3Op fpFormat64 false true tv0 (arr.l (row * lines + col)) (arr.d (row * lines + col))).1 b).1
    let b1' := fpDiv64 one64 (fp3Op fpFormat64 false false a (fp3Op fpFormat64 false true tv1 (arr.l (row * lines + col + 1)) (arr.d (row * lines + col + 1))).1 b).1
    let b2' := fpDiv64 one64 (fp3Op fpFormat64 false false a (fp3Op fpFormat64 false true tv2 (arr.l (row * lines + col + 2)) (arr.d (row * lines + col + 2))).1 b).1
    let b3' := fpDiv64 one64 (fp3Op fpFormat64 false false a (fp3Op fpFormat64 false true tv3 (arr.l (row * lines + col + 3)) (arr.d (row * lines + col + 3))).1 b).1
    let y0' := fpMul64 b0' (fp3Op fpFormat64 false false (fpMul64 (arr.l (row * lines + col)) (fpNeg fpFormat64 a)) p0 (arr.r (row * lines + col))).1
    let y1' := fpMul64 b1' (fp3Op fpFormat64 false false (fpMul64 (arr.l (row * lines + col + 1)) (fpNeg fpFormat64 a)) p1 (arr.r (row * lines + col + 1))).1
    let y2' := fpMul64 b2' (fp3Op fpFormat64 false false (fpMul64 (arr.l (row * lines + col + 2)) (fpNeg fpFormat64 a)) p2 (arr.r (row * lines + col + 2))).1
    let y3' := fpMul64 b3' (fp3Op fpFormat64 false false (fpMul64 (arr.l (row * lines + col + 3)) (fpNeg fpFormat64 a)) p3 (arr.r (row * lines + col + 3))).1
    let tmp1 : Nat → Word := fun t => if t = (col + 3) * L + row then tv3 else if t = (col + 2) * L + row then tv2 else if t = (col + 1) * L + row then tv1 else if t = col * L + row then tv0 else tmpM t
    let res1 : Nat → Word := fun i => if i = row * lines + col + 3 then y3' else if i = row * lines + col + 2 then y2' else if i = row * lines + col + 1 then y1' else if i = row * lines + col then y0' else resM i
    have hfmD : IndirectFastMemOk Z x22 x23 p (lines * L) sD.mem := by
      rw [hmemD, hmAC]; exact (((hfmA.writeRes (by omega) y0').writeRes (by omega) y1').writeRes (by omega) y2').writeRes (by omega) y3'
    have hldOD : solveIndirectOptCode.LoadedA sD.mem := by
      rw [hmemD, hmAC]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64 hldOA (hfmA.wrRes _ (by omega))) (canWrite_write64 (hfmA.wrRes _ (by omega)))) (canWrite_write64 (canWrite_write64 (hfmA.wrRes _ (by omega))))) (canWrite_write64 (canWrite_write64 (canWrite_write64 (hfmA.wrRes _ (by omega)))))
    have hldHD : solveIndirectHookCode.LoadedA sD.mem := by
      rw [hmemD, hmAC]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64 hldHA (hfmA.wrRes _ (by omega))) (canWrite_write64 (hfmA.wrRes _ (by omega)))) (canWrite_write64 (canWrite_write64 (hfmA.wrRes _ (by omega))))) (canWrite_write64 (canWrite_write64 (canWrite_write64 (hfmA.wrRes _ (by omega)))))
    have hldTD : solveIndirectTailCode.LoadedA sD.mem := by
      rw [hmemD, hmAC]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64 hldTA (hfmA.wrRes _ (by omega))) (canWrite_write64 (hfmA.wrRes _ (by omega)))) (canWrite_write64 (canWrite_write64 (hfmA.wrRes _ (by omega))))) (canWrite_write64 (canWrite_write64 (canWrite_write64 (hfmA.wrRes _ (by omega)))))
    have hscrD : MemModScratch Z p (lines * L) m0 sD.mem := by
      rw [hmemD, hmAC]; exact memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes hscrA (by omega) _) (by omega) _) (by omega) _) (by omega) _
    have hagrA : OptIndMapsAgree p (lines * L) sA.mem resM tmp1 := by
      rw [hmemA]
      exact optIndMapsAgree_writeTmp hn64 hg (by omega) (htmpLt 3 (by omega) row hrow2)
        (optIndMapsAgree_writeTmp hn64 hg (by omega) (htmpLt 2 (by omega) row hrow2)
          (optIndMapsAgree_writeTmp hn64 hg (by omega) (htmpLt 1 (by omega) row hrow2)
            (optIndMapsAgree_writeTmp hn64 hg (by omega) (htmpLt 0 (by omega) row hrow2) hagr tv0) tv1) tv2) tv3
    have hagrD : OptIndMapsAgree p (lines * L) sD.mem res1 tmp1 := by
      rw [hmemD, hmAC]
      exact optIndMapsAgree_writeRes hn64 hg (by omega)
        (optIndMapsAgree_writeRes hn64 hg (by omega)
          (optIndMapsAgree_writeRes hn64 hg (by omega)
            (optIndMapsAgree_writeRes hn64 hg (by omega) hagrA y0') y1') y2') y3'
    refine ⟨sD, hSAC.trans hSD, hrunD, hspD.trans hspAC, hldOD, hldHD, hldTD, hfmD, hscrD,
      fun j a0 a1 a3 a4 a5 a6 a7 => (hDr j a1 a3).trans (hCrKeep j a0 a1 a3 a4 a5 a6 a7),
      fun v hv => by rcases hv with rfl | rfl | rfl | rfl | rfl <;> exact (hDv _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hCvKeep _ (by decide)),
      .inr ⟨by simpa using hpcD,
        by rw [hDr 0#5 (by decide) (by decide), hCr, hBr 0#5 (by decide), hA0, hrowEq],
        by rw [hDr 4#5 (by decide) (by decide), hCr, hBr 4#5 (by decide), hA4, show col * L + row + 1 = (col + 1) * L by rw [Nat.succ_mul]; omega],
        by rw [hDr 5#5 (by decide) (by decide), hCr, hBr 5#5 (by decide), hA5, show (col + 1) * L + row + 1 = (col + 2) * L by rw [Nat.succ_mul (col + 1)]; omega],
        by rw [hDr 6#5 (by decide) (by decide), hCr, hBr 6#5 (by decide), hA6, show (col + 2) * L + row + 1 = (col + 3) * L by rw [Nat.succ_mul (col + 2)]; omega],
        by rw [hDr 7#5 (by decide) (by decide), hCr, hBr 7#5 (by decide), hA7, show (col + 3) * L + row + 1 = (col + 4) * L by rw [Nat.succ_mul (col + 3)]; omega],
        b0', b1', b2', b3', y0', y1', y2', y3', res1, tmp1,
        (hDv 16#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hCd16,
        (hDv 17#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hCd17,
        (hDv 18#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hCd18,
        (hDv 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hCd19,
        hDy0, hDy1, hDy2, hDy3, hagrD, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · change fwdSweep arr π _ _ _ _ _ _ = _; rw [fwdSweep]; dsimp only; have hp0 : ∀ r < L, π (col * L + r) = r * lines + col := fun r h => hpi 0 (by omega) r h
      rw [show col * L + row - 1 = col * L + (row - 1) by omega, hp0 (row - 1) (by omega), hp0 row hrow2,
          show arr.a = a from rfl, show arr.b = b from rfl, thomasFwdStep_some (by exact hz0)]; dsimp only [fwdSweep]
      congr 1; congr 1; congr 1; congr 1
      · funext i
        have hiff : (∃ r, row ≤ r ∧ r < L ∧ i = r * lines + col) ↔ i = row * lines + col := by
          constructor
          · rintro ⟨r, h1, h2, h3⟩; rw [show r = row by omega] at h3; omega
          · exact fun h => ⟨row, Nat.le_refl _, hrow2, by omega⟩
        simp only [hiff]; split
        · subst i; simp [res1] <;> rfl
        · rfl
      · funext t
        have hiff : (col * L + row ≤ t ∧ t < (col + 1) * L) ↔ t = col * L + row := by rw [Nat.succ_mul col]; omega
        simp only [hiff]; split
        · subst t; simp only [tmp1, ↓reduceIte, show col * L + row ≠ (col + 1) * L + row by intro h; have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < L) (Nat.add_right_cancel h); omega, show col * L + row ≠ (col + 2) * L + row by intro h; have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < L) (Nat.add_right_cancel h); omega, show col * L + row ≠ (col + 3) * L + row by intro h; have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < L) (Nat.add_right_cancel h); omega] <;> rfl
        · rfl

    · change fwdSweep arr π _ _ _ _ _ _ = _; rw [fwdSweep]; dsimp only
      rw [show (col + 1) * L + row - 1 = (col + 1) * L + (row - 1) by omega, hpi 1 (by omega) (row - 1) (by omega), hpi 1 (by omega) row hrow2,
          show (row - 1) * lines + (col + 1) = (row - 1) * lines + col + 1 by omega, show row * lines + (col + 1) = row * lines + col + 1 by omega,
          show arr.a = a from rfl, show arr.b = b from rfl, thomasFwdStep_some (by exact hz1)]; dsimp only [fwdSweep]
      congr 1; congr 1; congr 1; congr 1
      · funext i
        have hiff : (∃ r, row ≤ r ∧ r < L ∧ i = r * lines + (col + 1)) ↔ i = row * lines + col + 1 := by
          constructor
          · rintro ⟨r, h1, h2, h3⟩; rw [show r = row by omega] at h3; omega
          · exact fun h => ⟨row, Nat.le_refl _, hrow2, by omega⟩
        simp only [hiff]; split
        · subst i; simp [res1] <;> rfl
        · rfl
      · funext t
        have hiff : ((col + 1) * L + row ≤ t ∧ t < (col + 2) * L) ↔ t = (col + 1) * L + row := by rw [Nat.succ_mul (col + 1)]; omega
        simp only [hiff]; split
        · subst t; simp only [tmp1, ↓reduceIte, show (col + 1) * L + row ≠ (col + 2) * L + row by intro h; have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < L) (Nat.add_right_cancel h); omega, show (col + 1) * L + row ≠ (col + 3) * L + row by intro h; have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < L) (Nat.add_right_cancel h); omega] <;> rfl
        · rfl

    · change fwdSweep arr π _ _ _ _ _ _ = _; rw [fwdSweep]; dsimp only
      rw [show (col + 2) * L + row - 1 = (col + 2) * L + (row - 1) by omega, hpi 2 (by omega) (row - 1) (by omega), hpi 2 (by omega) row hrow2,
          show (row - 1) * lines + (col + 2) = (row - 1) * lines + col + 2 by omega, show row * lines + (col + 2) = row * lines + col + 2 by omega,
          show arr.a = a from rfl, show arr.b = b from rfl, thomasFwdStep_some (by exact hz2)]; dsimp only [fwdSweep]
      congr 1; congr 1; congr 1; congr 1
      · funext i
        have hiff : (∃ r, row ≤ r ∧ r < L ∧ i = r * lines + (col + 2)) ↔ i = row * lines + col + 2 := by
          constructor
          · rintro ⟨r, h1, h2, h3⟩; rw [show r = row by omega] at h3; omega
          · exact fun h => ⟨row, Nat.le_refl _, hrow2, by omega⟩
        simp only [hiff]; split
        · subst i; simp [res1] <;> rfl
        · rfl
      · funext t
        have hiff : ((col + 2) * L + row ≤ t ∧ t < (col + 3) * L) ↔ t = (col + 2) * L + row := by rw [Nat.succ_mul (col + 2)]; omega
        simp only [hiff]; split
        · subst t; simp only [tmp1, ↓reduceIte, show (col + 2) * L + row ≠ (col + 3) * L + row by intro h; have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < L) (Nat.add_right_cancel h); omega] <;> rfl
        · rfl

    · change fwdSweep arr π _ _ _ _ _ _ = _; rw [fwdSweep]; dsimp only
      rw [show (col + 3) * L + row - 1 = (col + 3) * L + (row - 1) by omega, hpi 3 (by omega) (row - 1) (by omega), hpi 3 (by omega) row hrow2,
          show (row - 1) * lines + (col + 3) = (row - 1) * lines + col + 3 by omega, show row * lines + (col + 3) = row * lines + col + 3 by omega,
          show arr.a = a from rfl, show arr.b = b from rfl, thomasFwdStep_some (by exact hz3)]; dsimp only [fwdSweep]
      congr 1; congr 1; congr 1; congr 1
      · funext i
        have hiff : (∃ r, row ≤ r ∧ r < L ∧ i = r * lines + (col + 3)) ↔ i = row * lines + col + 3 := by
          constructor
          · rintro ⟨r, h1, h2, h3⟩; rw [show r = row by omega] at h3; omega
          · exact fun h => ⟨row, Nat.le_refl _, hrow2, by omega⟩
        simp only [hiff]; split
        · subst i; simp [res1] <;> rfl
        · rfl
      · funext t
        have hiff : ((col + 3) * L + row ≤ t ∧ t < (col + 4) * L) ↔ t = (col + 3) * L + row := by rw [Nat.succ_mul (col + 3)]; omega
        simp only [hiff]; split
        · subst t; simp only [tmp1, ↓reduceIte] <;> rfl
        · rfl

    · intro i hi; simp only [res1, ↓reduceIte, Nat.add_assoc, hi row (Nat.le_refl _) hrow2 3 (by omega), hi row (Nat.le_refl _) hrow2 2 (by omega), hi row (Nat.le_refl _) hrow2 1 (by omega), show i ≠ row * lines + col from hi row (Nat.le_refl _) hrow2 0 (by omega)]
    · intro t ht
      have hne : ∀ k ≤ 3, t ≠ (col + k) * L + row := fun k hk heq => ht k hk ⟨by omega, by rw [Nat.succ_mul]; omega⟩
      simp only [↓reduceIte, tmp1, hne 3 (by omega), hne 2 (by omega), hne 1 (by omega), show t ≠ col * L + row from hne 0 (by omega)]
  | succ k ih =>
    intro row s b0 b1 b2 b3 p0 p1 p2 p3 resM tmpM hrow1 hsum hpc hrun hldO hldH hldT hfm hscr hagr
      h0 h3 h4 h5 h6 h7 h11 h15 h20 h25 h26 h27 hd0 hd2 hd8 hd9 hd16 hd17 hd18 hd19 hd20 hd21 hd22 hd23
    have hrow2 : row < L := by omega
    have ⟨hrS, hlS, hdS, huS, _⟩ := arrOfMem_eq_of_scratch hn64 hg hfm0 hscr
    have hPrevLt : (row - 1) * lines + col + 3 < lines * L := hrowLt (row - 1) (by omega)
    have hCurLt : row * lines + col + 3 < lines * L := hrowLt row hrow2
    obtain ⟨sA, hSA, hpcA, hrunA, hmemA, hspA, hAr, hA0, hA4, hA5, hA6, hA7, hAv, hAd16, hAd17, hAd18, hAd19⟩ :=
      opt_ind_fwd_p1a hL hlines hn32 hcol hrow1 hrow2 hpc hrun hldO hfm h0 h4 h5 h6 h7 h15 h27 hd9 hd16 hd17 hd18 hd19
        (huS _ (by omega)) (huS _ (by omega)) (huS _ (by omega)) (huS _ (by omega))
    let tv0 := fpMul64 b0 (fpMul64 (arr.u ((row - 1) * lines + col)) a)
    let tv1 := fpMul64 b1 (fpMul64 (arr.u ((row - 1) * lines + col + 1)) a)
    let tv2 := fpMul64 b2 (fpMul64 (arr.u ((row - 1) * lines + col + 2)) a)
    let tv3 := fpMul64 b3 (fpMul64 (arr.u ((row - 1) * lines + col + 3)) a)
    have hfmA : IndirectFastMemOk Z x22 x23 p (lines * L) sA.mem := by
      rw [hmemA]; exact (((hfm.writeTmp (htmpLt 0 (by omega) row hrow2) tv0).writeTmp (htmpLt 1 (by omega) row hrow2) tv1).writeTmp (htmpLt 2 (by omega) row hrow2) tv2).writeTmp (htmpLt 3 (by omega) row hrow2) tv3
    have hldOA : solveIndirectOptCode.LoadedA sA.mem := by
      rw [hmemA]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64 hldO (hfm.wrTmp _ (by omega) (htmpLt 0 (by omega) row hrow2))) (canWrite_write64 (hfm.wrTmp _ (by omega) (htmpLt 1 (by omega) row hrow2)))) (canWrite_write64 (canWrite_write64 (hfm.wrTmp _ (by omega) (htmpLt 2 (by omega) row hrow2))))) (canWrite_write64 (canWrite_write64 (canWrite_write64 (hfm.wrTmp _ (by omega) (htmpLt 3 (by omega) row hrow2)))))
    have hldHA : solveIndirectHookCode.LoadedA sA.mem := by
      rw [hmemA]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64 hldH (hfm.wrTmp _ (by omega) (htmpLt 0 (by omega) row hrow2))) (canWrite_write64 (hfm.wrTmp _ (by omega) (htmpLt 1 (by omega) row hrow2)))) (canWrite_write64 (canWrite_write64 (hfm.wrTmp _ (by omega) (htmpLt 2 (by omega) row hrow2))))) (canWrite_write64 (canWrite_write64 (canWrite_write64 (hfm.wrTmp _ (by omega) (htmpLt 3 (by omega) row hrow2)))))
    have hldTA : solveIndirectTailCode.LoadedA sA.mem := by
      rw [hmemA]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64 hldT (hfm.wrTmp _ (by omega) (htmpLt 0 (by omega) row hrow2))) (canWrite_write64 (hfm.wrTmp _ (by omega) (htmpLt 1 (by omega) row hrow2)))) (canWrite_write64 (canWrite_write64 (hfm.wrTmp _ (by omega) (htmpLt 2 (by omega) row hrow2))))) (canWrite_write64 (canWrite_write64 (canWrite_write64 (hfm.wrTmp _ (by omega) (htmpLt 3 (by omega) row hrow2)))))
    have hscrA : MemModScratch Z p (lines * L) m0 sA.mem := by
      rw [hmemA]; exact memModScratch_writeTmp (memModScratch_writeTmp (memModScratch_writeTmp (memModScratch_writeTmp hscr (by omega) (htmpLt 0 (by omega) row hrow2) _) (by omega) (htmpLt 1 (by omega) row hrow2) _) (by omega) (htmpLt 2 (by omega) row hrow2) _) (by omega) (htmpLt 3 (by omega) row hrow2) _
    have ⟨hrA, hlA, hdA, _, _⟩ := arrOfMem_eq_of_scratch hn64 hg hfm0 hscrA
    obtain ⟨sB, hSB, hpcB, hrunB, hmemB, hspB, hBr, hBv, hBd16, hBd17, hBd18, hBd19, hBd28, hBd29, hBd30, hBd31⟩ :=
      opt_ind_fwd_p1b hL hlines hn32 hcol hrow2 hpcA hrunA hldOA hfmA hA0
        ((hAr 25#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h25)
        ((hAr 26#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h26)
        ((hAv 8#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd8)
        ((hAv 9#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd9)
        hAd16 hAd17 hAd18 hAd19
        (hdA _ (by omega)) (hdA _ (by omega)) (hdA _ (by omega)) (hdA _ (by omega))
        (hlA _ (by omega)) (hlA _ (by omega)) (hlA _ (by omega)) (hlA _ (by omega))
    obtain ⟨sC, hSC, hrunC, hmemC, hspC, hCr, hCv, hresC⟩ :=
      opt_ind_fwd_p2 hpcB hrunB (hmemB ▸ hldOA)
        ((hBv 0#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hAv 0#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd0))
        hBd16 hBd17 hBd18 hBd19
    have hSAC := (hSA.trans hSB).trans hSC
    have hmAC : sC.mem = sA.mem := hmemC.trans hmemB
    have hspAC : sC.sp = s.sp := (hspC.trans hspB).trans hspA
    have hCrKeep : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 → j ≠ 7#5 → sC.regs.read j = s.regs.read j :=
      fun j a0 a1 a3 a4 a5 a6 a7 => by rw [hCr]; exact (hBr j a1).trans (hAr j a0 a1 a4 a5 a6 a7)
    have hCvKeep : ∀ v : BitVec 5, v = 0#5 ∨ v = 1#5 ∨ v = 2#5 ∨ v = 8#5 ∨ v = 9#5 → sC.readVReg64 v = s.readVReg64 v := fun v hv => by
      rcases hv with rfl | rfl | rfl | rfl | rfl <;>
        exact (hCv _ (by decide) (by decide) (by decide) (by decide)).trans
          ((hBv _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            (hAv _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
    rcases hresC with hfb | ⟨hpcC, hz0, hz1, hz2, hz3, hCd16, hCd17, hCd18, hCd19⟩
    · exact ⟨sC, hSAC, hrunC, hspAC, hmAC ▸ hldOA, hmAC ▸ hldHA, hmAC ▸ hldTA, hmAC ▸ hfmA, hmAC ▸ hscrA, hCrKeep, hCvKeep, .inl hfb⟩
    obtain ⟨sD, hSD, hpcD, hrunD, hmemD, hspD, hDr, hD3, hDv, hDy0, hDy1, hDy2, hDy3⟩ :=
      opt_ind_fwd_p3 (r0 := arr.r (row * lines + col)) (r1 := arr.r (row * lines + col + 1)) (r2 := arr.r (row * lines + col + 2)) (r3 := arr.r (row * lines + col + 3)) (rem' := k + 1) hL hlines hn32 hcol hrow2 (by omega) hpcC hrunC (hmAC ▸ hldOA) (hmAC ▸ hfmA)
        (by rw [hCr, hBr 0#5 (by decide)]; exact hA0) (by rw [hCr, hBr 3#5 (by decide), hAr 3#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3)
        ((hCrKeep 11#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h11)
        ((hCrKeep 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20)
        ((hCvKeep 2#5 (by decide)).trans hd2) hCd16 hCd17 hCd18 hCd19
        ((hCv 20#5 (by decide) (by decide) (by decide) (by decide)).trans ((hBv 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hAv 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd20)))
        ((hCv 21#5 (by decide) (by decide) (by decide) (by decide)).trans ((hBv 21#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hAv 21#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd21)))
        ((hCv 22#5 (by decide) (by decide) (by decide) (by decide)).trans ((hBv 22#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hAv 22#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd22)))
        ((hCv 23#5 (by decide) (by decide) (by decide) (by decide)).trans ((hBv 23#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hAv 23#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd23)))
        ((hCv 28#5 (by decide) (by decide) (by decide) (by decide)).trans hBd28)
        ((hCv 29#5 (by decide) (by decide) (by decide) (by decide)).trans hBd29)
        ((hCv 30#5 (by decide) (by decide) (by decide) (by decide)).trans hBd30)
        ((hCv 31#5 (by decide) (by decide) (by decide) (by decide)).trans hBd31)
        (by rw [hmAC]; exact hrA _ (by omega)) (by rw [hmAC]; exact hrA _ (by omega)) (by rw [hmAC]; exact hrA _ (by omega)) (by rw [hmAC]; exact hrA _ (by omega))
    let b0' := fpDiv64 one64 (fp3Op fpFormat64 false false a (fp3Op fpFormat64 false true tv0 (arr.l (row * lines + col)) (arr.d (row * lines + col))).1 b).1
    let b1' := fpDiv64 one64 (fp3Op fpFormat64 false false a (fp3Op fpFormat64 false true tv1 (arr.l (row * lines + col + 1)) (arr.d (row * lines + col + 1))).1 b).1
    let b2' := fpDiv64 one64 (fp3Op fpFormat64 false false a (fp3Op fpFormat64 false true tv2 (arr.l (row * lines + col + 2)) (arr.d (row * lines + col + 2))).1 b).1
    let b3' := fpDiv64 one64 (fp3Op fpFormat64 false false a (fp3Op fpFormat64 false true tv3 (arr.l (row * lines + col + 3)) (arr.d (row * lines + col + 3))).1 b).1
    let y0' := fpMul64 b0' (fp3Op fpFormat64 false false (fpMul64 (arr.l (row * lines + col)) (fpNeg fpFormat64 a)) p0 (arr.r (row * lines + col))).1
    let y1' := fpMul64 b1' (fp3Op fpFormat64 false false (fpMul64 (arr.l (row * lines + col + 1)) (fpNeg fpFormat64 a)) p1 (arr.r (row * lines + col + 1))).1
    let y2' := fpMul64 b2' (fp3Op fpFormat64 false false (fpMul64 (arr.l (row * lines + col + 2)) (fpNeg fpFormat64 a)) p2 (arr.r (row * lines + col + 2))).1
    let y3' := fpMul64 b3' (fp3Op fpFormat64 false false (fpMul64 (arr.l (row * lines + col + 3)) (fpNeg fpFormat64 a)) p3 (arr.r (row * lines + col + 3))).1
    let tmp1 : Nat → Word := fun t => if t = (col + 3) * L + row then tv3 else if t = (col + 2) * L + row then tv2 else if t = (col + 1) * L + row then tv1 else if t = col * L + row then tv0 else tmpM t
    let res1 : Nat → Word := fun i => if i = row * lines + col + 3 then y3' else if i = row * lines + col + 2 then y2' else if i = row * lines + col + 1 then y1' else if i = row * lines + col then y0' else resM i
    have hfmD : IndirectFastMemOk Z x22 x23 p (lines * L) sD.mem := by
      rw [hmemD, hmAC]; exact (((hfmA.writeRes (by omega) y0').writeRes (by omega) y1').writeRes (by omega) y2').writeRes (by omega) y3'
    have hldOD : solveIndirectOptCode.LoadedA sD.mem := by
      rw [hmemD, hmAC]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64 hldOA (hfmA.wrRes _ (by omega))) (canWrite_write64 (hfmA.wrRes _ (by omega)))) (canWrite_write64 (canWrite_write64 (hfmA.wrRes _ (by omega))))) (canWrite_write64 (canWrite_write64 (canWrite_write64 (hfmA.wrRes _ (by omega)))))
    have hldHD : solveIndirectHookCode.LoadedA sD.mem := by
      rw [hmemD, hmAC]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64 hldHA (hfmA.wrRes _ (by omega))) (canWrite_write64 (hfmA.wrRes _ (by omega)))) (canWrite_write64 (canWrite_write64 (hfmA.wrRes _ (by omega))))) (canWrite_write64 (canWrite_write64 (canWrite_write64 (hfmA.wrRes _ (by omega)))))
    have hldTD : solveIndirectTailCode.LoadedA sD.mem := by
      rw [hmemD, hmAC]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64 hldTA (hfmA.wrRes _ (by omega))) (canWrite_write64 (hfmA.wrRes _ (by omega)))) (canWrite_write64 (canWrite_write64 (hfmA.wrRes _ (by omega))))) (canWrite_write64 (canWrite_write64 (canWrite_write64 (hfmA.wrRes _ (by omega)))))
    have hscrD : MemModScratch Z p (lines * L) m0 sD.mem := by
      rw [hmemD, hmAC]; exact memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes hscrA (by omega) _) (by omega) _) (by omega) _) (by omega) _
    have hagrA : OptIndMapsAgree p (lines * L) sA.mem resM tmp1 := by
      rw [hmemA]
      exact optIndMapsAgree_writeTmp hn64 hg (by omega) (htmpLt 3 (by omega) row hrow2)
        (optIndMapsAgree_writeTmp hn64 hg (by omega) (htmpLt 2 (by omega) row hrow2)
          (optIndMapsAgree_writeTmp hn64 hg (by omega) (htmpLt 1 (by omega) row hrow2)
            (optIndMapsAgree_writeTmp hn64 hg (by omega) (htmpLt 0 (by omega) row hrow2) hagr tv0) tv1) tv2) tv3
    have hagrD : OptIndMapsAgree p (lines * L) sD.mem res1 tmp1 := by
      rw [hmemD, hmAC]
      exact optIndMapsAgree_writeRes hn64 hg (by omega)
        (optIndMapsAgree_writeRes hn64 hg (by omega)
          (optIndMapsAgree_writeRes hn64 hg (by omega)
            (optIndMapsAgree_writeRes hn64 hg (by omega) hagrA y0') y1') y2') y3'
    have hDkeep : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 → j ≠ 7#5 → sD.regs.read j = s.regs.read j :=
      fun j a0 a1 a3 a4 a5 a6 a7 => (hDr j a1 a3).trans (hCrKeep j a0 a1 a3 a4 a5 a6 a7)
    have hDvKeep : ∀ v : BitVec 5, v = 0#5 ∨ v = 1#5 ∨ v = 2#5 ∨ v = 8#5 ∨ v = 9#5 → sD.readVReg64 v = s.readVReg64 v := fun v hv => by
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> exact (hDv _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hCvKeep _ (by decide))
    obtain ⟨s', hSr, hrun', hsp', hldO', hldH', hldT', hfm', hscr', hr', hv', hres'⟩ :=
      ih (row + 1) sD b0' b1' b2' b3' y0' y1' y2' y3' res1 tmp1 (by omega) (by omega)
        (by simpa using hpcD) hrunD hldOD hldHD hldTD hfmD hscrD hagrD
        (by rw [hDr 0#5 (by decide) (by decide), hCr, hBr 0#5 (by decide), hA0, Nat.add_sub_cancel]) hD3
        (by rw [hDr 4#5 (by decide) (by decide), hCr, hBr 4#5 (by decide), hA4, show col * L + (row + 1) = col * L + row + 1 by omega])
        (by rw [hDr 5#5 (by decide) (by decide), hCr, hBr 5#5 (by decide), hA5, show (col + 1) * L + (row + 1) = (col + 1) * L + row + 1 by omega])
        (by rw [hDr 6#5 (by decide) (by decide), hCr, hBr 6#5 (by decide), hA6, show (col + 2) * L + (row + 1) = (col + 2) * L + row + 1 by omega])
        (by rw [hDr 7#5 (by decide) (by decide), hCr, hBr 7#5 (by decide), hA7, show (col + 3) * L + (row + 1) = (col + 3) * L + row + 1 by omega])
        ((hDkeep 11#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h11)
        ((hDkeep 15#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h15)
        ((hDkeep 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20)
        ((hDkeep 25#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h25)
        ((hDkeep 26#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h26)
        ((hDkeep 27#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h27)
        ((hDvKeep 0#5 (by decide)).trans hd0) ((hDvKeep 2#5 (by decide)).trans hd2)
        ((hDvKeep 8#5 (by decide)).trans hd8) ((hDvKeep 9#5 (by decide)).trans hd9)
        ((hDv 16#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hCd16)
        ((hDv 17#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hCd17)
        ((hDv 18#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hCd18)
        ((hDv 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hCd19)
        hDy0 hDy1 hDy2 hDy3
    refine ⟨s', (hSAC.trans hSD).trans hSr, hrun', hsp'.trans (hspD.trans hspAC), hldO', hldH', hldT', hfm', hscr',
      fun j a0 a1 a3 a4 a5 a6 a7 => (hr' j a0 a1 a3 a4 a5 a6 a7).trans (hDkeep j a0 a1 a3 a4 a5 a6 a7),
      fun v hv => (hv' v hv).trans (hDvKeep v hv), ?_⟩
    rcases hres' with hfb | ⟨hpc', h0', h4', h5', h6', h7', bo0, bo1, bo2, bo3, ro0, ro1, ro2, ro3, resOut, tmpOut,
        hd16', hd17', hd18', hd19', hd20', hd21', hd22', hd23', hagr', hsw0, hsw1, hsw2, hsw3, hpresR, hpresT⟩
    · exact .inl hfb
    · have hLift : ∀ (cOff : Nat) (bv pv bv' pv' tvV : Word) (hz : (evalFpCmp64 false (fp3Op fpFormat64 false false a (fp3Op fpFormat64 false true (fpMul64 bv (fpMul64 (arr.u ((row - 1) * lines + (col + cOff))) a)) (arr.l (row * lines + (col + cOff))) (arr.d (row * lines + (col + cOff)))).1 b).1 0#64).z = false),
          cOff ≤ 3 →
          tvV = fpMul64 bv (fpMul64 (arr.u ((row - 1) * lines + (col + cOff))) a) →
          bv' = fpDiv64 one64 (fp3Op fpFormat64 false false a (fp3Op fpFormat64 false true tvV (arr.l (row * lines + (col + cOff))) (arr.d (row * lines + (col + cOff)))).1 b).1 →
          pv' = fpMul64 bv' (fp3Op fpFormat64 false false (fpMul64 (arr.l (row * lines + (col + cOff))) (fpNeg fpFormat64 a)) pv (arr.r (row * lines + (col + cOff)))).1 →
          res1 (row * lines + (col + cOff)) = pv' → tmp1 ((col + cOff) * L + row) = tvV →
          ∀ (bo ro : Word),
          fwdSweep arr π ((col + cOff) * L + (row + 1)) (k + 1) bv' pv' res1 tmp1 =
            some (bo, ro, fun i => if ∃ r, row + 1 ≤ r ∧ r < L ∧ i = r * lines + (col + cOff) then resOut i else res1 i,
                          fun t => if (col + cOff) * L + (row + 1) ≤ t ∧ t < (col + cOff + 1) * L then tmpOut t else tmp1 t) →
          fwdSweep arr π ((col + cOff) * L + row) (k + 1 + 1) bv pv resM tmpM =
            some (bo, ro, fun i => if ∃ r, row ≤ r ∧ r < L ∧ i = r * lines + (col + cOff) then resOut i else resM i,
                          fun t => if (col + cOff) * L + row ≤ t ∧ t < (col + cOff + 1) * L then tmpOut t else tmpM t) := by
        intro cOff bv pv bv' pv' tvV hz hcOff htvE hbvE hpvE hr1E ht1E bo ro hsw
        rw [show k + 1 + 1 = (k + 1) + 1 from rfl, fwdSweep]; dsimp only
        rw [show (col + cOff) * L + row - 1 = (col + cOff) * L + (row - 1) by omega,
            hpi cOff hcOff (row - 1) (by omega), hpi cOff hcOff row hrow2,
            show arr.a = a from rfl, show arr.b = b from rfl, thomasFwdStep_some hz]; dsimp only
        rw [← htvE, ← hbvE, ← hpvE, show (col + cOff) * L + row + 1 = (col + cOff) * L + (row + 1) by omega]
        have hInd := fwdSweep_indep arr π ((col + cOff) * L + (row + 1)) (k + 1)
          (fun a' b' ha' hb' => transposePerm_inj lines L a' b' (by omega)
            (by have := htmpLt cOff hcOff (L - 1) (by omega); omega)
            (by have := htmpLt cOff hcOff (L - 1) (by omega); omega))
          bv' pv' (fun i => if i = row * lines + (col + cOff) then pv' else resM i)
          (fun t => if t = (col + cOff) * L + row then tvV else tmpM t) res1 tmp1
        rw [hsw] at hInd
        cases hLhs : fwdSweep arr π ((col + cOff) * L + (row + 1)) (k + 1) bv' pv'
            (fun i => if i = row * lines + (col + cOff) then pv' else resM i)
            (fun t => if t = (col + cOff) * L + row then tvV else tmpM t) with
        | none => rw [hLhs] at hInd; exact absurd hInd id
        | some oL =>
          rw [hLhs] at hInd; rcases oL with ⟨bL, rL, resL, tmpL⟩
          rcases hInd with ⟨hbL, hrL, hin, hfrL, hftL, _, _⟩
          subst hbL; subst hrL; congr 1; congr 1; congr 1; congr 1
          · funext i
            by_cases h1 : ∃ r, row + 1 ≤ r ∧ r < L ∧ i = r * lines + (col + cOff)
            · rcases h1 with ⟨r, hr1, hr2, rfl⟩
              have hpiR := hpi cOff hcOff r hr2
              have hIn := (hin ((col + cOff) * L + r) (by omega) (by omega)).1
              rw [hpiR] at hIn
              have hEx1 : ∃ r', row + 1 ≤ r' ∧ r' < L ∧ r * lines + (col + cOff) = r' * lines + (col + cOff) := ⟨r, hr1, hr2, rfl⟩
              have hEx2 : ∃ r', row ≤ r' ∧ r' < L ∧ r * lines + (col + cOff) = r' * lines + (col + cOff) := ⟨r, by omega, hr2, rfl⟩
              simp only [hEx1, hEx2, ↓reduceIte] at hIn ⊢; exact hIn
            · have hNotIn : ∀ t, (col + cOff) * L + (row + 1) ≤ t → t < (col + cOff) * L + (row + 1) + (k + 1) → i ≠ π t := by
                intro t ht1 ht2 heq
                have hrLt : t - (col + cOff) * L < L := by omega
                have htEq : t = (col + cOff) * L + (t - (col + cOff) * L) := by omega
                rw [htEq, hpi cOff hcOff _ hrLt] at heq
                exact h1 ⟨t - (col + cOff) * L, by omega, hrLt, heq⟩
              rw [hfrL i hNotIn]
              by_cases hi0 : i = row * lines + (col + cOff)
              · subst hi0
                have hPres := hpresR (row * lines + (col + cOff)) (fun r hr1 _ k' hk' heq => by
                  have hdiv : (row * lines + (col + cOff)) / lines = row := by
                    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
                  have hdiv2 : (r * lines + (col + k')) / lines = r := by
                    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
                  have := congrArg (· / lines) heq; rw [hdiv, hdiv2] at this; omega)
                have hEx2 : ∃ r', row ≤ r' ∧ r' < L ∧ row * lines + (col + cOff) = r' * lines + (col + cOff) := ⟨row, Nat.le_refl _, hrow2, rfl⟩
                simp only [hEx2, ↓reduceIte, hPres, hr1E]
              · have hNEx2 : ¬ (∃ r', row ≤ r' ∧ r' < L ∧ i = r' * lines + (col + cOff)) := by
                  rintro ⟨r', hr1', hr2', rfl⟩
                  by_cases hrr : r' = row
                  · subst hrr; exact hi0 rfl
                  · exact h1 ⟨r', by omega, hr2', rfl⟩
                simp only [hi0, hNEx2, ↓reduceIte]
          · funext t
            by_cases h1 : (col + cOff) * L + (row + 1) ≤ t ∧ t < (col + cOff + 1) * L
            · have hIn := (hin t (by omega) (by rw [Nat.succ_mul] at h1; omega)).2
              simp only [h1, show (col + cOff) * L + row ≤ t ∧ t < (col + cOff + 1) * L by omega] at hIn ⊢
              exact hIn
            · rw [hftL t (by rw [Nat.succ_mul] at h1; omega)]
              by_cases ht0 : t = (col + cOff) * L + row
              · subst ht0
                have hPres := hpresT ((col + cOff) * L + row) (fun k' hk' ⟨hlo, hhi⟩ => by
                  have hdiv : ((col + cOff) * L + row) / L = col + cOff := by
                    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrow2]; omega
                  have hdiv2 : ((col + cOff) * L + row) / L = col + k' :=
                    Nat.div_eq_of_lt_le (by omega) hhi
                  have hcEq : cOff = k' := by omega
                  subst hcEq; omega)
                have hIn2 : (col + cOff) * L + row ≤ (col + cOff) * L + row ∧ (col + cOff) * L + row < (col + cOff + 1) * L := by rw [Nat.succ_mul]; omega
                simp only [hIn2, and_self, ↓reduceIte, hPres, ht1E]
              · have hNIn2 : ¬ ((col + cOff) * L + row ≤ t ∧ t < (col + cOff + 1) * L) := by omega
                simp only [ht0, hNIn2, ↓reduceIte]
      have hneTmp : ∀ a b : Nat, a ≠ b → (col + a) * L + row ≠ (col + b) * L + row := fun a b hab heq => by
        have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < L) (Nat.add_right_cancel heq); omega
      refine .inr ⟨hpc', h0', h4', h5', h6', h7', bo0, bo1, bo2, bo3, ro0, ro1, ro2, ro3, resOut, tmpOut,
        hd16', hd17', hd18', hd19', hd20', hd21', hd22', hd23', hagr',
        hLift 0 b0 p0 b0' y0' tv0 (by simpa only [arr, arrOfMem, Nat.add_zero] using hz0) (by omega) (by simp [tv0]) (by simp [b0']) (by simp [y0']) (by simp [res1]) (by simp only [↓reduceIte, tmp1, show col * L + row ≠ (col + 3) * L + row from hneTmp 0 3 (by omega), show col * L + row ≠ (col + 2) * L + row from hneTmp 0 2 (by omega), show col * L + row ≠ (col + 1) * L + row from hneTmp 0 1 (by omega), show (col + 0) * L + row = col * L + row from rfl]) bo0 ro0 hsw0,
        hLift 1 b1 p1 b1' y1' tv1 (by simpa only [arr, arrOfMem, show (row - 1) * lines + (col + 1) = (row - 1) * lines + col + 1 by omega, show row * lines + (col + 1) = row * lines + col + 1 by omega] using hz1) (by omega) (by simp [tv1, show (row - 1) * lines + (col + 1) = (row - 1) * lines + col + 1 by omega]) (by simp [b1', show row * lines + (col + 1) = row * lines + col + 1 by omega]) (by simp [y1', show row * lines + (col + 1) = row * lines + col + 1 by omega]) (by simp [res1, show row * lines + (col + 1) = row * lines + col + 1 by omega]) (by simp only [↓reduceIte, tmp1, hneTmp 1 3 (by omega), hneTmp 1 2 (by omega)]) bo1 ro1 hsw1,
        hLift 2 b2 p2 b2' y2' tv2 (by simpa only [arr, arrOfMem, show (row - 1) * lines + (col + 2) = (row - 1) * lines + col + 2 by omega, show row * lines + (col + 2) = row * lines + col + 2 by omega] using hz2) (by omega) (by simp [tv2, show (row - 1) * lines + (col + 2) = (row - 1) * lines + col + 2 by omega]) (by simp [b2', show row * lines + (col + 2) = row * lines + col + 2 by omega]) (by simp [y2', show row * lines + (col + 2) = row * lines + col + 2 by omega]) (by simp [res1, show row * lines + (col + 2) = row * lines + col + 2 by omega]) (by simp only [↓reduceIte, tmp1, hneTmp 2 3 (by omega)]) bo2 ro2 hsw2,
        hLift 3 b3 p3 b3' y3' tv3 (by simpa only [arr, arrOfMem, show (row - 1) * lines + (col + 3) = (row - 1) * lines + col + 3 by omega, show row * lines + (col + 3) = row * lines + col + 3 by omega] using hz3) (by omega) (by simp [tv3, show (row - 1) * lines + (col + 3) = (row - 1) * lines + col + 3 by omega]) (by simp [b3', show row * lines + (col + 3) = row * lines + col + 3 by omega]) (by simp [y3', show row * lines + (col + 3) = row * lines + col + 3 by omega]) (by simp [res1, show row * lines + (col + 3) = row * lines + col + 3 by omega]) (by simp only [↓reduceIte, tmp1]) bo3 ro3 hsw3,
        fun i hi => (hpresR i (fun r hr1 hr2 k' hk' => hi r (by omega) hr2 k' hk')).trans (by simp only [res1, ↓reduceIte, Nat.add_assoc, hi row (Nat.le_refl _) hrow2 3 (by omega), hi row (Nat.le_refl _) hrow2 2 (by omega), hi row (Nat.le_refl _) hrow2 1 (by omega), show i ≠ row * lines + col from hi row (Nat.le_refl _) hrow2 0 (by omega)]),
        fun t ht => (hpresT t (fun k' hk' ⟨h1, h2⟩ => ht k' hk' ⟨by omega, h2⟩)).trans (by
          have hne : ∀ k' ≤ 3, t ≠ (col + k') * L + row := fun k' hk' heq => ht k' hk' ⟨by omega, by rw [Nat.succ_mul]; omega⟩
          simp only [↓reduceIte, tmp1, hne 3 (by omega), hne 2 (by omega), hne 1 (by omega), show t ≠ col * L + row from hne 0 (by omega)])⟩

/-! ### Section 6f: Post-Forward Checks, Boundary Stores, 4-Column Backward Loop, & Batch Loop -/

private theorem indFin1  : IndFinDec 0x1f012cc#64 16#5 := ⟨rfl, rfl, rfl, rfl⟩
private theorem indFin2  : IndFinDec 0x1f012dc#64 17#5 := ⟨rfl, rfl, rfl, rfl⟩
private theorem indFin3  : IndFinDec 0x1f012ec#64 18#5 := ⟨rfl, rfl, rfl, rfl⟩
private theorem indFin4  : IndFinDec 0x1f012fc#64 19#5 := ⟨rfl, rfl, rfl, rfl⟩
private theorem indFin5  : IndFinDec 0x1f0130c#64 20#5 := ⟨rfl, rfl, rfl, rfl⟩
private theorem indFin6  : IndFinDec 0x1f0131c#64 21#5 := ⟨rfl, rfl, rfl, rfl⟩
private theorem indFin7  : IndFinDec 0x1f0132c#64 22#5 := ⟨rfl, rfl, rfl, rfl⟩
private theorem indFin8  : IndFinDec 0x1f0133c#64 23#5 := ⟨rfl, rfl, rfl, rfl⟩
private theorem indNz1   : IndNzDec  0x1f0134c#64 20#5 := ⟨rfl, rfl, rfl⟩
private theorem indNz2   : IndNzDec  0x1f01358#64 21#5 := ⟨rfl, rfl, rfl⟩
private theorem indNz3   : IndNzDec  0x1f01364#64 22#5 := ⟨rfl, rfl, rfl⟩
private theorem indNz4   : IndNzDec  0x1f01370#64 23#5 := ⟨rfl, rfl, rfl⟩
private theorem indFin9  : IndFinDec 0x1f013f4#64 20#5 := ⟨rfl, rfl, rfl, rfl⟩
private theorem indFin10 : IndFinDec 0x1f01404#64 21#5 := ⟨rfl, rfl, rfl, rfl⟩
private theorem indFin11 : IndFinDec 0x1f01414#64 22#5 := ⟨rfl, rfl, rfl, rfl⟩
private theorem indFin12 : IndFinDec 0x1f01424#64 23#5 := ⟨rfl, rfl, rfl, rfl⟩

/-- Post-forward finite & non-negzero checks (`0x1f012cc..0x1f0137c`). -/
private theorem opt_ind_post_fwd_checks {s : State} {bo0 bo1 bo2 bo3 ro0 ro1 ro2 ro3 : Word}
    (hpc : s.pc = 0x1f012cc#64) (hrun : s.status = .Running)
    (hload : solveIndirectOptCode.LoadedA s.mem)
    (hd16 : s.readVReg64 16#5 = bo0) (hd17 : s.readVReg64 17#5 = bo1)
    (hd18 : s.readVReg64 18#5 = bo2) (hd19 : s.readVReg64 19#5 = bo3)
    (hd20 : s.readVReg64 20#5 = ro0) (hd21 : s.readVReg64 21#5 = ro1)
    (hd22 : s.readVReg64 22#5 = ro2) (hd23 : s.readVReg64 23#5 = ro3) :
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.vregs = s.vregs ∧
      (∀ j : BitVec 5, j ≠ 1#5 → s'.regs.read j = s.regs.read j) ∧
      (s'.pc = 0x1f01448#64 ∨
       (s'.pc = 0x1f0137c#64 ∧
        isFinite64 bo0 = true ∧ isFinite64 bo1 = true ∧ isFinite64 bo2 = true ∧ isFinite64 bo3 = true ∧
        isFinite64 ro0 = true ∧ isFinite64 ro1 = true ∧ isFinite64 ro2 = true ∧ isFinite64 ro3 = true ∧
        notNegZero64 ro0 = true ∧ notNegZero64 ro1 = true ∧ notNegZero64 ro2 = true ∧ notNegZero64 ro3 = true)) := by
  have hDR4 : ∀ pc : Word, 0x1f012cc ≤ pc.toNat → pc.toNat ≤ 0x1f0133c → ∀ k < 4, DR.mem (pc + BitVec.ofNat 64 (4 * k)) := by
    intro pc h1 h2 k hk

    have hto : (pc + BitVec.ofNat 64 (4 * k)).toNat = pc.toNat + 4 * k := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    apply memDR_opt <;> rw [hto] <;> omega
  have hDR3 : ∀ pc : Word, 0x1f0134c ≤ pc.toNat → pc.toNat ≤ 0x1f01370 → ∀ k < 3, DR.mem (pc + BitVec.ofNat 64 (4 * k)) := by
    intro pc h1 h2 k hk

    have hto : (pc + BitVec.ofNat 64 (4 * k)).toNat = pc.toNat + 4 * k := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    apply memDR_opt <;> rw [hto] <;> omega
  obtain ⟨s1, hS1, hr1, hm1, hsp1, hv1, hrg1, ho1⟩ := run_1_ind_fin (next := 0x1f012dc#64) indFin1 (by decide) (hDR4 0x1f012cc#64 (by decide) (by decide)) hpc hrun hload hd16
  rcases ho1 with hfb | ⟨hpc1, hf0⟩
  · exact ⟨s1, hS1, hr1, hm1, hsp1, hv1, hrg1, .inl hfb⟩
  obtain ⟨s2, hS2, hr2, hm2, hsp2, hv2, hrg2, ho2⟩ := run_1_ind_fin (next := 0x1f012ec#64) indFin2 (by decide) (hDR4 0x1f012dc#64 (by decide) (by decide)) hpc1 hr1 (hm1 ▸ hload) (by simp only [State.readVReg64, State.readVReg128, hv1]; exact hd17)
  rcases ho2 with hfb | ⟨hpc2, hf1⟩
  · exact ⟨s2, hS1.trans hS2, hr2, hm2.trans hm1, hsp2.trans hsp1, hv2.trans hv1, fun j hj => (hrg2 j hj).trans (hrg1 j hj), .inl hfb⟩
  obtain ⟨s3, hS3, hr3, hm3, hsp3, hv3, hrg3, ho3⟩ := run_1_ind_fin (next := 0x1f012fc#64) indFin3 (by decide) (hDR4 0x1f012ec#64 (by decide) (by decide)) hpc2 hr2 (hm2 ▸ hm1 ▸ hload) (by simp only [State.readVReg64, State.readVReg128, hv2, hv1]; exact hd18)
  rcases ho3 with hfb | ⟨hpc3, hf2⟩
  · exact ⟨s3, (hS1.trans hS2).trans hS3, hr3, hm3.trans (hm2.trans hm1), hsp3.trans (hsp2.trans hsp1), hv3.trans (hv2.trans hv1), fun j hj => (hrg3 j hj).trans ((hrg2 j hj).trans (hrg1 j hj)), .inl hfb⟩
  obtain ⟨s4, hS4, hr4, hm4, hsp4, hv4, hrg4, ho4⟩ := run_1_ind_fin (next := 0x1f0130c#64) indFin4 (by decide) (hDR4 0x1f012fc#64 (by decide) (by decide)) hpc3 hr3 (hm3 ▸ hm2 ▸ hm1 ▸ hload) (by simp only [State.readVReg64, State.readVReg128, hv3, hv2, hv1]; exact hd19)
  have hS04 := ((hS1.trans hS2).trans hS3).trans hS4
  have hm04 : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hsp04 : s4.sp = s.sp := hsp4.trans (hsp3.trans (hsp2.trans hsp1))
  have hv04 : s4.vregs = s.vregs := hv4.trans (hv3.trans (hv2.trans hv1))
  have hrg04 : ∀ j : BitVec 5, j ≠ 1#5 → s4.regs.read j = s.regs.read j := fun j hj => (hrg4 j hj).trans ((hrg3 j hj).trans ((hrg2 j hj).trans (hrg1 j hj)))
  rcases ho4 with hfb | ⟨hpc4, hf3⟩
  · exact ⟨s4, hS04, hr4, hm04, hsp04, hv04, hrg04, .inl hfb⟩
  obtain ⟨s5, hS5, hr5, hm5, hsp5, hv5, hrg5, ho5⟩ := run_1_ind_fin (next := 0x1f0131c#64) indFin5 (by decide) (hDR4 0x1f0130c#64 (by decide) (by decide)) hpc4 hr4 (hm04 ▸ hload) (by simp only [State.readVReg64, State.readVReg128, hv04]; exact hd20)
  rcases ho5 with hfb | ⟨hpc5, hf4⟩
  · exact ⟨s5, hS04.trans hS5, hr5, hm5.trans hm04, hsp5.trans hsp04, hv5.trans hv04, fun j hj => (hrg5 j hj).trans (hrg04 j hj), .inl hfb⟩
  obtain ⟨s6, hS6, hr6, hm6, hsp6, hv6, hrg6, ho6⟩ := run_1_ind_fin (next := 0x1f0132c#64) indFin6 (by decide) (hDR4 0x1f0131c#64 (by decide) (by decide)) hpc5 hr5 (hm5 ▸ hm04 ▸ hload) (by simp only [State.readVReg64, State.readVReg128, hv5, hv04]; exact hd21)
  rcases ho6 with hfb | ⟨hpc6, hf5⟩
  · exact ⟨s6, (hS04.trans hS5).trans hS6, hr6, hm6.trans (hm5.trans hm04), hsp6.trans (hsp5.trans hsp04), hv6.trans (hv5.trans hv04), fun j hj => (hrg6 j hj).trans ((hrg5 j hj).trans (hrg04 j hj)), .inl hfb⟩
  obtain ⟨s7, hS7, hr7, hm7, hsp7, hv7, hrg7, ho7⟩ := run_1_ind_fin (next := 0x1f0133c#64) indFin7 (by decide) (hDR4 0x1f0132c#64 (by decide) (by decide)) hpc6 hr6 (hm6 ▸ hm5 ▸ hm04 ▸ hload) (by simp only [State.readVReg64, State.readVReg128, hv6, hv5, hv04]; exact hd22)
  rcases ho7 with hfb | ⟨hpc7, hf6⟩
  · exact ⟨s7, ((hS04.trans hS5).trans hS6).trans hS7, hr7, hm7.trans (hm6.trans (hm5.trans hm04)), hsp7.trans (hsp6.trans (hsp5.trans hsp04)), hv7.trans (hv6.trans (hv5.trans hv04)), fun j hj => (hrg7 j hj).trans ((hrg6 j hj).trans ((hrg5 j hj).trans (hrg04 j hj))), .inl hfb⟩
  obtain ⟨s8, hS8, hr8, hm8, hsp8, hv8, hrg8, ho8⟩ := run_1_ind_fin (next := 0x1f0134c#64) indFin8 (by decide) (hDR4 0x1f0133c#64 (by decide) (by decide)) hpc7 hr7 (hm7 ▸ hm6 ▸ hm5 ▸ hm04 ▸ hload) (by simp only [State.readVReg64, State.readVReg128, hv7, hv6, hv5, hv04]; exact hd23)
  have hS08 := (((hS04.trans hS5).trans hS6).trans hS7).trans hS8
  have hm08 : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans hm04)))
  have hsp08 : s8.sp = s.sp := hsp8.trans (hsp7.trans (hsp6.trans (hsp5.trans hsp04)))
  have hv08 : s8.vregs = s.vregs := hv8.trans (hv7.trans (hv6.trans (hv5.trans hv04)))
  have hrg08 : ∀ j : BitVec 5, j ≠ 1#5 → s8.regs.read j = s.regs.read j := fun j hj => (hrg8 j hj).trans ((hrg7 j hj).trans ((hrg6 j hj).trans ((hrg5 j hj).trans (hrg04 j hj))))
  rcases ho8 with hfb | ⟨hpc8, hf7⟩
  · exact ⟨s8, hS08, hr8, hm08, hsp08, hv08, hrg08, .inl hfb⟩
  obtain ⟨s9, hS9, hr9, hm9, hsp9, hv9, hrg9, ho9⟩ := run_1_ind_nz (next := 0x1f01358#64) indNz1 (by decide) (hDR3 0x1f0134c#64 (by decide) (by decide)) hpc8 hr8 (hm08 ▸ hload) (by simp only [State.readVReg64, State.readVReg128, hv08]; exact hd20)
  rcases ho9 with hfb | ⟨hpc9, hnz0⟩
  · exact ⟨s9, hS08.trans hS9, hr9, hm9.trans hm08, hsp9.trans hsp08, hv9.trans hv08, fun j hj => (hrg9 j hj).trans (hrg08 j hj), .inl hfb⟩
  obtain ⟨s10, hS10, hr10, hm10, hsp10, hv10, hrg10, ho10⟩ := run_1_ind_nz (next := 0x1f01364#64) indNz2 (by decide) (hDR3 0x1f01358#64 (by decide) (by decide)) hpc9 hr9 (hm9 ▸ hm08 ▸ hload) (by simp only [State.readVReg64, State.readVReg128, hv9, hv08]; exact hd21)
  rcases ho10 with hfb | ⟨hpc10, hnz1⟩
  · exact ⟨s10, (hS08.trans hS9).trans hS10, hr10, hm10.trans (hm9.trans hm08), hsp10.trans (hsp9.trans hsp08), hv10.trans (hv9.trans hv08), fun j hj => (hrg10 j hj).trans ((hrg9 j hj).trans (hrg08 j hj)), .inl hfb⟩
  obtain ⟨s11, hS11, hr11, hm11, hsp11, hv11, hrg11, ho11⟩ := run_1_ind_nz (next := 0x1f01370#64) indNz3 (by decide) (hDR3 0x1f01364#64 (by decide) (by decide)) hpc10 hr10 (hm10 ▸ hm9 ▸ hm08 ▸ hload) (by simp only [State.readVReg64, State.readVReg128, hv10, hv9, hv08]; exact hd22)
  rcases ho11 with hfb | ⟨hpc11, hnz2⟩
  · exact ⟨s11, ((hS08.trans hS9).trans hS10).trans hS11, hr11, hm11.trans (hm10.trans (hm9.trans hm08)), hsp11.trans (hsp10.trans (hsp9.trans hsp08)), hv11.trans (hv10.trans (hv9.trans hv08)), fun j hj => (hrg11 j hj).trans ((hrg10 j hj).trans ((hrg9 j hj).trans (hrg08 j hj))), .inl hfb⟩
  obtain ⟨s12, hS12, hr12, hm12, hsp12, hv12, hrg12, ho12⟩ := run_1_ind_nz (next := 0x1f0137c#64) indNz4 (by decide) (hDR3 0x1f01370#64 (by decide) (by decide)) hpc11 hr11 (hm11 ▸ hm10 ▸ hm9 ▸ hm08 ▸ hload) (by simp only [State.readVReg64, State.readVReg128, hv11, hv10, hv9, hv08]; exact hd23)
  have hS012 := (((hS08.trans hS9).trans hS10).trans hS11).trans hS12
  have hm012 : s12.mem = s.mem := hm12.trans (hm11.trans (hm10.trans (hm9.trans hm08)))
  have hsp012 : s12.sp = s.sp := hsp12.trans (hsp11.trans (hsp10.trans (hsp9.trans hsp08)))
  have hv012 : s12.vregs = s.vregs := hv12.trans (hv11.trans (hv10.trans (hv9.trans hv08)))
  have hrg012 : ∀ j : BitVec 5, j ≠ 1#5 → s12.regs.read j = s.regs.read j := fun j hj => (hrg12 j hj).trans ((hrg11 j hj).trans ((hrg10 j hj).trans ((hrg9 j hj).trans (hrg08 j hj))))
  rcases ho12 with hfb | ⟨hpc12, hnz3⟩
  · exact ⟨s12, hS012, hr12, hm012, hsp012, hv012, hrg012, .inl hfb⟩
  exact ⟨s12, hS012, hr12, hm012, hsp012, hv012, hrg012, .inr ⟨hpc12, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7,
    by simp [notNegZero64, hnz0], by simp [notNegZero64, hnz1], by simp [notNegZero64, hnz2], by simp [notNegZero64, hnz3]⟩⟩

/-- Post-forward boundary `tmp` stores + `d1 := bo3` + `x3 := L - 1` (`0x1f0137c..0x1f013b4`, 14 instrs). -/
private theorem opt_ind_post_fwd_bnd {Z : Word → Prop} {x22 x23 : Word} {p : IndirectPtrs} {lines L col : Nat}
    {s : State} {a bo0 bo1 bo2 bo3 u0 u1 u2 : Word}
    (hL : 2 ≤ L) (hlines : 4 ≤ lines) (hn32 : lines * L < 2 ^ 32) (hcol : col + 3 < lines)
    (hpc : s.pc = 0x1f0137c#64) (hrun : s.status = .Running)
    (hload : solveIndirectOptCode.LoadedA s.mem)
    (hfm : IndirectFastMemOk Z x22 x23 p (lines * L) s.mem)
    (h0 : s.regs.read 0#5 = off8 ((L - 1) * lines + col))
    (h4 : s.regs.read 4#5 = p.tmp + off8 ((col + 1) * L))
    (h5 : s.regs.read 5#5 = p.tmp + off8 ((col + 2) * L))
    (h6 : s.regs.read 6#5 = p.tmp + off8 ((col + 3) * L))
    (h13 : s.regs.read 13#5 = BitVec.ofNat 64 L) (h27 : s.regs.read 27#5 = p.u)
    (hd9 : s.readVReg64 9#5 = a)
    (hd16 : s.readVReg64 16#5 = bo0) (hd17 : s.readVReg64 17#5 = bo1)
    (hd18 : s.readVReg64 18#5 = bo2) (hd19 : s.readVReg64 19#5 = bo3)
    (hU0 : s.mem.read64 (p.u + off8 ((L - 1) * lines + col)) = u0)
    (hU1 : s.mem.read64 (p.u + off8 ((L - 1) * lines + col + 1)) = u1)
    (hU2 : s.mem.read64 (p.u + off8 ((L - 1) * lines + col + 2)) = u2) :
    let tb0 := fpMul64 bo0 (fpMul64 u0 a)
    let tb1 := fpMul64 bo1 (fpMul64 u1 a)
    let tb2 := fpMul64 bo2 (fpMul64 u2 a)
    let m' := ((s.mem.write64 (p.tmp + off8 ((col + 1) * L)) tb0).write64
                (p.tmp + off8 ((col + 2) * L)) tb1).write64
                (p.tmp + off8 ((col + 3) * L)) tb2
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.pc = 0x1f013b4#64 ∧ s'.status = .Running ∧
      s'.mem = m' ∧ s'.sp = s.sp ∧
      (∀ j : BitVec 5, j ≠ 1#5 → j ≠ 3#5 → s'.regs.read j = s.regs.read j) ∧
      s'.regs.read 3#5 = BitVec.ofNat 64 (L - 1) ∧
      (∀ v : BitVec 5, v ≠ 1#5 → v ≠ 4#5 → v ≠ 5#5 → v ≠ 6#5 → s'.readVReg64 v = s.readVReg64 v) ∧
      s'.readVReg64 1#5 = bo3 := by
  have i37c : (solveIndirectOptCode.fetch 0x1f0137c#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 27#5) (.gpr 0#5) .LSL 0) := rfl
  have i380 : (solveIndirectOptCode.fetch 0x1f01380#64).bind Arm64.decode = some (.ldpSimd .D64 4#5 5#5 (.Offset (.gpr 1#5) 0#64)) := rfl
  have i384 : (solveIndirectOptCode.fetch 0x1f01384#64).bind Arm64.decode = some (.ldrSimd .D64 6#5 (.Offset (.gpr 1#5) 16#64)) := rfl
  have i388 : (solveIndirectOptCode.fetch 0x1f01388#64).bind Arm64.decode = some (.fpDataProc2 1#2 9#5 0#4 4#5 4#5) := rfl
  have i38c : (solveIndirectOptCode.fetch 0x1f0138c#64).bind Arm64.decode = some (.fpDataProc2 1#2 9#5 0#4 5#5 5#5) := rfl
  have i390 : (solveIndirectOptCode.fetch 0x1f01390#64).bind Arm64.decode = some (.fpDataProc2 1#2 9#5 0#4 6#5 6#5) := rfl
  have i394 : (solveIndirectOptCode.fetch 0x1f01394#64).bind Arm64.decode = some (.fpDataProc2 1#2 4#5 0#4 16#5 4#5) := rfl
  have i398 : (solveIndirectOptCode.fetch 0x1f01398#64).bind Arm64.decode = some (.fpDataProc2 1#2 5#5 0#4 17#5 5#5) := rfl
  have i39c : (solveIndirectOptCode.fetch 0x1f0139c#64).bind Arm64.decode = some (.fpDataProc2 1#2 6#5 0#4 18#5 6#5) := rfl
  have i3a0 : (solveIndirectOptCode.fetch 0x1f013a0#64).bind Arm64.decode = some (.strSimd .D64 4#5 (.Offset (.gpr 4#5) 0#64)) := rfl
  have i3a4 : (solveIndirectOptCode.fetch 0x1f013a4#64).bind Arm64.decode = some (.strSimd .D64 5#5 (.Offset (.gpr 5#5) 0#64)) := rfl
  have i3a8 : (solveIndirectOptCode.fetch 0x1f013a8#64).bind Arm64.decode = some (.strSimd .D64 6#5 (.Offset (.gpr 6#5) 0#64)) := rfl
  have i3ac : (solveIndirectOptCode.fetch 0x1f013ac#64).bind Arm64.decode = some (.fpDataProc1 1#2 0#6 19#5 1#5) := rfl
  have i3b0 : (solveIndirectOptCode.fetch 0x1f013b0#64).bind Arm64.decode = some (.addSubImm .W64 .SUB (.gpr 3#5) (.gpr 13#5) 1#12 false) := rfl
  have huLt : (L - 1) * lines + col + 2 < lines * L := by
    have h1 : (L - 1) * lines + lines = L * lines := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    rw [Nat.mul_comm lines L]; omega
  have htLt : ∀ k, 1 ≤ k → k ≤ 3 → (col + k) * L < lines * L := fun k _ hk =>
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have htGe : ∀ k, 1 ≤ k → 1 ≤ (col + k) * L := fun k hk => by
    have : 1 * 2 ≤ (col + k) * L := Nat.mul_le_mul (by omega) hL; omega
  let base := (L - 1) * lines + col
  let addr := p.u + off8 base
  let r1 := s.regs.write 1#5 addr
  let s1 : State := { s with pc := 0x1f01380#64, regs := r1 }
  let v2 := (s.vregs.write 4#5 (u0.zeroExtend 128)).write 5#5 (u1.zeroExtend 128)
  let s2 : State := { s1 with pc := 0x1f01384#64, vregs := v2 }
  let v3 := v2.write 6#5 (u2.zeroExtend 128)
  let s3 : State := { s2 with pc := 0x1f01388#64, vregs := v3 }
  let ua0 := fpMul64 u0 a; let ua1 := fpMul64 u1 a; let ua2 := fpMul64 u2 a
  let tb0 := fpMul64 bo0 ua0; let tb1 := fpMul64 bo1 ua1; let tb2 := fpMul64 bo2 ua2
  let f4 := s.fpsr ||| evalFp2OpFlags64 0#4 u0 a; let v4 := v3.write 4#5 (ua0.zeroExtend 128)
  let s4 : State := { s3 with pc := 0x1f0138c#64, vregs := v4, fpsr := f4 }
  let f5 := f4 ||| evalFp2OpFlags64 0#4 u1 a; let v5 := v4.write 5#5 (ua1.zeroExtend 128)
  let s5 : State := { s4 with pc := 0x1f01390#64, vregs := v5, fpsr := f5 }
  let f6 := f5 ||| evalFp2OpFlags64 0#4 u2 a; let v6 := v5.write 6#5 (ua2.zeroExtend 128)
  let s6 : State := { s5 with pc := 0x1f01394#64, vregs := v6, fpsr := f6 }
  let f7 := f6 ||| evalFp2OpFlags64 0#4 bo0 ua0; let v7 := v6.write 4#5 (tb0.zeroExtend 128)
  let s7 : State := { s6 with pc := 0x1f01398#64, vregs := v7, fpsr := f7 }
  let f8 := f7 ||| evalFp2OpFlags64 0#4 bo1 ua1; let v8 := v7.write 5#5 (tb1.zeroExtend 128)
  let s8 : State := { s7 with pc := 0x1f0139c#64, vregs := v8, fpsr := f8 }
  let f9 := f8 ||| evalFp2OpFlags64 0#4 bo2 ua2; let v9 := v8.write 6#5 (tb2.zeroExtend 128)
  let s9 : State := { s8 with pc := 0x1f013a0#64, vregs := v9, fpsr := f9 }
  let m10 := s.mem.write64 (p.tmp + off8 ((col + 1) * L)) tb0
  let s10 : State := { s9 with pc := 0x1f013a4#64, mem := m10 }
  let m11 := m10.write64 (p.tmp + off8 ((col + 2) * L)) tb1
  let s11 : State := { s10 with pc := 0x1f013a8#64, mem := m11 }
  let m12 := m11.write64 (p.tmp + off8 ((col + 3) * L)) tb2
  let s12 : State := { s11 with pc := 0x1f013ac#64, mem := m12 }
  let v13 := v9.write 1#5 (bo3.zeroExtend 128)
  let s13 : State := { s12 with pc := 0x1f013b0#64, vregs := v13 }
  let r14 := r1.write 3#5 (BitVec.ofNat 64 (L - 1))
  let s14 : State := { s13 with pc := 0x1f013b4#64, regs := r14 }
  have t0 : HwS s s1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i37c
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
    rw [exec_add_shift s (by decide) (by decide) (by decide) 0, h27, h0, show (0 % 64) = 0 from rfl, BitVec.shiftLeft_zero] at this
    simpa only [s1, r1, addr, base, hpc, State.advancePC, setR, show (0x1f0137c#64 : Word) + 4#64 = 0x1f01380#64 by decide] using this
  have t1 : HwS s1 s2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i380
    have h1 : s1.regs.read 1#5 = addr := by simp [s1, r1]
    have ha0 : addr + 0#64 = p.u + off8 base := by simp [addr]
    have ha1 : addr + 0#64 + 8#64 = p.u + off8 (base + 1) := by rw [ha0, BitVec.add_assoc, off8_add8]
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_ldp_d_off s1 4#5 5#5 (by decide) 0#64 (by rw [h1, ha0]; exact hfm.rdU _ (by omega)) (by rw [h1, ha1]; exact hfm.rdU _ (by omega)), h1, ha0, BitVec.add_assoc, off8_add8, show s1.mem = s.mem from rfl, hU0, hU1] at this
    simpa only [s2, s1, v2, State.advancePC, setD, show (0x1f01380#64 : Word) + 4#64 = 0x1f01384#64 by decide] using this
  have t2 : HwS s2 s3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i384
    have h1 : s2.regs.read 1#5 = addr := by simp [s2, s1, r1]
    have ha2 : addr + 16#64 = p.u + off8 (base + 2) := by rw [BitVec.add_assoc, off8_add16]
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_ldr_d_off s2 6#5 (by decide) 16#64 (by rw [h1, ha2]; exact hfm.rdU _ (by omega)), h1, ha2, show s2.mem = s.mem from rfl, hU2] at this
    simpa only [s3, s2, v3, State.advancePC, setD, show (0x1f01384#64 : Word) + 4#64 = 0x1f01388#64 by decide] using this
  have t3 : HwS s3 s4 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i388
    have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fmul64, show s3.readVReg64 4#5 = u0 by simp [State.readVReg64, State.readVReg128, s3, v3, v2, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 5#5), vread64_write_eq],
        show s3.readVReg64 9#5 = a by simp [State.readVReg64, State.readVReg128, s3, v3, v2, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 4#5)]; exact hd9] at this
    simpa only [s4, s3, v4, f4, ua0, State.advancePC, State.orFpsr, setD, show (0x1f01388#64 : Word) + 4#64 = 0x1f0138c#64 by decide] using this
  have t4 : HwS s4 s5 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i38c
    have := hwStep_of_fetch (s := s4) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fmul64, show s4.readVReg64 5#5 = u1 by simp [State.readVReg64, State.readVReg128, s4, v4, v3, v2, vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 4#5), vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 6#5), vread64_write_eq],
        show s4.readVReg64 9#5 = a by simp [State.readVReg64, State.readVReg128, s4, v4, v3, v2, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 4#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 5#5)]; exact hd9] at this
    simpa only [s5, s4, v5, f5, ua1, State.advancePC, State.orFpsr, setD, show (0x1f0138c#64 : Word) + 4#64 = 0x1f01390#64 by decide] using this
  have t5 : HwS s5 s6 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i390
    have := hwStep_of_fetch (s := s5) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fmul64, show s5.readVReg64 6#5 = u2 by simp [State.readVReg64, State.readVReg128, s5, v5, v4, v3, vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 4#5), vread64_write_eq],
        show s5.readVReg64 9#5 = a by simp [State.readVReg64, State.readVReg128, s5, v5, v4, v3, v2, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 4#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 6#5)]; exact hd9] at this
    simpa only [s6, s5, v6, f6, ua2, State.advancePC, State.orFpsr, setD, show (0x1f01390#64 : Word) + 4#64 = 0x1f01394#64 by decide] using this
  have t6 : HwS s6 s7 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i394
    have := hwStep_of_fetch (s := s6) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fmul64, show s6.readVReg64 16#5 = bo0 by simp [State.readVReg64, State.readVReg128, s6, v6, v5, v4, v3, v2, vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 4#5)]; exact hd16,
        show s6.readVReg64 4#5 = ua0 by simp [State.readVReg64, State.readVReg128, s6, v6, v5, v4, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 5#5), vread64_write_eq]] at this
    simpa only [s7, s6, v7, f7, tb0, State.advancePC, State.orFpsr, setD, show (0x1f01394#64 : Word) + 4#64 = 0x1f01398#64 by decide] using this
  have t7 : HwS s7 s8 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i398
    have := hwStep_of_fetch (s := s7) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fmul64, show s7.readVReg64 17#5 = bo1 by simp [State.readVReg64, State.readVReg128, s7, v7, v6, v5, v4, v3, v2, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 4#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 5#5)]; exact hd17,
        show s7.readVReg64 5#5 = ua1 by simp [State.readVReg64, State.readVReg128, s7, v7, v6, v5, vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 4#5), vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 6#5), vread64_write_eq]] at this
    simpa only [s8, s7, v8, f8, tb1, State.advancePC, State.orFpsr, setD, show (0x1f01398#64 : Word) + 4#64 = 0x1f0139c#64 by decide] using this
  have t8 : HwS s8 s9 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i39c
    have := hwStep_of_fetch (s := s8) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fmul64, show s8.readVReg64 18#5 = bo2 by simp [State.readVReg64, State.readVReg128, s8, v8, v7, v6, v5, v4, v3, v2, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 4#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 6#5)]; exact hd18,
        show s8.readVReg64 6#5 = ua2 by simp [State.readVReg64, State.readVReg128, s8, v8, v7, v6, vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 4#5), vread64_write_eq]] at this
    simpa only [s9, s8, v9, f9, tb2, State.advancePC, State.orFpsr, setD, show (0x1f0139c#64 : Word) + 4#64 = 0x1f013a0#64 by decide] using this
  have hw0 := hfm.wrTmp ((col + 1) * L) (htGe 1 (by omega)) (htLt 1 (by omega) (by omega))
  have hw1 := canWrite_write64 (a := p.tmp + off8 ((col + 1) * L)) (v := tb0) (hfm.wrTmp ((col + 2) * L) (htGe 2 (by omega)) (htLt 2 (by omega) (by omega)))
  have hw2 := canWrite_write64 (a := p.tmp + off8 ((col + 2) * L)) (v := tb1) (canWrite_write64 (a := p.tmp + off8 ((col + 1) * L)) (v := tb0) (hfm.wrTmp ((col + 3) * L) (htGe 3 (by omega)) (htLt 3 (by omega) (by omega))))
  have hload10 : solveIndirectOptCode.LoadedA m10 := loadedA_write64 hload hw0
  have hload11 : solveIndirectOptCode.LoadedA m11 := loadedA_write64 hload10 hw1
  have hload12 : solveIndirectOptCode.LoadedA m12 := loadedA_write64 hload11 hw2
  have t9 : HwS s9 s10 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i3a0
    have h4' : s9.regs.read 4#5 = p.tmp + off8 ((col + 1) * L) := by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, r1, read_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 1#5), h4]
    have := hwStep_of_fetch (s := s9) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_str_d_off s9 4#5 (by decide) 0#64 (by rw [h4', BitVec.add_zero]; exact hw0), h4', BitVec.add_zero,
        show s9.readVReg64 4#5 = tb0 by simp [State.readVReg64, State.readVReg128, s9, v9, v8, v7, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 5#5), vread64_write_eq]] at this
    simpa only [s10, s9, m10, State.advancePC, State.setMem, show (0x1f013a0#64 : Word) + 4#64 = 0x1f013a4#64 by decide] using this
  have t10 : HwS s10 s11 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i3a4
    have h5' : s10.regs.read 5#5 = p.tmp + off8 ((col + 2) * L) := by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, r1, read_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 1#5), h5]
    have := hwStep_of_fetch (s := s10) hrun (fetchMem_of_loaded hload10 hf hd) (by intro h; cases h)
    rw [exec_str_d_off s10 5#5 (by decide) 0#64 (by rw [h5', BitVec.add_zero]; exact hw1), h5', BitVec.add_zero,
        show s10.readVReg64 5#5 = tb1 by simp [State.readVReg64, State.readVReg128, s10, s9, v9, v8, vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 6#5), vread64_write_eq]] at this
    simpa only [s11, s10, m11, State.advancePC, State.setMem, show (0x1f013a4#64 : Word) + 4#64 = 0x1f013a8#64 by decide] using this
  have t11 : HwS s11 s12 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i3a8
    have h6' : s11.regs.read 6#5 = p.tmp + off8 ((col + 3) * L) := by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, r1, read_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 1#5), h6]
    have := hwStep_of_fetch (s := s11) hrun (fetchMem_of_loaded hload11 hf hd) (by intro h; cases h)
    rw [exec_str_d_off s11 6#5 (by decide) 0#64 (by rw [h6', BitVec.add_zero]; exact hw2), h6', BitVec.add_zero,
        show s11.readVReg64 6#5 = tb2 by simp [State.readVReg64, State.readVReg128, s11, s10, s9, v9, vread64_write_eq]] at this
    simpa only [s12, s11, m12, State.advancePC, State.setMem, show (0x1f013a8#64 : Word) + 4#64 = 0x1f013ac#64 by decide] using this
  have t12 : HwS s12 s13 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i3ac
    have := hwStep_of_fetch (s := s12) hrun (fetchMem_of_loaded hload12 hf hd) (by intro h; cases h)
    rw [exec_fmov_d_d, show s12.readVReg64 19#5 = bo3 by simp [State.readVReg64, State.readVReg128, s12, s11, s10, s9, v9, v8, v7, v6, v5, v4, v3, v2, vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 4#5)]; exact hd19] at this
    simpa only [s13, s12, v13, State.advancePC, setD, show (0x1f013ac#64 : Word) + 4#64 = 0x1f013b0#64 by decide] using this
  have t13 : HwS s13 s14 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i3b0
    have h13' : s13.regs.read 13#5 = BitVec.ofNat 64 L := by simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, r1, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 1#5), h13]
    have hLLt : L < 2 ^ 64 := by have : 4 * L ≤ lines * L := Nat.mul_le_mul_right L hlines; omega
    have hsub : BitVec.ofNat 64 L - (1#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 (L - 1) := by
      rw [show (1#12 : BitVec 12).zeroExtend 64 = 1#64 by decide]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hLLt, Nat.mod_eq_of_lt (by omega : L - 1 < 2 ^ 64)]; omega
    have := hwStep_of_fetch (s := s13) hrun (fetchMem_of_loaded hload12 hf hd) (by intro h; cases h)
    rw [exec_sub_imm64 s13 (by decide) (by decide) 1#12, h13', hsub] at this
    simpa only [s14, s13, r14, State.advancePC, setR, show (0x1f013b0#64 : Word) + 4#64 = 0x1f013b4#64 by decide] using this
  refine ⟨s14,
    .step ⟨memDR_of 0x1f0137c#64 hpc (by decide), hrun⟩ t0
    (.step ⟨memDR_of 0x1f01380#64 rfl (by decide), hrun⟩ t1
    (.step ⟨memDR_of 0x1f01384#64 rfl (by decide), hrun⟩ t2
    (.step ⟨memDR_of 0x1f01388#64 rfl (by decide), hrun⟩ t3
    (.step ⟨memDR_of 0x1f0138c#64 rfl (by decide), hrun⟩ t4
    (.step ⟨memDR_of 0x1f01390#64 rfl (by decide), hrun⟩ t5
    (.step ⟨memDR_of 0x1f01394#64 rfl (by decide), hrun⟩ t6
    (.step ⟨memDR_of 0x1f01398#64 rfl (by decide), hrun⟩ t7
    (.step ⟨memDR_of 0x1f0139c#64 rfl (by decide), hrun⟩ t8
    (.step ⟨memDR_of 0x1f013a0#64 rfl (by decide), hrun⟩ t9
    (.step ⟨memDR_of 0x1f013a4#64 rfl (by decide), hrun⟩ t10
    (.step ⟨memDR_of 0x1f013a8#64 rfl (by decide), hrun⟩ t11
    (.step ⟨memDR_of 0x1f013ac#64 rfl (by decide), hrun⟩ t12
    (.step ⟨memDR_of 0x1f013b0#64 rfl (by decide), hrun⟩ t13 (.refl _)))))))))))))),
    rfl, hrun, rfl, rfl,
    fun j a1 a3 => by simp [s14, r14, r1, read_write_ne _ a3, read_write_ne _ a1],
    by simp [s14, r14],
    fun v a1 a4 a5 a6 => by simp [State.readVReg64, State.readVReg128, s14, s13, v13, v9, v8, v7, v6, v5, v4, v3, v2, vread64_write_ne _ a1, vread64_write_ne _ a6, vread64_write_ne _ a5, vread64_write_ne _ a4],
    by simp [State.readVReg64, State.readVReg128, s14, s13, v13, vread64_write_eq]⟩

/-- One 4-column backward step (`0x1f013b4..0x1f013f4`, 16 instructions). -/
private theorem opt_ind_bwd_step {Z : Word → Prop} {x22 x23 : Word} {p : IndirectPtrs} {lines L col k : Nat}
    {s : State} {t0 t1 t2 t3 p0 p1 p2 p3 y0 y1 y2 y3 : Word}
    (hL : 2 ≤ L) (hlines : 4 ≤ lines) (hn32 : lines * L < 2 ^ 32)
    (hcol : col + 3 < lines) (hk : k + 1 < L)
    (hpc : s.pc = 0x1f013b4#64) (hrun : s.status = .Running)
    (hload : solveIndirectOptCode.LoadedA s.mem)
    (hfm : IndirectFastMemOk Z x22 x23 p (lines * L) s.mem)
    (h0 : s.regs.read 0#5 = off8 ((k + 1) * lines + col))
    (h3 : s.regs.read 3#5 = BitVec.ofNat 64 (k + 1))
    (h4 : s.regs.read 4#5 = p.tmp + off8 (col * L + k + 2))
    (h5 : s.regs.read 5#5 = p.tmp + off8 ((col + 1) * L + k + 2))
    (h6 : s.regs.read 6#5 = p.tmp + off8 ((col + 2) * L + k + 2))
    (h7 : s.regs.read 7#5 = p.tmp + off8 ((col + 3) * L + k + 2))
    (h15 : s.regs.read 15#5 = off8 lines) (h20 : s.regs.read 20#5 = p.res)
    (hd20 : s.readVReg64 20#5 = p0) (hd21 : s.readVReg64 21#5 = p1)
    (hd22 : s.readVReg64 22#5 = p2) (hd23 : s.readVReg64 23#5 = p3)
    (hT0 : s.mem.read64 (p.tmp + off8 (col * L + k + 1)) = t0)
    (hT1 : s.mem.read64 (p.tmp + off8 ((col + 1) * L + k + 1)) = t1)
    (hT2 : s.mem.read64 (p.tmp + off8 ((col + 2) * L + k + 1)) = t2)
    (hT3 : s.mem.read64 (p.tmp + off8 ((col + 3) * L + k + 1)) = t3)
    (hY0 : s.mem.read64 (p.res + off8 (k * lines + col)) = y0)
    (hY1 : s.mem.read64 (p.res + off8 (k * lines + col + 1)) = y1)
    (hY2 : s.mem.read64 (p.res + off8 (k * lines + col + 2)) = y2)
    (hY3 : s.mem.read64 (p.res + off8 (k * lines + col + 3)) = y3) :
    let z0 := thomasBwdStep t0 p0 y0
    let z1 := thomasBwdStep t1 p1 y1
    let z2 := thomasBwdStep t2 p2 y2
    let z3 := thomasBwdStep t3 p3 y3
    let m' := (((s.mem.write64 (p.res + off8 (k * lines + col)) z0).write64
                (p.res + off8 (k * lines + col + 1)) z1).write64
                (p.res + off8 (k * lines + col + 2)) z2).write64
                (p.res + off8 (k * lines + col + 3)) z3
    ∃ s', Core.Steps HwS (InD DR) s s' ∧
      s'.pc = (if k = 0 then 0x1f013f4#64 else 0x1f013b4#64) ∧ s'.status = .Running ∧
      s'.mem = m' ∧ s'.sp = s.sp ∧
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 → j ≠ 7#5 → s'.regs.read j = s.regs.read j) ∧
      s'.regs.read 0#5 = off8 (k * lines + col) ∧
      s'.regs.read 3#5 = BitVec.ofNat 64 k ∧
      s'.regs.read 4#5 = p.tmp + off8 (col * L + k + 1) ∧
      s'.regs.read 5#5 = p.tmp + off8 ((col + 1) * L + k + 1) ∧
      s'.regs.read 6#5 = p.tmp + off8 ((col + 2) * L + k + 1) ∧
      s'.regs.read 7#5 = p.tmp + off8 ((col + 3) * L + k + 1) ∧
      (∀ v : BitVec 5, v ≠ 4#5 → v ≠ 5#5 → v ≠ 6#5 → v ≠ 7#5 →
        v ≠ 20#5 → v ≠ 21#5 → v ≠ 22#5 → v ≠ 23#5 →
        v ≠ 24#5 → v ≠ 25#5 → v ≠ 26#5 → v ≠ 27#5 → s'.readVReg64 v = s.readVReg64 v) ∧
      s'.readVReg64 20#5 = z0 ∧ s'.readVReg64 21#5 = z1 ∧ s'.readVReg64 22#5 = z2 ∧ s'.readVReg64 23#5 = z3 := by
  have i3b4 : (solveIndirectOptCode.fetch 0x1f013b4#64).bind Arm64.decode = some (.ldrSimd .D64 4#5 (.PreIndex (.gpr 4#5) 0xfffffffffffffff8#64)) := rfl
  have i3b8 : (solveIndirectOptCode.fetch 0x1f013b8#64).bind Arm64.decode = some (.ldrSimd .D64 5#5 (.PreIndex (.gpr 5#5) 0xfffffffffffffff8#64)) := rfl
  have i3bc : (solveIndirectOptCode.fetch 0x1f013bc#64).bind Arm64.decode = some (.ldrSimd .D64 6#5 (.PreIndex (.gpr 6#5) 0xfffffffffffffff8#64)) := rfl
  have i3c0 : (solveIndirectOptCode.fetch 0x1f013c0#64).bind Arm64.decode = some (.ldrSimd .D64 7#5 (.PreIndex (.gpr 7#5) 0xfffffffffffffff8#64)) := rfl
  have i3c4 : (solveIndirectOptCode.fetch 0x1f013c4#64).bind Arm64.decode = some (.addSubShift .W64 .SUB (.gpr 0#5) (.gpr 0#5) (.gpr 15#5) .LSL 0) := rfl
  have i3c8 : (solveIndirectOptCode.fetch 0x1f013c8#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 20#5) (.gpr 0#5) .LSL 0) := rfl
  have i3cc : (solveIndirectOptCode.fetch 0x1f013cc#64).bind Arm64.decode = some (.ldpSimd .D64 24#5 25#5 (.Offset (.gpr 1#5) 0#64)) := rfl
  have i3d0 : (solveIndirectOptCode.fetch 0x1f013d0#64).bind Arm64.decode = some (.ldpSimd .D64 26#5 27#5 (.Offset (.gpr 1#5) 16#64)) := rfl
  have i3d4 : (solveIndirectOptCode.fetch 0x1f013d4#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 20#5 true 24#5 4#5 20#5) := rfl
  have i3d8 : (solveIndirectOptCode.fetch 0x1f013d8#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 21#5 true 25#5 5#5 21#5) := rfl
  have i3dc : (solveIndirectOptCode.fetch 0x1f013dc#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 22#5 true 26#5 6#5 22#5) := rfl
  have i3e0 : (solveIndirectOptCode.fetch 0x1f013e0#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 23#5 true 27#5 7#5 23#5) := rfl
  have i3e4 : (solveIndirectOptCode.fetch 0x1f013e4#64).bind Arm64.decode = some (.stpSimd .D64 20#5 21#5 (.Offset (.gpr 1#5) 0#64)) := rfl
  have i3e8 : (solveIndirectOptCode.fetch 0x1f013e8#64).bind Arm64.decode = some (.stpSimd .D64 22#5 23#5 (.Offset (.gpr 1#5) 16#64)) := rfl
  have i3ec : (solveIndirectOptCode.fetch 0x1f013ec#64).bind Arm64.decode = some (.addSubImm .W64 .SUBS (.gpr 3#5) (.gpr 3#5) 1#12 false) := rfl
  have i3f0 : (solveIndirectOptCode.fetch 0x1f013f0#64).bind Arm64.decode = some (.bCond .NE (0x1f013b4#64 - 0x1f013f0#64)) := rfl
  have htLt : ∀ c ≤ 3, (col + c) * L + k + 1 < lines * L := fun c hc => by
    have h1 : (col + c) * L + L = (col + c + 1) * L := by rw [Nat.succ_mul]
    have h2 : (col + c + 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega)
    omega
  have hrLt : k * lines + col + 3 < lines * L := by
    have h1 : k * lines + lines = (k + 1) * lines := by rw [Nat.succ_mul]
    have h2 : (k + 1) * lines ≤ L * lines := Nat.mul_le_mul_right lines (by omega)
    rw [Nat.mul_comm lines L]; omega
  let r1 := s.regs.write 4#5 (p.tmp + off8 (col * L + k + 1)); let v1 := s.vregs.write 4#5 (t0.zeroExtend 128)
  let s1 : State := { s with pc := 0x1f013b8#64, regs := r1, vregs := v1 }
  let r2 := r1.write 5#5 (p.tmp + off8 ((col + 1) * L + k + 1)); let v2 := v1.write 5#5 (t1.zeroExtend 128)
  let s2 : State := { s1 with pc := 0x1f013bc#64, regs := r2, vregs := v2 }
  let r3 := r2.write 6#5 (p.tmp + off8 ((col + 2) * L + k + 1)); let v3 := v2.write 6#5 (t2.zeroExtend 128)
  let s3 : State := { s2 with pc := 0x1f013c0#64, regs := r3, vregs := v3 }
  let r4 := r3.write 7#5 (p.tmp + off8 ((col + 3) * L + k + 1)); let v4 := v3.write 7#5 (t3.zeroExtend 128)
  let s4 : State := { s3 with pc := 0x1f013c4#64, regs := r4, vregs := v4 }
  let r5 := r4.write 0#5 (off8 (k * lines + col))
  let s5 : State := { s4 with pc := 0x1f013c8#64, regs := r5 }
  have hpre : ∀ a : Nat, p.tmp + off8 (a + 2) + 0xfffffffffffffff8#64 = p.tmp + off8 (a + 1) := fun a => by
    rw [BitVec.add_assoc, off8_sub8 (by omega)]; congr 2
  have t0' : HwS s s1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i3b4
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
    rw [exec_ldr_d_pre s 4#5 (by decide) 0xfffffffffffffff8#64 (by rw [h4, hpre]; exact hfm.rdTmp _ (by omega) (htLt 0 (by omega))), h4, hpre, hT0] at this
    simpa only [s1, r1, v1, hpc, State.advancePC, setR, setD, show (0x1f013b4#64 : Word) + 4#64 = 0x1f013b8#64 by decide] using this
  have t1' : HwS s1 s2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i3b8
    have h5' : s1.regs.read 5#5 = p.tmp + off8 ((col + 1) * L + k + 2) := by simp [s1, r1, read_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 4#5), h5]
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_ldr_d_pre s1 5#5 (by decide) 0xfffffffffffffff8#64 (by rw [h5', hpre]; exact hfm.rdTmp _ (by omega) (htLt 1 (by omega))), h5', hpre, show s1.mem = s.mem from rfl, hT1] at this
    simpa only [s2, s1, r2, v2, State.advancePC, setR, setD, show (0x1f013b8#64 : Word) + 4#64 = 0x1f013bc#64 by decide] using this
  have t2' : HwS s2 s3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i3bc
    have h6' : s2.regs.read 6#5 = p.tmp + off8 ((col + 2) * L + k + 2) := by simp [s2, r2, r1, read_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 5#5), read_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 4#5), h6]
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_ldr_d_pre s2 6#5 (by decide) 0xfffffffffffffff8#64 (by rw [h6', hpre]; exact hfm.rdTmp _ (by omega) (htLt 2 (by omega))), h6', hpre, show s2.mem = s.mem from rfl, hT2] at this
    simpa only [s3, s2, r3, v3, State.advancePC, setR, setD, show (0x1f013bc#64 : Word) + 4#64 = 0x1f013c0#64 by decide] using this
  have t3' : HwS s3 s4 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i3c0
    have h7' : s3.regs.read 7#5 = p.tmp + off8 ((col + 3) * L + k + 2) := by simp [s3, r3, r2, r1, read_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 6#5), read_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 5#5), read_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 4#5), h7]
    have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_ldr_d_pre s3 7#5 (by decide) 0xfffffffffffffff8#64 (by rw [h7', hpre]; exact hfm.rdTmp _ (by omega) (htLt 3 (by omega))), h7', hpre, show s3.mem = s.mem from rfl, hT3] at this
    simpa only [s4, s3, r4, v4, State.advancePC, setR, setD, show (0x1f013c0#64 : Word) + 4#64 = 0x1f013c4#64 by decide] using this
  have t4' : HwS s4 s5 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i3c4
    have h0' : s4.regs.read 0#5 = off8 ((k + 1) * lines + col) := by simp [s4, r4, r3, r2, r1, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 7#5), read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 6#5), read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 5#5), read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 4#5), h0]
    have h15' : s4.regs.read 15#5 = off8 lines := by simp [s4, r4, r3, r2, r1, read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 7#5), read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 6#5), read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 5#5), read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 4#5), h15]
    have hsub : off8 ((k + 1) * lines + col) - off8 lines = off8 (k * lines + col) := by
      rw [off8_sub_off8 (by rw [Nat.succ_mul]; omega)]; congr 1; rw [Nat.succ_mul]; omega
    have := hwStep_of_fetch (s := s4) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_sub_shift0 s4 (by decide) (by decide) (by decide), h0', h15', hsub] at this
    simpa only [s5, s4, r5, State.advancePC, setR, show (0x1f013c4#64 : Word) + 4#64 = 0x1f013c8#64 by decide] using this
  obtain ⟨s6, hS56, hpc6, hrun6, hmem6, hsp6, hregs6, hv6⟩ :=
    step_ind_ldp4 (s := s5) (pc := 0x1f013c8#64) (next := 0x1f013d4#64) (base := p.res) (baseReg := 20#5)
      (dA := 24#5) (dB := 25#5) (dC := 26#5) (dD := 27#5) (idx := k * lines + col) (by decide) (by decide)
      (by decide) (by decide) (by decide) i3c8 i3cc i3d0 rfl hrun hload
      (by simp [s5, r5, r4, r3, r2, r1, read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 7#5), read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 6#5), read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 5#5), read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 4#5), h20])
      (by simp [s5, r5])
      (hfm.rdRes _ (by omega)) (hfm.rdRes _ (by omega)) (hfm.rdRes _ (by omega)) (hfm.rdRes _ (by omega))
  have hs6v : ∀ v : BitVec 5, v ≠ 24#5 → v ≠ 25#5 → v ≠ 26#5 → v ≠ 27#5 → s6.readVReg64 v = s5.readVReg64 v := fun v a24 a25 a26 a27 => by
    simp [State.readVReg64, State.readVReg128, hv6, vread64_write_ne _ a27, vread64_write_ne _ a26, vread64_write_ne _ a25, vread64_write_ne _ a24]
  let z0 := thomasBwdStep t0 p0 y0; let z1 := thomasBwdStep t1 p1 y1
  let z2 := thomasBwdStep t2 p2 y2; let z3 := thomasBwdStep t3 p3 y3
  let f7 := s6.fpsr ||| evalFp3OpFlags64 false true t0 p0 y0; let v7 := s6.vregs.write 20#5 (z0.zeroExtend 128)
  let s7 : State := { s6 with pc := 0x1f013d8#64, vregs := v7, fpsr := f7 }
  let f8 := f7 ||| evalFp3OpFlags64 false true t1 p1 y1; let v8 := v7.write 21#5 (z1.zeroExtend 128)
  let s8 : State := { s7 with pc := 0x1f013dc#64, vregs := v8, fpsr := f8 }
  let f9 := f8 ||| evalFp3OpFlags64 false true t2 p2 y2; let v9 := v8.write 22#5 (z2.zeroExtend 128)
  let s9 : State := { s8 with pc := 0x1f013e0#64, vregs := v9, fpsr := f9 }
  let f10 := f9 ||| evalFp3OpFlags64 false true t3 p3 y3; let v10 := v9.write 23#5 (z3.zeroExtend 128)
  let s10 : State := { s9 with pc := 0x1f013e4#64, vregs := v10, fpsr := f10 }
  have t6 : HwS s6 s7 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i3d4
    have := hwStep_of_fetch (s := s6) hrun6 (fetchMem_of_loaded (hmem6 ▸ hload) (hpc6 ▸ hf) hd) (by intro h; cases h)
    rw [exec_fmsub64, hs6v 4#5 (by decide) (by decide) (by decide) (by decide),
        show s5.readVReg64 4#5 = t0 by simp [State.readVReg64, State.readVReg128, s5, s4, v4, v3, v2, v1, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 7#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 5#5), vread64_write_eq],
        hs6v 20#5 (by decide) (by decide) (by decide) (by decide),
        show s5.readVReg64 20#5 = p0 by simp [State.readVReg64, State.readVReg128, s5, s4, v4, v3, v2, v1, vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 7#5), vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 4#5)]; exact hd20,
        show s6.readVReg64 24#5 = y0 by simp [State.readVReg64, State.readVReg128, hv6, vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 27#5), vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 26#5), vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 25#5), vread64_write_eq, show s5.mem = s.mem from rfl, hY0]] at this
    simpa only [s7, v7, f7, z0, thomasBwdStep, hpc6, State.advancePC, State.orFpsr, setD, show (0x1f013d4#64 : Word) + 4#64 = 0x1f013d8#64 by decide] using this
  have t7 : HwS s7 s8 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i3d8
    have := hwStep_of_fetch (s := s7) hrun6 (fetchMem_of_loaded (hmem6 ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_fmsub64,
        show s7.readVReg64 5#5 = t1 by simp [State.readVReg64, State.readVReg128, s7, v7, vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 20#5)]; change s6.readVReg64 5#5 = _; rw [hs6v 5#5 (by decide) (by decide) (by decide) (by decide)]; simp [State.readVReg64, State.readVReg128, s5, s4, v4, v3, v2, vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 7#5), vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 6#5), vread64_write_eq],
        show s7.readVReg64 21#5 = p1 by simp [State.readVReg64, State.readVReg128, s7, v7, vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 20#5)]; change s6.readVReg64 21#5 = _; rw [hs6v 21#5 (by decide) (by decide) (by decide) (by decide)]; simp [State.readVReg64, State.readVReg128, s5, s4, v4, v3, v2, v1, vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 7#5), vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 4#5)]; exact hd21,
        show s7.readVReg64 25#5 = y1 by simp [State.readVReg64, State.readVReg128, s7, v7, hv6, vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 20#5), vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 27#5), vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 26#5), vread64_write_eq, show s5.mem = s.mem from rfl, hY1]] at this
    simpa only [s8, s7, v8, f8, z1, thomasBwdStep, State.advancePC, State.orFpsr, setD, show (0x1f013d8#64 : Word) + 4#64 = 0x1f013dc#64 by decide] using this
  have t8 : HwS s8 s9 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i3dc
    have := hwStep_of_fetch (s := s8) hrun6 (fetchMem_of_loaded (hmem6 ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_fmsub64,
        show s8.readVReg64 6#5 = t2 by simp [State.readVReg64, State.readVReg128, s8, v8, v7, vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 20#5)]; change s6.readVReg64 6#5 = _; rw [hs6v 6#5 (by decide) (by decide) (by decide) (by decide)]; simp [State.readVReg64, State.readVReg128, s5, s4, v4, v3, vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 7#5), vread64_write_eq],
        show s8.readVReg64 22#5 = p2 by simp [State.readVReg64, State.readVReg128, s8, v8, v7, vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 20#5)]; change s6.readVReg64 22#5 = _; rw [hs6v 22#5 (by decide) (by decide) (by decide) (by decide)]; simp [State.readVReg64, State.readVReg128, s5, s4, v4, v3, v2, v1, vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 7#5), vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 4#5)]; exact hd22,
        show s8.readVReg64 26#5 = y2 by simp [State.readVReg64, State.readVReg128, s8, v8, v7, hv6, vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 20#5), vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 27#5), vread64_write_eq, show s5.mem = s.mem from rfl, hY2]] at this
    simpa only [s9, s8, v9, f9, z2, thomasBwdStep, State.advancePC, State.orFpsr, setD, show (0x1f013dc#64 : Word) + 4#64 = 0x1f013e0#64 by decide] using this
  have t9 : HwS s9 s10 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i3e0
    have := hwStep_of_fetch (s := s9) hrun6 (fetchMem_of_loaded (hmem6 ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_fmsub64,
        show s9.readVReg64 7#5 = t3 by simp [State.readVReg64, State.readVReg128, s9, v9, v8, v7, vread64_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 20#5)]; change s6.readVReg64 7#5 = _; rw [hs6v 7#5 (by decide) (by decide) (by decide) (by decide)]; simp [State.readVReg64, State.readVReg128, s5, s4, v4, vread64_write_eq],
        show s9.readVReg64 23#5 = p3 by simp [State.readVReg64, State.readVReg128, s9, v9, v8, v7, vread64_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 20#5)]; change s6.readVReg64 23#5 = _; rw [hs6v 23#5 (by decide) (by decide) (by decide) (by decide)]; simp [State.readVReg64, State.readVReg128, s5, s4, v4, v3, v2, v1, vread64_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 7#5), vread64_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 4#5)]; exact hd23,
        show s9.readVReg64 27#5 = y3 by simp [State.readVReg64, State.readVReg128, s9, v9, v8, v7, hv6, vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 20#5), vread64_write_eq, show s5.mem = s.mem from rfl, hY3]] at this
    simpa only [s10, s9, v10, f10, z3, thomasBwdStep, State.advancePC, State.orFpsr, setD, show (0x1f013e0#64 : Word) + 4#64 = 0x1f013e4#64 by decide] using this
  have hz20 : s10.readVReg64 20#5 = z0 := by simp [State.readVReg64, State.readVReg128, s10, v10, v9, v8, v7, vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 21#5), vread64_write_eq]
  have hz21 : s10.readVReg64 21#5 = z1 := by simp [State.readVReg64, State.readVReg128, s10, v10, v9, v8, vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 22#5), vread64_write_eq]
  have hz22 : s10.readVReg64 22#5 = z2 := by simp [State.readVReg64, State.readVReg128, s10, v10, v9, vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 23#5), vread64_write_eq]
  have hz23 : s10.readVReg64 23#5 = z3 := by simp [State.readVReg64, State.readVReg128, s10, v10, vread64_write_eq]
  have h1s10 : s10.regs.read 1#5 = p.res + off8 (k * lines + col) := by simp [s10, s9, s8, s7, hregs6]
  have hw0 := hfm.wrRes (k * lines + col) (by omega)
  have hw1 := hfm.wrRes (k * lines + col + 1) (by omega)
  have hw2 := hfm.wrRes (k * lines + col + 2) (by omega)
  have hw3 := hfm.wrRes (k * lines + col + 3) (by omega)
  let m11 := (s.mem.write64 (p.res + off8 (k * lines + col)) z0).write64 (p.res + off8 (k * lines + col + 1)) z1
  let s11 : State := { s10 with pc := 0x1f013e8#64, mem := m11 }
  let m12 := (m11.write64 (p.res + off8 (k * lines + col + 2)) z2).write64 (p.res + off8 (k * lines + col + 3)) z3
  let s12 : State := { s11 with pc := 0x1f013ec#64, mem := m12 }
  have hload11 : solveIndirectOptCode.LoadedA m11 := loadedA_write64 (loadedA_write64 hload hw0) (canWrite_write64 hw1)
  have hload12 : solveIndirectOptCode.LoadedA m12 := loadedA_write64 (loadedA_write64 hload11 (canWrite_write64 (canWrite_write64 hw2))) (canWrite_write64 (canWrite_write64 (canWrite_write64 hw3)))
  have t10 : HwS s10 s11 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i3e4
    have ha0 : p.res + off8 (k * lines + col) + 0#64 = p.res + off8 (k * lines + col) := by simp
    have ha1 : p.res + off8 (k * lines + col) + 0#64 + 8#64 = p.res + off8 (k * lines + col + 1) := by rw [ha0, BitVec.add_assoc, off8_add8]
    have := hwStep_of_fetch (s := s10) hrun6 (fetchMem_of_loaded (hmem6 ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_stp_d_off s10 20#5 21#5 (by decide) 0#64 (by rw [h1s10, ha0, show s10.mem = s.mem from hmem6]; exact hw0) (by rw [h1s10, ha1, show s10.mem = s.mem from hmem6]; exact hw1),
        h1s10, ha0, BitVec.add_assoc, off8_add8, hz20, hz21, show s10.mem = s.mem from hmem6] at this
    simpa only [s11, s10, m11, State.advancePC, State.setMem, show (0x1f013e4#64 : Word) + 4#64 = 0x1f013e8#64 by decide] using this
  have t11 : HwS s11 s12 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i3e8
    have ha2 : p.res + off8 (k * lines + col) + 16#64 = p.res + off8 (k * lines + col + 2) := by rw [BitVec.add_assoc, off8_add16]
    have ha3 : p.res + off8 (k * lines + col) + 16#64 + 8#64 = p.res + off8 (k * lines + col + 3) := by rw [ha2, BitVec.add_assoc, off8_add8]
    have := hwStep_of_fetch (s := s11) hrun6 (fetchMem_of_loaded hload11 hf hd) (by intro h; cases h)
    rw [exec_stp_d_off s11 22#5 23#5 (by decide) 16#64 (by rw [show s11.regs.read 1#5 = p.res + off8 (k * lines + col) from h1s10, ha2]; exact canWrite_write64 (canWrite_write64 hw2))
        (by rw [show s11.regs.read 1#5 = p.res + off8 (k * lines + col) from h1s10, ha3]; exact canWrite_write64 (canWrite_write64 hw3)),
        show s11.regs.read 1#5 = p.res + off8 (k * lines + col) from h1s10, ha2, BitVec.add_assoc, off8_add8, show s11.readVReg64 22#5 = z2 from hz22, show s11.readVReg64 23#5 = z3 from hz23] at this
    simpa only [s12, s11, m12, State.advancePC, State.setMem, show (0x1f013e8#64 : Word) + 4#64 = 0x1f013ec#64 by decide] using this
  have h3s12 : s12.regs.read 3#5 = BitVec.ofNat 64 (k + 1) := by
    simp [s12, s11, s10, s9, s8, s7, hregs6, s5, r5, r4, r3, r2, r1,
      read_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 1#5), read_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 0#5),
      read_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 7#5), read_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 6#5),
      read_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 5#5), read_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 4#5), h3]
  have hkLt : k + 1 < 2 ^ 64 := by have : 4 * L ≤ lines * L := Nat.mul_le_mul_right L hlines; omega
  have hsub3 : BitVec.ofNat 64 (k + 1) - (1#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 k := by
    rw [show (1#12 : BitVec 12).zeroExtend 64 = 1#64 by decide]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hkLt, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; omega
  let ps13 := (AddWithCarry64 (BitVec.ofNat 64 (k + 1)) (~~~(1#12 : BitVec 12).zeroExtend 64) true).2
  let r13 := s12.regs.write 3#5 (BitVec.ofNat 64 k)
  let s13 : State := { s12 with pc := 0x1f013f0#64, regs := r13, pstate := ps13 }
  have t12 : HwS s12 s13 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i3ec
    have := hwStep_of_fetch (s := s12) hrun6 (fetchMem_of_loaded hload12 hf hd) (by intro h; cases h)
    rw [exec_sub_imm64_s s12 (by decide) (by decide) 1#12, h3s12, hsub3] at this
    simpa only [s13, s12, r13, ps13, State.advancePC, State.setPState, setR, show (0x1f013ec#64 : Word) + 4#64 = 0x1f013f0#64 by decide] using this
  have hpsZ : ps13.z = (BitVec.ofNat 64 k == 0#64) := by
    have aux : ∀ a b : Word, (AddWithCarry64 a (~~~b) true).2.z = (a - b == 0#64) := fun a b => by rw [← addWithCarry_sub]; rfl
    dsimp only [ps13]; rw [aux, hsub3]
  have hS013 : Core.Steps HwS (InD DR) s s13 :=
    (((Core.Steps.step ⟨memDR_of 0x1f013b4#64 hpc (by decide), hrun⟩ t0'
      (.step ⟨memDR_of 0x1f013b8#64 rfl (by decide), hrun⟩ t1'
      (.step ⟨memDR_of 0x1f013bc#64 rfl (by decide), hrun⟩ t2'
      (.step ⟨memDR_of 0x1f013c0#64 rfl (by decide), hrun⟩ t3'
      (.step ⟨memDR_of 0x1f013c4#64 rfl (by decide), hrun⟩ t4' hS56)))))).trans
      (.step ⟨memDR_of 0x1f013d4#64 hpc6 (by decide), hrun6⟩ t6
      (.step ⟨memDR_of 0x1f013d8#64 rfl (by decide), hrun6⟩ t7
      (.step ⟨memDR_of 0x1f013dc#64 rfl (by decide), hrun6⟩ t8
      (.step ⟨memDR_of 0x1f013e0#64 rfl (by decide), hrun6⟩ t9
      (.step ⟨memDR_of 0x1f013e4#64 rfl (by decide), hrun6⟩ t10
      (.step ⟨memDR_of 0x1f013e8#64 rfl (by decide), hrun6⟩ t11
      (.step ⟨memDR_of 0x1f013ec#64 rfl (by decide), hrun6⟩ t12 (.refl _)))))))))
  obtain ⟨_, hf13, hd13⟩ := Option.bind_eq_some_iff.mp i3f0
  have hkeepR : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 → j ≠ 7#5 → s13.regs.read j = s.regs.read j :=
    fun j a0 a1 a3 a4 a5 a6 a7 => by simp [s13, r13, s12, s11, s10, s9, s8, s7, hregs6, s5, r5, r4, r3, r2, r1, read_write_ne _ a3, read_write_ne _ a1, read_write_ne _ a0, read_write_ne _ a7, read_write_ne _ a6, read_write_ne _ a5, read_write_ne _ a4]
  have hkeepV : ∀ v : BitVec 5, v ≠ 4#5 → v ≠ 5#5 → v ≠ 6#5 → v ≠ 7#5 → v ≠ 20#5 → v ≠ 21#5 → v ≠ 22#5 → v ≠ 23#5 → v ≠ 24#5 → v ≠ 25#5 → v ≠ 26#5 → v ≠ 27#5 → s13.readVReg64 v = s.readVReg64 v :=
    fun v a4 a5 a6 a7 a20 a21 a22 a23 a24 a25 a26 a27 => by
      simp [State.readVReg64, State.readVReg128, s13, s12, s11, s10, v10, v9, v8, v7,
        vread64_write_ne _ a23, vread64_write_ne _ a22, vread64_write_ne _ a21, vread64_write_ne _ a20]
      change s6.readVReg64 v = s.readVReg64 v; rw [hs6v v a24 a25 a26 a27]
      simp [State.readVReg64, State.readVReg128, s5, s4, v4, v3, v2, v1, vread64_write_ne _ a7, vread64_write_ne _ a6, vread64_write_ne _ a5, vread64_write_ne _ a4]
  by_cases hk0 : k = 0
  · subst hk0
    have hneF : ConditionHolds .NE ps13 = false := by simp [ConditionHolds, hpsZ]
    let s14 : State := { s13 with pc := 0x1f013f4#64 }
    have t13 : HwS s13 s14 := hwStep_bCond_fall (s := s13) hrun6 (fetchMem_of_loaded hload12 hf13 hd13) hneF (by simp only [s13]; decide)
    exact ⟨s14, hS013.trans (.step ⟨memDR_of 0x1f013f0#64 rfl (by decide), hrun6⟩ t13 (.refl _)), by simp [s14], hrun6, rfl, hsp6, hkeepR,
      by simp [s14, s13, r13, s12, s11, s10, s9, s8, s7, hregs6, s5, r5, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5), read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5)],
      by simp [s14, s13, r13],
      by simp [s14, s13, r13, s12, s11, s10, s9, s8, s7, hregs6, s5, r5, r4, r3, r2, r1, read_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 3#5), read_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 1#5), read_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 7#5), read_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 6#5), read_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 5#5)],
      by simp [s14, s13, r13, s12, s11, s10, s9, s8, s7, hregs6, s5, r5, r4, r3, r2, read_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 3#5), read_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 1#5), read_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 7#5), read_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 6#5)],
      by simp [s14, s13, r13, s12, s11, s10, s9, s8, s7, hregs6, s5, r5, r4, r3, read_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 3#5), read_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 1#5), read_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 7#5)],
      by simp [s14, s13, r13, s12, s11, s10, s9, s8, s7, hregs6, s5, r5, r4, read_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 3#5), read_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 1#5), read_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 0#5)],
      hkeepV, hz20, hz21, hz22, hz23⟩
  · have hneT : ConditionHolds .NE ps13 = true := by
      simp only [ConditionHolds, hpsZ, Bool.not_eq_true']
      cases h : (BitVec.ofNat 64 k == 0#64)
      · rfl
      · have : BitVec.ofNat 64 k = 0#64 := by simpa using h
        have := congrArg BitVec.toNat this
        simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at this; omega
    let s14 : State := { s13 with pc := 0x1f013b4#64 }
    have t13 : HwS s13 s14 := hwStep_bCond_to (s := s13) hrun6 (fetchMem_of_loaded hload12 hf13 hd13) hneT (add_sub_cancel_bv _ _)
    exact ⟨s14, hS013.trans (.step ⟨memDR_of 0x1f013f0#64 rfl (by decide), hrun6⟩ t13 (.refl _)), by simp [s14, hk0], hrun6, rfl, hsp6, hkeepR,
      by simp [s14, s13, r13, s12, s11, s10, s9, s8, s7, hregs6, s5, r5, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5), read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5)],
      by simp [s14, s13, r13],
      by simp [s14, s13, r13, s12, s11, s10, s9, s8, s7, hregs6, s5, r5, r4, r3, r2, r1, read_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 3#5), read_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 1#5), read_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 7#5), read_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 6#5), read_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 5#5)],
      by simp [s14, s13, r13, s12, s11, s10, s9, s8, s7, hregs6, s5, r5, r4, r3, r2, read_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 3#5), read_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 1#5), read_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 7#5), read_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 6#5)],
      by simp [s14, s13, r13, s12, s11, s10, s9, s8, s7, hregs6, s5, r5, r4, r3, read_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 3#5), read_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 1#5), read_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 7#5)],
      by simp [s14, s13, r13, s12, s11, s10, s9, s8, s7, hregs6, s5, r5, r4, read_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 3#5), read_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 1#5), read_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 0#5)],
      hkeepV, hz20, hz21, hz22, hz23⟩

/-- Updating an index outside column `c` commutes with `bwdSweep` on column `c`. -/
private theorem bwdSweep_col_update_comm (lines L c m : Nat) (hL : 2 ≤ L) (hc : c < lines) (hm : m < L)
    (tmp R : Nat → Word) (idx : Nat) (v : Word) (hOut : ∀ j < L, idx ≠ j * lines + c) :
    bwdSweep (transposePerm lines L) tmp (c * L + m) m (fun i => if i = idx then v else R i) =
    fun i => if i = idx then v else bwdSweep (transposePerm lines L) tmp (c * L + m) m R i := by
  funext i
  have hpiC : ∀ t, c * L ≤ t → t ≤ c * L + m → transposePerm lines L t = (t - c * L) * lines + c := by
    intro t ht1 ht2
    have heq : t = c * L + (t - c * L) := by omega
    conv => lhs; rw [heq, transposePerm_eq lines L c (t - c * L) (by omega)]
  by_cases hi : i = idx
  · subst i
    simp only [↓reduceIte]
    rw [bwdSweep_frame (transposePerm lines L) tmp (c * L + m) m (by omega) _ idx
      (fun t ht1 ht2 => by rw [hpiC t (by omega) (by omega)]; exact hOut (t - c * L) (by omega))]
    simp
  · simp only [hi, ↓reduceIte]
    by_cases hIn : ∃ j ≤ m, i = j * lines + c
    · rcases hIn with ⟨j, hj, rfl⟩
      have heq := transposePerm_eq lines L c j (by omega)
      rw [← heq]
      refine bwdSweep_congr (transposePerm lines L) tmp tmp (c * L + m) m (by omega)
        (fun a b ha1 ha2 hb1 hb2 => transposePerm_inj lines L a b (by omega)
          (by have : (c + 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega); rw [Nat.succ_mul] at this; omega)
          (by have : (c + 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega); rw [Nat.succ_mul] at this; omega))
        (fun i => if i = idx then v else R i) R (fun _ _ _ => rfl)
        (fun t ht1 ht2 => by
          rw [hpiC t (by omega) ht2]
          have hne : (t - c * L) * lines + c ≠ idx := (hOut (t - c * L) (by omega)).symm
          simp [hne])
        (c * L + j) (by omega) (by omega)
    · rw [bwdSweep_frame (transposePerm lines L) tmp (c * L + m) m (by omega) _ i
            (fun t ht1 ht2 => by rw [hpiC t (by omega) (by omega)]; intro h; exact hIn ⟨t - c * L, by omega, h⟩),
          bwdSweep_frame (transposePerm lines L) tmp (c * L + m) m (by omega) _ i
            (fun t ht1 ht2 => by rw [hpiC t (by omega) (by omega)]; intro h; exact hIn ⟨t - c * L, by omega, h⟩)]
      simp [hi]

/-- One step of 4-column interleaved backward sweep equals 4 single-column `bwdSweep` steps. -/
private theorem bwdSweep_4cols_step (lines L col k : Nat) (hL : 2 ≤ L) (hcol : col + 3 < lines) (hk : k + 1 < L)
    (tmp res : Nat → Word) :
    let π := transposePerm lines L
    let res1 : Nat → Word := fun i =>
      if i = k * lines + col + 3 then thomasBwdStep (tmp ((col + 3) * L + k + 1)) (res ((k + 1) * lines + col + 3)) (res (k * lines + col + 3))
      else if i = k * lines + col + 2 then thomasBwdStep (tmp ((col + 2) * L + k + 1)) (res ((k + 1) * lines + col + 2)) (res (k * lines + col + 2))
      else if i = k * lines + col + 1 then thomasBwdStep (tmp ((col + 1) * L + k + 1)) (res ((k + 1) * lines + col + 1)) (res (k * lines + col + 1))
      else if i = k * lines + col then thomasBwdStep (tmp (col * L + k + 1)) (res ((k + 1) * lines + col)) (res (k * lines + col))
      else res i
    bwdSweep π tmp (col * L + k + 1) (k + 1)
      (bwdSweep π tmp ((col + 1) * L + k + 1) (k + 1)
        (bwdSweep π tmp ((col + 2) * L + k + 1) (k + 1)
          (bwdSweep π tmp ((col + 3) * L + k + 1) (k + 1) res))) =
    bwdSweep π tmp (col * L + k) k
      (bwdSweep π tmp ((col + 1) * L + k) k
        (bwdSweep π tmp ((col + 2) * L + k) k
          (bwdSweep π tmp ((col + 3) * L + k) k res1))) := by
  have hcolNe : ∀ c1 c2, c1 ≤ 3 → c2 ≤ 3 → c1 ≠ c2 → ∀ r1 r2, r1 * lines + (col + c1) ≠ r2 * lines + (col + c2) := by
    intro c1 c2 hc1 hc2 hne r1 r2 heq
    have h1 : (r1 * lines + (col + c1)) % lines = col + c1 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have h2 : (r2 * lines + (col + c2)) % lines = col + c2 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have := congrArg (· % lines) heq; rw [h1, h2] at this; omega
  have hpi : ∀ c ≤ 3, ∀ r < L, transposePerm lines L ((col + c) * L + r) = r * lines + (col + c) :=
    fun c _ r hr => transposePerm_eq lines L (col + c) r hr
  have hfr : ∀ c1 c2, c1 ≤ 3 → c2 ≤ 3 → c1 ≠ c2 → ∀ m < L, ∀ R r,
      bwdSweep (transposePerm lines L) tmp ((col + c1) * L + m) m R (r * lines + (col + c2)) = R (r * lines + (col + c2)) := by
    intro c1 c2 hc1 hc2 hne m hm R r
    refine bwdSweep_frame (transposePerm lines L) tmp ((col + c1) * L + m) m (by omega) R _ (fun t ht1 ht2 => ?_)
    have heq : t = (col + c1) * L + (t - (col + c1) * L) := by omega
    rw [heq, hpi c1 hc1 _ (by omega)]
    exact hcolNe c2 c1 hc2 hc1 hne.symm r _
  dsimp only
  simp only [bwdSweep, Nat.add_sub_cancel]
  simp only [show ∀ c, (col + c) * L + k + 1 = (col + c) * L + (k + 1) by intro c; omega,
    show col * L + k + 1 = col * L + (k + 1) by omega]
  rw [transposePerm_eq lines L col k (by omega), transposePerm_eq lines L col (k + 1) hk,
      hpi 1 (by omega) k (by omega), hpi 1 (by omega) (k + 1) hk,
      hpi 2 (by omega) k (by omega), hpi 2 (by omega) (k + 1) hk,
      hpi 3 (by omega) k (by omega), hpi 3 (by omega) (k + 1) hk]

  -- Simplify all reads inside the 4 updates using `hfr`:
  have hfr10 := hfr 1 0 (by omega) (by omega) (by omega) k (by omega)
  simp only [Nat.add_zero] at hfr10
  have hcolNe10 := hcolNe 0 1 (by omega) (by omega) (by omega)
  simp only [Nat.add_zero] at hcolNe10
  have hfr20 := hfr 2 0 (by omega) (by omega) (by omega) k (by omega)
  simp only [Nat.add_zero] at hfr20
  have hcolNe20 := hcolNe 0 2 (by omega) (by omega) (by omega)
  simp only [Nat.add_zero] at hcolNe20
  have hfr30 := hfr 3 0 (by omega) (by omega) (by omega) k (by omega)
  simp only [Nat.add_zero] at hfr30
  have hcolNe30 := hcolNe 0 3 (by omega) (by omega) (by omega)
  simp only [Nat.add_zero] at hcolNe30
  simp only [↓reduceIte, hfr10,
    hcolNe10,
    hfr20,
    hcolNe20,
    hfr 2 1 (by omega) (by omega) (by omega) k (by omega),
    hcolNe 1 2 (by omega) (by omega) (by omega),
    hfr30,
    hcolNe30,
    hfr 3 1 (by omega) (by omega) (by omega) k (by omega),
    hcolNe 1 3 (by omega) (by omega) (by omega),
    hfr 3 2 (by omega) (by omega) (by omega) k (by omega),
    hcolNe 2 3 (by omega) (by omega) (by omega)]

  -- Push all updates past the inner `bwdSweep`s using `bwdSweep_col_update_comm`:
  have h10 := bwdSweep_col_update_comm lines L (col + 1) k hL (by omega) (by omega) tmp
  have h20 := bwdSweep_col_update_comm lines L (col + 2) k hL (by omega) (by omega) tmp
  have h30 := bwdSweep_col_update_comm lines L (col + 3) k hL (by omega) (by omega) tmp
  rw [← h30 _ (k * lines + (col + 2)) _ (fun j _ => hcolNe 2 3 (by omega) (by omega) (by omega) k j),
      ← h20 _ (k * lines + (col + 1)) _ (fun j _ => hcolNe 1 2 (by omega) (by omega) (by omega) k j),
      ← h30 _ (k * lines + (col + 1)) _ (fun j _ => hcolNe 1 3 (by omega) (by omega) (by omega) k j),
      ← h10 _ (k * lines + col) _ (fun j _ => hcolNe 0 1 (by omega) (by omega) (by omega) k j),
      ← h20 _ (k * lines + col) _ (fun j _ => hcolNe 0 2 (by omega) (by omega) (by omega) k j),
      ← h30 _ (k * lines + col) _ (fun j _ => hcolNe 0 3 (by omega) (by omega) (by omega) k j)]

  congr 4
  funext i
  have hne01 : k * lines + col ≠ k * lines + col + 1 := by omega
  have hne02 : k * lines + col ≠ k * lines + col + 2 := by omega
  have hne03 : k * lines + col ≠ k * lines + col + 3 := by omega
  have hne12 : k * lines + col + 1 ≠ k * lines + col + 2 := by omega
  have hne13 : k * lines + col + 1 ≠ k * lines + col + 3 := by omega
  have hne23 : k * lines + col + 2 ≠ k * lines + col + 3 := by omega
  have hneR01 : (k + 1) * lines + col ≠ k * lines + col + 1 := hcolNe 0 1 (by omega) (by omega) (by omega) (k + 1) k
  have hneR02 : (k + 1) * lines + col ≠ k * lines + col + 2 := hcolNe 0 2 (by omega) (by omega) (by omega) (k + 1) k
  have hneR03 : (k + 1) * lines + col ≠ k * lines + col + 3 := hcolNe 0 3 (by omega) (by omega) (by omega) (k + 1) k
  have hneR12 : (k + 1) * lines + (col + 1) ≠ k * lines + col + 2 := hcolNe 1 2 (by omega) (by omega) (by omega) (k + 1) k
  have hneR13 : (k + 1) * lines + (col + 1) ≠ k * lines + col + 3 := hcolNe 1 3 (by omega) (by omega) (by omega) (k + 1) k
  have hneR23 : (k + 1) * lines + (col + 2) ≠ k * lines + col + 3 := hcolNe 2 3 (by omega) (by omega) (by omega) (k + 1) k
  simp only [show k * lines + (col + 1) = k * lines + col + 1 by omega,
    show k * lines + (col + 2) = k * lines + col + 2 by omega,
    show k * lines + (col + 3) = k * lines + col + 3 by omega,
    show (k + 1) * lines + (col + 1) = (k + 1) * lines + col + 1 by omega,
    show (k + 1) * lines + (col + 2) = (k + 1) * lines + col + 2 by omega,
    show (k + 1) * lines + (col + 3) = (k + 1) * lines + col + 3 by omega]
  by_cases hi3 : i = k * lines + col + 3
  · subst hi3; simp
  · by_cases hi2 : i = k * lines + col + 2
    · subst hi2; simp
    · by_cases hi1 : i = k * lines + col + 1
      · subst hi1; simp
      · by_cases hi0 : i = k * lines + col
        · subst hi0; simp
        · simp [hi3, hi2, hi1, hi0]

/-- 4-column backward loop (`0x1f013b4..0x1f013f4`) over `k + 1` steps down to row `0`. -/
private theorem opt_ind_bwd_loop {Z : Word → Prop} {x22 x23 : Word} {p : IndirectPtrs} {lines L col : Nat}
    (hL : 2 ≤ L) (hlines : 4 ≤ lines) (hn32 : lines * L < 2 ^ 32)
    (hcol : col + 3 < lines) (hg : indirectGuards p (lines * L) = true)
    (m0 : Memory) (tmpM : Nat → Word) :
    ∀ (k : Nat) (s : State) (resM : Nat → Word),
    k + 1 < L →
    s.pc = 0x1f013b4#64 → s.status = .Running →
    solveIndirectOptCode.LoadedA s.mem → solveIndirectHookCode.LoadedA s.mem → solveIndirectTailCode.LoadedA s.mem →
    IndirectFastMemOk Z x22 x23 p (lines * L) s.mem →
    MemModScratch Z p (lines * L) m0 s.mem →
    OptIndMapsAgree p (lines * L) s.mem resM tmpM →
    s.regs.read 0#5 = off8 ((k + 1) * lines + col) →
    s.regs.read 3#5 = BitVec.ofNat 64 (k + 1) →
    s.regs.read 4#5 = p.tmp + off8 (col * L + k + 2) →
    s.regs.read 5#5 = p.tmp + off8 ((col + 1) * L + k + 2) →
    s.regs.read 6#5 = p.tmp + off8 ((col + 2) * L + k + 2) →
    s.regs.read 7#5 = p.tmp + off8 ((col + 3) * L + k + 2) →
    s.regs.read 15#5 = off8 lines → s.regs.read 20#5 = p.res →
    s.readVReg64 20#5 = resM ((k + 1) * lines + col) →
    s.readVReg64 21#5 = resM ((k + 1) * lines + col + 1) →
    s.readVReg64 22#5 = resM ((k + 1) * lines + col + 2) →
    s.readVReg64 23#5 = resM ((k + 1) * lines + col + 3) →
    let π := transposePerm lines L
    let resF := bwdSweep π tmpM (col * L + k + 1) (k + 1)
      (bwdSweep π tmpM ((col + 1) * L + k + 1) (k + 1)
        (bwdSweep π tmpM ((col + 2) * L + k + 1) (k + 1)
          (bwdSweep π tmpM ((col + 3) * L + k + 1) (k + 1) resM)))
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.pc = 0x1f013f4#64 ∧ s'.status = .Running ∧ s'.sp = s.sp ∧
      solveIndirectOptCode.LoadedA s'.mem ∧ solveIndirectHookCode.LoadedA s'.mem ∧ solveIndirectTailCode.LoadedA s'.mem ∧
      IndirectFastMemOk Z x22 x23 p (lines * L) s'.mem ∧
      MemModScratch Z p (lines * L) m0 s'.mem ∧
      OptIndMapsAgree p (lines * L) s'.mem resF tmpM ∧
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 → j ≠ 7#5 → s'.regs.read j = s.regs.read j) ∧
      (∀ v : BitVec 5, v = 0#5 ∨ v = 1#5 ∨ v = 2#5 ∨ v = 8#5 ∨ v = 9#5 → s'.readVReg64 v = s.readVReg64 v) ∧
      s'.readVReg64 20#5 = resF col ∧ s'.readVReg64 21#5 = resF (col + 1) ∧
      s'.readVReg64 22#5 = resF (col + 2) ∧ s'.readVReg64 23#5 = resF (col + 3) := by
  have hn64 : 8 * (lines * L) < 2 ^ 64 := by omega
  intro k
  induction k with
  | zero =>
    intro s resM hk hpc hrun hldO hldH hldT hfm hscr hagr h0 h3 h4 h5 h6 h7 h15 h20 hd20 hd21 hd22 hd23
    have htLt : ∀ c ≤ 3, (col + c) * L + 1 < lines * L := fun c hc => by
      have h1 : (col + c) * L + L = (col + c + 1) * L := by rw [Nat.succ_mul]
      have h2 : (col + c + 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega)
      omega
    have hrLt : col + 3 < lines * L := by
      have : lines * 1 ≤ lines * L := Nat.mul_le_mul_left lines (by omega); omega
    obtain ⟨s1, hS1, hpc1, hrun1, hmem1, hsp1, h1r, _, _, _, _, _, _, h1v, h1d20, h1d21, h1d22, h1d23⟩ :=
      opt_ind_bwd_step (k := 0) hL hlines hn32 hcol hk hpc hrun hldO hfm h0 h3 h4 h5 h6 h7 h15 h20 hd20 hd21 hd22 hd23
        (hagr.tmpEq _ (by omega) (htLt 0 (by omega))) (hagr.tmpEq _ (by omega) (htLt 1 (by omega)))
        (hagr.tmpEq _ (by omega) (htLt 2 (by omega))) (hagr.tmpEq _ (by omega) (htLt 3 (by omega)))
        (hagr.resEq _ (by omega)) (hagr.resEq _ (by omega)) (hagr.resEq _ (by omega)) (hagr.resEq _ (by omega))
    have hstep := bwdSweep_4cols_step lines L col 0 hL hcol hk tmpM resM
    simp only [bwdSweep.eq_1, Nat.zero_mul, Nat.zero_add] at hstep
    let z0 := thomasBwdStep (tmpM (col * L + 1)) (resM (1 * lines + col)) (resM col)
    let z1 := thomasBwdStep (tmpM ((col + 1) * L + 1)) (resM (1 * lines + col + 1)) (resM (col + 1))
    let z2 := thomasBwdStep (tmpM ((col + 2) * L + 1)) (resM (1 * lines + col + 2)) (resM (col + 2))
    let z3 := thomasBwdStep (tmpM ((col + 3) * L + 1)) (resM (1 * lines + col + 3)) (resM (col + 3))
    let res1 : Nat → Word := fun i => if i = col + 3 then z3 else if i = col + 2 then z2 else if i = col + 1 then z1 else if i = col then z0 else resM i
    have hresF : bwdSweep (transposePerm lines L) tmpM (col * L + 0 + 1) 1
        (bwdSweep (transposePerm lines L) tmpM ((col + 1) * L + 0 + 1) 1
          (bwdSweep (transposePerm lines L) tmpM ((col + 2) * L + 0 + 1) 1
            (bwdSweep (transposePerm lines L) tmpM ((col + 3) * L + 0 + 1) 1 resM))) = res1 := by
      simpa only [Nat.add_zero, res1, z0, z1, z2, z3, Nat.add_assoc] using hstep
    refine ⟨s1, hS1, by simpa using hpc1, hrun1, hsp1,
      by rw [hmem1]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64 hldO (hfm.wrRes _ (by omega))) (canWrite_write64 (hfm.wrRes _ (by omega)))) (canWrite_write64 (canWrite_write64 (hfm.wrRes _ (by omega))))) (canWrite_write64 (canWrite_write64 (canWrite_write64 (hfm.wrRes _ (by omega))))),
      by rw [hmem1]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64 hldH (hfm.wrRes _ (by omega))) (canWrite_write64 (hfm.wrRes _ (by omega)))) (canWrite_write64 (canWrite_write64 (hfm.wrRes _ (by omega))))) (canWrite_write64 (canWrite_write64 (canWrite_write64 (hfm.wrRes _ (by omega))))),
      by rw [hmem1]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64 hldT (hfm.wrRes _ (by omega))) (canWrite_write64 (hfm.wrRes _ (by omega)))) (canWrite_write64 (canWrite_write64 (hfm.wrRes _ (by omega))))) (canWrite_write64 (canWrite_write64 (canWrite_write64 (hfm.wrRes _ (by omega))))),
      by rw [hmem1]; exact (((hfm.writeRes (by omega) _).writeRes (by omega) _).writeRes (by omega) _).writeRes (by omega) _,
      by rw [hmem1]; exact memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes hscr (by omega) _) (by omega) _) (by omega) _) (by omega) _,
      by rw [hresF, hmem1]; simpa only [Nat.zero_mul, Nat.zero_add, z0, z1, z2, z3, res1] using
        optIndMapsAgree_writeRes hn64 hg (show col + 3 < lines * L by omega)
          (optIndMapsAgree_writeRes hn64 hg (show col + 2 < lines * L by omega)
            (optIndMapsAgree_writeRes hn64 hg (show col + 1 < lines * L by omega)
              (optIndMapsAgree_writeRes hn64 hg (show col < lines * L by omega) hagr z0) z1) z2) z3,
      h1r,
      fun v hv => by rcases hv with rfl | rfl | rfl | rfl | rfl <;> exact h1v _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by rw [hresF]; simpa only [Nat.zero_mul, Nat.zero_add, res1, show col ≠ col + 3 by omega, show col ≠ col + 2 by omega, show col ≠ col + 1 by omega, ↓reduceIte] using h1d20,
      by rw [hresF]; simpa only [Nat.zero_mul, Nat.zero_add, res1, show col + 1 ≠ col + 3 by omega, show col + 1 ≠ col + 2 by omega, ↓reduceIte] using h1d21,
      by rw [hresF]; simpa only [Nat.zero_mul, Nat.zero_add, res1, show col + 2 ≠ col + 3 by omega, ↓reduceIte] using h1d22,
      by rw [hresF]; simpa only [Nat.zero_mul, Nat.zero_add, res1, ↓reduceIte] using h1d23⟩
  | succ k ih =>
    intro s resM hk hpc hrun hldO hldH hldT hfm hscr hagr h0 h3 h4 h5 h6 h7 h15 h20 hd20 hd21 hd22 hd23
    have htLt : ∀ c ≤ 3, (col + c) * L + (k + 1) + 1 < lines * L := fun c hc => by
      have h1 : (col + c) * L + L = (col + c + 1) * L := by rw [Nat.succ_mul]
      have h2 : (col + c + 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega)
      omega
    have hrLt : (k + 1) * lines + col + 3 < lines * L := by
      have h1 : (k + 1) * lines + lines = (k + 2) * lines := by rw [Nat.succ_mul (k + 1)]
      have h2 : (k + 2) * lines ≤ L * lines := Nat.mul_le_mul_right lines (by omega)
      rw [Nat.mul_comm lines L]; omega
    obtain ⟨s1, hS1, hpc1, hrun1, hmem1, hsp1, h1r, h10, h13, h14, h15', h16, h17, h1v, h1d20, h1d21, h1d22, h1d23⟩ :=
      opt_ind_bwd_step (k := k + 1) hL hlines hn32 hcol hk hpc hrun hldO hfm h0 h3 h4 h5 h6 h7 h15 h20 hd20 hd21 hd22 hd23
        (hagr.tmpEq _ (by omega) (htLt 0 (by omega))) (hagr.tmpEq _ (by omega) (htLt 1 (by omega)))
        (hagr.tmpEq _ (by omega) (htLt 2 (by omega))) (hagr.tmpEq _ (by omega) (htLt 3 (by omega)))
        (hagr.resEq _ (by omega)) (hagr.resEq _ (by omega)) (hagr.resEq _ (by omega)) (hagr.resEq _ (by omega))
    let z0 := thomasBwdStep (tmpM (col * L + (k + 1) + 1)) (resM ((k + 1 + 1) * lines + col)) (resM ((k + 1) * lines + col))
    let z1 := thomasBwdStep (tmpM ((col + 1) * L + (k + 1) + 1)) (resM ((k + 1 + 1) * lines + col + 1)) (resM ((k + 1) * lines + col + 1))
    let z2 := thomasBwdStep (tmpM ((col + 2) * L + (k + 1) + 1)) (resM ((k + 1 + 1) * lines + col + 2)) (resM ((k + 1) * lines + col + 2))
    let z3 := thomasBwdStep (tmpM ((col + 3) * L + (k + 1) + 1)) (resM ((k + 1 + 1) * lines + col + 3)) (resM ((k + 1) * lines + col + 3))
    let res1 : Nat → Word := fun i =>
      if i = (k + 1) * lines + col + 3 then z3 else if i = (k + 1) * lines + col + 2 then z2
      else if i = (k + 1) * lines + col + 1 then z1 else if i = (k + 1) * lines + col then z0 else resM i
    have hfm1 : IndirectFastMemOk Z x22 x23 p (lines * L) s1.mem := by
      rw [hmem1]; exact (((hfm.writeRes (by omega) _).writeRes (by omega) _).writeRes (by omega) _).writeRes (by omega) _
    have hldO1 : solveIndirectOptCode.LoadedA s1.mem := by
      rw [hmem1]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64 hldO (hfm.wrRes _ (by omega))) (canWrite_write64 (hfm.wrRes _ (by omega)))) (canWrite_write64 (canWrite_write64 (hfm.wrRes _ (by omega))))) (canWrite_write64 (canWrite_write64 (canWrite_write64 (hfm.wrRes _ (by omega)))))
    have hldH1 : solveIndirectHookCode.LoadedA s1.mem := by
      rw [hmem1]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64 hldH (hfm.wrRes _ (by omega))) (canWrite_write64 (hfm.wrRes _ (by omega)))) (canWrite_write64 (canWrite_write64 (hfm.wrRes _ (by omega))))) (canWrite_write64 (canWrite_write64 (canWrite_write64 (hfm.wrRes _ (by omega)))))
    have hldT1 : solveIndirectTailCode.LoadedA s1.mem := by
      rw [hmem1]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64 hldT (hfm.wrRes _ (by omega))) (canWrite_write64 (hfm.wrRes _ (by omega)))) (canWrite_write64 (canWrite_write64 (hfm.wrRes _ (by omega))))) (canWrite_write64 (canWrite_write64 (canWrite_write64 (hfm.wrRes _ (by omega)))))
    have hscr1 : MemModScratch Z p (lines * L) m0 s1.mem := by
      rw [hmem1]; exact memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes hscr (by omega) _) (by omega) _) (by omega) _) (by omega) _
    have hagr1 : OptIndMapsAgree p (lines * L) s1.mem res1 tmpM := by
      rw [hmem1]
      exact optIndMapsAgree_writeRes hn64 hg (by omega)
        (optIndMapsAgree_writeRes hn64 hg (by omega)
          (optIndMapsAgree_writeRes hn64 hg (by omega)
            (optIndMapsAgree_writeRes hn64 hg (by omega) hagr z0) z1) z2) z3
    obtain ⟨s', hSr, hpc', hrun', hsp', hldO', hldH', hldT', hfm', hscr', hagr', hr', hv', hd20', hd21', hd22', hd23'⟩ :=
      ih s1 res1 (by omega) (by simpa using hpc1) hrun1 hldO1 hldH1 hldT1 hfm1 hscr1 hagr1
        h10 h13 h14 h15' h16 h17
        ((h1r 15#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h15)
        ((h1r 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20)
        (by rw [h1d20]; simp [res1, z0, z1, z2, z3])
        (by rw [h1d21]; simp [res1, z0, z1, z2, z3])
        (by rw [h1d22]; simp [res1, z0, z1, z2, z3])
        (by rw [h1d23]; simp [res1, z0, z1, z2, z3])
    have hstep := bwdSweep_4cols_step lines L col (k + 1) hL hcol hk tmpM resM
    refine ⟨s', hS1.trans hSr, hpc', hrun', hsp'.trans hsp1, hldO', hldH', hldT', hfm', hscr',
      by rw [hstep]; exact hagr',
      fun j a0 a1 a3 a4 a5 a6 a7 => (hr' j a0 a1 a3 a4 a5 a6 a7).trans (h1r j a0 a1 a3 a4 a5 a6 a7),
      fun v hv => (hv' v hv).trans (by rcases hv with rfl | rfl | rfl | rfl | rfl <;> exact h1v _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
      by rw [hstep]; exact hd20', by rw [hstep]; exact hd21', by rw [hstep]; exact hd22', by rw [hstep]; exact hd23'⟩

/-- Post-backward finite checks + batch advance + branch (`0x1f013f4..0x1f01444`, 20 instructions). -/
private theorem opt_ind_post_bwd {p : IndirectPtrs} {lines L col : Nat}
    {s : State} {y0 y1 y2 y3 : Word}
    (hL : 2 ≤ L) (hlines : 4 ≤ lines) (hn32 : lines * L < 2 ^ 32) (hcol : col + 4 ≤ lines)
    (hpc : s.pc = 0x1f013f4#64) (hrun : s.status = .Running)
    (hload : solveIndirectOptCode.LoadedA s.mem)
    (h10 : s.regs.read 10#5 = BitVec.ofNat 64 col)
    (h12 : s.regs.read 12#5 = BitVec.ofNat 64 lines)
    (h16 : s.regs.read 16#5 = off8 L)
    (h17 : s.regs.read 17#5 = p.tmp + off8 (col * L))
    (hd20 : s.readVReg64 20#5 = y0) (hd21 : s.readVReg64 21#5 = y1)
    (hd22 : s.readVReg64 22#5 = y2) (hd23 : s.readVReg64 23#5 = y3) :
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.vregs = s.vregs ∧
      (∀ j : BitVec 5, j ≠ 1#5 → j ≠ 10#5 → j ≠ 17#5 → s'.regs.read j = s.regs.read j) ∧
      (s'.pc = 0x1f01448#64 ∨
       (s'.pc = (if col + 4 < lines then 0x1f0112c#64 else 0x1f01444#64) ∧
        s'.regs.read 10#5 = BitVec.ofNat 64 (col + 4) ∧
        s'.regs.read 17#5 = p.tmp + off8 ((col + 4) * L) ∧
        isFinite64 y0 = true ∧ isFinite64 y1 = true ∧ isFinite64 y2 = true ∧ isFinite64 y3 = true)) := by
  have i434 : (solveIndirectOptCode.fetch 0x1f01434#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 16#5) .LSL 2) := rfl
  have i438 : (solveIndirectOptCode.fetch 0x1f01438#64).bind Arm64.decode = some (.addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 4#12 false) := rfl
  have i43c : (solveIndirectOptCode.fetch 0x1f0143c#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 10#5) (.gpr 12#5) .LSL 0) := rfl
  have i440 : (solveIndirectOptCode.fetch 0x1f01440#64).bind Arm64.decode = some (.bCond .CC (0x1f0112c#64 - 0x1f01440#64)) := rfl
  have hDR4 : ∀ pc : Word, 0x1f013f4 ≤ pc.toNat → pc.toNat ≤ 0x1f01424 → ∀ k < 4, DR.mem (pc + BitVec.ofNat 64 (4 * k)) := by
    intro pc h1 h2 k hk

    have hto : (pc + BitVec.ofNat 64 (4 * k)).toNat = pc.toNat + 4 * k := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    apply memDR_opt <;> rw [hto] <;> omega
  obtain ⟨s1, hS1, hr1, hm1, hsp1, hv1, hrg1, ho1⟩ := run_1_ind_fin (next := 0x1f01404#64) indFin9 (by decide) (hDR4 0x1f013f4#64 (by decide) (by decide)) hpc hrun hload hd20
  rcases ho1 with hfb | ⟨hpc1, hf0⟩
  · exact ⟨s1, hS1, hr1, hm1, hsp1, hv1, fun j a1 _ _ => hrg1 j a1, .inl hfb⟩
  obtain ⟨s2, hS2, hr2, hm2, hsp2, hv2, hrg2, ho2⟩ := run_1_ind_fin (next := 0x1f01414#64) indFin10 (by decide) (hDR4 0x1f01404#64 (by decide) (by decide)) hpc1 hr1 (hm1 ▸ hload) (by simp only [State.readVReg64, State.readVReg128, hv1]; exact hd21)
  rcases ho2 with hfb | ⟨hpc2, hf1⟩
  · exact ⟨s2, hS1.trans hS2, hr2, hm2.trans hm1, hsp2.trans hsp1, hv2.trans hv1, fun j a1 _ _ => (hrg2 j a1).trans (hrg1 j a1), .inl hfb⟩
  obtain ⟨s3, hS3, hr3, hm3, hsp3, hv3, hrg3, ho3⟩ := run_1_ind_fin (next := 0x1f01424#64) indFin11 (by decide) (hDR4 0x1f01414#64 (by decide) (by decide)) hpc2 hr2 (hm2 ▸ hm1 ▸ hload) (by simp only [State.readVReg64, State.readVReg128, hv2, hv1]; exact hd22)
  rcases ho3 with hfb | ⟨hpc3, hf2⟩
  · exact ⟨s3, (hS1.trans hS2).trans hS3, hr3, hm3.trans (hm2.trans hm1), hsp3.trans (hsp2.trans hsp1), hv3.trans (hv2.trans hv1), fun j a1 _ _ => (hrg3 j a1).trans ((hrg2 j a1).trans (hrg1 j a1)), .inl hfb⟩
  obtain ⟨s4, hS4, hr4, hm4, hsp4, hv4, hrg4, ho4⟩ := run_1_ind_fin (next := 0x1f01434#64) indFin12 (by decide) (hDR4 0x1f01424#64 (by decide) (by decide)) hpc3 hr3 (hm3 ▸ hm2 ▸ hm1 ▸ hload) (by simp only [State.readVReg64, State.readVReg128, hv3, hv2, hv1]; exact hd23)
  have hS04 := ((hS1.trans hS2).trans hS3).trans hS4
  have hm04 : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hsp04 : s4.sp = s.sp := hsp4.trans (hsp3.trans (hsp2.trans hsp1))
  have hv04 : s4.vregs = s.vregs := hv4.trans (hv3.trans (hv2.trans hv1))
  have hrg04 : ∀ j : BitVec 5, j ≠ 1#5 → s4.regs.read j = s.regs.read j := fun j hj => (hrg4 j hj).trans ((hrg3 j hj).trans ((hrg2 j hj).trans (hrg1 j hj)))
  rcases ho4 with hfb | ⟨hpc4, hf3⟩
  · exact ⟨s4, hS04, hr4, hm04, hsp04, hv04, fun j a1 _ _ => hrg04 j a1, .inl hfb⟩
  have hshl2 : off8 L <<< (2 % 64) = off8 (4 * L) := by
    have hLLt : 4 * L < 2 ^ 61 := by have : 4 * L ≤ lines * L := Nat.mul_le_mul_right L hlines; omega
    apply BitVec.eq_of_toNat_eq; simp only [off8, show (2 % 64) = 2 from rfl, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 8 * L < 2 ^ 64), Nat.shiftLeft_eq, show 8 * L * 2 ^ 2 = 8 * (4 * L) by omega,
        Nat.mod_eq_of_lt (by omega : 8 * (4 * L) < 2 ^ 64)]
  have hadd17 : p.tmp + off8 (col * L) + (off8 L <<< (2 % 64)) = p.tmp + off8 ((col + 4) * L) := by
    rw [hshl2, BitVec.add_assoc, off8_add_off8]; congr 2; rw [Nat.add_mul]
  let r5 := s4.regs.write 17#5 (p.tmp + off8 ((col + 4) * L))
  let s5 : State := { s4 with pc := 0x1f01438#64, regs := r5 }
  let r6 := r5.write 10#5 (BitVec.ofNat 64 (col + 4))
  let s6 : State := { s5 with pc := 0x1f0143c#64, regs := r6 }
  let ps7 := (AddWithCarry64 (BitVec.ofNat 64 (col + 4)) (~~~BitVec.ofNat 64 lines) true).2
  let s7 : State := { s6 with pc := 0x1f01440#64, pstate := ps7 }
  have t4 : HwS s4 s5 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i434
    have := hwStep_of_fetch (s := s4) hr4 (fetchMem_of_loaded (hm04 ▸ hload) (hpc4 ▸ hf) hd) (by intro h; cases h)
    rw [exec_add_shift s4 (by decide) (by decide) (by decide) 2, hrg04 17#5 (by decide), h17, hrg04 16#5 (by decide), h16, hadd17] at this
    simpa only [s5, r5, hpc4, State.advancePC, setR, show (0x1f01434#64 : Word) + 4#64 = 0x1f01438#64 by decide] using this
  have t5 : HwS s5 s6 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i438
    have h10' : s5.regs.read 10#5 = BitVec.ofNat 64 col := by simp [s5, r5, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 17#5), hrg04 10#5 (by decide), h10]
    have := hwStep_of_fetch (s := s5) hr4 (fetchMem_of_loaded (hm04 ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_add_imm64 s5 (by decide) (by decide) 4#12, h10', show (4#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 4 by decide, ← BitVec.ofNat_add] at this
    simpa only [s6, s5, r6, State.advancePC, setR, show (0x1f01438#64 : Word) + 4#64 = 0x1f0143c#64 by decide] using this
  have t6 : HwS s6 s7 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i43c
    have h12' : s6.regs.read 12#5 = BitVec.ofNat 64 lines := by
      simp [s6, r6, r5, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 10#5), read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 17#5), hrg04 12#5 (by decide), h12]
    have := hwStep_of_fetch (s := s6) hr4 (fetchMem_of_loaded (hm04 ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_cmp_reg s6 (by decide) (by decide), show s6.regs.read 10#5 = BitVec.ofNat 64 (col + 4) by simp [s6, r6], h12'] at this
    simpa only [s7, s6, ps7, State.advancePC, State.setPState, show (0x1f0143c#64 : Word) + 4#64 = 0x1f01440#64 by decide] using this
  have hS07 := hS04.trans (.step ⟨memDR_of 0x1f01434#64 hpc4 (by decide), hr4⟩ t4
    (.step ⟨memDR_of 0x1f01438#64 rfl (by decide), hr4⟩ t5
    (.step ⟨memDR_of 0x1f0143c#64 rfl (by decide), hr4⟩ t6 (.refl _))))
  have hccEq : ConditionHolds .CC ps7 = decide (col + 4 < lines) := by
    have hlinesLt : lines < 2 ^ 64 := by have : lines * 2 ≤ lines * L := Nat.mul_le_mul_left lines hL; omega
    simp only [ps7, condCC_sub_eq, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : col + 4 < 2 ^ 64), Nat.mod_eq_of_lt hlinesLt]

  obtain ⟨_, hf7, hd7⟩ := Option.bind_eq_some_iff.mp i440
  have hkeepR : ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 10#5 → j ≠ 17#5 → s7.regs.read j = s.regs.read j :=
    fun j a1 a10 a17 => by simp [s7, s6, r6, r5, read_write_ne _ a10, read_write_ne _ a17, hrg04 j a1]
  by_cases hlt : col + 4 < lines
  · have hccT : ConditionHolds .CC ps7 = true := by rw [hccEq]; simp [hlt]
    let s8 : State := { s7 with pc := 0x1f0112c#64 }
    have t7 : HwS s7 s8 := hwStep_bCond_to (s := s7) hr4 (fetchMem_of_loaded (hm04 ▸ hload) hf7 hd7) hccT (add_sub_cancel_bv _ _)
    exact ⟨s8, hS07.trans (.step ⟨memDR_of 0x1f01440#64 rfl (by decide), hr4⟩ t7 (.refl _)), hr4, hm04, hsp04, hv04, hkeepR,
      .inr ⟨by simp [s8, hlt], by simp [s8, s7, s6, r6], by simp [s8, s7, s6, r6, r5, read_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 10#5)], hf0, hf1, hf2, hf3⟩⟩
  · have hccF : ConditionHolds .CC ps7 = false := by rw [hccEq]; simp [hlt]
    let s8 : State := { s7 with pc := 0x1f01444#64 }
    have t7 : HwS s7 s8 := hwStep_bCond_fall (s := s7) hr4 (fetchMem_of_loaded (hm04 ▸ hload) hf7 hd7) hccF (by simp only [s7]; decide)
    exact ⟨s8, hS07.trans (.step ⟨memDR_of 0x1f01440#64 rfl (by decide), hr4⟩ t7 (.refl _)), hr4, hm04, hsp04, hv04, hkeepR,
      .inr ⟨by simp [s8, hlt], by simp [s8, s7, s6, r6], by simp [s8, s7, s6, r6, r5, read_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 10#5)], hf0, hf1, hf2, hf3⟩⟩

/-- Extending `seqFwd` by one decoupled column `c` (`1 ≤ c`). -/
private theorem seqFwd_extend_col (arr : ThomasArrays) (lines L c : Nat) (hL : 2 ≤ L) (hc : 1 ≤ c)
    (res0 tmp0 resC tmpC : Nat → Word) (prevB prevR : Word)
    (ha : isFinite64 arr.a = true) (hB : IndirectBoundaryOk arr lines L c)
    (hbPrev : isFinite64 prevB = true) (hrPrev : isFinite64 prevR = true)
    (hPrev : seqFwd arr (transposePerm lines L) (c * L) res0 tmp0 = some (prevB, prevR, resC, tmpC)) :
    let tb := fpMul64 prevB (fpMul64 (arr.u ((L - 1) * lines + (c - 1))) arr.a)
    isZero64 tb = true ∧
    seqFwd arr (transposePerm lines L) ((c + 1) * L) res0 tmp0 =
      blockFwd arr (transposePerm lines L) (c * L) L resC (fun t => if t = c * L then tb else tmpC t) := by
  have hcL : 1 ≤ c * L := by have : 1 * 2 ≤ c * L := Nat.mul_le_mul hc hL; omega
  have hdec := indirect_col_fwd_decouple arr lines L c hL hc prevB prevR resC tmpC ha hB hbPrev hrPrev
  refine ⟨hdec.1, ?_⟩
  have hmul : (c + 1) * L = ((c * L - 1) + L) + 1 := by rw [Nat.succ_mul]; omega
  rw [hmul]; unfold seqFwd
  have hPrev' : seqFwd arr (transposePerm lines L) ((c * L - 1) + 1) res0 tmp0 = some (prevB, prevR, resC, tmpC) := by
    rwa [Nat.sub_add_cancel hcL]
  dsimp only [seqFwd] at hPrev' ⊢
  cases hI : thomasInit arr.a arr.b (arr.d (transposePerm lines L 0)) (arr.r (transposePerm lines L 0)) with
  | none => rw [hI] at hPrev'; cases hPrev'
  | some br =>
    rw [hI] at hPrev'; dsimp only at hPrev' ⊢
    rw [fwdSweep_split, hPrev']; dsimp only
    rw [show 1 + (c * L - 1) = c * L by omega]
    exact hdec.2

/-- Full 4-column batched loop (`0x1f0112c..0x1f01444`) over `remB` remaining 4-column batches
    starting at column `col` (`col + 4 * remB = lines`, `remB ≥ 1`), returning either fallback
    `0x1f01448` or normal completion at `0x1f01444` with `seqFwd` + `bwdSweep` matching `orig_indirect_run`! -/
private theorem opt_ind_col_loop {Z : Word → Prop} {x22 x23 : Word} {p : IndirectPtrs} {lines L : Nat}
    (hL : 2 ≤ L) (hlines : 4 ≤ lines) (hn32 : lines * L < 2 ^ 32)
    (hg : indirectGuards p (lines * L) = true)
    (m0 : Memory) (a b : Word) (hfm0 : IndirectFastMemOk Z x22 x23 p (lines * L) m0)
    (hFinA : isFinite64 a = true)
    (hBnd : ∀ k, 1 ≤ k → k < lines → IndirectBoundaryOk (arrOfMem a b p m0) lines L k)
    (res0 tmp0 : Nat → Word) :
    ∀ (remB col : Nat) (s : State) (prevB prevR : Word) (resCur resFwdCur tmpCur : Nat → Word),
    1 ≤ remB → col + 4 * remB = lines →
    s.pc = 0x1f0112c#64 → s.status = .Running →
    solveIndirectOptCode.LoadedA s.mem → solveIndirectHookCode.LoadedA s.mem → solveIndirectTailCode.LoadedA s.mem →
    IndirectFastMemOk Z x22 x23 p (lines * L) s.mem →
    MemModScratch Z p (lines * L) m0 s.mem →
    OptIndMapsAgree p (lines * L) s.mem resCur tmpCur →
    (col = 0 → resCur = res0 ∧ resFwdCur = res0 ∧ tmpCur = tmp0) →
    (col > 0 →
      seqFwd (arrOfMem a b p m0) (transposePerm lines L) (col * L) res0 tmp0 = some (prevB, prevR, resFwdCur, tmpCur) ∧
      isFinite64 prevB = true ∧ isFinite64 prevR = true ∧
      (∀ c, 1 ≤ c → c < col → isZero64 (tmpCur (c * L)) = true) ∧
      (∀ c < col, isFinite64 (resFwdCur ((L - 1) * lines + c)) = true ∧ notNegZero64 (resFwdCur ((L - 1) * lines + c)) = true) ∧
      (∀ c < col, isFinite64 (colBwd lines L c tmpCur resFwdCur c) = true) ∧
      resCur = bwdSweep (transposePerm lines L) tmpCur (col * L - 1) (col * L - 1) resFwdCur) →
    (∀ i, (∀ r < L, ∀ c < col, i ≠ r * lines + c) → resCur i = res0 i ∧ resFwdCur i = res0 i) →
    (∀ t, col * L ≤ t → tmpCur t = tmp0 t) →
    s.regs.read 10#5 = BitVec.ofNat 64 col →
    s.regs.read 11#5 = p.r → s.regs.read 12#5 = BitVec.ofNat 64 lines →
    s.regs.read 13#5 = BitVec.ofNat 64 L → s.regs.read 14#5 = BitVec.ofNat 64 ((L - 1) * lines) →
    s.regs.read 15#5 = off8 lines → s.regs.read 16#5 = off8 L →
    s.regs.read 17#5 = p.tmp + off8 (col * L) →
    s.regs.read 20#5 = p.res → s.regs.read 25#5 = p.l → s.regs.read 26#5 = p.d → s.regs.read 27#5 = p.u →
    s.readVReg64 0#5 = one64 → s.readVReg64 1#5 = prevB → s.readVReg64 2#5 = fpNeg fpFormat64 a →
    s.readVReg64 8#5 = b → s.readVReg64 9#5 = a →
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧ s'.sp = s.sp ∧
      solveIndirectOptCode.LoadedA s'.mem ∧ solveIndirectHookCode.LoadedA s'.mem ∧ solveIndirectTailCode.LoadedA s'.mem ∧
      IndirectFastMemOk Z x22 x23 p (lines * L) s'.mem ∧
      MemModScratch Z p (lines * L) m0 s'.mem ∧
      (∀ j : BitVec 5, j = 9#5 ∨ (20 ≤ j.toNat ∧ j.toNat ≤ 30) → s'.regs.read j = s.regs.read j) ∧
      s'.readVReg64 8#5 = b ∧ s'.readVReg64 9#5 = a ∧
      (s'.pc = 0x1f01448#64 ∨
       (s'.pc = 0x1f01444#64 ∧
        ∃ bo ro resFwdF tmpF,
          seqFwd (arrOfMem a b p m0) (transposePerm lines L) (lines * L) res0 tmp0 = some (bo, ro, resFwdF, tmpF) ∧
          OptIndMapsAgree p (lines * L) s'.mem (bwdSweep (transposePerm lines L) tmpF (lines * L - 1) (lines * L - 1) resFwdF) tmpF)) := by
  have hn64 : 8 * (lines * L) < 2 ^ 64 := by omega
  let arr := arrOfMem a b p m0
  let π := transposePerm lines L
  have hcolNe : ∀ c1 c2, c1 < lines → c2 < lines → c1 ≠ c2 → ∀ r1 r2, r1 * lines + c1 ≠ r2 * lines + c2 := by
    intro c1 c2 hc1 hc2 hne r1 r2 heq
    have h1 : (r1 * lines + c1) % lines = c1 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc1]
    have h2 : (r2 * lines + c2) % lines = c2 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc2]
    have := congrArg (· % lines) heq; rw [h1, h2] at this; omega
  have hpi : ∀ c < lines, ∀ r < L, π (c * L + r) = r * lines + c :=
    fun c _ r hr => transposePerm_eq lines L c r hr
  have hcolInj : ∀ c < lines, ∀ a' b', a' < c * L + 1 + (L - 2 + 1) →
      b' < c * L + 1 + (L - 2 + 1) → π a' = π b' → a' = b' := fun c hc a' b' ha2 hb2 =>
    transposePerm_inj lines L a' b' (by omega)
      (by have : (c + 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega); rw [Nat.succ_mul] at this; omega)
      (by have : (c + 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega); rw [Nat.succ_mul] at this; omega)
  intro remB
  induction remB with
  | zero => intro _ _ _ _ _ _ _ h1; omega
  | succ remB' ih =>
    intro col s prevB prevR resCur resFwdCur tmpCur _ hsum hpc hrun hldO hldH hldT hfm hscr hagr
      hcol0 hcolPos houtR houtT h10 h11 h12 h13 h14 h15 h16 h17 h20 h25 h26 h27 hd0 hd1 hd2 hd8 hd9
    have hcol4 : col + 4 ≤ lines := by omega
    have hcol3 : col + 3 < lines := by omega
    have hcolLlt : col * L < lines * L := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have ⟨hrS0, hlS0, hdS0, huS0, _⟩ := arrOfMem_eq_of_scratch hn64 hg hfm0 hscr
    have huBndLt : col > 0 → (L - 1) * lines + (col - 1) < lines * L := fun _ => by
      have h1 : (L - 1) * lines + lines = L * lines := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      rw [Nat.mul_comm lines L]; omega
    -- Step 1: `opt_ind_bnd_write` (`0x1f0112c..0x1f01148`)
    let uB := if col = 0 then 0#64 else arr.u ((L - 1) * lines + (col - 1))
    obtain ⟨s1, hS1, hpc1, hrun1, hmem1, hsp1, h1r, h1v⟩ :=
      opt_ind_bnd_write (uB := uB) hL hlines hn32 (by omega) hpc hrun hldO hfm h10 h14 h17 h27 hd1 hd9
        (fun hc => by simp only [uB, show col ≠ 0 by omega, ↓reduceIte]; exact huS0 _ (huBndLt hc))
    let tbPrev := fpMul64 prevB (fpMul64 uB a)
    let tmp1 : Nat → Word := if col = 0 then tmpCur else fun t => if t = col * L then tbPrev else tmpCur t
    have hfm1 : IndirectFastMemOk Z x22 x23 p (lines * L) s1.mem := by
      rw [hmem1]; by_cases hc0 : col = 0 <;> simp only [hc0, ↓reduceIte]
      · exact hfm
      · exact hfm.writeTmp hcolLlt tbPrev
    have hldO1 : solveIndirectOptCode.LoadedA s1.mem := by
      rw [hmem1]; by_cases hc0 : col = 0 <;> simp only [hc0, ↓reduceIte]
      · exact hldO
      · have hge : 1 ≤ col * L := by have : 1 * 2 ≤ col * L := Nat.mul_le_mul (by omega) hL; omega
        exact loadedA_write64 hldO (hfm.wrTmp _ hge hcolLlt)
    have hldH1 : solveIndirectHookCode.LoadedA s1.mem := by
      rw [hmem1]; by_cases hc0 : col = 0 <;> simp only [hc0, ↓reduceIte]
      · exact hldH
      · have hge : 1 ≤ col * L := by have : 1 * 2 ≤ col * L := Nat.mul_le_mul (by omega) hL; omega
        exact loadedA_write64 hldH (hfm.wrTmp _ hge hcolLlt)
    have hldT1 : solveIndirectTailCode.LoadedA s1.mem := by
      rw [hmem1]; by_cases hc0 : col = 0 <;> simp only [hc0, ↓reduceIte]
      · exact hldT
      · have hge : 1 ≤ col * L := by have : 1 * 2 ≤ col * L := Nat.mul_le_mul (by omega) hL; omega
        exact loadedA_write64 hldT (hfm.wrTmp _ hge hcolLlt)
    have hscr1 : MemModScratch Z p (lines * L) m0 s1.mem := by
      rw [hmem1]; by_cases hc0 : col = 0 <;> simp only [hc0, ↓reduceIte]
      · exact hscr
      · have hge : 1 ≤ col * L := by have : 1 * 2 ≤ col * L := Nat.mul_le_mul (by omega) hL; omega
        exact memModScratch_writeTmp hscr hge hcolLlt tbPrev
    have hagr1 : OptIndMapsAgree p (lines * L) s1.mem resCur tmp1 := by
      rw [hmem1]; unfold tmp1; by_cases hc0 : col = 0 <;> simp only [hc0, ↓reduceIte]
      · exact hagr
      · have hge : 1 ≤ col * L := by have : 1 * 2 ≤ col * L := Nat.mul_le_mul (by omega) hL; omega
        exact optIndMapsAgree_writeTmp hn64 hg hge hcolLlt hagr tbPrev
    have ⟨hrS1, hlS1, hdS1, huS1, _⟩ := arrOfMem_eq_of_scratch hn64 hg hfm0 hscr1
    have hcolLtN : col + 3 < lines * L := by have : lines * 1 ≤ lines * L := Nat.mul_le_mul_left lines (by omega); omega
    -- Step 2: `opt_ind_init_p1` (`0x1f01148..0x1f01188`)
    obtain ⟨s2, hS2, hrun2, hmem2, hsp2, h2r, h2v, hres2⟩ :=
      opt_ind_init_p1 hL hlines hn32 hcol3 hpc1 hrun1 hldO1 hfm1
        ((h1r 10#5 (by decide)).trans h10) ((h1r 26#5 (by decide)).trans h26)
        ((h1v 8#5 (by decide)).trans hd8) ((h1v 9#5 (by decide)).trans hd9)
        (hdS1 col (by omega)) (hdS1 (col + 1) (by omega)) (hdS1 (col + 2) (by omega)) (hdS1 (col + 3) (by omega))
    have hS12 := hS1.trans hS2
    have h12cal : ∀ j : BitVec 5, j = 9#5 ∨ (20 ≤ j.toNat ∧ j.toNat ≤ 30) → s2.regs.read j = s.regs.read j := fun j hj => by
      have a0 : j ≠ 0#5 := by intro h; subst j; simp at hj
      have a1 : j ≠ 1#5 := by intro h; subst j; simp at hj
      exact (h2r j a0 a1).trans (h1r j a1)
    have h12d8 : s2.readVReg64 8#5 = b := (h2v 8#5 (by decide) (by decide) (by decide) (by decide)).trans ((h1v 8#5 (by decide)).trans hd8)
    have h12d9 : s2.readVReg64 9#5 = a := (h2v 9#5 (by decide) (by decide) (by decide) (by decide)).trans ((h1v 9#5 (by decide)).trans hd9)
    rcases hres2 with hfb | ⟨hpc2, h2_0, h2d16, h2d17, h2d18, h2d19, hzI0, hzI1, hzI2, hzI3⟩
    · exact ⟨s2, hS12, hrun2, hsp2.trans hsp1, hmem2 ▸ hldO1, hmem2 ▸ hldH1, hmem2 ▸ hldT1, hmem2 ▸ hfm1, hmem2 ▸ hscr1, h12cal, h12d8, h12d9, .inl hfb⟩
    -- Step 3: `opt_ind_init_p2` (`0x1f01188..0x1f011d4`)
    let bi0 := fpDiv64 one64 (fp3Op fpFormat64 false false a (arr.d col) b).1
    let bi1 := fpDiv64 one64 (fp3Op fpFormat64 false false a (arr.d (col + 1)) b).1
    let bi2 := fpDiv64 one64 (fp3Op fpFormat64 false false a (arr.d (col + 2)) b).1
    let bi3 := fpDiv64 one64 (fp3Op fpFormat64 false false a (arr.d (col + 3)) b).1
    let yi0 := fpMul64 bi0 (arr.r col); let yi1 := fpMul64 bi1 (arr.r (col + 1))
    let yi2 := fpMul64 bi2 (arr.r (col + 2)); let yi3 := fpMul64 bi3 (arr.r (col + 3))
    obtain ⟨s3, hS3, hpc3, hrun3, hmem3, hsp3, h3r, h3_3, h3_4, h3_5, h3_6, h3_7, h3v,
        h3d16, h3d17, h3d18, h3d19, h3d20, h3d21, h3d22, h3d23⟩ :=
      opt_ind_init_p2 (r0 := arr.r col) (r1 := arr.r (col + 1)) (r2 := arr.r (col + 2)) (r3 := arr.r (col + 3)) hL hlines hn32 hcol3 hpc2 hrun2 (hmem2 ▸ hldO1) (hmem2 ▸ hfm1) h2_0
        ((h2r 11#5 (by decide) (by decide)).trans ((h1r 11#5 (by decide)).trans h11))
        ((h2r 13#5 (by decide) (by decide)).trans ((h1r 13#5 (by decide)).trans h13))
        ((h2r 16#5 (by decide) (by decide)).trans ((h1r 16#5 (by decide)).trans h16))
        ((h2r 17#5 (by decide) (by decide)).trans ((h1r 17#5 (by decide)).trans h17))
        ((h2r 20#5 (by decide) (by decide)).trans ((h1r 20#5 (by decide)).trans h20))
        ((h2v 0#5 (by decide) (by decide) (by decide) (by decide)).trans ((h1v 0#5 (by decide)).trans hd0))
        h2d16 h2d17 h2d18 h2d19
        (by rw [hmem2]; exact hrS1 col (by omega)) (by rw [hmem2]; exact hrS1 (col + 1) (by omega))
        (by rw [hmem2]; exact hrS1 (col + 2) (by omega)) (by rw [hmem2]; exact hrS1 (col + 3) (by omega))
    let resI : Nat → Word := fun i =>
      if i = col + 3 then yi3 else if i = col + 2 then yi2 else if i = col + 1 then yi1 else if i = col then yi0 else resCur i
    have hfm3 : IndirectFastMemOk Z x22 x23 p (lines * L) s3.mem := by
      rw [hmem3, hmem2]; exact (((hfm1.writeRes (by omega) yi0).writeRes (by omega) yi1).writeRes (by omega) yi2).writeRes (by omega) yi3
    have hldO3 : solveIndirectOptCode.LoadedA s3.mem := by
      rw [hmem3, hmem2]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64 hldO1 (hfm1.wrRes _ (by omega))) (canWrite_write64 (hfm1.wrRes _ (by omega)))) (canWrite_write64 (canWrite_write64 (hfm1.wrRes _ (by omega))))) (canWrite_write64 (canWrite_write64 (canWrite_write64 (hfm1.wrRes _ (by omega)))))
    have hldH3 : solveIndirectHookCode.LoadedA s3.mem := by
      rw [hmem3, hmem2]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64 hldH1 (hfm1.wrRes _ (by omega))) (canWrite_write64 (hfm1.wrRes _ (by omega)))) (canWrite_write64 (canWrite_write64 (hfm1.wrRes _ (by omega))))) (canWrite_write64 (canWrite_write64 (canWrite_write64 (hfm1.wrRes _ (by omega)))))
    have hldT3 : solveIndirectTailCode.LoadedA s3.mem := by
      rw [hmem3, hmem2]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64 hldT1 (hfm1.wrRes _ (by omega))) (canWrite_write64 (hfm1.wrRes _ (by omega)))) (canWrite_write64 (canWrite_write64 (hfm1.wrRes _ (by omega))))) (canWrite_write64 (canWrite_write64 (canWrite_write64 (hfm1.wrRes _ (by omega)))))
    have hscr3 : MemModScratch Z p (lines * L) m0 s3.mem := by
      rw [hmem3, hmem2]; exact memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes hscr1 (by omega) _) (by omega) _) (by omega) _) (by omega) _
    have hagr3 : OptIndMapsAgree p (lines * L) s3.mem resI tmp1 := by
      rw [hmem3, hmem2]
      exact optIndMapsAgree_writeRes hn64 hg (by omega)
        (optIndMapsAgree_writeRes hn64 hg (by omega)
          (optIndMapsAgree_writeRes hn64 hg (by omega)
            (optIndMapsAgree_writeRes hn64 hg (by omega) hagr1 yi0) yi1) yi2) yi3
    have h3keep : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 → j ≠ 7#5 → s3.regs.read j = s.regs.read j :=
      fun j a0 a1 a3 a4 a5 a6 a7 => (h3r j a1 a3 a4 a5 a6 a7).trans ((h2r j a0 a1).trans (h1r j a1))
    have h3vkeep : ∀ v : BitVec 5, v = 0#5 ∨ v = 2#5 ∨ v = 8#5 ∨ v = 9#5 → s3.readVReg64 v = s.readVReg64 v := fun v hv => by
      rcases hv with rfl | rfl | rfl | rfl <;>
        exact (h3v _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((h2v _ (by decide) (by decide) (by decide) (by decide)).trans (h1v _ (by decide)))
    -- Step 4: `opt_ind_fwd_loop` (`0x1f011d4..0x1f012cc`)
    obtain ⟨s4, hS4, hrun4, hsp4, hldO4, hldH4, hldT4, hfm4, hscr4, h4r, h4v, hres4⟩ :=
      opt_ind_fwd_loop hL hlines hn32 hcol3 hg m0 a b hfm0 (L - 2) 1 s3 bi0 bi1 bi2 bi3 yi0 yi1 yi2 yi3 resI tmp1
        (Nat.le_refl 1) (by omega) hpc3 hrun3 hldO3 hldH3 hldT3 hfm3 hscr3 hagr3
        (by rw [h3r 0#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h2_0]; simp)
        (by rw [h3_3]; congr 1; omega) h3_4 h3_5 h3_6 h3_7
        ((h3keep 11#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h11)
        ((h3keep 15#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h15)
        ((h3keep 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20)
        ((h3keep 25#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h25)
        ((h3keep 26#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h26)
        ((h3keep 27#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h27)
        ((h3vkeep 0#5 (by decide)).trans hd0) ((h3vkeep 2#5 (by decide)).trans hd2)
        ((h3vkeep 8#5 (by decide)).trans hd8) ((h3vkeep 9#5 (by decide)).trans hd9)
        h3d16 h3d17 h3d18 h3d19 h3d20 h3d21 h3d22 h3d23
    have hS14 := (hS12.trans hS3).trans hS4
    have hsp14 : s4.sp = s.sp := hsp4.trans (hsp3.trans (hsp2.trans hsp1))
    have h4keep : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 → j ≠ 7#5 → s4.regs.read j = s.regs.read j :=
      fun j a0 a1 a3 a4 a5 a6 a7 => (h4r j a0 a1 a3 a4 a5 a6 a7).trans (h3keep j a0 a1 a3 a4 a5 a6 a7)
    have h4cal : ∀ j : BitVec 5, j = 9#5 ∨ (20 ≤ j.toNat ∧ j.toNat ≤ 30) → s4.regs.read j = s.regs.read j := fun j hj => by
      rcases hj with rfl | ⟨h1, _⟩
      · exact h4keep 9#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact h4keep j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)
          (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)
    have h4d8 : s4.readVReg64 8#5 = b := (h4v 8#5 (by decide)).trans ((h3vkeep 8#5 (by decide)).trans hd8)
    have h4d9 : s4.readVReg64 9#5 = a := (h4v 9#5 (by decide)).trans ((h3vkeep 9#5 (by decide)).trans hd9)
    rcases hres4 with hfb | ⟨hpc4, h4_0, h4_4, h4_5, h4_6, h4_7, bo0, bo1, bo2, bo3, ro0, ro1, ro2, ro3, resMid, tmpMid,
        h4d16, h4d17, h4d18, h4d19, h4d20, h4d21, h4d22, h4d23, hagr4, hsw0, hsw1, hsw2, hsw3, hpresR4, hpresT4⟩
    · exact ⟨s4, hS14, hrun4, hsp14, hldO4, hldH4, hldT4, hfm4, hscr4, h4cal, h4d8, h4d9, .inl hfb⟩
    -- Step 5: `opt_ind_post_fwd_checks` (`0x1f012cc..0x1f0137c`)
    obtain ⟨s5, hS5, hrun5, hmem5, hsp5, hv5, h5r, hres5⟩ :=
      opt_ind_post_fwd_checks hpc4 hrun4 hldO4 h4d16 h4d17 h4d18 h4d19 h4d20 h4d21 h4d22 h4d23
    have hS15 := hS14.trans hS5
    have hsp15 : s5.sp = s.sp := hsp5.trans hsp14
    have h5cal : ∀ j : BitVec 5, j = 9#5 ∨ (20 ≤ j.toNat ∧ j.toNat ≤ 30) → s5.regs.read j = s.regs.read j := fun j hj => by
      have a1 : j ≠ 1#5 := by intro h; subst j; simp at hj
      exact (h5r j a1).trans (h4cal j hj)
    have h5d8 : s5.readVReg64 8#5 = b := by simp only [State.readVReg64, State.readVReg128, hv5]; exact h4d8
    have h5d9 : s5.readVReg64 9#5 = a := by simp only [State.readVReg64, State.readVReg128, hv5]; exact h4d9
    rcases hres5 with hfb | ⟨hpc5, hfb0, hfb1, hfb2, hfb3, hfr0, hfr1, hfr2, hfr3, hnr0, hnr1, hnr2, hnr3⟩
    · exact ⟨s5, hS15, hrun5, hsp15, hmem5 ▸ hldO4, hmem5 ▸ hldH4, hmem5 ▸ hldT4, hmem5 ▸ hfm4, hmem5 ▸ hscr4, h5cal, h5d8, h5d9, .inl hfb⟩
    -- Step 6: `opt_ind_post_fwd_bnd` (`0x1f0137c..0x1f013b4`)
    have ⟨_, _, _, huS4, _⟩ := arrOfMem_eq_of_scratch hn64 hg hfm0 hscr4
    have huRowLt : (L - 1) * lines + col + 2 < lines * L := by
      have h1 : (L - 1) * lines + lines = L * lines := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      rw [Nat.mul_comm lines L]; omega
    obtain ⟨s6, hS6, hpc6, hrun6, hmem6, hsp6, h6r, h6_3, h6v, h6d1⟩ :=
      opt_ind_post_fwd_bnd (u0 := arr.u ((L - 1) * lines + col)) (u1 := arr.u ((L - 1) * lines + col + 1)) (u2 := arr.u ((L - 1) * lines + col + 2)) hL hlines hn32 hcol3 hpc5 hrun5 (hmem5 ▸ hldO4) (hmem5 ▸ hfm4)
        ((h5r 0#5 (by decide)).trans h4_0) ((h5r 4#5 (by decide)).trans h4_4)
        ((h5r 5#5 (by decide)).trans h4_5) ((h5r 6#5 (by decide)).trans h4_6)
        ((h5r 13#5 (by decide)).trans ((h4keep 13#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h13))
        ((h5r 27#5 (by decide)).trans ((h4keep 27#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h27))
        h5d9 (by simp only [State.readVReg64, State.readVReg128, hv5]; exact h4d16)
        (by simp only [State.readVReg64, State.readVReg128, hv5]; exact h4d17)
        (by simp only [State.readVReg64, State.readVReg128, hv5]; exact h4d18)
        (by simp only [State.readVReg64, State.readVReg128, hv5]; exact h4d19)
        (by rw [hmem5]; exact huS4 _ (by omega)) (by rw [hmem5]; exact huS4 _ (by omega)) (by rw [hmem5]; exact huS4 _ (by omega))
    let tb0 := fpMul64 bo0 (fpMul64 (arr.u ((L - 1) * lines + col)) a)
    let tb1 := fpMul64 bo1 (fpMul64 (arr.u ((L - 1) * lines + col + 1)) a)
    let tb2 := fpMul64 bo2 (fpMul64 (arr.u ((L - 1) * lines + col + 2)) a)
    let tmpNext : Nat → Word := fun t =>
      if t = (col + 3) * L then tb2 else if t = (col + 2) * L then tb1 else if t = (col + 1) * L then tb0 else tmpMid t
    have htLt3 : ∀ k, 1 ≤ k → k ≤ 3 → (col + k) * L < lines * L := fun k _ hk => Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have htGe3 : ∀ k, 1 ≤ k → 1 ≤ (col + k) * L := fun k hk => by have : 1 * 2 ≤ (col + k) * L := Nat.mul_le_mul (by omega) hL; omega
    have hfm6 : IndirectFastMemOk Z x22 x23 p (lines * L) s6.mem := by
      rw [hmem6, hmem5]; exact ((hfm4.writeTmp (htLt3 1 (by omega) (by omega)) tb0).writeTmp (htLt3 2 (by omega) (by omega)) tb1).writeTmp (htLt3 3 (by omega) (by omega)) tb2
    have hldO6 : solveIndirectOptCode.LoadedA s6.mem := by
      rw [hmem6, hmem5]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 hldO4 (hfm4.wrTmp _ (htGe3 1 (by omega)) (htLt3 1 (by omega) (by omega)))) (canWrite_write64 (hfm4.wrTmp _ (htGe3 2 (by omega)) (htLt3 2 (by omega) (by omega))))) (canWrite_write64 (canWrite_write64 (hfm4.wrTmp _ (htGe3 3 (by omega)) (htLt3 3 (by omega) (by omega)))))
    have hldH6 : solveIndirectHookCode.LoadedA s6.mem := by
      rw [hmem6, hmem5]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 hldH4 (hfm4.wrTmp _ (htGe3 1 (by omega)) (htLt3 1 (by omega) (by omega)))) (canWrite_write64 (hfm4.wrTmp _ (htGe3 2 (by omega)) (htLt3 2 (by omega) (by omega))))) (canWrite_write64 (canWrite_write64 (hfm4.wrTmp _ (htGe3 3 (by omega)) (htLt3 3 (by omega) (by omega)))))
    have hldT6 : solveIndirectTailCode.LoadedA s6.mem := by
      rw [hmem6, hmem5]; exact loadedA_write64 (loadedA_write64 (loadedA_write64 hldT4 (hfm4.wrTmp _ (htGe3 1 (by omega)) (htLt3 1 (by omega) (by omega)))) (canWrite_write64 (hfm4.wrTmp _ (htGe3 2 (by omega)) (htLt3 2 (by omega) (by omega))))) (canWrite_write64 (canWrite_write64 (hfm4.wrTmp _ (htGe3 3 (by omega)) (htLt3 3 (by omega) (by omega)))))
    have hscr6 : MemModScratch Z p (lines * L) m0 s6.mem := by
      rw [hmem6, hmem5]; exact memModScratch_writeTmp (memModScratch_writeTmp (memModScratch_writeTmp hscr4 (htGe3 1 (by omega)) (htLt3 1 (by omega) (by omega)) _) (htGe3 2 (by omega)) (htLt3 2 (by omega) (by omega)) _) (htGe3 3 (by omega)) (htLt3 3 (by omega) (by omega)) _
    have hagr6 : OptIndMapsAgree p (lines * L) s6.mem resMid tmpNext := by
      rw [hmem6, hmem5]
      exact optIndMapsAgree_writeTmp hn64 hg (htGe3 3 (by omega)) (htLt3 3 (by omega) (by omega))
        (optIndMapsAgree_writeTmp hn64 hg (htGe3 2 (by omega)) (htLt3 2 (by omega) (by omega))
          (optIndMapsAgree_writeTmp hn64 hg (htGe3 1 (by omega)) (htLt3 1 (by omega) (by omega)) hagr4 tb0) tb1) tb2
    -- Bridge `opt_ind_fwd_loop` output to `seqFwd arr π ((col + 4) * L) res0 tmp0`!
    have hresMidLast : ∀ k ≤ 3, resMid ((L - 1) * lines + (col + k)) =
        (match k with | 0 => ro0 | 1 => ro1 | 2 => ro2 | _ => ro3) := by
      intro k hk

      have hlast : ∀ (c : Nat) (bI rI bo ro : Word) (hsw : fwdSweep arr π (c * L + 1) (L - 2 + 1) bI rI resI tmp1 =
          some (bo, ro, fun i => if ∃ r, 1 ≤ r ∧ r < L ∧ i = r * lines + c then resMid i else resI i,
                        fun t => if c * L + 1 ≤ t ∧ t < (c + 1) * L then tmpMid t else tmp1 t)),
          c < lines → resMid ((L - 1) * lines + c) = ro := by
        intro c bI rI bo ro hsw hc
        have hsp := fwdSweep_split arr π (c * L + 1) (L - 2) 1 bI rI resI tmp1
        rw [hsw] at hsp
        cases h1 : fwdSweep arr π (c * L + 1) (L - 2) bI rI resI tmp1 with
        | none => rw [h1] at hsp; cases hsp
        | some o1 =>
          rcases o1 with ⟨bm, rm, resm, tmpm⟩
          rw [h1] at hsp; simp only [Option.bind_some, fwdSweep] at hsp
          have heq : c * L + 1 + (L - 2) = c * L + (L - 1) := by omega
          rw [heq] at hsp
          cases h2 : thomasFwdStep arr.a arr.b (arr.u (π (c * L + (L - 1) - 1))) (arr.l (π (c * L + (L - 1))))
              (arr.d (π (c * L + (L - 1)))) (arr.r (π (c * L + (L - 1)))) bm rm with
          | none => rw [h2] at hsp; cases hsp
          | some o2 =>
            rcases o2 with ⟨tvL, bL, rL⟩
            rw [h2] at hsp; simp only [Option.some.injEq, Prod.mk.injEq] at hsp
            rcases hsp with ⟨_, hrEq, hresEq, _⟩
            have hv := congrFun hresEq ((L - 1) * lines + c)
            rw [hpi c hc (L - 1) (by omega)] at hv
            have hEx : ∃ r, 1 ≤ r ∧ r < L ∧ (L - 1) * lines + c = r * lines + c := ⟨L - 1, by omega, by omega, rfl⟩
            simp only [hEx, ↓reduceIte] at hv
            exact hv.trans hrEq.symm
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
      · exact hlast col bi0 yi0 bo0 ro0 hsw0 (by omega)
      · exact hlast (col + 1) bi1 yi1 bo1 ro1 hsw1 (by omega)
      · exact hlast (col + 2) bi2 yi2 bo2 ro2 hsw2 (by omega)
      · exact hlast (col + 3) bi3 yi3 bo3 ro3 hsw3 (by omega)
    have hresI0 : ∀ k ≤ 3, resMid (col + k) = (match k with | 0 => yi0 | 1 => yi1 | 2 => yi2 | _ => yi3) := by
      intro k hk
      have hpres := hpresR4 (col + k) (fun r hr1 _ k' hk' heq => by
        have h1 : (col + k) / lines = 0 := Nat.div_eq_of_lt (by omega)
        have h2 : (r * lines + (col + k')) / lines = r := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
        have := congrArg (· / lines) heq; rw [h1, h2] at this; omega)
      rw [hpres]; rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp [resI]
    -- Build intermediate forward maps `resF0..resF3`, `tmpF0..tmpF3` for `seqFwd` over `col+1..col+4`:
    let resF : Nat → Nat → Word := fun m i =>
      if ∃ r < L, ∃ c, col ≤ c ∧ c < col + m ∧ i = r * lines + c then resMid i else resFwdCur i
    let tmpF : Nat → Nat → Word := fun m t =>
      if col * L ≤ t ∧ t < (col + m) * L then tmpNext t else tmpCur t
    have hblockK : ∀ (m : Nat) (hm : m ≤ 3) (bI rI bo ro : Word) (resIn tmpIn : Nat → Word),
        thomasInit a b (arr.d (col + m)) (arr.r (col + m)) = some (bI, rI) →
        resMid (col + m) = rI →
        fwdSweep arr π ((col + m) * L + 1) (L - 2 + 1) bI rI resI tmp1 =
          some (bo, ro, fun i => if ∃ r, 1 ≤ r ∧ r < L ∧ i = r * lines + (col + m) then resMid i else resI i,
                        fun t => if (col + m) * L + 1 ≤ t ∧ t < (col + m + 1) * L then tmpMid t else tmp1 t) →
        (∀ i, (∃ r < L, i = r * lines + (col + m)) → resMid i = resMid i) →
        blockFwd arr π ((col + m) * L) L resIn tmpIn =
          some (bo, ro, fun i => if ∃ r < L, i = r * lines + (col + m) then resMid i else resIn i,
                        fun t => if (col + m) * L + 1 ≤ t ∧ t < (col + m + 1) * L then tmpMid t else tmpIn t) := by
      intro m hm bI rI bo ro resIn tmpIn hIn hrm0 hsw _
      have hLs : L = (L - 2 + 1) + 1 := by omega
      rw [show blockFwd arr π ((col + m) * L) L resIn tmpIn = blockFwd arr π ((col + m) * L) ((L - 2 + 1) + 1) resIn tmpIn by rw [← hLs]]
      simp only [blockFwd, show π ((col + m) * L) = col + m by simpa using hpi (col + m) (by omega) 0 (by omega), show arr.a = a from rfl, show arr.b = b from rfl, hIn]

      have hInd := fwdSweep_indep arr π ((col + m) * L + 1) (L - 2 + 1) (hcolInj (col + m) (by omega))
        bI rI (fun i => if i = col + m then rI else resIn i) tmpIn resI tmp1
      rw [hsw] at hInd
      cases hLhs : fwdSweep arr π ((col + m) * L + 1) (L - 2 + 1) bI rI (fun i => if i = col + m then rI else resIn i) tmpIn with
      | none => rw [hLhs] at hInd; exact absurd hInd id
      | some oL =>
        rw [hLhs] at hInd; rcases oL with ⟨bL, rL, resL, tmpL⟩
        rcases hInd with ⟨hbL, hrL, hin, hfrL, hftL, _, _⟩
        subst hbL; subst hrL; congr 1; congr 1; congr 1; congr 1
        · funext i
          by_cases h1 : ∃ r, 1 ≤ r ∧ r < L ∧ i = r * lines + (col + m)
          · rcases h1 with ⟨r, hr1, hr2, rfl⟩
            have hIn' := (hin ((col + m) * L + r) (by omega) (by omega)).1
            rw [hpi (col + m) (by omega) r hr2] at hIn'
            have hE1 : ∃ r', 1 ≤ r' ∧ r' < L ∧ r * lines + (col + m) = r' * lines + (col + m) := ⟨r, hr1, hr2, rfl⟩
            have hE2 : ∃ r' < L, r * lines + (col + m) = r' * lines + (col + m) := ⟨r, hr2, rfl⟩
            simp only [hE1, hE2, ↓reduceIte] at hIn' ⊢; exact hIn'
          · rw [hfrL i (fun t ht1 ht2 heq => by
              have hrLt : t - (col + m) * L < L := by omega
              have htE : t = (col + m) * L + (t - (col + m) * L) := by omega
              rw [htE, hpi (col + m) (by omega) _ hrLt] at heq
              exact h1 ⟨t - (col + m) * L, by omega, hrLt, heq⟩)]
            by_cases hi0 : i = col + m
            · subst hi0; have hE2 : ∃ r' < L, col + m = r' * lines + (col + m) := ⟨0, by omega, by simp⟩
              simp only [hE2, ↓reduceIte, hrm0]
            · have hNE2 : ¬ (∃ r' < L, i = r' * lines + (col + m)) := by
                rintro ⟨r', hr', rfl⟩; cases r' with | zero => exact hi0 (by simp) | succ r'' => exact h1 ⟨r'' + 1, by omega, hr', rfl⟩
              simp only [hi0, hNE2, ↓reduceIte]
        · funext t
          by_cases h1 : (col + m) * L + 1 ≤ t ∧ t < (col + m + 1) * L
          · have hIn' := (hin t (by omega) (by rw [Nat.succ_mul] at h1; omega)).2
            simp only [h1] at hIn' ⊢; exact hIn'
          · rw [hftL t (by rw [Nat.succ_mul] at h1; omega)]; simp only [h1, ↓reduceIte]
    have htmpNextEq : ∀ m ≤ 3, ∀ t, (col + m) * L + 1 ≤ t → t < (col + m + 1) * L → tmpNext t = tmpMid t := by
      intro m hm t ht1 ht2
      have hn : ∀ j, t ≠ (col + j) * L := by
        intro j he
        by_cases h : j ≤ m
        · have := Nat.mul_le_mul_right L (show col + j ≤ col + m by omega); omega
        · have := Nat.mul_le_mul_right L (show col + m + 1 ≤ col + j by omega); omega
      have hne1 := hn 1; have hne2 := hn 2; have hne3 := hn 3

      simp [tmpNext, hne1, hne2, hne3]
    -- Show `seqFwd arr π ((col + 1) * L)` through `((col + 4) * L)`:
    have hSeq1 : (col > 0 → isZero64 tbPrev = true) ∧
        seqFwd arr π ((col + 1) * L) res0 tmp0 = some (bo0, ro0, resF 1, tmpF 1) := by
      have hB0 := hblockK 0 (by omega) bi0 yi0 bo0 ro0 resFwdCur
        (if col = 0 then tmpCur else fun t => if t = col * L then tbPrev else tmpCur t)
        (thomasInit_some hzI0) (hresI0 0 (by omega)) hsw0 (fun _ _ => rfl)
      by_cases hc0 : col = 0
      · subst hc0
        obtain ⟨_, hrF0, ht0⟩ := hcol0 rfl
        refine ⟨fun h => False.elim (by omega), ?_⟩
        simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul, ↓reduceIte] at hB0 ⊢
        have hseqEq : seqFwd arr π L res0 tmp0 = blockFwd arr π 0 L res0 tmp0 := by
          cases L with | zero => omega | succ m => rfl
        rw [hseqEq, ← hrF0, ← ht0, hB0]; congr 1; congr 1; congr 1; congr 1
        · funext i; simp only [resF, Nat.zero_add]
          by_cases h : ∃ r < L, i = r * lines + 0
          · rcases h with ⟨r, hr, rfl⟩
            have h2 : ∃ r' < L, ∃ c, 0 ≤ c ∧ c < 1 ∧ r * lines + 0 = r' * lines + c := ⟨r, hr, 0, by omega, by omega, rfl⟩
            simp
          · have h2 : ¬ (∃ r' < L, ∃ c, 0 ≤ c ∧ c < 1 ∧ i = r' * lines + c) := by
              rintro ⟨r', hr', c, _, hc1, rfl⟩; exact h ⟨r', hr', congrArg (r' * lines + ·) (by omega : c = 0)⟩
            simp
        · funext t; simp only [tmpF, Nat.zero_add, Nat.zero_mul, Nat.one_mul]
          by_cases ht : 1 ≤ t ∧ t < L
          · rw [htmpNextEq 0 (by omega) t (by omega) (by omega)]
            simp [ht, show 0 ≤ t ∧ t < L by omega]
          · by_cases ht0' : t = 0
            · subst ht0'
              have hpres := hpresT4 0 (fun k' hk' ⟨hlo, _⟩ => by omega)
              have hne1 : (0 : Nat) ≠ 1 * L := by omega
              have hne2 : (0 : Nat) ≠ 2 * L := by omega
              have hne3 : (0 : Nat) ≠ 3 * L := by omega
              simp [tmpNext, show (0 : Nat) ≠ L by omega, hne2, hne3, hpres, tmp1, show (0 : Nat) < L by omega]
            · simp [show ¬ t < L by omega]
      · have hpos : col > 0 := by omega
        obtain ⟨hSeqP, hfpB, hfpR, _, _, _, _⟩ := hcolPos hpos
        have hExt := seqFwd_extend_col arr lines L col hL hpos res0 tmp0 resFwdCur tmpCur prevB prevR
          hFinA (hBnd col hpos (by omega)) hfpB hfpR hSeqP
        simp only [show col ≠ 0 by omega, ↓reduceIte] at hB0
        refine ⟨fun _ => by simpa only [arr, arrOfMem, tbPrev, uB, hc0, ↓reduceIte] using hExt.1, ?_⟩
        rw [hExt.2]
        rw [show fpMul64 prevB (fpMul64 (arr.u ((L - 1) * lines + (col - 1))) arr.a) = tbPrev by simp [tbPrev, uB, hc0, arr, arrOfMem]]
        simp only [π, Nat.add_zero] at hB0; rw [hB0]; congr 1; congr 1; congr 1; congr 1
        · funext i; simp only [resF]
          by_cases h : ∃ r < L, i = r * lines + col
          · rcases h with ⟨r, hr, rfl⟩
            have h2 : ∃ r' < L, ∃ c, col ≤ c ∧ c < col + 1 ∧ r * lines + col = r' * lines + c := ⟨r, hr, col, by omega, by omega, rfl⟩
            simp only [↓reduceIte, h2, show ∃ r' < L, r * lines + col = r' * lines + col from ⟨r, hr, rfl⟩]
          · have h2 : ¬ (∃ r' < L, ∃ c, col ≤ c ∧ c < col + 1 ∧ i = r' * lines + c) := by
              rintro ⟨r', hr', c, hc1, hc2, rfl⟩; exact h ⟨r', hr', congrArg (r' * lines + ·) (by omega : c = col)⟩
            simp [h, h2]
        · funext t; simp only [tmpF]
          by_cases ht : col * L + 1 ≤ t ∧ t < (col + 1) * L
          · rw [htmpNextEq 0 (by omega) t (by simpa using ht.1) (by simpa using ht.2)]
            simp only [↓reduceIte, and_self, ht, show col * L ≤ t ∧ t < (col + 1) * L by omega]
          · by_cases ht0' : t = col * L
            · subst ht0'
              have hpres := hpresT4 (col * L) (fun k' hk' ⟨hlo, _⟩ => by
                have : col * L ≤ (col + k') * L := Nat.mul_le_mul_right L (by omega); omega)
              have hne1 : col * L ≠ (col + 1) * L := by have : col * L < (col + 1) * L := Nat.mul_lt_mul_of_pos_right (by omega) (by omega); omega
              have hne2 : col * L ≠ (col + 2) * L := by have : col * L < (col + 2) * L := Nat.mul_lt_mul_of_pos_right (by omega) (by omega); omega
              have hne3 : col * L ≠ (col + 3) * L := by have : col * L < (col + 3) * L := Nat.mul_lt_mul_of_pos_right (by omega) (by omega); omega
              have hlt1 : col * L < (col + 1) * L := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
              simp only [tmpNext, hne1, hne2, hne3, hpres, tmp1, hc0, hlt1, Nat.le_refl, and_self, ↓reduceIte, ite_self]
            · simp [ht, ht0', show ¬ (col * L ≤ t ∧ t < (col + 1) * L) by omega]
    have hSeqStep : ∀ (m : Nat) (hm : 1 ≤ m) (hm3 : m ≤ 3) (bp rp bI rI bo ro : Word) (tbM : Word),
        isFinite64 bp = true → isFinite64 rp = true →
        seqFwd arr π ((col + m) * L) res0 tmp0 = some (bp, rp, resF m, tmpF m) →
        tbM = fpMul64 bp (fpMul64 (arr.u ((L - 1) * lines + (col + m - 1))) a) →
        tmpNext ((col + m) * L) = tbM →
        thomasInit a b (arr.d (col + m)) (arr.r (col + m)) = some (bI, rI) →
        resMid (col + m) = rI →
        fwdSweep arr π ((col + m) * L + 1) (L - 2 + 1) bI rI resI tmp1 =
          some (bo, ro, fun i => if ∃ r, 1 ≤ r ∧ r < L ∧ i = r * lines + (col + m) then resMid i else resI i,
                        fun t => if (col + m) * L + 1 ≤ t ∧ t < (col + m + 1) * L then tmpMid t else tmp1 t) →
        isZero64 tbM = true ∧ seqFwd arr π ((col + (m + 1)) * L) res0 tmp0 = some (bo, ro, resF (m + 1), tmpF (m + 1)) := by
      intro m hm hm3 bp rp bI rI bo ro tbM hfbp hfrp hSeqP htbE htmpE hIn hrm0 hsw
      have hExt := seqFwd_extend_col arr lines L (col + m) hL (by omega) res0 tmp0 (resF m) (tmpF m) bp rp
        hFinA (hBnd (col + m) (by omega) (by omega)) hfbp hfrp hSeqP
      refine ⟨htbE ▸ hExt.1, ?_⟩
      rw [show col + (m + 1) = (col + m) + 1 by omega, hExt.2]
      rw [show fpMul64 bp (fpMul64 (arr.u ((L - 1) * lines + (col + m - 1))) arr.a) = tbM from htbE.symm]
      rw [hblockK m hm3 bI rI bo ro (resF m) (fun t => if t = (col + m) * L then tbM else tmpF m t) hIn hrm0 hsw (fun _ _ => rfl)]
      congr 1; congr 1; congr 1; congr 1
      · funext i; simp only [show col + (m + 1) = col + m + 1 by omega, resF]
        by_cases h1 : ∃ r < L, i = r * lines + (col + m)
        · rcases h1 with ⟨r, hr, rfl⟩
          have h2 : ∃ r' < L, ∃ c, col ≤ c ∧ c < col + m + 1 ∧ r * lines + (col + m) = r' * lines + c := ⟨r, hr, col + m, by omega, by omega, rfl⟩
          simp only [↓reduceIte, h2, show ∃ r' < L, r * lines + (col + m) = r' * lines + (col + m) from ⟨r, hr, rfl⟩]
        · by_cases h2 : ∃ r' < L, ∃ c, col ≤ c ∧ c < col + m ∧ i = r' * lines + c
          · rcases h2 with ⟨r', hr', c, hc1, hc2, rfl⟩
            have h3 : ∃ r'' < L, ∃ c', col ≤ c' ∧ c' < col + m + 1 ∧ r' * lines + c = r'' * lines + c' := ⟨r', hr', c, hc1, by omega, rfl⟩
            simp only [↓reduceIte, h1, h3, show ∃ r'' < L, ∃ c', col ≤ c' ∧ c' < col + m ∧ r' * lines + c = r'' * lines + c' from ⟨r', hr', c, hc1, hc2, rfl⟩]
          · have h3 : ¬ (∃ r'' < L, ∃ c', col ≤ c' ∧ c' < col + m + 1 ∧ i = r'' * lines + c') := by
              rintro ⟨r'', hr'', c', hc1, hc2, rfl⟩
              by_cases hcm : c' = col + m
              · subst hcm; exact h1 ⟨r'', hr'', rfl⟩
              · exact h2 ⟨r'', hr'', c', hc1, by omega, rfl⟩
            simp only [↓reduceIte, h1, h2, h3]
      · funext t; simp only [show col + (m + 1) = col + m + 1 by omega, tmpF]
        by_cases ht : (col + m) * L + 1 ≤ t ∧ t < (col + m + 1) * L
        · rw [htmpNextEq m hm3 t ht.1 ht.2]
          have hlo : col * L ≤ t := by have : col * L ≤ (col + m) * L := Nat.mul_le_mul_right L (by omega); omega
          simp only [↓reduceIte, and_self, ht, hlo]
        · by_cases htm : t = (col + m) * L
          · subst htm
            have hlo : col * L ≤ (col + m) * L := Nat.mul_le_mul_right L (by omega)
            have hhi : (col + m) * L < (col + m + 1) * L := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
            simp only [↓reduceIte, and_true, show ¬ ((col + m) * L + 1 ≤ (col + m) * L) by omega, and_self, hlo, hhi, htmpE]
          · by_cases hprev : col * L ≤ t ∧ t < (col + m) * L
            · have hhi : t < (col + m + 1) * L := by have : (col + m) * L ≤ (col + m + 1) * L := Nat.mul_le_mul_right L (by omega); omega
              simp only [↓reduceIte, and_true, show ¬ ((col + m) * L + 1 ≤ t) by omega, and_self, htm, hprev, hhi]
            · have hnot : ¬ (col * L ≤ t ∧ t < (col + m + 1) * L) := by omega
              simp only [↓reduceIte, ht, htm, hprev, hnot]
    have htb0E : tmpNext ((col + 1) * L) = tb0 := by
      have hne1 : (col + 1) * L ≠ (col + 3) * L := by have : (col + 1) * L < (col + 3) * L := Nat.mul_lt_mul_of_pos_right (by omega) (by omega); omega
      have hne2 : (col + 1) * L ≠ (col + 2) * L := by have : (col + 1) * L < (col + 2) * L := Nat.mul_lt_mul_of_pos_right (by omega) (by omega); omega
      simp [tmpNext, hne1, hne2]
    have htb1E : tmpNext ((col + 2) * L) = tb1 := by
      have hne1 : (col + 2) * L ≠ (col + 3) * L := by have : (col + 2) * L < (col + 3) * L := Nat.mul_lt_mul_of_pos_right (by omega) (by omega); omega
      simp [tmpNext, hne1]
    have htb2E : tmpNext ((col + 3) * L) = tb2 := by simp [tmpNext]
    have ⟨hzTb0, hSeq2⟩ := hSeqStep 1 (by omega) (by omega) bo0 ro0 bi1 yi1 bo1 ro1 tb0 hfb0 hfr0 hSeq1.2 (by simp [tb0]) htb0E (thomasInit_some hzI1) (hresI0 1 (by omega)) hsw1
    have ⟨hzTb1, hSeq3⟩ := hSeqStep 2 (by omega) (by omega) bo1 ro1 bi2 yi2 bo2 ro2 tb1 hfb1 hfr1 hSeq2 (by simp [Nat.add_assoc, tb1, show col + 2 - 1 = col + 1 by omega]) htb1E (thomasInit_some hzI2) (hresI0 2 (by omega)) hsw2
    have ⟨hzTb2, hSeq4⟩ := hSeqStep 3 (by omega) (by omega) bo2 ro2 bi3 yi3 bo3 ro3 tb2 hfb2 hfr2 hSeq3 (by simp [Nat.add_assoc, tb2, show col + 3 - 1 = col + 2 by omega]) htb2E (thomasInit_some hzI3) (hresI0 3 (by omega)) hsw3
    -- Step 7: `opt_ind_bwd_loop` (`0x1f013b4..0x1f013f4`)
    have h6keep : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 → j ≠ 7#5 → s6.regs.read j = s.regs.read j :=
      fun j a0 a1 a3 a4 a5 a6 a7 => (h6r j a1 a3).trans ((h5r j a1).trans (h4keep j a0 a1 a3 a4 a5 a6 a7))
    have h6vkeep : ∀ v : BitVec 5, v = 0#5 ∨ v = 2#5 ∨ v = 8#5 ∨ v = 9#5 → s6.readVReg64 v = s.readVReg64 v := fun v hv => by
      rcases hv with rfl | rfl | rfl | rfl <;>
        exact (h6v _ (by decide) (by decide) (by decide) (by decide)).trans
          (by simp only [State.readVReg64, State.readVReg128, hv5]; exact (h4v _ (by decide)).trans (h3vkeep _ (by decide)))
    obtain ⟨s7, hS7, hpc7, hrun7, hsp7, hldO7, hldH7, hldT7, hfm7, hscr7, hagr7, h7r, h7v, h7d20, h7d21, h7d22, h7d23⟩ :=
      opt_ind_bwd_loop hL hlines hn32 hcol3 hg m0 tmpNext (L - 2) s6 resMid (by omega) hpc6 hrun6
        hldO6 hldH6 hldT6 hfm6 hscr6 hagr6
        (by rw [h6r 0#5 (by decide) (by decide), h5r 0#5 (by decide), h4_0, show L - 2 + 1 = L - 1 by omega])
        (by rw [h6_3]; congr 1; omega)
        (by rw [h6r 4#5 (by decide) (by decide), h5r 4#5 (by decide), h4_4]; congr 2; rw [Nat.succ_mul]; omega)
        (by rw [h6r 5#5 (by decide) (by decide), h5r 5#5 (by decide), h4_5]; congr 2; rw [Nat.succ_mul]; omega)
        (by rw [h6r 6#5 (by decide) (by decide), h5r 6#5 (by decide), h4_6]; congr 2; rw [Nat.succ_mul]; omega)
        (by rw [h6r 7#5 (by decide) (by decide), h5r 7#5 (by decide), h4_7]; congr 2; rw [Nat.succ_mul]; omega)
        ((h6keep 15#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h15)
        ((h6keep 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20)
        (by rw [h6v 20#5 (by decide) (by decide) (by decide) (by decide)]; simp only [State.readVReg64, State.readVReg128, hv5]; rw [show L - 2 + 1 = L - 1 by omega, show (L - 1) * lines + col = (L - 1) * lines + (col + 0) by omega, hresMidLast 0 (by omega)]; exact h4d20)
        (by rw [h6v 21#5 (by decide) (by decide) (by decide) (by decide)]; simp only [State.readVReg64, State.readVReg128, hv5]; rw [show L - 2 + 1 = L - 1 by omega, show (L - 1) * lines + col + 1 = (L - 1) * lines + (col + 1) by omega, hresMidLast 1 (by omega)]; exact h4d21)
        (by rw [h6v 22#5 (by decide) (by decide) (by decide) (by decide)]; simp only [State.readVReg64, State.readVReg128, hv5]; rw [show L - 2 + 1 = L - 1 by omega, show (L - 1) * lines + col + 2 = (L - 1) * lines + (col + 2) by omega, hresMidLast 2 (by omega)]; exact h4d22)
        (by rw [h6v 23#5 (by decide) (by decide) (by decide) (by decide)]; simp only [State.readVReg64, State.readVReg128, hv5]; rw [show L - 2 + 1 = L - 1 by omega, show (L - 1) * lines + col + 3 = (L - 1) * lines + (col + 3) by omega, hresMidLast 3 (by omega)]; exact h4d23)
    let resNext := bwdSweep π tmpNext (col * L + (L - 2) + 1) (L - 2 + 1)
      (bwdSweep π tmpNext ((col + 1) * L + (L - 2) + 1) (L - 2 + 1)
        (bwdSweep π tmpNext ((col + 2) * L + (L - 2) + 1) (L - 2 + 1)
          (bwdSweep π tmpNext ((col + 3) * L + (L - 2) + 1) (L - 2 + 1) resMid)))
    have h7keep : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 → j ≠ 7#5 → s7.regs.read j = s.regs.read j :=
      fun j a0 a1 a3 a4 a5 a6 a7 => (h7r j a0 a1 a3 a4 a5 a6 a7).trans (h6keep j a0 a1 a3 a4 a5 a6 a7)
    -- Step 8: `opt_ind_post_bwd` (`0x1f013f4..0x1f01444`)
    obtain ⟨s8, hS8, hrun8, hmem8, hsp8, hv8, h8r, hres8⟩ :=
      opt_ind_post_bwd hL hlines hn32 hcol4 hpc7 hrun7 hldO7
        ((h7keep 10#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h10)
        ((h7keep 12#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h12)
        ((h7keep 16#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h16)
        ((h7keep 17#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h17)
        h7d20 h7d21 h7d22 h7d23
    have hS18 := ((hS15.trans hS6).trans hS7).trans hS8
    have hsp18 : s8.sp = s.sp := hsp8.trans (hsp7.trans (hsp6.trans hsp15))
    have h8keep : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 → j ≠ 7#5 → j ≠ 10#5 → j ≠ 17#5 → s8.regs.read j = s.regs.read j :=
      fun j a0 a1 a3 a4 a5 a6 a7 a10 a17 => (h8r j a1 a10 a17).trans (h7keep j a0 a1 a3 a4 a5 a6 a7)
    have h8cal : ∀ j : BitVec 5, j = 9#5 ∨ (20 ≤ j.toNat ∧ j.toNat ≤ 30) → s8.regs.read j = s.regs.read j := fun j hj => by
      rcases hj with rfl | ⟨h1, _⟩
      · exact h8keep 9#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact h8keep j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)
          (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)
          (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)
    have h8d8 : s8.readVReg64 8#5 = b := by simp only [State.readVReg64, State.readVReg128, hv8]; exact (h7v 8#5 (by decide)).trans ((h6vkeep 8#5 (by decide)).trans hd8)
    have h8d9 : s8.readVReg64 9#5 = a := by simp only [State.readVReg64, State.readVReg128, hv8]; exact (h7v 9#5 (by decide)).trans ((h6vkeep 9#5 (by decide)).trans hd9)
    rcases hres8 with hfb | ⟨hpc8, h8_10, h8_17, hpf0, hpf1, hpf2, hpf3⟩
    · exact ⟨s8, hS18, hrun8, hsp18, hmem8 ▸ hldO7, hmem8 ▸ hldH7, hmem8 ▸ hldT7, hmem8 ▸ hfm7, hmem8 ▸ hscr7, h8cal, h8d8, h8d9, .inl hfb⟩
    -- Prove the algebraic backward-sweep identity for `resNext` vs `bwdSweep π (tmpF 4) ((col+4)*L - 1) ((col+4)*L - 1) (resF 4)`!
    have htmpNextEqF : ∀ t, 1 ≤ t → t < (col + 4) * L → tmpNext t = tmpF 4 t := by
      intro t ht1 ht2
      by_cases hge : col * L ≤ t
      · simp [tmpF, hge, ht2]
      · simp only [tmpF, hge, false_and, ↓reduceIte]
        have hne1 : t ≠ (col + 1) * L := by have : col * L ≤ (col + 1) * L := Nat.mul_le_mul_right L (by omega); omega
        have hne2 : t ≠ (col + 2) * L := by have : col * L ≤ (col + 2) * L := Nat.mul_le_mul_right L (by omega); omega
        have hne3 : t ≠ (col + 3) * L := by have : col * L ≤ (col + 3) * L := Nat.mul_le_mul_right L (by omega); omega
        have hpres := hpresT4 t (fun k' hk' ⟨hlo, _⟩ => by have : col * L ≤ (col + k') * L := Nat.mul_le_mul_right L (by omega); omega)
        simp only [tmpNext, hne1, hne2, hne3, ↓reduceIte, hpres, tmp1]
        by_cases hc0 : col = 0 <;> simp only [hc0, ↓reduceIte]

        simp [show t ≠ col * L by omega]
    have htmpNextOut : ∀ t, (col + 4) * L ≤ t → tmpF 4 t = tmp0 t := by
      intro t ht
      have hge : col * L ≤ t := by have : col * L ≤ (col + 4) * L := Nat.mul_le_mul_right L (by omega); omega
      simp [tmpF, show ¬ (col * L ≤ t ∧ t < (col + 4) * L) by omega, houtT t hge]
    have hresMidOut : ∀ i, (∀ r < L, ∀ c, col ≤ c → c < col + 4 → i ≠ r * lines + c) → resMid i = resCur i := by
      intro i hi
      have hpres := hpresR4 i (fun r hr1 hr2 k' hk' => hi r hr2 (col + k') (by omega) (by omega))
      rw [hpres]; simp only [resI]
      have hne : ∀ k' ≤ 3, i ≠ col + k' := fun k' hk' => by simpa using hi 0 (by omega) (col + k') (by omega) (by omega)
      simp [hne 3 (by omega), hne 2 (by omega), hne 1 (by omega), show i ≠ col from hne 0 (by omega)]
    have hresNextColBwd : resNext = colBwd lines L col (tmpF 4) (colBwd lines L (col + 1) (tmpF 4)
        (colBwd lines L (col + 2) (tmpF 4) (colBwd lines L (col + 3) (tmpF 4) resMid))) := by
      have hcbEq : ∀ c, col ≤ c → c < col + 4 → ∀ R,
          bwdSweep π tmpNext (c * L + (L - 2) + 1) (L - 2 + 1) R = colBwd lines L c (tmpF 4) R := by
        intro c hc1 hc2 R
        unfold colBwd
        rw [show c * L + (L - 2) + 1 = c * L + L - 1 by omega, show L - 2 + 1 = L - 1 by omega]
        funext i
        by_cases hIn : ∃ j < L, i = j * lines + c
        · rcases hIn with ⟨j, hj, rfl⟩
          rw [← hpi c (by omega) j hj]
          exact bwdSweep_congr π tmpNext (tmpF 4) (c * L + L - 1) (L - 1) (by omega)
            (fun a' b' _ ha2 _ hb2 => transposePerm_inj lines L a' b' (by omega)
              (by have : (c + 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega); rw [Nat.succ_mul] at this; omega)
              (by have : (c + 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega); rw [Nat.succ_mul] at this; omega))
            R R (fun t ht1 ht2 => htmpNextEqF t (by omega)
              (by have : (c + 1) * L ≤ (col + 4) * L := Nat.mul_le_mul_right L (by omega); rw [Nat.succ_mul] at this; omega))
            (fun _ _ _ => rfl) (c * L + j) (by omega) (by omega)
        · rw [bwdSweep_frame π tmpNext (c * L + L - 1) (L - 1) (by omega) R i (fun t ht1 ht2 => by
                have heq : t = c * L + (t - c * L) := by omega
                rw [heq, hpi c (by omega) _ (by omega)]; intro h; exact hIn ⟨t - c * L, by omega, h⟩),
              bwdSweep_frame π (tmpF 4) (c * L + L - 1) (L - 1) (by omega) R i (fun t ht1 ht2 => by
                have heq : t = c * L + (t - c * L) := by omega
                rw [heq, hpi c (by omega) _ (by omega)]; intro h; exact hIn ⟨t - c * L, by omega, h⟩)]
      dsimp only [resNext]
      rw [hcbEq col (by omega) (by omega), hcbEq (col + 1) (by omega) (by omega),
          hcbEq (col + 2) (by omega) (by omega), hcbEq (col + 3) (by omega) (by omega)]
    -- Prove `colBwd c (tmpF 4) (resF 4) c` is finite for all `c < col + 4`:
    have hPostAll : ∀ c < col + 4, isFinite64 (colBwd lines L c (tmpF 4) (resF 4) c) = true := by
      intro c hc
      by_cases hlt : c < col
      · obtain ⟨_, _, _, _, _, hpfPrev, _⟩ := hcolPos (by omega)
        have heq : colBwd lines L c (tmpF 4) (resF 4) c = colBwd lines L c tmpCur resFwdCur c := by
          have h0 : c = π (c * L + 0) := by simpa using (hpi c (by omega) 0 (by omega)).symm
          unfold colBwd; conv => lhs; arg 6; rw [h0]
          conv => rhs; arg 6; rw [h0]
          refine bwdSweep_congr π (tmpF 4) tmpCur (c * L + L - 1) (L - 1) (by omega)
            (fun a' b' _ ha2 _ hb2 => transposePerm_inj lines L a' b' (by omega)
              (by have : (c + 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega); rw [Nat.succ_mul] at this; omega)
              (by have : (c + 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega); rw [Nat.succ_mul] at this; omega))
            (resF 4) resFwdCur
            (fun t ht1 ht2 => by
              have hlt' : t < col * L := by have : (c + 1) * L ≤ col * L := Nat.mul_le_mul_right L (by omega); rw [Nat.succ_mul] at this; omega
              simp [tmpF, show ¬ (col * L ≤ t ∧ t < (col + 4) * L) by omega])
            (fun t ht1 ht2 => by
              have heq' : t = c * L + (t - c * L) := by omega
              rw [heq', hpi c (by omega) _ (by omega)]
              have hN : ¬ (∃ r < L, ∃ c', col ≤ c' ∧ c' < col + 4 ∧ (t - c * L) * lines + c = r * lines + c') := by
                rintro ⟨r, _, c', hc1, hc2, heq2⟩; exact hcolNe c c' (by omega) (by omega) (by omega) _ r heq2
              simp [resF, hN])
            (c * L + 0) (by omega) (by omega)
        rw [heq]; exact hpfPrev c hlt
      · have hcIn : col ≤ c ∧ c < col + 4 := ⟨by omega, hc⟩
        have hEqNext : colBwd lines L c (tmpF 4) (resF 4) c = resNext c := by
          have h0 : c = π (c * L + 0) := by simpa using (hpi c (by omega) 0 (by omega)).symm
          have hCongr : colBwd lines L c (tmpF 4) (resF 4) c = colBwd lines L c (tmpF 4) resMid c := by
            unfold colBwd; conv => lhs; arg 6; rw [h0]
            conv => rhs; arg 6; rw [h0]
            refine bwdSweep_congr π (tmpF 4) (tmpF 4) (c * L + L - 1) (L - 1) (by omega)
              (fun a' b' _ ha2 _ hb2 => transposePerm_inj lines L a' b' (by omega)
                (by have : (c + 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega); rw [Nat.succ_mul] at this; omega)
                (by have : (c + 1) * L ≤ lines * L := Nat.mul_le_mul_right L (by omega); rw [Nat.succ_mul] at this; omega))
              (resF 4) resMid (fun _ _ _ => rfl)
              (fun t ht1 ht2 => by
                have heq' : t = c * L + (t - c * L) := by omega
                rw [heq', hpi c (by omega) _ (by omega)]
                have hIn' : ∃ r < L, ∃ c', col ≤ c' ∧ c' < col + 4 ∧ (t - c * L) * lines + c = r * lines + c' :=
                  ⟨t - c * L, by omega, c, hcIn.1, hcIn.2, rfl⟩
                simp [resF, hIn'])
              (c * L + 0) (by omega) (by omega)
          rw [hCongr, hresNextColBwd]
          have hFr : ∀ c1 c2, c1 < lines → c2 < lines → c1 ≠ c2 → ∀ R, colBwd lines L c1 (tmpF 4) R c2 = R c2 :=
            fun c1 c2 h1 h2 hne R => colBwd_frame lines L c1 hL h1 (tmpF 4) R c2 (fun j _ => by simpa using hcolNe c2 c1 h2 h1 hne.symm 0 j)
          rcases (show c = col ∨ c = col + 1 ∨ c = col + 2 ∨ c = col + 3 by omega) with he | he | he | he <;> subst c
          · rw [colBwd_comm lines L col (col + 1) hL (by omega) (by omega) (by omega),
                colBwd_comm lines L col (col + 2) hL (by omega) (by omega) (by omega),
                colBwd_comm lines L col (col + 3) hL (by omega) (by omega) (by omega),
                hFr (col + 1) col (by omega) (by omega) (by omega),
                hFr (col + 2) col (by omega) (by omega) (by omega),
                hFr (col + 3) col (by omega) (by omega) (by omega)]
          · rw [hFr col (col + 1) (by omega) (by omega) (by omega),
                colBwd_comm lines L (col + 1) (col + 2) hL (by omega) (by omega) (by omega),
                colBwd_comm lines L (col + 1) (col + 3) hL (by omega) (by omega) (by omega),
                hFr (col + 2) (col + 1) (by omega) (by omega) (by omega),
                hFr (col + 3) (col + 1) (by omega) (by omega) (by omega)]
          · rw [hFr col (col + 2) (by omega) (by omega) (by omega),
                hFr (col + 1) (col + 2) (by omega) (by omega) (by omega),
                colBwd_comm lines L (col + 2) (col + 3) hL (by omega) (by omega) (by omega),
                hFr (col + 3) (col + 2) (by omega) (by omega) (by omega)]
          · rw [hFr col (col + 3) (by omega) (by omega) (by omega),
                hFr (col + 1) (col + 3) (by omega) (by omega) (by omega),
                hFr (col + 2) (col + 3) (by omega) (by omega) (by omega)]
        rw [hEqNext]
        rcases (show c = col ∨ c = col + 1 ∨ c = col + 2 ∨ c = col + 3 by omega) with rfl | rfl | rfl | rfl
        · exact hpf0
        · exact hpf1
        · exact hpf2
        · exact hpf3
    have hPreAll : ∀ c < col + 4, isFinite64 (resF 4 ((L - 1) * lines + c)) = true ∧ notNegZero64 (resF 4 ((L - 1) * lines + c)) = true := by
      intro c hc
      by_cases hlt : c < col
      · obtain ⟨_, _, _, _, hprePrev, _, _⟩ := hcolPos (by omega)
        have hN : ¬ (∃ r < L, ∃ c', col ≤ c' ∧ c' < col + 4 ∧ (L - 1) * lines + c = r * lines + c') := by
          rintro ⟨r, _, c', hc1, _, heq⟩; exact hcolNe c c' (by omega) (by omega) (by omega) (L - 1) r heq
        simp only [resF, hN, ↓reduceIte]; exact hprePrev c hlt
      · have hIn : ∃ r < L, ∃ c', col ≤ c' ∧ c' < col + 4 ∧ (L - 1) * lines + c = r * lines + c' :=
          ⟨L - 1, by omega, c, by omega, hc, rfl⟩
        simp only [resF, hIn, ↓reduceIte]
        rcases (show c = col ∨ c = col + 1 ∨ c = col + 2 ∨ c = col + 3 by omega) with he | he | he | he <;> subst c
        · rw [show (L - 1) * lines + col = (L - 1) * lines + (col + 0) by omega, hresMidLast 0 (by omega)]; exact ⟨hfr0, hnr0⟩
        · rw [hresMidLast 1 (by omega)]; exact ⟨hfr1, hnr1⟩
        · rw [hresMidLast 2 (by omega)]; exact ⟨hfr2, hnr2⟩
        · rw [hresMidLast 3 (by omega)]; exact ⟨hfr3, hnr3⟩
    have hzAll : ∀ c, 1 ≤ c → c < col + 4 → isZero64 (tmpF 4 (c * L)) = true := by
      intro c hc1 hc2
      by_cases hlt : c < col
      · obtain ⟨_, _, _, hzPrev, _, _, _⟩ := hcolPos (by omega)
        have hltL : c * L < col * L := Nat.mul_lt_mul_of_pos_right hlt (by omega)
        simp only [tmpF, show ¬ (col * L ≤ c * L ∧ c * L < (col + 4) * L) by omega, ↓reduceIte]
        exact hzPrev c hc1 hlt
      · have hgeL : col * L ≤ c * L := Nat.mul_le_mul_right L (by omega)
        have hltL : c * L < (col + 4) * L := Nat.mul_lt_mul_of_pos_right hc2 (by omega)
        simp only [tmpF, hgeL, hltL, and_self, ↓reduceIte]
        rcases (show c = col ∨ c = col + 1 ∨ c = col + 2 ∨ c = col + 3 by omega) with he | he | he | he <;> subst c
        · have hpres := hpresT4 (col * L) (fun k' hk' ⟨hlo, _⟩ => by have : col * L ≤ (col + k') * L := Nat.mul_le_mul_right L (by omega); omega)
          have hne1 : col * L ≠ (col + 1) * L := by have : col * L < (col + 1) * L := Nat.mul_lt_mul_of_pos_right (by omega) (by omega); omega
          have hne2 : col * L ≠ (col + 2) * L := by have : col * L < (col + 2) * L := Nat.mul_lt_mul_of_pos_right (by omega) (by omega); omega
          have hne3 : col * L ≠ (col + 3) * L := by have : col * L < (col + 3) * L := Nat.mul_lt_mul_of_pos_right (by omega) (by omega); omega
          simp only [tmpNext, hne1, hne2, hne3, ↓reduceIte, hpres, tmp1, show col ≠ 0 by omega]
          exact hSeq1.1 (by omega)
        · rw [htb0E]; exact hzTb0
        · rw [htb1E]; exact hzTb1
        · rw [htb2E]; exact hzTb2
    -- Prove `resNext = bwdSweep π (tmpF 4) ((col + 4) * L - 1) ((col + 4) * L - 1) (resF 4)`!
    have hResNextEq : resNext = bwdSweep π (tmpF 4) ((col + 4) * L - 1) ((col + 4) * L - 1) (resF 4) := by
      have hsp4 := bwdSweep_cols_split lines L hL (tmpF 4) (resF 4) (col + 4) hcol4 (by omega) hzAll hPostAll hPreAll
      have hsp3 := bwdSweep_cols_split lines L hL (tmpF 4) (resF 4) (col + 3) (by omega) (by omega) (fun c h1 h2 => hzAll c h1 (by omega)) (fun c h => hPostAll c (by omega)) (fun c h => hPreAll c (by omega))
      have hsp2 := bwdSweep_cols_split lines L hL (tmpF 4) (resF 4) (col + 2) (by omega) (by omega) (fun c h1 h2 => hzAll c h1 (by omega)) (fun c h => hPostAll c (by omega)) (fun c h => hPreAll c (by omega))
      have hsp1 := bwdSweep_cols_split lines L hL (tmpF 4) (resF 4) (col + 1) (by omega) (by omega) (fun c h1 h2 => hzAll c h1 (by omega)) (fun c h => hPostAll c (by omega)) (fun c h => hPreAll c (by omega))
      simp only [show col + 4 ≠ 1 by omega, show col + 3 ≠ 1 by omega, show col + 2 ≠ 1 by omega, ↓reduceIte, Nat.add_sub_cancel, show col + 4 - 1 = col + 3 by omega, show col + 3 - 1 = col + 2 by omega, show col + 2 - 1 = col + 1 by omega] at hsp4 hsp3 hsp2 hsp1
      rw [hsp4, hsp3, hsp2, hsp1, hresNextColBwd]
      rw [colBwd_comm lines L col (col + 1) hL (by omega) (by omega) (by omega),
          colBwd_comm lines L col (col + 2) hL (by omega) (by omega) (by omega),
          colBwd_comm lines L col (col + 3) hL (by omega) (by omega) (by omega),
          colBwd_comm lines L (col + 1) (col + 2) hL (by omega) (by omega) (by omega),
          colBwd_comm lines L (col + 1) (col + 3) hL (by omega) (by omega) (by omega),
          colBwd_comm lines L (col + 2) (col + 3) hL (by omega) (by omega) (by omega)]
      -- Suffices to show `resMid = if col + 1 = 1 then resF 4 else bwdSweep π (tmpF 4) (col * L - 1) (col * L - 1) (resF 4)`!
      congr 4
      funext idx
      by_cases hIn4 : ∃ r < L, ∃ c, col ≤ c ∧ c < col + 4 ∧ idx = r * lines + c
      · by_cases hc0 : col = 0
        · subst hc0; simp only [Nat.zero_add, ↓reduceIte, resF, hIn4]
        · simp only [show col + 1 ≠ 1 by omega, ↓reduceIte]
          rw [bwdSweep_frame π (tmpF 4) (col * L - 1) (col * L - 1) (by omega) (resF 4) idx (fun t _ ht2 heq => by
            rcases hIn4 with ⟨r, _, c, hc1, hc2, rfl⟩
            have hcT : t / L < col := Nat.div_lt_of_lt_mul (by have : 0 < col * L := Nat.mul_pos (by omega) (by omega); rw [Nat.mul_comm]; omega)
            have htE : t = (t / L) * L + t % L := by rw [Nat.mul_comm, Nat.div_add_mod]
            rw [htE, hpi (t / L) (by omega) (t % L) (Nat.mod_lt t (by omega))] at heq
            exact hcolNe c (t / L) (by omega) (by omega) (by omega) r (t % L) heq)]
          simp only [resF, hIn4, ↓reduceIte]
      · rw [hresMidOut idx (fun r hr c hc1 hc2 heq => hIn4 ⟨r, hr, c, hc1, hc2, heq⟩)]
        by_cases hc0 : col = 0
        · subst hc0; obtain ⟨hrC, hrF, _⟩ := hcol0 rfl
          simp only [Nat.zero_add, ↓reduceIte, resF, hIn4, hrC, hrF]
        · simp only [show col + 1 ≠ 1 by omega, ↓reduceIte]
          obtain ⟨_, _, _, _, _, _, hrcEq⟩ := hcolPos (by omega)
          by_cases hInP : ∃ r < L, ∃ c < col, idx = r * lines + c
          · rcases hInP with ⟨r, hr, c, hc, rfl⟩
            rw [hrcEq, ← hpi c (by omega) r hr]
            refine (bwdSweep_congr π (tmpF 4) tmpCur (col * L - 1) (col * L - 1) (by omega)
              (fun a' b' _ ha2 _ hb2 => transposePerm_inj lines L a' b' (by omega)
                (by have : col * L ≤ lines * L := Nat.mul_le_mul_right L (by omega); omega)
                (by have : col * L ≤ lines * L := Nat.mul_le_mul_right L (by omega); omega))
              (resF 4) resFwdCur
              (fun t _ ht2 => by simp [tmpF, show ¬ (col * L ≤ t ∧ t < (col + 4) * L) by omega])
              (fun t _ ht2 => by
                have hcT : t / L < col := Nat.div_lt_of_lt_mul (by have : 0 < col * L := Nat.mul_pos (by omega) (by omega); rw [Nat.mul_comm]; omega)
                have htE : t = (t / L) * L + t % L := by rw [Nat.mul_comm, Nat.div_add_mod]
                rw [htE, hpi (t / L) (by omega) (t % L) (Nat.mod_lt t (by omega))]
                have hN : ¬ (∃ r' < L, ∃ c', col ≤ c' ∧ c' < col + 4 ∧ (t % L) * lines + t / L = r' * lines + c') := by
                  rintro ⟨r', _, c', hc1, _, heq⟩; exact hcolNe (t / L) c' (by omega) (by omega) (by omega) _ r' heq
                simp [resF, hN])
              (c * L + r) (by omega)
              (by have : (c + 1) * L ≤ col * L := Nat.mul_le_mul_right L (by omega); rw [Nat.succ_mul] at this; omega)).symm
          · rw [bwdSweep_frame π (tmpF 4) (col * L - 1) (col * L - 1) (by omega) (resF 4) idx (fun t _ ht2 heq => by
              have hcT : t / L < col := Nat.div_lt_of_lt_mul (by have : 0 < col * L := Nat.mul_pos (by omega) (by omega); rw [Nat.mul_comm]; omega)
              have htE : t = (t / L) * L + t % L := by rw [Nat.mul_comm, Nat.div_add_mod]
              rw [htE, hpi (t / L) (by omega) (t % L) (Nat.mod_lt t (by omega))] at heq
              exact hInP ⟨t % L, Nat.mod_lt t (by omega), t / L, hcT, heq⟩)]
            simp only [resF, hIn4, ↓reduceIte]
            have hOut := houtR idx (fun r hr c hc heq => hInP ⟨r, hr, c, hc, heq⟩)
            exact hOut.1.trans hOut.2.symm
    have hagr8 : OptIndMapsAgree p (lines * L) s8.mem resNext (tmpF 4) := by
      rw [hmem8]
      exact ⟨fun i hi => hagr7.resEq i hi, fun t ht1 ht2 => by
        rw [hagr7.tmpEq t ht1 ht2]
        by_cases hlt : t < (col + 4) * L
        · exact htmpNextEqF t ht1 hlt
        · rw [htmpNextOut t (by omega)]
          have hne1 : t ≠ (col + 1) * L := by have : (col + 1) * L < (col + 4) * L := Nat.mul_lt_mul_of_pos_right (by omega) (by omega); omega
          have hne2 : t ≠ (col + 2) * L := by have : (col + 2) * L < (col + 4) * L := Nat.mul_lt_mul_of_pos_right (by omega) (by omega); omega
          have hne3 : t ≠ (col + 3) * L := by have : (col + 3) * L < (col + 4) * L := Nat.mul_lt_mul_of_pos_right (by omega) (by omega); omega
          have hpres := hpresT4 t (fun k' hk' ⟨_, hhi⟩ => by have : (col + k' + 1) * L ≤ (col + 4) * L := Nat.mul_le_mul_right L (by omega); omega)
          simp only [tmpNext, hne1, hne2, hne3, ↓reduceIte, hpres, tmp1]
          by_cases hc0 : col = 0 <;> simp only [hc0, ↓reduceIte]
          · exact houtT t (by simp [hc0])
          · have hne0 : t ≠ col * L := by have : col * L < (col + 4) * L := Nat.mul_lt_mul_of_pos_right (by omega) (by omega); omega
            simp only [hne0, ↓reduceIte]
            exact houtT t (by have : col * L ≤ (col + 4) * L := Nat.mul_le_mul_right L (by omega); omega)⟩
    -- Base case (`remB' = 0`, `col + 4 = lines`) vs recursive step (`remB' ≥ 1`, `col + 4 < lines`):
    cases remB' with
    | zero =>
      have hEqLines : col + 4 = lines := by omega
      refine ⟨s8, hS18, hrun8, hsp18, hmem8 ▸ hldO7, hmem8 ▸ hldH7, hmem8 ▸ hldT7, hmem8 ▸ hfm7, hmem8 ▸ hscr7,
        h8cal, h8d8, h8d9, .inr ⟨by simp [hpc8, show ¬ (col + 4 < lines) by omega],
          bo3, ro3, resF 4, tmpF 4, by rw [hEqLines] at hSeq4; exact hSeq4,
          by rw [hEqLines] at hResNextEq; rw [← hResNextEq]; exact hagr8⟩⟩
    | succ remB'' =>
      have hLtLines : col + 4 < lines := by omega
      have hOutNext : ∀ i, (∀ r < L, ∀ c < col + 4, i ≠ r * lines + c) → resNext i = res0 i ∧ resF 4 i = res0 i := by
        intro i hi
        have hN4 : ¬ (∃ r < L, ∃ c, col ≤ c ∧ c < col + 4 ∧ i = r * lines + c) := by
          rintro ⟨r, hr, c, _, hc2, heq⟩; exact hi r hr c hc2 heq
        have hNP : ∀ r < L, ∀ c < col, i ≠ r * lines + c := fun r hr c hc => hi r hr c (by omega)
        have hOut0 := houtR i hNP
        have hResN : resNext i = res0 i := by
          rw [hresNextColBwd]
          rw [colBwd_frame lines L col hL (by omega) (tmpF 4) _ i (fun j hj => hi j hj col (by omega)),
              colBwd_frame lines L (col + 1) hL (by omega) (tmpF 4) _ i (fun j hj => hi j hj (col + 1) (by omega)),
              colBwd_frame lines L (col + 2) hL (by omega) (tmpF 4) _ i (fun j hj => hi j hj (col + 2) (by omega)),
              colBwd_frame lines L (col + 3) hL (by omega) (tmpF 4) _ i (fun j hj => hi j hj (col + 3) (by omega)),
              hresMidOut i (fun r hr c hc1 hc2 => hi r hr c hc2)]
          exact hOut0.1
        exact ⟨hResN, by simp [resF, hN4, hOut0.2]⟩
      obtain ⟨s', hSr, hrun', hsp', hldO', hldH', hldT', hfm', hscr', hr', hd8', hd9', hres'⟩ :=
        ih (col + 4) s8 bo3 ro3 resNext (resF 4) (tmpF 4) (by omega) (by omega)
          (by simp [hpc8, hLtLines]) hrun8 (hmem8 ▸ hldO7) (hmem8 ▸ hldH7) (hmem8 ▸ hldT7) (hmem8 ▸ hfm7) (hmem8 ▸ hscr7) hagr8
          (fun h => absurd h (by omega))
          (fun _ => ⟨hSeq4, hfb3, hfr3, hzAll, hPreAll, hPostAll, hResNextEq⟩)
          hOutNext htmpNextOut h8_10
          ((h8keep 11#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h11)
          ((h8keep 12#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h12)
          ((h8keep 13#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h13)
          ((h8keep 14#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h14)
          ((h8keep 15#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h15)
          ((h8keep 16#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h16)
          h8_17
          ((h8keep 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20)
          ((h8keep 25#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h25)
          ((h8keep 26#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h26)
          ((h8keep 27#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h27)
          (by simp only [State.readVReg64, State.readVReg128, hv8]; exact (h7v 0#5 (by decide)).trans ((h6vkeep 0#5 (by decide)).trans hd0))
          (by simp only [State.readVReg64, State.readVReg128, hv8]; exact (h7v 1#5 (by decide)).trans h6d1)
          (by simp only [State.readVReg64, State.readVReg128, hv8]; exact (h7v 2#5 (by decide)).trans ((h6vkeep 2#5 (by decide)).trans hd2))
          h8d8 h8d9
      exact ⟨s', hS18.trans hSr, hrun', hsp'.trans hsp18, hldO', hldH', hldT', hfm', hscr',
        fun j hj => (hr' j hj).trans (h8cal j hj), hd8', hd9', hres'⟩

/-! ## 7. Master Run-Matching & Standard NoCompiler Equivalence Theorems -/

/-- Entry relation for `TripleBandLinearOp::solve_splitting` Indirect (`0xa3b968 -> 0xa3bd74`).
    Captures live ABI registers, loaded code, non-aliasing with excluded zone `Z`,
    pointer-slot readability, and `IndirectFastMemOk` whenever the runtime guards pass. -/
structure EntryRel (Z : Word → Prop) (l r : State) : Prop where
  pcL : l.pc = 0xa3b968#64
  pcR : r.pc = 0xa3b968#64
  liveL : l.status = .Running
  liveR : r.status = .Running
  spEq : l.sp = r.sp
  memZ : MemZ Z l.mem r.mem
  perm : PermEqZ Z l.mem r.mem
  loadL : solveIndirectOrigCode.LoadedA l.mem
  loadTL : solveIndirectTailCode.LoadedA l.mem
  loadRH : solveIndirectHookCode.LoadedA r.mem
  loadTR : solveIndirectTailCode.LoadedA r.mem
  loadRO : solveIndirectOptCode.LoadedA r.mem
  calleeEq : ∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat ≤ 30 → l.regs.read j = r.regs.read j
  d8Eq : l.readVReg64 8#5 = r.readVReg64 8#5
  d9Eq : l.readVReg64 9#5 = r.readVReg64 9#5
  avoidsZ : ∀ s', Core.Steps HwS (InD DL) l s' →
    ∀ a k, origIndirectMemAccess s' = some (a, k) → ∀ j < k, ¬ Z (a + BitVec.ofNat 64 j)
  rdPtrs : let n := (l.regs.read 24#5).toNat
    8 ≤ n → n < 2 ^ 32 →
    l.mem.canRead (l.regs.read 23#5) 8 = true ∧
    l.mem.canRead (l.regs.read 22#5 + 64#64) 8 = true ∧
    (∀ k < 8, ¬ Z (l.regs.read 23#5 + BitVec.ofNat 64 k) ∧ ¬ Z (l.regs.read 22#5 + 64#64 + BitVec.ofNat 64 k))
  fastMem : let n := (l.regs.read 24#5).toNat
    let p : IndirectPtrs := ⟨l.regs.read 20#5, l.mem.read64 (l.regs.read 22#5 + 64#64),
      l.mem.read64 (l.regs.read 23#5), l.regs.read 25#5, l.regs.read 26#5, l.regs.read 27#5,
      l.mem.read64 (l.regs.read 22#5 + 32#64)⟩
    8 ≤ n → n < 2 ^ 32 → indirectGuards p n = true →
    IndirectFastMemOk Z (l.regs.read 22#5) (l.regs.read 23#5) p n l.mem

/-- Transfer `IndirectFastMemOk` across `MemZ Z` + `PermEqZ Z`. -/
private theorem indirectFastMemOk_transfer {Z : Word → Prop} {x22 x23 : Word} {p : IndirectPtrs} {n : Nat}
    {m1 m2 : Memory} (hfm : IndirectFastMemOk Z x22 x23 p n m1) (hm : MemZ Z m1 m2) (hp : PermEqZ Z m1 m2) :
    IndirectFastMemOk Z x22 x23 p n m2 := {
  rdPtrRev := by rw [← permEqZ_canRead hp (fun k hk => (hfm.missZPtr k hk).1)]; exact hfm.rdPtrRev
  valPtrRev := by rw [← hm.read64 (fun k hk => (hfm.missZPtr k hk).1)]; exact hfm.valPtrRev
  disjPtrRevRes := hfm.disjPtrRevRes
  disjPtrRevTmp := hfm.disjPtrRevTmp
  rdPtrR := by rw [← permEqZ_canRead hp (fun k hk => (hfm.missZPtr k hk).2.1)]; exact hfm.rdPtrR
  valPtrR := by rw [← hm.read64 (fun k hk => (hfm.missZPtr k hk).2.1)]; exact hfm.valPtrR
  rdPtrTmp := by rw [← permEqZ_canRead hp (fun k hk => (hfm.missZPtr k hk).2.2)]; exact hfm.rdPtrTmp
  valPtrTmp := by rw [← hm.read64 (fun k hk => (hfm.missZPtr k hk).2.2)]; exact hfm.valPtrTmp
  disjPtrRRes := hfm.disjPtrRRes
  disjPtrRTmp := hfm.disjPtrRTmp
  disjPtrTRes := hfm.disjPtrTRes
  disjPtrTTmp := hfm.disjPtrTTmp
  rdR := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (hfm.missZ i hi k hk).2.2.1)]; exact hfm.rdR i hi
  rdL := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (hfm.missZ i hi k hk).2.2.2.1)]; exact hfm.rdL i hi
  rdD := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (hfm.missZ i hi k hk).2.2.2.2.1)]; exact hfm.rdD i hi
  rdU := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (hfm.missZ i hi k hk).2.2.2.2.2.1)]; exact hfm.rdU i hi
  rdRev := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (hfm.missZ i hi k hk).2.2.2.2.2.2)]; exact hfm.rdRev i hi
  rdRes := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (hfm.missZ i hi k hk).1)]; exact hfm.rdRes i hi
  wrRes := fun i hi => by rw [← permEqZ_canWrite hp (fun k hk => (hfm.missZ i hi k hk).1)]; exact hfm.wrRes i hi
  rdTmp := fun i h1 h2 => by rw [← permEqZ_canRead hp (fun k hk => (hfm.missZ i h2 k hk).2.1)]; exact hfm.rdTmp i h1 h2
  wrTmp := fun i h1 h2 => by rw [← permEqZ_canWrite hp (fun k hk => (hfm.missZ i h2 k hk).2.1)]; exact hfm.wrTmp i h1 h2
  missZ := hfm.missZ
  missZPtr := hfm.missZPtr }

/-- **Master Run-Matching Theorem** for `TripleBandLinearOp::solve_splitting` Indirect (`0xa3b968 -> 0xa3bd74`).
    Handles EVERY execution path:
    1. Entry-check fallback (`n < 8 ∨ n ≥ 2^32 ∨ ¬isFinite64 a`) -> `prewrite_fallback`
    2. Disjointness-guard fallback (`indirectGuards p n = false`, incl. `rhs == temp_`) -> `prewrite_fallback`
    3. `rev` 2D transpose verification fallback -> `prewrite_fallback`
    4. Column-boundary decoupling verification fallback -> `prewrite_fallback`
    5. Mid-batch zero-pivot / post-fwd / post-bwd fallback -> `orig_indirect_overwrites_scratch`
    6. Fast-path 4-column batched completion (`0x1f01444: b 0xa3bd74`) -> `Thomas.indirect_col_fwd_decouple` +
       `bwdSweep_cols_split` + `memMatchesMaps_memZ`! -/
theorem thomasIndirect_match_run {Z : Word → Prop} (l r f : State) (he : EntryRel Z l r)
    (runL : Core.Run HwS (InD DL) l f) (hfExit : f.pc = 0xa3bd74#64) (hfRun : f.status = .Running) :
    ∃ g, Core.Run HwS (InD DR) r g ∧ ExitObs Z f g := by
  have hb40L : (solveIndirectOrigCode.fetch 0xa3b968#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 22#5) 32#64)) := rfl
  have hb44L : (solveIndirectOrigCode.fetch 0xa3b96c#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 9#5) 0#64)) := rfl
  have hb40R : (solveIndirectHookCode.fetch 0xa3b968#64).bind Arm64.decode = some (.b (0x1f00ea0#64 - 0xa3b968#64)) := rfl
  have hea0R : (solveIndirectOptCode.fetch 0x1f00ea0#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 22#5) 32#64)) := rfl
  -- Step 1: advance `l` by 2 steps (`0xa3b968` -> `0xa3b96c` -> `0xa3b970`)
  have hinL0 : InD DL l := ⟨memDL_of 0xa3b968#64 he.pcL (by decide), he.liveL⟩
  obtain ⟨l1, stL0, runL1⟩ := run_step_of_inD runL hinL0
  have hliveL1 : l1.status = .Running := run_next_running runL1 hfRun
  obtain ⟨_, hfL0, hdL0⟩ := Option.bind_eq_some_iff.mp hb40L
  have hl1Eq := hwStep_inv_fetch (fetchMem_of_loaded he.loadL (he.pcL ▸ hfL0) hdL0) (by intro h; cases h) stL0
  have hcrRevPtrL : l.mem.canRead (l.regs.read 22#5 + 32#64) 8 = true :=
    canRead_of_ldr64_off_running (by decide) (hl1Eq ▸ hliveL1)
  rw [exec_ldr64_off l (by decide) (by decide) 32#64 hcrRevPtrL] at hl1Eq
  have hpcL1 : l1.pc = 0xa3b96c#64 := by rw [hl1Eq]; simp only [State.advancePC, he.pcL]; decide
  have hspL1 : l1.sp = l.sp := by rw [hl1Eq]; rfl
  have hmemL1 : l1.mem = l.mem := by rw [hl1Eq]; rfl
  have hvL1 : l1.vregs = l.vregs := by rw [hl1Eq]; rfl
  have h9L1 : l1.regs.read 9#5 = l.mem.read64 (l.regs.read 22#5 + 32#64) := by rw [hl1Eq]; simp [State.advancePC]
  have hL1r : ∀ j : BitVec 5, j ≠ 9#5 → l1.regs.read j = l.regs.read j := fun j hj => by rw [hl1Eq]; simp [State.advancePC, read_write_ne _ hj]
  have hzRevPtr : ∀ j < 8, ¬ Z (l.regs.read 22#5 + 32#64 + BitVec.ofNat 64 j) :=
    he.avoidsZ l (.refl _) (l.regs.read 22#5 + 32#64) 8 (by simp [origIndirectMemAccess, he.pcL])
  have hinL1 : InD DL l1 := ⟨memDL_of 0xa3b96c#64 hpcL1 (by decide), hliveL1⟩
  obtain ⟨l2, stL1, runL2⟩ := run_step_of_inD runL1 hinL1
  have hliveL2 : l2.status = .Running := run_next_running runL2 hfRun
  obtain ⟨_, hfL1, hdL1⟩ := Option.bind_eq_some_iff.mp hb44L
  have hl2Eq := hwStep_inv_fetch (fetchMem_of_loaded (hmemL1 ▸ he.loadL) (hpcL1 ▸ hfL1) hdL1) (by intro h; cases h) stL1
  have hcrRev0L : l1.mem.canRead (l1.regs.read 9#5 + 0#64) 8 = true :=
    canRead_of_ldr64_off_running (by decide) (hl2Eq ▸ hliveL2)
  rw [exec_ldr64_off l1 (by decide) (by decide) 0#64 hcrRev0L, BitVec.add_zero] at hl2Eq
  have hpcL2 : l2.pc = 0xa3b970#64 := by rw [hl2Eq]; simp only [State.advancePC, hpcL1]; decide
  have hspL2 : l2.sp = l.sp := by rw [hl2Eq]; exact hspL1
  have hmemL2 : l2.mem = l.mem := by rw [hl2Eq]; exact hmemL1
  have hvL2 : l2.vregs = l.vregs := by rw [hl2Eq]; exact hvL1
  have h9L2 : l2.regs.read 9#5 = l.mem.read64 (l.regs.read 22#5 + 32#64) := by
    rw [hl2Eq]; simp [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5), h9L1]
  have h10L2 : l2.regs.read 10#5 = l2.mem.read64 (l2.regs.read 9#5) := by
    rw [hmemL2, h9L2, hl2Eq]; simp [State.advancePC, hmemL1, h9L1]
  have hL2r : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → l2.regs.read j = l.regs.read j := fun j h9 h10 => by
    rw [hl2Eq]; simp [State.advancePC, read_write_ne _ h10, hL1r j h9]
  have hzRev0 : ∀ j < 8, ¬ Z (l2.regs.read 9#5 + BitVec.ofNat 64 j) := by
    rw [h9L2, ← h9L1]
    exact he.avoidsZ l1 (.step hinL0 stL0 (.refl _)) (l1.regs.read 9#5) 8 (by simp [origIndirectMemAccess, hpcL1])
  have havL2 : ∀ s', Core.Steps HwS (InD DL) l2 s' →
      ∀ a k, origIndirectMemAccess s' = some (a, k) → ∀ j < k, ¬ Z (a + BitVec.ofNat 64 j) :=
    fun s' hSt => he.avoidsZ s' (.step hinL0 stL0 (.step hinL1 stL1 hSt))
  -- The hook branches to the relocated pointer load.
  have hcrRevPtrR : r.mem.canRead (r.regs.read 22#5 + 32#64) 8 = true := by
    rw [← he.calleeEq 22#5 (by decide) (by decide), ← permEqZ_canRead he.perm hzRevPtr]; exact hcrRevPtrL
  have hRevPtrEq : r.mem.read64 (r.regs.read 22#5 + 32#64) = l.mem.read64 (l.regs.read 22#5 + 32#64) := by
    rw [← he.calleeEq 22#5 (by decide) (by decide)]; exact (he.memZ.read64 hzRevPtr).symm
  let r0 : State := { r with pc := 0x1f00ea0#64 }
  have stR0 : HwS r r0 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hb40R
    apply hwStep_b_to he.liveR
    rw [he.pcR]; exact fetchMem_of_loaded he.loadRH hf hd
  let r1 : State := { r0 with pc := 0x1f00ea4#64, regs := r.regs.write 9#5 (l.mem.read64 (l.regs.read 22#5 + 32#64)) }
  have stR1 : HwS r0 r1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hea0R
    have := hwStep_of_fetch (s := r0) he.liveR (fetchMem_of_loaded he.loadRO hf hd) (by intro h; cases h)
    rw [exec_ldr64_off r0 (by decide) (by decide) 32#64 hcrRevPtrR] at this
    simpa only [r1, r0, hRevPtrEq, State.advancePC, setR, show (0x1f00ea0#64 : Word) + 4#64 = 0x1f00ea4#64 by decide] using this
  have hSr01 : Core.Steps HwS (InD DR) r r1 :=
    .step ⟨memDR_of 0xa3b968#64 he.pcR (by decide), he.liveR⟩ stR0
      (.step ⟨memDR_of 0x1f00ea0#64 rfl (by decide), he.liveR⟩ stR1 (.refl _))
  have hcrRev0R : r.mem.canRead (l2.regs.read 9#5) 8 = true := by
    rw [← permEqZ_canRead he.perm hzRev0, h9L2, ← h9L1, ← hmemL1]; simpa [BitVec.add_zero] using hcrRev0L
  have finishPre : ∀ (rFb : State), Core.Steps HwS (InD DR) r rFb →
      rFb.pc = 0x1f01448#64 → rFb.status = .Running → rFb.mem = r.mem → rFb.sp = r.sp →
      rFb.regs.read 9#5 = l2.regs.read 9#5 →
      (∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat ≤ 30 → rFb.regs.read j = r.regs.read j) →
      rFb.readVReg64 8#5 = r.readVReg64 8#5 → rFb.readVReg64 9#5 = r.readVReg64 9#5 →
      ∃ g, Core.Run HwS (InD DR) r g ∧ ExitObs Z f g := by
    intro rFb hSr hpcFb hrunFb hmemFb hspFb h9Fb hcalFb hd8Fb hd9Fb
    obtain ⟨g, runG, hObs⟩ := prewrite_fallback runL2 hpcL2 hfExit hfRun hpcFb hrunFb
      (hspL2.trans (he.spEq.trans hspFb.symm)) (hmemL2.symm ▸ hmemFb.symm ▸ he.memZ) (hmemL2.symm ▸ hmemFb.symm ▸ he.perm)
      (hmemL2.symm ▸ he.loadL) (hmemL2.symm ▸ he.loadTL) (hmemFb.symm ▸ he.loadRH) (hmemFb.symm ▸ he.loadRO) (hmemFb.symm ▸ he.loadTR)
      h9Fb.symm h10L2 (by rw [hmemFb, h9Fb]; exact hcrRev0R) hzRev0
      (fun j h1 h2 => (hL2r j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)).trans ((he.calleeEq j h1 h2).trans (hcalFb j h1 h2).symm))
      (by simp only [State.readVReg64, State.readVReg128, hvL2]; exact he.d8Eq.trans hd8Fb.symm)
      (by simp only [State.readVReg64, State.readVReg128, hvL2]; exact he.d9Eq.trans hd9Fb.symm)
      havL2
    exact ⟨g, steps_trans_run hSr runG, hObs⟩
  -- Step 3: Entry checks (`0x1f00ea4..0x1f00ec4`)
  let n := (l.regs.read 24#5).toNat
  let a := l.readVReg64 9#5
  let b := l.readVReg64 8#5
  have hr1_24 : r1.regs.read 24#5 = l.regs.read 24#5 := by
    simp [r1, read_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 9#5), ← he.calleeEq 24#5 (by decide) (by decide)]
  have hr1_9 : r1.regs.read 9#5 = l2.regs.read 9#5 := by simp [r1, h9L2]
  have hr1_cal : ∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat ≤ 30 → r1.regs.read j = r.regs.read j := fun j h1 _ => by
    simp [r1, read_write_ne _ (show j ≠ 9#5 by intro h; subst h; simp at h1)]
  have hr1_d8 : r1.readVReg64 8#5 = b := he.d8Eq.symm
  have hr1_d9 : r1.readVReg64 9#5 = a := he.d9Eq.symm
  obtain ⟨r2, hSr2, hrun2, hmem2, hsp2, hv2, hreg2, hpc2⟩ := nc_ind_entry_checks (s := r1) rfl he.liveR he.loadRO
  rw [hr1_24, show r1.readVReg64 9#5 = a from hr1_d9] at hpc2
  change r2.pc = (if 8 ≤ n ∧ n < 2 ^ 32 ∧ isFinite64 a = true then 0x1f00ec4#64 else 0x1f01448#64) at hpc2; by_cases hEnt : 8 ≤ n ∧ n < 2 ^ 32 ∧ isFinite64 a = true
  rotate_left
  · simp only [hEnt, ↓reduceIte] at hpc2
    exact finishPre r2 (hSr01.trans hSr2) hpc2 hrun2 hmem2 hsp2
      ((hreg2 9#5 (by decide)).trans hr1_9)
      (fun j h1 h2 => (hreg2 j (by intro h; subst h; simp at h1)).trans (hr1_cal j h1 h2))
      (by simp only [State.readVReg64, State.readVReg128, hv2]; rfl)
      (by simp only [State.readVReg64, State.readVReg128, hv2]; rfl)
  rcases hEnt with ⟨hn8, hn32, hFinA⟩
  simp only [hn8, hn32, hFinA, and_self, ↓reduceIte] at hpc2
  -- Step 4: Load pointers & 11 `CHECK_DISJOINT` guards (`0x1f00ec4..0x1f01030`)
  obtain ⟨hcrRL, hcrTL, hzPtrs⟩ := he.rdPtrs hn8 hn32
  have hr2_22 : r2.regs.read 22#5 = l.regs.read 22#5 := ((hreg2 22#5 (by decide)).trans (hr1_cal 22#5 (by decide) (by decide))).trans (he.calleeEq 22#5 (by decide) (by decide)).symm
  have hr2_23 : r2.regs.read 23#5 = l.regs.read 23#5 := ((hreg2 23#5 (by decide)).trans (hr1_cal 23#5 (by decide) (by decide))).trans (he.calleeEq 23#5 (by decide) (by decide)).symm
  have hr2_24 : r2.regs.read 24#5 = BitVec.ofNat 64 n := by rw [hreg2 24#5 (by decide), hr1_24]; exact BitVec.eq_of_toNat_eq (by simp [n])
  have hcrRR : r2.mem.canRead (r2.regs.read 23#5) 8 = true := by
    rw [hmem2, hr2_23, ← permEqZ_canRead he.perm (fun k hk => (hzPtrs k hk).1)]; exact hcrRL
  have hcrTR : r2.mem.canRead (r2.regs.read 22#5 + 64#64) 8 = true := by
    rw [hmem2, hr2_22, ← permEqZ_canRead he.perm (fun k hk => (hzPtrs k hk).2)]; exact hcrTL
  obtain ⟨r3, hSr3, hrun3, hmem3, hsp3, hv3, hreg3, hres3⟩ :=
    nc_ind_ptrs_and_guards (n := n) hpc2 hrun2 (hmem2 ▸ he.loadRO) hr2_24 hn32 hcrRR hcrTR
  let p : IndirectPtrs := ⟨l.regs.read 20#5, l.mem.read64 (l.regs.read 22#5 + 64#64),
    l.mem.read64 (l.regs.read 23#5), l.regs.read 25#5, l.regs.read 26#5, l.regs.read 27#5,
    l.mem.read64 (l.regs.read 22#5 + 32#64)⟩
  have hpEq : (⟨r2.regs.read 20#5, r2.mem.read64 (r2.regs.read 22#5 + 64#64),
      r2.mem.read64 (r2.regs.read 23#5), r2.regs.read 25#5, r2.regs.read 26#5, r2.regs.read 27#5, r2.regs.read 9#5⟩ : IndirectPtrs) = p := by
    dsimp only [p]; congr 1
    · exact ((hreg2 20#5 (by decide)).trans (hr1_cal 20#5 (by decide) (by decide))).trans (he.calleeEq 20#5 (by decide) (by decide)).symm
    · rw [hmem2, hr2_22]; exact (he.memZ.read64 (fun k hk => (hzPtrs k hk).2)).symm
    · rw [hmem2, hr2_23]; exact (he.memZ.read64 (fun k hk => (hzPtrs k hk).1)).symm
    · exact ((hreg2 25#5 (by decide)).trans (hr1_cal 25#5 (by decide) (by decide))).trans (he.calleeEq 25#5 (by decide) (by decide)).symm
    · exact ((hreg2 26#5 (by decide)).trans (hr1_cal 26#5 (by decide) (by decide))).trans (he.calleeEq 26#5 (by decide) (by decide)).symm
    · exact ((hreg2 27#5 (by decide)).trans (hr1_cal 27#5 (by decide) (by decide))).trans (he.calleeEq 27#5 (by decide) (by decide)).symm
    · exact ((hreg2 9#5 (by decide)).trans hr1_9).trans h9L2
  rw [hpEq] at hres3
  have hSr03 := (hSr01.trans hSr2).trans hSr3
  have hm3 : r3.mem = r.mem := hmem3.trans hmem2
  have hsp03 : r3.sp = r.sp := hsp3.trans hsp2
  have hv03 : r3.vregs = r.vregs := hv3.trans hv2
  have hr3_9 : r3.regs.read 9#5 = l2.regs.read 9#5 := (hreg3 9#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hreg2 9#5 (by decide)).trans hr1_9)
  have hr3_cal : ∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat ≤ 30 → r3.regs.read j = r.regs.read j := fun j h1 h2 =>
    (hreg3 j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)
      (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)).trans
      ((hreg2 j (by intro h; subst h; simp at h1)).trans (hr1_cal j h1 h2))
  cases hg : indirectGuards p n
  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hres3
    exact finishPre r3 hSr03 hres3 hrun3 hm3 hsp03 hr3_9 hr3_cal
      (by simp only [State.readVReg64, State.readVReg128, hv03])
      (by simp only [State.readVReg64, State.readVReg128, hv03])
  simp only [hg, ↓reduceIte] at hres3
  rcases hres3 with ⟨hpc3, hr3_8, hr3_11⟩
  -- Now we have `IndirectFastMemOk` on both `l.mem` and `r.mem`!
  have hfmL : IndirectFastMemOk Z (l.regs.read 22#5) (l.regs.read 23#5) p n l.mem := he.fastMem hn8 hn32 hg
  have hfmR : IndirectFastMemOk Z (l.regs.read 22#5) (l.regs.read 23#5) p n r.mem := indirectFastMemOk_transfer hfmL he.memZ he.perm
  -- Step 5: `rev` 2D transpose verification (`0x1f01030..0x1f01098`)
  obtain ⟨r4, hSr4, hrun4, hmem4, hsp4, hv4, hreg4, hres4⟩ :=
    nc_ind_check_rev (Z := Z) (x22 := l.regs.read 22#5) (x23 := l.regs.read 23#5) hn8 hn32
      hpc3 hrun3 (hm3 ▸ he.loadRO) (hm3 ▸ hfmR) (hr3_9.trans h9L2)
      ((hreg3 24#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr2_24)
  have hSr04 := hSr03.trans hSr4
  have hm4 : r4.mem = r.mem := hmem4.trans hm3
  have hsp04 : r4.sp = r.sp := hsp4.trans hsp03
  have hv04 : r4.vregs = r.vregs := hv4.trans hv03
  have hr4_9 : r4.regs.read 9#5 = l2.regs.read 9#5 := (hreg4 9#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr3_9
  have hr4_cal : ∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat ≤ 30 → r4.regs.read j = r.regs.read j := fun j h1 h2 =>
    (hreg4 j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)
      (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)
      (by intro h; subst h; simp at h1)).trans (hr3_cal j h1 h2)
  rcases hres4 with hfb | ⟨lines, L, hlines, hlines4, hL, hmulN, hpc4, hr4_12, hr4_13, hrevR⟩
  · exact finishPre r4 hSr04 hfb hrun4 hm4 hsp04 hr4_9 hr4_cal
      (by simp only [State.readVReg64, State.readVReg128, hv04])
      (by simp only [State.readVReg64, State.readVReg128, hv04])
  -- Step 6: Column-boundary decoupling verification (`0x1f01098..0x1f01110`)
  have hfmRn : IndirectFastMemOk Z (l.regs.read 22#5) (l.regs.read 23#5) p (lines * L) r4.mem := by rw [hm4, hmulN]; exact hfmR
  have hfmLn : IndirectFastMemOk Z (l.regs.read 22#5) (l.regs.read 23#5) p (lines * L) l.mem := by rw [hmulN]; exact hfmL
  have hgn : indirectGuards p (lines * L) = true := by rw [hmulN]; exact hg
  have hn32' : lines * L < 2 ^ 32 := by rw [hmulN]; exact hn32
  have hrevL : ∀ t < lines * L, l.mem.read64 (p.rev + off8 t) = BitVec.ofNat 64 (transposePerm lines L t) := fun t ht => by
    have h1 := hrevR t (hmulN ▸ ht)
    rw [hm3] at h1
    exact (he.memZ.read64 (fun k hk => (hfmLn.missZ t ht k hk).2.2.2.2.2.2)).trans h1
  obtain ⟨r5, hSr5, hrun5, hmem5, hsp5, hreg5, hv5, hres5⟩ :=
    nc_ind_check_dec hL hlines hn32' hpc4 hrun4 (hm4 ▸ he.loadRO) hfmRn
      ((hreg4 11#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr3_11)
      hr4_12 hr4_13
      ((hr4_cal 25#5 (by decide) (by decide)).trans (he.calleeEq 25#5 (by decide) (by decide)).symm)
      ((hr4_cal 26#5 (by decide) (by decide)).trans (he.calleeEq 26#5 (by decide) (by decide)).symm)
      ((hr4_cal 27#5 (by decide) (by decide)).trans (he.calleeEq 27#5 (by decide) (by decide)).symm)
  have hSr05 := hSr04.trans hSr5
  have hm5 : r5.mem = r.mem := hmem5.trans hm4
  have hsp05 : r5.sp = r.sp := hsp5.trans hsp04
  have hr5_9 : r5.regs.read 9#5 = l2.regs.read 9#5 := (hreg5 9#5 (by decide) (by decide) (by decide) (by decide)).trans hr4_9
  have hr5_cal : ∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat ≤ 30 → r5.regs.read j = r.regs.read j := fun j h1 h2 =>
    (hreg5 j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)
      (by intro h; subst h; simp at h1)).trans (hr4_cal j h1 h2)
  have hr5_d8 : r5.readVReg64 8#5 = b := (hv5 8#5 (by decide)).trans (by simp only [State.readVReg64, State.readVReg128, hv04]; exact he.d8Eq.symm)
  have hr5_d9 : r5.readVReg64 9#5 = a := (hv5 9#5 (by decide)).trans (by simp only [State.readVReg64, State.readVReg128, hv04]; exact he.d9Eq.symm)
  rcases hres5 with hfb | ⟨hpc5, hr5_14, hBndR⟩
  · exact finishPre r5 hSr05 hfb hrun5 hm5 hsp05 hr5_9 hr5_cal
      (hr5_d8.trans he.d8Eq) (hr5_d9.trans he.d9Eq)
  -- Step 7: Batch prologue (`0x1f01110..0x1f0112c`)
  obtain ⟨r6, hSr6, hpc6, hrun6, hmem6, hsp6, hreg6, hr6_10, hr6_15, hr6_16, hr6_17, hv6, hr6_d0, hr6_d1, hr6_d2⟩ :=
    opt_ind_prologue (p := p) hL hlines hn32' hpc5 hrun5 (hm5 ▸ he.loadRO)
      ((hreg5 8#5 (by decide) (by decide) (by decide) (by decide)).trans ((hreg4 8#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr3_8))
      ((hreg5 12#5 (by decide) (by decide) (by decide) (by decide)).trans hr4_12)
      ((hreg5 13#5 (by decide) (by decide) (by decide) (by decide)).trans hr4_13) hr5_d9
  have hSr06 := hSr05.trans hSr6
  have hm6 : r6.mem = r.mem := hmem6.trans hm5
  have hsp06 : r6.sp = r.sp := hsp6.trans hsp05
  -- Step 8: 4-column batched loop (`0x1f0112c..0x1f01444`)
  let res0 : Nat → Word := fun i => r.mem.read64 (p.res + off8 i)
  let tmp0 : Nat → Word := fun t => r.mem.read64 (p.tmp + off8 t)
  have hBndR' : ∀ k, 1 ≤ k → k < lines → IndirectBoundaryOk (arrOfMem a b p r.mem) lines L k := fun k hk1 hk2 => by
    have h := hBndR k hk1 hk2
    rwa [hm4, show r4.readVReg64 9#5 = a by simp only [State.readVReg64, State.readVReg128, hv04]; exact he.d9Eq.symm,
         show r4.readVReg64 8#5 = b by simp only [State.readVReg64, State.readVReg128, hv04]; exact he.d8Eq.symm] at h
  have hscrInit : MemModScratch Z p (lines * L) r.mem r6.mem := by rw [hm6]; exact fun _ _ _ _ => rfl
  obtain ⟨r7, hSr7, hrun7, hsp7, hldO7, hldH7, hldT7, hfm7, hscr7, h7cal, h7d8, h7d9, hres7⟩ :=
    opt_ind_col_loop hL hlines hn32' hgn r.mem a b (hmulN ▸ hfmR) hFinA hBndR' res0 tmp0
      (lines / 4) 0 r6 0#64 0#64 res0 res0 tmp0 (by omega) (by omega) hpc6 hrun6
      (hm6 ▸ he.loadRO) (hm6 ▸ he.loadRH) (hm6 ▸ he.loadTR) (hm6 ▸ hmulN ▸ hfmR) hscrInit
      ⟨fun i _ => by rw [hm6], fun i _ _ => by rw [hm6]⟩
      (fun _ => ⟨rfl, rfl, rfl⟩) (fun h => False.elim (by omega))
      (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl)
      hr6_10
      ((hreg6 11#5 (by decide) (by decide) (by decide) (by decide)).trans ((hreg5 11#5 (by decide) (by decide) (by decide) (by decide)).trans ((hreg4 11#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr3_11)))
      ((hreg6 12#5 (by decide) (by decide) (by decide) (by decide)).trans ((hreg5 12#5 (by decide) (by decide) (by decide) (by decide)).trans hr4_12))
      ((hreg6 13#5 (by decide) (by decide) (by decide) (by decide)).trans ((hreg5 13#5 (by decide) (by decide) (by decide) (by decide)).trans hr4_13))
      ((hreg6 14#5 (by decide) (by decide) (by decide) (by decide)).trans hr5_14)
      hr6_15 hr6_16 (by simpa [off8] using hr6_17)
      ((hreg6 20#5 (by decide) (by decide) (by decide) (by decide)).trans ((hr5_cal 20#5 (by decide) (by decide)).trans (he.calleeEq 20#5 (by decide) (by decide)).symm))
      ((hreg6 25#5 (by decide) (by decide) (by decide) (by decide)).trans ((hr5_cal 25#5 (by decide) (by decide)).trans (he.calleeEq 25#5 (by decide) (by decide)).symm))
      ((hreg6 26#5 (by decide) (by decide) (by decide) (by decide)).trans ((hr5_cal 26#5 (by decide) (by decide)).trans (he.calleeEq 26#5 (by decide) (by decide)).symm))
      ((hreg6 27#5 (by decide) (by decide) (by decide) (by decide)).trans ((hr5_cal 27#5 (by decide) (by decide)).trans (he.calleeEq 27#5 (by decide) (by decide)).symm))
      hr6_d0 hr6_d1 hr6_d2
      ((hv6 8#5 (by decide) (by decide) (by decide)).trans hr5_d8)
      ((hv6 9#5 (by decide) (by decide) (by decide)).trans hr5_d9)
  have hSr07 := hSr06.trans hSr7
  have hsp07 : r7.sp = r.sp := hsp7.trans hsp06
  have hr7_9 : r7.regs.read 9#5 = p.rev :=
    (h7cal 9#5 (.inl rfl)).trans ((hreg6 9#5 (by decide) (by decide) (by decide) (by decide)).trans (hr5_9.trans h9L2))
  have hr7_cal : ∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat ≤ 30 → r7.regs.read j = r.regs.read j := fun j h1 h2 =>
    (h7cal j (.inr ⟨h1, h2⟩)).trans ((hreg6 j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)).trans (hr5_cal j h1 h2))
  rcases hres7 with hfb | ⟨hpc7, bo, ro, resFwdF, tmpF, hSeqR, hagr7⟩
  · -- Post-write fallback! `orig_indirect_overwrites_scratch` proves exact recovery at `0xa3bd74`!
    have hpi0 : transposePerm lines L 0 = 0 := by simp [transposePerm]
    have h10_0 : l2.regs.read 10#5 = 0#64 := by rw [h10L2, hmemL2, h9L2]; simpa [off8, hpi0] using hrevL 0 (by omega)
    have hscrL : MemModScratch Z p (lines * L) l2.mem r7.mem := by
      rw [hmemL2]; exact memModScratch_trans (memModScratch_of_memZ he.memZ) hscr7
    obtain ⟨g, runG, hObs⟩ := orig_indirect_overwrites_scratch hL hlines hn32' hgn l2 r7 f
      (by rw [hmemL2]; exact hrevL) hpcL2 hfb hliveL2 hrun7 (hspL2.trans (he.spEq.trans hsp07.symm))
      (hmemL2.symm ▸ he.loadL) (hmemL2.symm ▸ he.loadTL) hldH7 hldT7 hldO7 (hmemL2.symm ▸ hfmLn) hfm7 hscrL
      h9L2 h10_0
      (hL2r 20#5 (by decide) (by decide)) (hL2r 22#5 (by decide) (by decide)) (hL2r 23#5 (by decide) (by decide))
      (by rw [hL2r 24#5 (by decide) (by decide), hmulN]; exact BitVec.eq_of_toNat_eq (by simp [n]))
      (hL2r 25#5 (by decide) (by decide)) (hL2r 26#5 (by decide) (by decide)) (hL2r 27#5 (by decide) (by decide))
      hr7_9
      (fun j h1 h2 => (hL2r j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)).trans ((he.calleeEq j h1 h2).trans (hr7_cal j h1 h2).symm))
      (by simp only [State.readVReg64, State.readVReg128, hvL2]; exact h7d8.symm)
      (by simp only [State.readVReg64, State.readVReg128, hvL2]; exact h7d9.symm)
      runL2 hfExit
    exact ⟨g, steps_trans_run hSr07 runG, hObs⟩
  · -- Fast-path completion! Step `0x1f01444: b 0xa3bd74` and connect to `orig_indirect_run` on `l2`!
    have i444 : (solveIndirectOptCode.fetch 0x1f01444#64).bind Arm64.decode = some (.b (0xa3bd74#64 - 0x1f01444#64)) := rfl
    let g : State := { r7 with pc := 0xa3bd74#64 }
    have stG : HwS r7 g := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i444
      apply hwStep_b_to hrun7; rw [hpc7]; exact fetchMem_of_loaded hldO7 hf hd
    have hrunG : Core.Run HwS (InD DR) r g :=
      steps_trans_run (hSr07.trans (.step ⟨memDR_of 0x1f01444#64 hpc7 (by decide), hrun7⟩ stG (.refl _)))
        (.done (fun h => absurd h.1 (by show ¬ DR.mem 0xa3bd74#64; decide)))
    -- Run `orig_indirect_run` on `l2` and compare with `(resFwdF, tmpF)`!
    let π := transposePerm lines L
    have hpi0 : π 0 = 0 := by simp [π, transposePerm]
    have h10_0 : l2.regs.read 10#5 = 0#64 := by rw [h10L2, hmemL2, h9L2]; simpa [off8, transposePerm, p] using hrevL 0 (by omega)
    have hArrC := seqFwd_arr_congr (arrOfMem a b p l.mem) (arrOfMem a b p r.mem) π (lines * L)
      (fun _ => 0#64) (fun _ => 0#64) rfl rfl
      (fun t ht => he.memZ.read64 (fun k hk => (hfmLn.missZ _ (transposePerm_lt lines L t (by omega) ht) k hk).2.2.1))
      (fun t ht => he.memZ.read64 (fun k hk => (hfmLn.missZ _ (transposePerm_lt lines L t (by omega) ht) k hk).2.2.2.1))
      (fun t ht => he.memZ.read64 (fun k hk => (hfmLn.missZ _ (transposePerm_lt lines L t (by omega) ht) k hk).2.2.2.2.1))
      (fun t ht => he.memZ.read64 (fun k hk => (hfmLn.missZ _ (transposePerm_lt lines L t (by omega) ht) k hk).2.2.2.2.2.1))
    have hInd := seqFwd_indep (arrOfMem a b p r.mem) π (lines * L) (by omega)
      (fun a' b' ha' hb' => transposePerm_inj lines L a' b' (by omega) ha' hb') res0 tmp0 (fun _ => 0#64) (fun _ => 0#64)
    rw [hSeqR] at hInd
    cases hSeqZ : seqFwd (arrOfMem a b p r.mem) π (lines * L) (fun _ => 0#64) (fun _ => 0#64) with
    | none => rw [hSeqZ] at hInd; exact absurd hInd id
    | some oZ =>
      rcases oZ with ⟨bZ, rZ, resZ, tmpZ⟩
      rw [hSeqZ] at hInd; rcases hInd with ⟨_, _, hResZEq, hTmpZEq⟩
      have hOrigL := orig_indirect_run (D := DL) (c := solveIndirectOrigCode) (Z := Z)
        (x22 := l.regs.read 22#5) (x23 := l.regs.read 23#5) origIndirect_dec
        (fun a' h1 h2 => memDL_orig h1 h2) (fun a' h1 h2 => memDL_tail h1 h2)
        hL hlines hn32' hgn (by rw [hmemL2]; exact hrevL) hpcL2 hliveL2
        (hmemL2.symm ▸ he.loadL) (hmemL2.symm ▸ he.loadTL) (hmemL2.symm ▸ hfmLn)
        h9L2 h10_0
        (hL2r 20#5 (by decide) (by decide)) (hL2r 22#5 (by decide) (by decide)) (hL2r 23#5 (by decide) (by decide))
        (by rw [hL2r 24#5 (by decide) (by decide), hmulN]; exact BitVec.eq_of_toNat_eq (by simp [n]))
        (hL2r 25#5 (by decide) (by decide)) (hL2r 26#5 (by decide) (by decide)) (hL2r 27#5 (by decide) (by decide))
      dsimp only at hOrigL
      rw [hmemL2, show l2.readVReg64 9#5 = a by simp only [State.readVReg64, State.readVReg128, hvL2, a],
          show l2.readVReg64 8#5 = b by simp only [State.readVReg64, State.readVReg128, hvL2, b],
          hArrC, hSeqZ] at hOrigL
      obtain ⟨fOk, hStOk, hpcOk, hrunOk, hspOk, hmatchOk, hcalOk, hd8Ok, hd9Ok⟩ := hOrigL
      have hRest := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) hStOk runL2
      have hfEq : f = fOk := run_end_of_not_mem hRest (by rw [hpcOk]; show ¬ DL.mem 0xa3bd74#64; decide)
      subst hfEq
      have hBwdCongr : ∀ i < lines * L,
          bwdSweep π tmpZ (lines * L - 1) (lines * L - 1) resZ i =
          bwdSweep π tmpF (lines * L - 1) (lines * L - 1) resFwdF i := fun i hi => by
        obtain ⟨htLt, htEq⟩ := transposePerm_surj lines L i (by omega) (by omega) hi
        rw [← htEq]
        exact bwdSweep_congr π tmpZ tmpF (lines * L - 1) (lines * L - 1) (by omega)
          (fun a' b' _ ha2 _ hb2 => transposePerm_inj lines L a' b' (by omega) (by omega) (by omega))
          resZ resFwdF
          (fun t ht1 ht2 => (hTmpZEq t (by omega) (by omega)).symm)
          (fun t _ ht2 => (hResZEq t (by omega)).symm)
          ((i % lines) * L + i / lines) (by rw [Nat.sub_self]; exact Nat.zero_le _) (Nat.le_sub_one_of_lt htLt)
      have hmatchG : MemMatchesMaps Z p (lines * L) r.mem g.mem
          (bwdSweep π tmpZ (lines * L - 1) (lines * L - 1) resZ) tmpZ := {
        resEq := fun i hi => by rw [show g.mem = r7.mem from rfl, hagr7.resEq i hi, hBwdCongr i hi]
        tmpEq := fun i h1 h2 => by rw [show g.mem = r7.mem from rfl, hagr7.tmpEq i h1 h2, ← hTmpZEq i h1 h2]
        frame := fun addr ha hnr hnt => hscr7 addr ha hnr hnt }
      refine ⟨g, hrunG, hpcOk, rfl, hrunOk, hrun7,
        (hspOk.trans hspL2).trans (he.spEq.trans hsp07.symm),
        memMatchesMaps_memZ (hmemL2 ▸ hmatchOk) hmatchG (memModScratch_of_memZ he.memZ),
        fun j ⟨h1, h2⟩ => (hcalOk j h1 h2).trans ((hL2r j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)).trans ((he.calleeEq j h1 h2).trans (hr7_cal j h1 h2).symm)),
        hd8Ok.trans (by simp only [State.readVReg64, State.readVReg128]; exact h7d8.symm),
        hd9Ok.trans (by simp only [State.readVReg64, State.readVReg128]; exact h7d9.symm)⟩

/-- Strengthened entry relation requiring normal (non-exception, non-faulting) return at `0xa3bd74`.
    Explicitly excludes zero-pivot exception exits (`0xa3ba80`, `0xa3be4c`). -/
def SafeEntryRel (Z : Word → Prop) (l r : State) : Prop :=
  EntryRel Z l r ∧ ∀ f, Core.Run HwS (InD DL) l f → f.pc = 0xa3bd74#64 ∧ f.status = .Running

/-- **Standard NoCompiler Region Contract** for `TripleBandLinearOp::solve_splitting` Indirect. -/
def thomasIndirectContract (Z : Word → Prop) : Core.RegionContract State where
  Rin l r := SafeEntryRel Z l r
  Rout _ _ l r := ExitObs Z l r

/-- **Standard NoCompiler `Core.RelSim`** for `TripleBandLinearOp::solve_splitting` Indirect. -/
theorem thomasIndirect_relSim (Z : Word → Prop) (l0 r0 : State) :
    Core.RelSim HwS HwS (InD DL) (InD DR)
      (relSimInv (InD DL) (InD DR) (SafeEntryRel Z) (fun _ _ => ExitObs Z) l0 r0)
      (ExitObs Z) :=
  relSim_of_run_match
    (fun _ _ h => ⟨⟨memDL_of 0xa3b968#64 h.1.pcL (by decide), h.1.liveL⟩,
                   ⟨memDR_of 0xa3b968#64 h.1.pcR (by decide), h.1.liveR⟩⟩)
    (fun l r f h runL => thomasIndirect_match_run l r f h.1 runL (h.2 f runL).1 (h.2 f runL).2)
    l0 r0

/-- **Standard NoCompiler `Core.RegionRefines`** for `TripleBandLinearOp::solve_splitting` Indirect. -/
theorem thomasIndirect_regionRefines (Z : Word → Prop) :
    Core.RegionRefines HwS HwS (InD DL) (InD DR) (thomasIndirectContract Z) :=
  regionRefines_of_run_match (hwStep_det Arm64.noSyscalls (InD DR))
    (fun _ _ h => ⟨⟨memDL_of 0xa3b968#64 h.1.pcL (by decide), h.1.liveL⟩,
                   ⟨memDR_of 0xa3b968#64 h.1.pcR (by decide), h.1.liveR⟩⟩)
    (fun l r f h runL => thomasIndirect_match_run l r f h.1 runL (h.2 f runL).1 (h.2 f runL).2)

/-- **Standard NoCompiler `Core.PartialEquiv`** for `TripleBandLinearOp::solve_splitting` Indirect. -/
theorem thomasIndirect_partialEquiv (Z : Word → Prop) (l0 r0 : State) (h0 : SafeEntryRel Z l0 r0) :
    Core.PartialEquiv HwS (InD DL) HwS (InD DR)
      (fun _ => l0) (fun _ => r0) (fun _ => True) (fun _ => ExitObs Z) :=
  (thomasIndirect_regionRefines Z l0 r0 h0).1

/-- **Standard NoCompiler `Core.CondTotalRefine`** for `TripleBandLinearOp::solve_splitting` Indirect. -/
theorem thomasIndirect_condTotalRefine (Z : Word → Prop) (l0 r0 : State) (h0 : SafeEntryRel Z l0 r0) :
    Core.CondTotalRefine HwS HwS (InD DL) (InD DR) (ExitObs Z) l0 r0 :=
  (thomasIndirect_relSim Z l0 r0).condTotalRefine (hwStep_det Arm64.noSyscalls (InD DR)) (.inl ⟨rfl, rfl, h0⟩)

#print axioms thomasIndirect_regionRefines
#print axioms thomasIndirect_partialEquiv
#print axioms thomasIndirect_condTotalRefine
#print axioms orig_indirect_overwrites_scratch

end QuantLib.ThomasIndirectEquiv
