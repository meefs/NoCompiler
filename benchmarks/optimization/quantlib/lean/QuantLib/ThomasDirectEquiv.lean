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
# Standard NoCompiler Machine-Code Equivalence & Refinement Proof for `TripleBandLinearOp::solve_splitting` (Direct, 4-Way Thomas)

Proves NoCompiler's **standard** binary equivalence and refinement theorems
(`Core.RelSim`, `Core.RegionRefines`, `Core.PartialEquiv`, `Core.CondTotalRefine`)
directly over the actual decoded ELF machine-code slices in `QuantLib.Code`
(`solveDirectOrigCode`, `solveDirectHookCode`, `solveDirectOptCode`) under
NoCompiler's standard AArch64 semantics (`NoCompiler.ISA.AArch64.HwStep` / `HwS`).

## Verification Scope & Contract
- **Normal-return refinement**: `SafeEntryRel` scopes to runs where the original
  solver terminates normally at `0xa3bd74` (excluding zero-pivot exception throws
  at `0xa3bdb0` and `0xa3bee4`).
- **Mid-sweep & post-sweep fallback exactness (`orig_direct_overwrites_scratch`)**:
  Whenever `nc_solve_direct` takes `.Ldir_fb` (`0x1f00e8c`) after writing intermediate
  values to `result[0..n-1]` and/or `temp_[1..n-1]`, all 9 `CHECK_DISJOINT` guards
  have already passed, so inputs `(rhs, lower, diag, upper)` and `temp_[0]` are
  untouched, and re-running the original sequential loop at `0xa3bc88` completely
  overwrites every `result[0..n-1]` and `temp_[1..n-1]` to bit-exact parity with
  the unpatched binary.
- **Observable state**: Matches NoCompiler's `Rel.Obs.Eq` conventions: `pc`, `status`,
  `sp`, all callee-saved / live-out registers (`x19..x30`, `d8`, `d9`), and every
  memory byte outside code zone `Z` (`MemZ Z`, including both `result` and `temp_`).
  `FPSR` sticky exception flags and caller-saved scratch registers (`x0..x18`,
  `d0..d7`, `d16..d31`) are excluded.
-/
namespace QuantLib.ThomasDirectEquiv

open NoCompiler NoCompiler.Core NoCompiler.ISA.AArch64 Arm64
open QuantLib.Code QuantLib.IEEE QuantLib.Guards QuantLib.Thomas QuantLib.Steps

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

private theorem fpFma64_eq_fp3Op (acc a b : Word) :
    fpFma64 acc a b = (fp3Op fpFormat64 false false a b acc).1 := rfl

private theorem thomasInit_none {a b d0 r0 : Word}
    (hz : (evalFpCmp64 false (fp3Op fpFormat64 false false a d0 b).1 0#64).z = true) :
    thomasInit a b d0 r0 = none := by
  unfold thomasInit; simp only [hz, ↓reduceIte]

private theorem thomasInit_some {a b d0 r0 : Word}
    (hz : (evalFpCmp64 false (fp3Op fpFormat64 false false a d0 b).1 0#64).z = false) :
    thomasInit a b d0 r0 =
      let denom := (fp3Op fpFormat64 false false a d0 b).1
      let beta := fpDiv64 one64 denom
      some (beta, fpMul64 beta r0) := by
  unfold thomasInit; simp only [hz, Bool.false_eq_true, ↓reduceIte]

private theorem thomasFwdStep_none {a b uP lC dC rC beta prevR : Word}
    (hz : (evalFpCmp64 false (fp3Op fpFormat64 false false a (fp3Op fpFormat64 false true (fpMul64 beta (fpMul64 uP a)) lC dC).1 b).1 0#64).z = true) :
    thomasFwdStep a b uP lC dC rC beta prevR = none := by
  unfold thomasFwdStep; simp only [hz, ↓reduceIte]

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

/-! ## 1. Domains, Observations, Memory Model, and Bit-Exact Helpers -/

/-- Original direct Thomas region (`0xa3bc84..0xa3bd74`, 60 words). -/
def DL : Dom := [(0xa3bc84#64, 0xf0)]

/-- Patched direct Thomas region: hooked original + placed `nc_solve_direct` (`0x1f00920..0x1f00ea0`). -/
def DR : Dom := [(0xa3bc84#64, 0xf0), (0x1f00920#64, 0x580)]

private theorem memDL_of {s : State} (a : Word) (h : s.pc = a) (ha : DL.mem a) : DL.mem s.pc := h ▸ ha
private theorem memDR_of {s : State} (a : Word) (h : s.pc = a) (ha : DR.mem a) : DR.mem s.pc := h ▸ ha

private theorem memDL_range {a : Word} (h1 : a.toNat ≥ 0xa3bc84) (h2 : a.toNat < 0xa3bd74) : DL.mem a := by
  unfold DL Machine.Dom.mem; simp only [List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq]
  have hsub : (a - 0xa3bc84#64).toNat = a.toNat - 0xa3bc84 := by rw [BitVec.toNat_sub]; simp; omega
  omega

private theorem memDR_orig {a : Word} (h1 : a.toNat ≥ 0xa3bc84) (h2 : a.toNat < 0xa3bd74) : DR.mem a := by
  unfold DR Machine.Dom.mem; simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
  left
  have hsub : (a - 0xa3bc84#64).toNat = a.toNat - 0xa3bc84 := by rw [BitVec.toNat_sub]; simp; omega
  omega

private theorem memDR_opt {a : Word} (h1 : a.toNat ≥ 0x1f00920) (h2 : a.toNat < 0x1f00ea0) : DR.mem a := by
  unfold DR Machine.Dom.mem; simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
  right
  have hsub : (a - 0x1f00920#64).toNat = a.toNat - 0x1f00920 := by rw [BitVec.toNat_sub]; simp; omega
  omega

private theorem vread64_write_eq (vf : VRegFile) (r : BitVec 5) (v : Word) :
    ((vf.write r (v.zeroExtend 128)).read r).truncate 64 = v := by
  simp [VRegFile.read, VRegFile.write]

private theorem vread64_write_ne (vf : VRegFile) {r1 r2 : BitVec 5} (h : r2 ≠ r1) (v : BitVec 128) :
    ((vf.write r1 v).read r2).truncate 64 = (vf.read r2).truncate 64 := by
  simp [VRegFile.read, VRegFile.write, h]

private theorem condNE_sub_eq (a b : Word) :
    ConditionHolds .NE (AddWithCarry64 a (~~~b) true).2 = (a != b) := by
  unfold ConditionHolds AddWithCarry64; dsimp only; bv_decide

private theorem condCC_sub_eq (a b : Word) :
    ConditionHolds .CC (AddWithCarry64 a (~~~b) true).2 = decide (a < b) := by
  unfold ConditionHolds AddWithCarry64; dsimp only; bv_decide

private theorem condHI_sub_eq (a b : Word) :
    ConditionHolds .HI (AddWithCarry64 a (~~~b) true).2 = decide (b < a) := by
  unfold ConditionHolds AddWithCarry64; dsimp only; bv_decide

private theorem condLS_sub_eq (a b : Word) :
    ConditionHolds .LS (AddWithCarry64 a (~~~b) true).2 = decide (a ≤ b) := by
  unfold ConditionHolds AddWithCarry64; dsimp only; bv_decide

private theorem ofNat_shl3 (k : Nat) (hk : 8 * k < 2 ^ 64) :
    BitVec.ofNat 64 k <<< 3 = off8 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [off8, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk]
  have : k * 2 ^ 3 = 8 * k := by omega
  rw [this, Nat.mod_eq_of_lt hk]

private theorem ofNat_shl4 (k : Nat) (hk : 16 * k < 2 ^ 64) :
    BitVec.ofNat 64 k <<< 4 = off8 (2 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [off8, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * (2 * k) < 2 ^ 64)]
  have : k * 2 ^ 4 = 8 * (2 * k) := by omega
  rw [this, Nat.mod_eq_of_lt (by omega : 8 * (2 * k) < 2 ^ 64)]

private theorem ofNat_lsr2 (q : Nat) (hq : 4 * q < 2 ^ 64) :
    BitVec.ofNat 64 (4 * q) >>> 2 = BitVec.ofNat 64 q := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64)]; omega

private theorem off8_add8 (i : Nat) : off8 i + 8#64 = off8 (i + 1) := by
  simp only [off8, show 8 * (i + 1) = 8 * i + 8 by omega, BitVec.ofNat_add]

private theorem off8_sub8 {i : Nat} (hi : 1 ≤ i) : off8 i - 8#64 = off8 (i - 1) := by
  have h1 : off8 (i - 1) + 8#64 = off8 i := by rw [off8_add8, Nat.sub_add_cancel hi]
  rw [← h1]; bv_decide

private theorem off8_add_off8 (a b : Nat) : off8 a + off8 b = off8 (a + b) := by
  simp only [off8, show 8 * (a + b) = 8 * a + 8 * b by omega, BitVec.ofNat_add]

private theorem addr_off8_succ (base : Word) (i : Nat) :
    base + off8 (i + 1) = base + off8 i + 8#64 := by
  rw [← off8_add8, BitVec.add_assoc]

private theorem w32_add1_ofNat (i : Nat) (hi : i + 1 < 2 ^ 32) :
    ((BitVec.ofNat 64 i).truncate 32 + 1#32).zeroExtend 64 = BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]

private theorem read8_eq_of_read64_eq_bv
    (b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 8)
    (h : b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0 =
         c7 ++ c6 ++ c5 ++ c4 ++ c3 ++ c2 ++ c1 ++ c0) :
    b0 = c0 ∧ b1 = c1 ∧ b2 = c2 ∧ b3 = c3 ∧ b4 = c4 ∧ b5 = c5 ∧ b6 = c6 ∧ b7 = c7 := by
  refine ⟨by bv_decide, by bv_decide, by bv_decide, by bv_decide,
          by bv_decide, by bv_decide, by bv_decide, by bv_decide⟩

private theorem read8_eq_of_read64_eq {m1 m2 : Memory} {a : Word}
    (h : m1.read64 a = m2.read64 a) :
    ∀ k < 8, m1.read8 (a + BitVec.ofNat 64 k) = m2.read8 (a + BitVec.ofNat 64 k) := by
  unfold Memory.read64 at h
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := read8_eq_of_read64_eq_bv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  intro k hk
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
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

/-! ### Live Pointers, Guard Conjunction, Observable Exit, and Scratch-Overwrite Model -/

structure DirectPtrs where
  res : Word
  tmp : Word
  r   : Word
  l   : Word
  d   : Word
  u   : Word

/-- Exact conjunction of the 9 `CHECK_DISJOINT` guards in `nc_solve_direct` (`0x1f00954..0x1f00a70`). -/
def directGuards (p : DirectPtrs) (n : Nat) : Bool :=
  let len := BitVec.ofNat 64 (8 * n)
  checkDisjointPasses p.res len p.tmp len &&
  checkDisjointPasses p.res len p.r   len &&
  checkDisjointPasses p.res len p.l   len &&
  checkDisjointPasses p.res len p.d   len &&
  checkDisjointPasses p.res len p.u   len &&
  checkDisjointPasses p.tmp len p.r   len &&
  checkDisjointPasses p.tmp len p.l   len &&
  checkDisjointPasses p.tmp len p.d   len &&
  checkDisjointPasses p.tmp len p.u   len

/-- Observable exit agreement at `0xa3bd74` (normal return). -/
def ExitObs (Z : Word → Prop) (l r : State) : Prop :=
  l.pc = 0xa3bd74#64 ∧ r.pc = 0xa3bd74#64 ∧
  l.status = .Running ∧ r.status = .Running ∧
  l.sp = r.sp ∧ MemZ Z l.mem r.mem ∧
  (∀ j : BitVec 5, (19 ≤ j.toNat ∧ j.toNat ≤ 30) → l.regs.read j = r.regs.read j) ∧
  l.readVReg64 8#5 = r.readVReg64 8#5 ∧
  l.readVReg64 9#5 = r.readVReg64 9#5

/-- Pure `ThomasArrays` snapshot extracted from memory `m`. -/
def arrOfMem (a b : Word) (p : DirectPtrs) (m : Memory) : ThomasArrays where
  a := a
  b := b
  r := fun i => m.read64 (p.r + off8 i)
  l := fun i => m.read64 (p.l + off8 i)
  d := fun i => m.read64 (p.d + off8 i)
  u := fun i => m.read64 (p.u + off8 i)

/-- Memory `m` has readable inputs `(r, l, d, u)` on `[0, n)`, readable/writable `res` on `[0, n)`,
    readable/writable `tmp` on `[1, n)`, readable pointer slots `[x23]` and `[x22 + 64]`,
    and all accessed addresses lie outside code zone `Z`. -/
structure DirectFastMemOk (Z : Word → Prop) (x22 x23 : Word) (p : DirectPtrs) (n : Nat) (m : Memory) : Prop where
  rdPtrR   : m.canRead x23 8 = true
  valPtrR  : m.read64 x23 = p.r
  rdPtrTmp : m.canRead (x22 + 64#64) 8 = true
  valPtrTmp : m.read64 (x22 + 64#64) = p.tmp
  disjPtrRRes : ∀ i < n, Disjoint8 (p.res + off8 i) x23
  disjPtrRTmp : ∀ i < n, Disjoint8 (p.tmp + off8 i) x23
  disjPtrTRes : ∀ i < n, Disjoint8 (p.res + off8 i) (x22 + 64#64)
  disjPtrTTmp : ∀ i < n, Disjoint8 (p.tmp + off8 i) (x22 + 64#64)
  rdR   : ∀ i < n, m.canRead (p.r + off8 i) 8 = true
  rdL   : ∀ i < n, m.canRead (p.l + off8 i) 8 = true
  rdD   : ∀ i < n, m.canRead (p.d + off8 i) 8 = true
  rdU   : ∀ i < n, m.canRead (p.u + off8 i) 8 = true
  rdRes : ∀ i < n, m.canRead (p.res + off8 i) 8 = true
  wrRes : ∀ i < n, m.canWrite (p.res + off8 i) 8 = true
  rdTmp : ∀ i, 1 ≤ i → i < n → m.canRead (p.tmp + off8 i) 8 = true
  wrTmp : ∀ i, 1 ≤ i → i < n → m.canWrite (p.tmp + off8 i) 8 = true
  missZ : ∀ i < n, ∀ k < 8,
    ¬ Z (p.res + off8 i + BitVec.ofNat 64 k) ∧ ¬ Z (p.tmp + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.r + off8 i + BitVec.ofNat 64 k) ∧ ¬ Z (p.l + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.d + off8 i + BitVec.ofNat 64 k) ∧ ¬ Z (p.u + off8 i + BitVec.ofNat 64 k)
  missZPtr : ∀ k < 8, ¬ Z (x23 + BitVec.ofNat 64 k) ∧ ¬ Z (x22 + 64#64 + BitVec.ofNat 64 k)

/-- Writing to `res[i]` or `tmp[i]` (`i < n`) preserves `DirectFastMemOk`. -/
private theorem DirectFastMemOk.writeRes {Z : Word → Prop} {x22 x23 : Word} {p : DirectPtrs} {n : Nat} {m : Memory}
    (h : DirectFastMemOk Z x22 x23 p n m) {i : Nat} (hi : i < n) (v : Word) :
    DirectFastMemOk Z x22 x23 p n (m.write64 (p.res + off8 i) v) := {
  rdPtrR := canRead_write64 h.rdPtrR
  valPtrR := by rw [read64_write64_disjoint m (h.disjPtrRRes i hi), h.valPtrR]
  rdPtrTmp := canRead_write64 h.rdPtrTmp
  valPtrTmp := by rw [read64_write64_disjoint m (h.disjPtrTRes i hi), h.valPtrTmp]
  disjPtrRRes := h.disjPtrRRes, disjPtrRTmp := h.disjPtrRTmp
  disjPtrTRes := h.disjPtrTRes, disjPtrTTmp := h.disjPtrTTmp
  rdR := fun j hj => canRead_write64 (h.rdR j hj)
  rdL := fun j hj => canRead_write64 (h.rdL j hj)
  rdD := fun j hj => canRead_write64 (h.rdD j hj)
  rdU := fun j hj => canRead_write64 (h.rdU j hj)
  rdRes := fun j hj => canRead_write64 (h.rdRes j hj)
  wrRes := fun j hj => canWrite_write64 (h.wrRes j hj)
  rdTmp := fun j h1 h2 => canRead_write64 (h.rdTmp j h1 h2)
  wrTmp := fun j h1 h2 => canWrite_write64 (h.wrTmp j h1 h2)
  missZ := h.missZ, missZPtr := h.missZPtr }

private theorem DirectFastMemOk.writeTmp {Z : Word → Prop} {x22 x23 : Word} {p : DirectPtrs} {n : Nat} {m : Memory}
    (h : DirectFastMemOk Z x22 x23 p n m) {i : Nat} (hi : i < n) (v : Word) :
    DirectFastMemOk Z x22 x23 p n (m.write64 (p.tmp + off8 i) v) := {
  rdPtrR := canRead_write64 h.rdPtrR
  valPtrR := by rw [read64_write64_disjoint m (h.disjPtrRTmp i hi), h.valPtrR]
  rdPtrTmp := canRead_write64 h.rdPtrTmp
  valPtrTmp := by rw [read64_write64_disjoint m (h.disjPtrTTmp i hi), h.valPtrTmp]
  disjPtrRRes := h.disjPtrRRes, disjPtrRTmp := h.disjPtrRTmp
  disjPtrTRes := h.disjPtrTRes, disjPtrTTmp := h.disjPtrTTmp
  rdR := fun j hj => canRead_write64 (h.rdR j hj)
  rdL := fun j hj => canRead_write64 (h.rdL j hj)
  rdD := fun j hj => canRead_write64 (h.rdD j hj)
  rdU := fun j hj => canRead_write64 (h.rdU j hj)
  rdRes := fun j hj => canRead_write64 (h.rdRes j hj)
  wrRes := fun j hj => canWrite_write64 (h.wrRes j hj)
  rdTmp := fun j h1 h2 => canRead_write64 (h.rdTmp j h1 h2)
  wrTmp := fun j h1 h2 => canWrite_write64 (h.wrTmp j h1 h2)
  missZ := h.missZ, missZPtr := h.missZPtr }

/-- Memory `m` agrees with `m0` everywhere outside `Z ∪ res[0..n-1] ∪ tmp[1..n-1]`. -/
def MemModScratch (Z : Word → Prop) (p : DirectPtrs) (n : Nat) (m0 m : Memory) : Prop :=
  ∀ a : Word, ¬ Z a →
    (∀ i < n, ∀ k < 8, a ≠ p.res + off8 i + BitVec.ofNat 64 k) →
    (∀ i, 1 ≤ i → i < n → ∀ k < 8, a ≠ p.tmp + off8 i + BitVec.ofNat 64 k) →
    m.read8 a = m0.read8 a

private theorem memModScratch_refl (Z : Word → Prop) (p : DirectPtrs) (n : Nat) (m : Memory) :
    MemModScratch Z p n m m := fun _ _ _ _ => rfl

private theorem memModScratch_of_memZ {Z : Word → Prop} {p : DirectPtrs} {n : Nat} {m0 m : Memory}
    (h : MemZ Z m0 m) : MemModScratch Z p n m0 m := fun a ha _ _ => (h a ha).symm

private theorem memModScratch_trans {Z : Word → Prop} {p : DirectPtrs} {n : Nat} {m0 m1 m2 : Memory}
    (h1 : MemModScratch Z p n m0 m1) (h2 : MemModScratch Z p n m1 m2) : MemModScratch Z p n m0 m2 :=
  fun a ha hr ht => (h2 a ha hr ht).trans (h1 a ha hr ht)

private theorem memModScratch_writeRes {Z : Word → Prop} {p : DirectPtrs} {n : Nat} {m0 m : Memory}
    (h : MemModScratch Z p n m0 m) {i : Nat} (hi : i < n) (v : Word) :
    MemModScratch Z p n m0 (m.write64 (p.res + off8 i) v) := fun a ha hr ht => by
  rw [read8_write64_disjoint m v (fun k hk => hr i hi k hk)]
  exact h a ha hr ht

private theorem memModScratch_writeTmp {Z : Word → Prop} {p : DirectPtrs} {n : Nat} {m0 m : Memory}
    (h : MemModScratch Z p n m0 m) {i : Nat} (h1 : 1 ≤ i) (hi : i < n) (v : Word) :
    MemModScratch Z p n m0 (m.write64 (p.tmp + off8 i) v) := fun a ha hr ht => by
  rw [read8_write64_disjoint m v (fun k hk => ht i h1 hi k hk)]
  exact h a ha hr ht

/-- Under `directGuards p n = true`, `MemModScratch Z p n m0 m` preserves `arrOfMem` and pointer slots! -/
private theorem arrOfMem_eq_of_scratch {Z : Word → Prop} {x22 x23 : Word} {p : DirectPtrs} {n : Nat}
    {m0 m : Memory} (hn64 : 8 * n < 2 ^ 64) (hg : directGuards p n = true)
    (hfm : DirectFastMemOk Z x22 x23 p n m0) (hs : MemModScratch Z p n m0 m) :
    (∀ i < n, m.read64 (p.r + off8 i) = m0.read64 (p.r + off8 i)) ∧
    (∀ i < n, m.read64 (p.l + off8 i) = m0.read64 (p.l + off8 i)) ∧
    (∀ i < n, m.read64 (p.d + off8 i) = m0.read64 (p.d + off8 i)) ∧
    (∀ i < n, m.read64 (p.u + off8 i) = m0.read64 (p.u + off8 i)) := by
  unfold directGuards at hg; simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨⟨⟨⟨⟨⟨⟨_, grr⟩, grl⟩, grd⟩, gru⟩, gtr⟩, gtl⟩, gtd⟩, gtu⟩
  have hEq : ∀ (arrPtr : Word),
      checkDisjointPasses p.res (BitVec.ofNat 64 (8 * n)) arrPtr (BitVec.ofNat 64 (8 * n)) = true →
      checkDisjointPasses p.tmp (BitVec.ofNat 64 (8 * n)) arrPtr (BitVec.ofNat 64 (8 * n)) = true →
      (∀ i < n, ∀ k < 8, ¬ Z (arrPtr + off8 i + BitVec.ofNat 64 k)) →
      ∀ i < n, m.read64 (arrPtr + off8 i) = m0.read64 (arrPtr + off8 i) := by
    intro arrPtr gRes gTmp hz i hi
    have h8 : ∀ k < 8, m.read8 (arrPtr + off8 i + BitVec.ofNat 64 k) = m0.read8 (arrPtr + off8 i + BitVec.ofNat 64 k) :=
      fun k hk => hs _ (hz i hi k hk)
        (fun j hj k' hk' heq => elem8_disjoint_of_ranges hn64 (checkDisjoint_sound _ _ _ _ gRes) hj hi k' k hk' hk heq.symm)
        (fun j _ hj k' hk' heq => elem8_disjoint_of_ranges hn64 (checkDisjoint_sound _ _ _ _ gTmp) hj hi k' k hk' hk heq.symm)
    unfold Memory.read64
    rw [h8 0 (by omega), h8 1 (by omega), h8 2 (by omega), h8 3 (by omega),
        h8 4 (by omega), h8 5 (by omega), h8 6 (by omega), h8 7 (by omega)]
  refine ⟨hEq p.r grr gtr (fun i hi k hk => (hfm.missZ i hi k hk).2.2.1),
          hEq p.l grl gtl (fun i hi k hk => (hfm.missZ i hi k hk).2.2.2.1),
          hEq p.d grd gtd (fun i hi k hk => (hfm.missZ i hi k hk).2.2.2.2.1),
          hEq p.u gru gtu (fun i hi k hk => (hfm.missZ i hi k hk).2.2.2.2.2)⟩

/-- `m` matches pure `(resMap, tmpMap)` on `res[0..n-1]` and `tmp[1..n-1]`, and agrees with `m0` outside them. -/
structure MemMatchesMaps (Z : Word → Prop) (p : DirectPtrs) (n : Nat)
    (m0 m : Memory) (resMap tmpMap : Nat → Word) : Prop where
  resEq : ∀ i < n, m.read64 (p.res + off8 i) = resMap i
  tmpEq : ∀ i, 1 ≤ i → i < n → m.read64 (p.tmp + off8 i) = tmpMap i
  frame : MemModScratch Z p n m0 m

/-- **Key Unifying Theorem**: If `mL` and `mR` match the SAME `(resMap, tmpMap)` on `res[0..n-1]`
    and `tmp[1..n-1]` and their base memories agree outside `Z ∪ res[0..n-1] ∪ tmp[1..n-1]`,
    then `mL` and `mR` are **100% bit-identical everywhere outside `Z`** (`MemZ Z mL mR`)!
    This single lemma proves BOTH fast-path exactness AND mid-sweep fallback overwrite exactness! -/
private theorem memMatchesMaps_memZ {Z : Word → Prop} {p : DirectPtrs} {n : Nat}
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

/-! ## 2. Exact Decoded Instructions for Original Direct Thomas (`0xa3bc88..0xa3bd70`) -/

private structure DirectOrigDec (c : Code) : Prop where
  ie60 : (c.fetch 0xa3bc88#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 0#5 false 8#5 9#5 1#5)
  ie64 : (c.fetch 0xa3bc8c#64).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 1#5 8#5)
  ie68 : (c.fetch 0xa3bc90#64).bind Arm64.decode = some (.bCond .EQ (0xa3bdb0#64 - 0xa3bc90#64))
  ie6c : (c.fetch 0xa3bc94#64).bind Arm64.decode = some (.fpImm 1#2 0x70#8 0#5)
  ie70 : (c.fetch 0xa3bc98#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 23#5) 0#64))
  ie74 : (c.fetch 0xa3bc9c#64).bind Arm64.decode = some (.addSubImm .W64 .SUBS .xzr (.gpr 24#5) 1#12 false)
  ie78 : (c.fetch 0xa3bca0#64).bind Arm64.decode = some (.fpDataProc2 1#2 1#5 1#4 0#5 1#5)
  ie7c : (c.fetch 0xa3bca4#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.Offset (.gpr 9#5) 0#64))
  ie80 : (c.fetch 0xa3bca8#64).bind Arm64.decode = some (.fpDataProc2 1#2 2#5 0#4 1#5 2#5)
  ie84 : (c.fetch 0xa3bcac#64).bind Arm64.decode = some (.strSimd .D64 2#5 (.Offset (.gpr 19#5) 0#64))
  ie88 : (c.fetch 0xa3bcb0#64).bind Arm64.decode = some (.bCond .LS (0xa3bd2c#64 - 0xa3bcb0#64))
  ie8c : (c.fetch 0xa3bcb4#64).bind Arm64.decode = some (.fpDataProc1 1#2 2#6 9#5 2#5)
  ie90 : (c.fetch 0xa3bcb8#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 10#5) .xzr .xzr .LSL 0)
  ie94 : (c.fetch 0xa3bcbc#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 22#5) 64#64))
  ie98 : (c.fetch 0xa3bcc0#64).bind Arm64.decode = some (.moveWide .W32 .MOVZ (.gpr 13#5) 1#16 0)
  ie9c : (c.fetch 0xa3bcc4#64).bind Arm64.decode = some (.ldrSimd .D64 3#5 (.RegOffset (.gpr 27#5) (.gpr 10#5) .UXTX 3))
  iea0 : (c.fetch 0xa3bcc8#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 12#5) (.gpr 13#5) 61 60)
  iea4 : (c.fetch 0xa3bccc#64).bind Arm64.decode = some (.fpDataProc2 1#2 9#5 0#4 3#5 3#5)
  iea8 : (c.fetch 0xa3bcd0#64).bind Arm64.decode = some (.fpDataProc2 1#2 3#5 0#4 1#5 1#5)
  ieac : (c.fetch 0xa3bcd4#64).bind Arm64.decode = some (.strSimd .D64 1#5 (.RegOffset (.gpr 8#5) (.gpr 12#5) .UXTX 0))
  ieb0 : (c.fetch 0xa3bcd8#64).bind Arm64.decode = some (.ldrSimd .D64 4#5 (.RegOffset (.gpr 26#5) (.gpr 12#5) .UXTX 0))
  ieb4 : (c.fetch 0xa3bcdc#64).bind Arm64.decode = some (.ldrSimd .D64 3#5 (.RegOffset (.gpr 25#5) (.gpr 12#5) .UXTX 0))
  ieb8 : (c.fetch 0xa3bce0#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 3#5 true 4#5 1#5 1#5)
  iebc : (c.fetch 0xa3bce4#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 1#5 false 8#5 9#5 1#5)
  iec0 : (c.fetch 0xa3bce8#64).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 1#5 8#5)
  iec4 : (c.fetch 0xa3bcec#64).bind Arm64.decode = some (.bCond .EQ (0xa3bee4#64 - 0xa3bcec#64))
  iec8 : (c.fetch 0xa3bcf0#64).bind Arm64.decode = some (.fpDataProc2 1#2 1#5 1#4 0#5 1#5)
  iecc : (c.fetch 0xa3bcf4#64).bind Arm64.decode = some (.ldrSimd .D64 4#5 (.RegOffset (.gpr 9#5) (.gpr 12#5) .UXTX 0))
  ied0 : (c.fetch 0xa3bcf8#64).bind Arm64.decode = some (.ldrSimd .D64 5#5 (.RegOffset (.gpr 19#5) (.gpr 10#5) .UXTX 3))
  ied4 : (c.fetch 0xa3bcfc#64).bind Arm64.decode = some (.fpDataProc2 1#2 2#5 0#4 3#5 3#5)
  ied8 : (c.fetch 0xa3bd00#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 11#5) .xzr (.gpr 13#5) .LSL 0)
  iedc : (c.fetch 0xa3bd04#64).bind Arm64.decode = some (.addSubImm .W32 .ADD (.gpr 13#5) (.gpr 11#5) 1#12 false)
  iee0 : (c.fetch 0xa3bd08#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 10#5) .xzr (.gpr 11#5) .LSL 0)
  iee4 : (c.fetch 0xa3bd0c#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 24#5) (.gpr 13#5) .LSL 0)
  iee8 : (c.fetch 0xa3bd10#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 5#5 false 4#5 3#5 3#5)
  ieec : (c.fetch 0xa3bd14#64).bind Arm64.decode = some (.fpDataProc2 1#2 3#5 0#4 1#5 3#5)
  ief0 : (c.fetch 0xa3bd18#64).bind Arm64.decode = some (.strSimd .D64 3#5 (.RegOffset (.gpr 19#5) (.gpr 12#5) .UXTX 0))
  ief4 : (c.fetch 0xa3bd1c#64).bind Arm64.decode = some (.bCond .HI (0xa3bcc4#64 - 0xa3bd1c#64))
  ief8 : (c.fetch 0xa3bd20#64).bind Arm64.decode = some (.addSubImm .W64 .SUBS (.gpr 9#5) (.gpr 24#5) 2#12 false)
  iefc : (c.fetch 0xa3bd24#64).bind Arm64.decode = some (.bCond .NE (0xa3bd34#64 - 0xa3bd24#64))
  if00 : (c.fetch 0xa3bd28#64).bind Arm64.decode = some (.b (0xa3bd58#64 - 0xa3bd28#64))
  if04 : (c.fetch 0xa3bd2c#64).bind Arm64.decode = some (.addSubImm .W64 .SUB (.gpr 9#5) (.gpr 24#5) 2#12 false)
  if08 : (c.fetch 0xa3bd30#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 22#5) 64#64))
  if0c : (c.fetch 0xa3bd34#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 10#5) (.gpr 9#5) 61 60)
  if10 : (c.fetch 0xa3bd38#64).bind Arm64.decode = some (.addSubImm .W64 .SUBS (.gpr 9#5) (.gpr 9#5) 1#12 false)
  if14 : (c.fetch 0xa3bd3c#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 11#5) (.gpr 8#5) (.gpr 10#5) .LSL 0)
  if18 : (c.fetch 0xa3bd40#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 10#5) (.gpr 19#5) (.gpr 10#5) .LSL 0)
  if1c : (c.fetch 0xa3bd44#64).bind Arm64.decode = some (.ldpSimd .D64 2#5 1#5 (.Offset (.gpr 10#5) 0#64))
  if20 : (c.fetch 0xa3bd48#64).bind Arm64.decode = some (.ldrSimd .D64 0#5 (.Offset (.gpr 11#5) 8#64))
  if24 : (c.fetch 0xa3bd4c#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 1#5 true 2#5 0#5 0#5)
  if28 : (c.fetch 0xa3bd50#64).bind Arm64.decode = some (.strSimd .D64 0#5 (.Offset (.gpr 10#5) 0#64))
  if2c : (c.fetch 0xa3bd54#64).bind Arm64.decode = some (.bCond .NE (0xa3bd34#64 - 0xa3bd54#64))
  if30 : (c.fetch 0xa3bd58#64).bind Arm64.decode = some (.addSubImm .W64 .ADD (.gpr 9#5) (.gpr 19#5) 8#12 false)
  if34 : (c.fetch 0xa3bd5c#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 19#5) .LSL 0)
  if38 : (c.fetch 0xa3bd60#64).bind Arm64.decode = some (.ldrSimd .D64 0#5 (.Offset (.gpr 8#5) 8#64))
  if3c : (c.fetch 0xa3bd64#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.Offset (.gpr 9#5) 0#64))
  if40 : (c.fetch 0xa3bd68#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.Offset (.gpr 19#5) 0#64))
  if44 : (c.fetch 0xa3bd6c#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 1#5 true 2#5 0#5 0#5)
  if48 : (c.fetch 0xa3bd70#64).bind Arm64.decode = some (.strSimd .D64 0#5 (.Offset (.gpr 19#5) 0#64))

private theorem origDirect_dec : DirectOrigDec solveDirectOrigCode :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem hookDirect_dec : DirectOrigDec solveDirectHookCode :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. Generic Original Direct Solver Execution (`0xa3bc88..0xa3bd74`) & Fallback Overwrite Theorem

Proved ONCE parametrically over `(c : Code) (D : Dom) (dc : DirectOrigDec c)` so it applies
identically to BOTH `solveDirectOrigCode` on `DL` AND `solveDirectHookCode` on `DR`!
-/

/-- Pure `fwdSweep` depends ONLY on `arr, base, len, beta, prevR` (not on initial `res, tmp`),
    and overwrites `res[base..base+len-1]` and `tmp[base..base+len-1]` while preserving outside slots! -/
private theorem fwdSweep_indep (arr : ThomasArrays) (start len : Nat) (beta prevR : Word)
    (res1 tmp1 res2 tmp2 : Nat → Word) :
    match fwdSweep arr id start len beta prevR res1 tmp1,
          fwdSweep arr id start len beta prevR res2 tmp2 with
    | none, none => True
    | some (b1, r1, resO1, tmpO1), some (b2, r2, resO2, tmpO2) =>
      b1 = b2 ∧ r1 = r2 ∧
      (∀ i, start ≤ i → i < start + len → resO1 i = resO2 i ∧ tmpO1 i = tmpO2 i)
    | _, _ => False := by
  induction len generalizing start beta prevR res1 tmp1 res2 tmp2 with
  | zero => simp [fwdSweep]; intro i h1 h2; omega
  | succ len ih =>
    simp only [fwdSweep, id_eq]
    cases hst : thomasFwdStep arr.a arr.b (arr.u (start - 1)) (arr.l start) (arr.d start) (arr.r start) beta prevR with
    | none => simp
    | some v =>
      rcases v with ⟨tv, beta', res'⟩
      dsimp only
      have h := ih (start + 1) beta' res'
        (fun i => if i = start then res' else res1 i) (fun i => if i = start then tv else tmp1 i)
        (fun i => if i = start then res' else res2 i) (fun i => if i = start then tv else tmp2 i)
      cases h1 : fwdSweep arr id (start + 1) len beta' res'
          (fun i => if i = start then res' else res1 i) (fun i => if i = start then tv else tmp1 i) with
      | none =>
        rw [h1] at h
        cases h2 : fwdSweep arr id (start + 1) len beta' res'
            (fun i => if i = start then res' else res2 i) (fun i => if i = start then tv else tmp2 i) with
        | none => trivial
        | some _ => rw [h2] at h; exact h
      | some o1 =>
        rcases o1 with ⟨b1, r1, resO1, tmpO1⟩
        rw [h1] at h
        cases h2 : fwdSweep arr id (start + 1) len beta' res'
            (fun i => if i = start then res' else res2 i) (fun i => if i = start then tv else tmp2 i) with
        | none => rw [h2] at h; exact h
        | some o2 =>
          rcases o2 with ⟨b2, r2, resO2, tmpO2⟩
          rw [h2] at h
          rcases h with ⟨rfl, rfl, hmid⟩
          refine ⟨rfl, rfl, fun i hi1 hi2 => ?_⟩
          by_cases hs : i = start
          · subst hs
            have ⟨hr1, ht1⟩ := fwdSweep_frame arr id (i + 1) len beta' res' _ _ _ _ _ _ h1
            have ⟨hr2, ht2⟩ := fwdSweep_frame arr id (i + 1) len beta' res' _ _ _ _ _ _ h2
            rw [hr1 i (fun t ht _ => by simp; omega), hr2 i (fun t ht _ => by simp; omega),
                ht1 i (by left; omega), ht2 i (by left; omega)]
            simp
          · exact hmid i (by omega) (by omega)

/-- `seqFwd` for `n ≥ 1` produces identical `(bEnd, rEnd, res[0..n-1], tmp[1..n-1])`
    regardless of initial `(res0, tmp0)`! -/
private theorem seqFwd_indep (arr : ThomasArrays) (n : Nat) (hn : n ≥ 1)
    (res1 tmp1 res2 tmp2 : Nat → Word) :
    match seqFwd arr id n res1 tmp1, seqFwd arr id n res2 tmp2 with
    | none, none => True
    | some (b1, r1, resO1, tmpO1), some (b2, r2, resO2, tmpO2) =>
      b1 = b2 ∧ r1 = r2 ∧
      (∀ i < n, resO1 i = resO2 i) ∧ (∀ i, 1 ≤ i → i < n → tmpO1 i = tmpO2 i)
    | _, _ => False := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold seqFwd; dsimp only [id_eq]
  cases hinit : thomasInit arr.a arr.b (arr.d 0) (arr.r 0) with
  | none => simp
  | some br =>
    rcases br with ⟨b0, r0⟩
    dsimp only
    have h := fwdSweep_indep arr 1 m b0 r0
      (fun i => if i = 0 then r0 else res1 i) tmp1
      (fun i => if i = 0 then r0 else res2 i) tmp2
    cases h1 : fwdSweep arr id 1 m b0 r0 (fun i => if i = 0 then r0 else res1 i) tmp1 with
    | none =>
      rw [h1] at h
      cases h2 : fwdSweep arr id 1 m b0 r0 (fun i => if i = 0 then r0 else res2 i) tmp2 with
      | none => trivial
      | some _ => rw [h2] at h; exact h
    | some o1 =>
      rcases o1 with ⟨b1, r1, resO1, tmpO1⟩
      rw [h1] at h
      cases h2 : fwdSweep arr id 1 m b0 r0 (fun i => if i = 0 then r0 else res2 i) tmp2 with
      | none => rw [h2] at h; exact h
      | some o2 =>
        rcases o2 with ⟨b2, r2, resO2, tmpO2⟩
        rw [h2] at h
        rcases h with ⟨rfl, rfl, hmid⟩
        refine ⟨rfl, rfl, fun i hi => ?_, fun i h1' hi => (hmid i h1' (by omega)).2⟩
        by_cases hz : i = 0
        · subst hz
          have ⟨hr1, _⟩ := fwdSweep_frame arr id 1 m b0 r0 _ _ _ _ _ _ h1
          have ⟨hr2, _⟩ := fwdSweep_frame arr id 1 m b0 r0 _ _ _ _ _ _ h2
          rw [hr1 0 (fun t ht _ => by simp; omega), hr2 0 (fun t ht _ => by simp; omega)]; simp
        · exact (hmid i (by omega) (by omega)).1

/-- `bwdSweep` on `hi` down to `hi - k` depends only on `tmp` on `(hi - k, hi]` and `res` on `[hi - k, hi]`. -/
private theorem bwdSweep_congr (tmp1 tmp2 : Nat → Word) (hi k : Nat) (hk : k ≤ hi)
    (res1 res2 : Nat → Word)
    (ht : ∀ i, hi - k < i → i ≤ hi → tmp1 i = tmp2 i)
    (hr : ∀ i, hi - k ≤ i → i ≤ hi → res1 i = res2 i) :
    ∀ i, hi - k ≤ i → i ≤ hi → bwdSweep id tmp1 hi k res1 i = bwdSweep id tmp2 hi k res2 i := by
  induction k generalizing hi res1 res2 with
  | zero => intro i h1 h2; exact hr i h1 h2
  | succ k ih =>
    intro i h1 h2
    simp only [bwdSweep, id_eq]
    have hstep : thomasBwdStep (tmp1 hi) (res1 hi) (res1 (hi - 1)) =
        thomasBwdStep (tmp2 hi) (res2 hi) (res2 (hi - 1)) := by
      rw [ht hi (by omega) (Nat.le_refl _), hr hi (by omega) (Nat.le_refl _), hr (hi - 1) (by omega) (by omega)]
    by_cases hhi : i = hi
    · subst hhi
      rw [bwdSweep_frame id tmp1 (i - 1) k (by omega) _ i (fun t _ ht2 => by simp; omega),
          bwdSweep_frame id tmp2 (i - 1) k (by omega) _ i (fun t _ ht2 => by simp; omega)]
      simp [show i ≠ i - 1 by omega, hr i (by omega) (Nat.le_refl _)]
    · exact ih (hi - 1) (by omega) _ _
        (fun j hj1 hj2 => ht j (by omega) (by omega))
        (fun j hj1 hj2 => by
          by_cases hjm : j = hi - 1
          · subst hjm; simp [hstep]
          · simp [hjm, hr j (by omega) (by omega)])
        i (by omega) (by omega)

/-- `fwdSweep` agrees when `arr1` and `arr2` agree on `[0, start + len)`. -/
private theorem fwdSweep_arr_congr (arr1 arr2 : ThomasArrays) (start len : Nat) (beta prevR : Word)
    (res tmp : Nat → Word)
    (ha : arr1.a = arr2.a) (hb : arr1.b = arr2.b)
    (hr : ∀ i < start + len, arr1.r i = arr2.r i)
    (hl : ∀ i < start + len, arr1.l i = arr2.l i)
    (hd : ∀ i < start + len, arr1.d i = arr2.d i)
    (hu : ∀ i < start + len, arr1.u i = arr2.u i) :
    fwdSweep arr1 id start len beta prevR res tmp = fwdSweep arr2 id start len beta prevR res tmp := by
  induction len generalizing start beta prevR res tmp with
  | zero => rfl
  | succ len ih =>
    simp only [fwdSweep, id_eq, ha, hb,
      hu (start - 1) (by omega), hl start (by omega), hd start (by omega), hr start (by omega)]
    cases thomasFwdStep arr2.a arr2.b (arr2.u (start - 1)) (arr2.l start) (arr2.d start) (arr2.r start) beta prevR with
    | none => rfl
    | some v =>
      exact ih (start + 1) v.2.1 v.2.2 _ _
        (fun i hi => hr i (by omega)) (fun i hi => hl i (by omega))
        (fun i hi => hd i (by omega)) (fun i hi => hu i (by omega))

private theorem seqFwd_arr_congr (arr1 arr2 : ThomasArrays) (n : Nat) (res tmp : Nat → Word)
    (ha : arr1.a = arr2.a) (hb : arr1.b = arr2.b)
    (hr : ∀ i < n, arr1.r i = arr2.r i) (hl : ∀ i < n, arr1.l i = arr2.l i)
    (hd : ∀ i < n, arr1.d i = arr2.d i) (hu : ∀ i < n, arr1.u i = arr2.u i) :
    seqFwd arr1 id n res tmp = seqFwd arr2 id n res tmp := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [seqFwd, id_eq, ha, hb, hd 0 (by omega), hr 0 (by omega)]
    cases thomasInit arr2.a arr2.b (arr2.d 0) (arr2.r 0) with
    | none => rfl
    | some br =>
      exact fwdSweep_arr_congr arr1 arr2 1 m br.1 br.2 _ _ ha hb
        (fun i hi => hr i (by omega)) (fun i hi => hl i (by omega))
        (fun i hi => hd i (by omega)) (fun i hi => hu i (by omega))

/-- Sub-block 1 of `orig_direct_fwd_step` (`0xa3bcc4..0xa3bcec`, 10 instructions). -/
private theorem orig_fwd_p1 {Z : Word → Prop} {c : Code} {D : Dom}
    (dc : DirectOrigDec c) (hD : ∀ a : Word, a.toNat ≥ 0xa3bc84 → a.toNat < 0xa3bd74 → D.mem a)
    {s : State} {x22 x23 : Word} {p : DirectPtrs} {n i : Nat}
    (hn32 : n < 2 ^ 32) (hi1 : 1 ≤ i) (hi : i < n)
    (hg : directGuards p n = true)
    (hpc : s.pc = 0xa3bcc4#64) (hrun : s.status = .Running) (hload : c.LoadedA s.mem)
    (hfm : DirectFastMemOk Z x22 x23 p n s.mem)
    (h8 : s.regs.read 8#5 = p.tmp) (h10 : s.regs.read 10#5 = BitVec.ofNat 64 (i - 1))
    (h13 : s.regs.read 13#5 = BitVec.ofNat 64 i)
    (h25 : s.regs.read 25#5 = p.l) (h26 : s.regs.read 26#5 = p.d) (h27 : s.regs.read 27#5 = p.u)
    {a b beta uP dC lC : Word}
    (ha : s.readVReg64 9#5 = a) (hb : s.readVReg64 8#5 = b) (hbeta : s.readVReg64 1#5 = beta)
    (hd0 : s.readVReg64 0#5 = one64) (hd2 : s.readVReg64 2#5 = fpNeg fpFormat64 a)
    (huP : s.mem.read64 (p.u + off8 (i - 1)) = uP)
    (hdC : s.mem.read64 (p.d + off8 i) = dC) (hlC : s.mem.read64 (p.l + off8 i) = lC) :
    let tv := fpMul64 beta (fpMul64 uP a)
    let sub : Word := (fp3Op fpFormat64 false true tv lC dC).1
    let denom : Word := (fp3Op fpFormat64 false false a sub b).1
    ∃ sA, Core.Steps HwS (InD D) s sA ∧ sA.pc = 0xa3bcec#64 ∧ sA.status = .Running ∧
      sA.sp = s.sp ∧ sA.mem = s.mem.write64 (p.tmp + off8 i) tv ∧ c.LoadedA sA.mem ∧
      sA.pstate = evalFpCmp64 false denom 0#64 ∧
      (sA.regs.read 12#5 = off8 i ∧ ∀ j : BitVec 5, j ≠ 12#5 → sA.regs.read j = s.regs.read j) ∧
      (sA.readVReg64 0#5 = one64 ∧ sA.readVReg64 1#5 = denom ∧
       sA.readVReg64 2#5 = fpNeg fpFormat64 a ∧ sA.readVReg64 3#5 = lC ∧
       sA.readVReg64 8#5 = b ∧ sA.readVReg64 9#5 = a) := by
  have hn64 : 8 * n < 2 ^ 64 := by omega
  have hg' := hg; unfold directGuards at hg'; simp only [Bool.and_eq_true] at hg'
  rcases hg' with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, gTL⟩, gTD⟩, _⟩
  let t1 := fpMul64 uP a
  let tv := fpMul64 beta t1
  let m1 := s.mem.write64 (p.tmp + off8 i) tv
  let sub : Word := (fp3Op fpFormat64 false true tv lC dC).1
  let denom : Word := (fp3Op fpFormat64 false false a sub b).1
  have hsh_im1 : BitVec.ofNat 64 (i - 1) <<< 3 = off8 (i - 1) := ofNat_shl3 (i - 1) (by omega)
  have hsh_i : BitVec.ofNat 64 i <<< 3 = off8 i := ofNat_shl3 i (by omega)
  let r2 := s.regs.write 12#5 (off8 i)
  let v1 := s.vregs.write 3#5 (uP.zeroExtend 128)
  let v3 := v1.write 3#5 (t1.zeroExtend 128)
  let v4 := v3.write 1#5 (tv.zeroExtend 128)
  let f3 := s.fpsr ||| evalFp2OpFlags64 0#4 uP a
  let f4 := f3 ||| evalFp2OpFlags64 0#4 beta t1
  let s1 : State := { s with pc := 0xa3bcc8#64, vregs := v1 }
  let s2 : State := { s with pc := 0xa3bccc#64, regs := r2, vregs := v1 }
  let s3 : State := { s with pc := 0xa3bcd0#64, regs := r2, vregs := v3, fpsr := f3 }
  let s4 : State := { s with pc := 0xa3bcd4#64, regs := r2, vregs := v4, fpsr := f4 }
  let s5 : State := { s with pc := 0xa3bcd8#64, regs := r2, vregs := v4, fpsr := f4, mem := m1 }
  have st0 : HwS s s1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ie9c
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
    rw [exec_ldr_d_reg_lsl3 s 3#5 (by decide) (by decide) (by rw [h27, h10, hsh_im1]; exact hfm.rdU (i - 1) (by omega))] at this
    simpa only [s1, v1, h27, h10, hsh_im1, huP, hpc, State.advancePC, setD, show (0xa3bcc4#64 : Word) + 4#64 = 0xa3bcc8#64 by decide] using this
  have st1 : HwS s1 s2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.iea0
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_lsl3_64 s1 (by decide) (by decide)] at this
    simpa only [s2, s1, r2, h13, hsh_i, State.advancePC, setR, show (0xa3bcc8#64 : Word) + 4#64 = 0xa3bccc#64 by decide] using this
  have st2 : HwS s2 s3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.iea4
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fmul64 s2 3#5 3#5 9#5] at this
    have hr3 : s2.readVReg64 3#5 = uP := by simp only [State.readVReg64, State.readVReg128, s2, v1, vread64_write_eq]
    have hr9 : s2.readVReg64 9#5 = a := by simp only [State.readVReg64, State.readVReg128, s2, v1, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 3#5)]; exact ha
    rw [hr3, hr9] at this; simpa only [s3, s2, v3, f3, t1, State.advancePC, State.orFpsr, setD, show (0xa3bccc#64 : Word) + 4#64 = 0xa3bcd0#64 by decide] using this
  have st3 : HwS s3 s4 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.iea8
    have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fmul64 s3 1#5 1#5 3#5] at this
    have hr1 : s3.readVReg64 1#5 = beta := by simp only [State.readVReg64, State.readVReg128, s3, v3, v1, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5)]; exact hbeta
    have hr3 : s3.readVReg64 3#5 = t1 := by simp only [State.readVReg64, State.readVReg128, s3, v3, vread64_write_eq]
    rw [hr1, hr3] at this; simpa only [s4, s3, v4, f4, tv, State.advancePC, State.orFpsr, setD, show (0xa3bcd0#64 : Word) + 4#64 = 0xa3bcd4#64 by decide] using this
  have st4 : HwS s4 s5 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ieac
    have hcw : s4.mem.canWrite (s4.regs.read 8#5 + s4.regs.read 12#5) 8 = true := by
      simp only [s4, r2, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 12#5), read_write_eq, h8]; exact hfm.wrTmp i hi1 hi
    have := hwStep_of_fetch (s := s4) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_str_d_reg s4 1#5 (by decide) (by decide) hcw] at this
    have ha4 : s4.regs.read 8#5 + s4.regs.read 12#5 = p.tmp + off8 i := by
      simp [s4, r2, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 12#5), h8]
    have hv1 : s4.readVReg64 1#5 = tv := by simp only [State.readVReg64, State.readVReg128, s4, v4, vread64_write_eq]
    rw [ha4, hv1] at this; simpa only [s5, s4, m1, State.advancePC, State.setMem, show (0xa3bcd4#64 : Word) + 4#64 = 0xa3bcd8#64 by decide] using this
  have hload5 : c.LoadedA m1 := loadedA_write64 hload (hfm.wrTmp i hi1 hi)
  have hfm5 := hfm.writeTmp hi tv
  have hdC1 : m1.read64 (p.d + off8 i) = dC := by
    rw [read64_write64_disjoint s.mem (elem8_disjoint_of_ranges hn64 (checkDisjoint_sound _ _ _ _ gTD) hi hi) tv, hdC]
  have hlC1 : m1.read64 (p.l + off8 i) = lC := by
    rw [read64_write64_disjoint s.mem (elem8_disjoint_of_ranges hn64 (checkDisjoint_sound _ _ _ _ gTL) hi hi) tv, hlC]
  let v6 := v4.write 4#5 (dC.zeroExtend 128)
  let v7 := v6.write 3#5 (lC.zeroExtend 128)
  let v8 := v7.write 1#5 (sub.zeroExtend 128)
  let v9 := v8.write 1#5 (denom.zeroExtend 128)
  let f8 := f4 ||| evalFp3OpFlags64 false true tv lC dC
  let f9 := f8 ||| evalFp3OpFlags64 false false a sub b
  let f10 := f9 ||| evalFpCmpFlags64 false denom 0#64
  let s6 : State := { s with pc := 0xa3bcdc#64, regs := r2, vregs := v6, fpsr := f4, mem := m1 }
  let s7 : State := { s with pc := 0xa3bce0#64, regs := r2, vregs := v7, fpsr := f4, mem := m1 }
  let s8 : State := { s with pc := 0xa3bce4#64, regs := r2, vregs := v8, fpsr := f8, mem := m1 }
  let s9 : State := { s with pc := 0xa3bce8#64, regs := r2, vregs := v9, fpsr := f9, mem := m1 }
  let s10 : State := { s with pc := 0xa3bcec#64, regs := r2, vregs := v9, pstate := evalFpCmp64 false denom 0#64, fpsr := f10, mem := m1 }
  have st5 : HwS s5 s6 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ieb0
    have ha5 : s5.regs.read 26#5 + s5.regs.read 12#5 = p.d + off8 i := by
      simp [s5, r2, read_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 12#5), h26]
    have := hwStep_of_fetch (s := s5) hrun (fetchMem_of_loaded hload5 hf hd) (by intro h; cases h)
    rw [exec_ldr_d_reg s5 4#5 (by decide) (by decide) (by rw [ha5]; exact hfm5.rdD i hi)] at this
    rw [ha5] at this; simpa only [s6, s5, v6, hdC1, State.advancePC, setD, show (0xa3bcd8#64 : Word) + 4#64 = 0xa3bcdc#64 by decide] using this
  have st6 : HwS s6 s7 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ieb4
    have ha6 : s6.regs.read 25#5 + s6.regs.read 12#5 = p.l + off8 i := by
      simp [s6, r2, read_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 12#5), h25]
    have := hwStep_of_fetch (s := s6) hrun (fetchMem_of_loaded hload5 hf hd) (by intro h; cases h)
    rw [exec_ldr_d_reg s6 3#5 (by decide) (by decide) (by rw [ha6]; exact hfm5.rdL i hi)] at this
    rw [ha6] at this; simpa only [s7, s6, v7, hlC1, State.advancePC, setD, show (0xa3bcdc#64 : Word) + 4#64 = 0xa3bce0#64 by decide] using this
  have st7 : HwS s7 s8 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ieb8
    have := hwStep_of_fetch (s := s7) hrun (fetchMem_of_loaded hload5 hf hd) (by intro h; cases h)
    rw [exec_fmsub64 s7 1#5 1#5 3#5 4#5] at this
    have hr1 : s7.readVReg64 1#5 = tv := by simp only [State.readVReg64, State.readVReg128, s7, v7, v6, v4, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5), vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 4#5), vread64_write_eq]
    have hr3 : s7.readVReg64 3#5 = lC := by simp only [State.readVReg64, State.readVReg128, s7, v7, vread64_write_eq]
    have hr4 : s7.readVReg64 4#5 = dC := by simp only [State.readVReg64, State.readVReg128, s7, v7, v6, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 3#5), vread64_write_eq]
    rw [hr1, hr3, hr4] at this; simpa only [s8, s7, v8, f8, sub, State.advancePC, State.orFpsr, setD, show (0xa3bce0#64 : Word) + 4#64 = 0xa3bce4#64 by decide] using this
  have st8 : HwS s8 s9 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.iebc
    have := hwStep_of_fetch (s := s8) hrun (fetchMem_of_loaded hload5 hf hd) (by intro h; cases h)
    rw [exec_fmadd64 s8 1#5 9#5 1#5 8#5] at this
    have hr1 : s8.readVReg64 1#5 = sub := by simp only [State.readVReg64, State.readVReg128, s8, v8, vread64_write_eq]
    have hr9 : s8.readVReg64 9#5 = a := by simp only [State.readVReg64, State.readVReg128, s8, v8, v7, v6, v4, v3, v1, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 3#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 4#5)]; exact ha
    have hr8 : s8.readVReg64 8#5 = b := by simp only [State.readVReg64, State.readVReg128, s8, v8, v7, v6, v4, v3, v1, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 3#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 4#5)]; exact hb
    rw [hr1, hr9, hr8] at this
    simpa only [s9, s8, v9, f9, denom, fpFma64_eq_fp3Op, State.advancePC, State.orFpsr, setD, show (0xa3bce4#64 : Word) + 4#64 = 0xa3bce8#64 by decide] using this
  have st9 : HwS s9 s10 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.iec0
    have := hwStep_of_fetch (s := s9) hrun (fetchMem_of_loaded hload5 hf hd) (by intro h; cases h)
    rw [exec_fcmp_zero64 s9 1#5] at this
    have hr1 : s9.readVReg64 1#5 = denom := by simp only [State.readVReg64, State.readVReg128, s9, v9, vread64_write_eq]
    rw [hr1] at this; simpa only [s10, s9, f10, State.advancePC, State.setPState, State.orFpsr, show (0xa3bce8#64 : Word) + 4#64 = 0xa3bcec#64 by decide] using this
  have hS : Core.Steps HwS (InD D) s s10 :=
    .step ⟨hpc ▸ hD 0xa3bcc4#64 (by decide) (by decide), hrun⟩ st0
    (.step ⟨hD 0xa3bcc8#64 (by decide) (by decide), hrun⟩ st1
    (.step ⟨hD 0xa3bccc#64 (by decide) (by decide), hrun⟩ st2
    (.step ⟨hD 0xa3bcd0#64 (by decide) (by decide), hrun⟩ st3
    (.step ⟨hD 0xa3bcd4#64 (by decide) (by decide), hrun⟩ st4
    (.step ⟨hD 0xa3bcd8#64 (by decide) (by decide), hrun⟩ st5
    (.step ⟨hD 0xa3bcdc#64 (by decide) (by decide), hrun⟩ st6
    (.step ⟨hD 0xa3bce0#64 (by decide) (by decide), hrun⟩ st7
    (.step ⟨hD 0xa3bce4#64 (by decide) (by decide), hrun⟩ st8
    (.step ⟨hD 0xa3bce8#64 (by decide) (by decide), hrun⟩ st9 (.refl _))))))))))
  exact ⟨s10, hS, rfl, hrun, rfl, rfl, hload5, rfl,
    ⟨by simp [s10, r2], fun j hj => by simp [s10, r2, read_write_ne _ hj]⟩,
    ⟨by simp only [State.readVReg64, State.readVReg128, s10, v9, v8, v7, v6, v4, v3, v1, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 4#5)]; exact hd0,
     by simp only [State.readVReg64, State.readVReg128, s10, v9, vread64_write_eq]; rfl,
     by simp only [State.readVReg64, State.readVReg128, s10, v9, v8, v7, v6, v4, v3, v1, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5), vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5), vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 4#5)]; exact hd2,
     by simp only [State.readVReg64, State.readVReg128, s10, v9, v8, v7, vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 1#5), vread64_write_eq],
     by simp only [State.readVReg64, State.readVReg128, s10, v9, v8, v7, v6, v4, v3, v1, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 3#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 4#5)]; exact hb,
     by simp only [State.readVReg64, State.readVReg128, s10, v9, v8, v7, v6, v4, v3, v1, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 3#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 4#5)]; exact ha⟩⟩

/-- Sub-block 2 of `orig_direct_fwd_step` (`0xa3bcec..0xa3bd0c`, 8 instructions, non-zero pivot). -/
private theorem orig_fwd_p2 {Z : Word → Prop} {c : Code} {D : Dom}
    (dc : DirectOrigDec c) (hD : ∀ a : Word, a.toNat ≥ 0xa3bc84 → a.toNat < 0xa3bd74 → D.mem a)
    {sA : State} {x22 x23 : Word} {p : DirectPtrs} {n i : Nat}
    (hn32 : n < 2 ^ 32) (hi1 : 1 ≤ i) (hi : i < n)
    (hpcA : sA.pc = 0xa3bcec#64) (hrunA : sA.status = .Running) (hloadA : c.LoadedA sA.mem)
    (hfm1 : DirectFastMemOk Z x22 x23 p n sA.mem)
    {a b denom lC rC prevR : Word}
    (hpsA : sA.pstate = evalFpCmp64 false denom 0#64) (hz : (evalFpCmp64 false denom 0#64).z = false)
    (h8 : sA.regs.read 8#5 = p.tmp) (h9 : sA.regs.read 9#5 = p.r)
    (h10 : sA.regs.read 10#5 = BitVec.ofNat 64 (i - 1)) (h12 : sA.regs.read 12#5 = off8 i)
    (h13 : sA.regs.read 13#5 = BitVec.ofNat 64 i) (h19 : sA.regs.read 19#5 = p.res)
    (hv0 : sA.readVReg64 0#5 = one64) (hv1 : sA.readVReg64 1#5 = denom)
    (hv2 : sA.readVReg64 2#5 = fpNeg fpFormat64 a) (hv3 : sA.readVReg64 3#5 = lC)
    (hv8 : sA.readVReg64 8#5 = b) (hv9 : sA.readVReg64 9#5 = a)
    (hrC : sA.mem.read64 (p.r + off8 i) = rC) (hprevR : sA.mem.read64 (p.res + off8 (i - 1)) = prevR) :
    let beta' := fpDiv64 one64 denom
    let nl := fpMul64 lC (fpNeg fpFormat64 a)
    ∃ sB, Core.Steps HwS (InD D) sA sB ∧ sB.pc = 0xa3bd0c#64 ∧ sB.status = .Running ∧
      sB.sp = sA.sp ∧ sB.mem = sA.mem ∧
      (sB.regs.read 8#5 = p.tmp ∧ sB.regs.read 9#5 = p.r ∧ sB.regs.read 10#5 = BitVec.ofNat 64 i ∧
       sB.regs.read 12#5 = off8 i ∧ sB.regs.read 13#5 = BitVec.ofNat 64 (i + 1) ∧
       ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → sB.regs.read j = sA.regs.read j) ∧
      (sB.readVReg64 0#5 = one64 ∧ sB.readVReg64 1#5 = beta' ∧
       sB.readVReg64 2#5 = fpNeg fpFormat64 a ∧ sB.readVReg64 3#5 = nl ∧
       sB.readVReg64 4#5 = rC ∧ sB.readVReg64 5#5 = prevR ∧
       sB.readVReg64 8#5 = b ∧ sB.readVReg64 9#5 = a) := by
  let beta' := fpDiv64 one64 denom
  let nl := fpMul64 lC (fpNeg fpFormat64 a)
  let v2 := sA.vregs.write 1#5 (beta'.zeroExtend 128)
  let v3 := v2.write 4#5 (rC.zeroExtend 128)
  let v4 := v3.write 5#5 (prevR.zeroExtend 128)
  let v5 := v4.write 3#5 (nl.zeroExtend 128)
  let f2 := sA.fpsr ||| evalFp2OpFlags64 1#4 one64 denom
  let f5 := f2 ||| evalFp2OpFlags64 0#4 lC (fpNeg fpFormat64 a)
  let r6 := sA.regs.write 11#5 (BitVec.ofNat 64 i)
  let r7 := r6.write 13#5 (BitVec.ofNat 64 (i + 1))
  let r8 := r7.write 10#5 (BitVec.ofNat 64 i)
  let u1 : State := { sA with pc := 0xa3bcf0#64 }
  let u2 : State := { sA with pc := 0xa3bcf4#64, vregs := v2, fpsr := f2 }
  let u3 : State := { sA with pc := 0xa3bcf8#64, vregs := v3, fpsr := f2 }
  let u4 : State := { sA with pc := 0xa3bcfc#64, vregs := v4, fpsr := f2 }
  let u5 : State := { sA with pc := 0xa3bd00#64, vregs := v5, fpsr := f5 }
  let u6 : State := { sA with pc := 0xa3bd04#64, regs := r6, vregs := v5, fpsr := f5 }
  let u7 : State := { sA with pc := 0xa3bd08#64, regs := r7, vregs := v5, fpsr := f5 }
  let u8 : State := { sA with pc := 0xa3bd0c#64, regs := r8, vregs := v5, fpsr := f5 }
  obtain ⟨_, hfEc4, hdEc4⟩ := Option.bind_eq_some_iff.mp dc.iec4
  have t0 : HwS sA u1 := hwStep_bCond_fall (s := sA) hrunA (fetchMem_of_loaded hloadA (hpcA ▸ hfEc4) hdEc4)
    (by rw [hpsA]; exact hz) (by rw [hpcA]; decide)
  have t1 : HwS u1 u2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.iec8
    have := hwStep_of_fetch (s := u1) hrunA (fetchMem_of_loaded hloadA hf hd) (by intro h; cases h)
    rw [exec_fdiv64 u1 1#5 0#5 1#5] at this
    have h0 : u1.readVReg64 0#5 = one64 := hv0
    have h1 : u1.readVReg64 1#5 = denom := hv1
    rw [h0, h1] at this
    simpa only [u2, u1, v2, f2, beta', State.advancePC, State.orFpsr, setD, show (0xa3bcf0#64 : Word) + 4#64 = 0xa3bcf4#64 by decide] using this
  have t2 : HwS u2 u3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.iecc
    have ha : u2.regs.read 9#5 + u2.regs.read 12#5 = p.r + off8 i := by simp [u2, h9, h12]
    have := hwStep_of_fetch (s := u2) hrunA (fetchMem_of_loaded hloadA hf hd) (by intro h; cases h)
    rw [exec_ldr_d_reg u2 4#5 (by decide) (by decide) (by rw [ha]; exact hfm1.rdR i hi)] at this
    rw [ha] at this
    simpa only [u3, u2, v3, hrC, State.advancePC, setD, show (0xa3bcf4#64 : Word) + 4#64 = 0xa3bcf8#64 by decide] using this
  have t3 : HwS u3 u4 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ied0
    have ha : u3.regs.read 19#5 + (u3.regs.read 10#5 <<< 3) = p.res + off8 (i - 1) := by
      simp [u3, h19, h10, ofNat_shl3 (i - 1) (by omega)]
    have := hwStep_of_fetch (s := u3) hrunA (fetchMem_of_loaded hloadA hf hd) (by intro h; cases h)
    rw [exec_ldr_d_reg_lsl3 u3 5#5 (by decide) (by decide) (by rw [ha]; exact hfm1.rdRes (i - 1) (by omega))] at this
    rw [ha] at this
    simpa only [u4, u3, v4, hprevR, State.advancePC, setD, show (0xa3bcf8#64 : Word) + 4#64 = 0xa3bcfc#64 by decide] using this
  have t4 : HwS u4 u5 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ied4
    have := hwStep_of_fetch (s := u4) hrunA (fetchMem_of_loaded hloadA hf hd) (by intro h; cases h)
    rw [exec_fmul64 u4 3#5 3#5 2#5] at this
    have hr3 : u4.readVReg64 3#5 = lC := by simp only [State.readVReg64, State.readVReg128, u4, v4, v3, v2, vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 4#5), vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 1#5)]; exact hv3
    have hr2 : u4.readVReg64 2#5 = fpNeg fpFormat64 a := by simp only [State.readVReg64, State.readVReg128, u4, v4, v3, v2, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 4#5), vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5)]; exact hv2
    rw [hr3, hr2] at this; simpa only [u5, u4, v5, f5, nl, State.advancePC, State.orFpsr, setD, show (0xa3bcfc#64 : Word) + 4#64 = 0xa3bd00#64 by decide] using this
  have t5 : HwS u5 u6 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ied8
    have := hwStep_of_fetch (s := u5) hrunA (fetchMem_of_loaded hloadA hf hd) (by intro h; cases h)
    rw [exec_mov64 u5 (by decide) (by decide)] at this
    have hr13 : u5.regs.read 13#5 = BitVec.ofNat 64 i := h13
    rw [hr13] at this; simpa only [u6, u5, r6, State.advancePC, setR, show (0xa3bd00#64 : Word) + 4#64 = 0xa3bd04#64 by decide] using this
  have t6 : HwS u6 u7 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.iedc
    have := hwStep_of_fetch (s := u6) hrunA (fetchMem_of_loaded hloadA hf hd) (by intro h; cases h)
    rw [exec_add_imm32 u6 (by decide) (by decide) 1#12] at this
    have hr11 : u6.regs.read 11#5 = BitVec.ofNat 64 i := by simp [u6, r6]
    rw [hr11, show (1#12 : BitVec 12).zeroExtend 32 = 1#32 by decide, w32_add1_ofNat i (by omega)] at this
    simpa only [u7, u6, r7, State.advancePC, setR, show (0xa3bd04#64 : Word) + 4#64 = 0xa3bd08#64 by decide] using this
  have t7 : HwS u7 u8 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.iee0
    have := hwStep_of_fetch (s := u7) hrunA (fetchMem_of_loaded hloadA hf hd) (by intro h; cases h)
    rw [exec_mov64 u7 (by decide) (by decide)] at this
    have hr11 : u7.regs.read 11#5 = BitVec.ofNat 64 i := by simp [u7, r7, r6, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 13#5)]
    rw [hr11] at this; simpa only [u8, u7, r8, State.advancePC, setR, show (0xa3bd08#64 : Word) + 4#64 = 0xa3bd0c#64 by decide] using this
  refine ⟨u8, .step ⟨hpcA ▸ hD 0xa3bcec#64 (by decide) (by decide), hrunA⟩ t0
    (.step ⟨hD 0xa3bcf0#64 (by decide) (by decide), hrunA⟩ t1 (.step ⟨hD 0xa3bcf4#64 (by decide) (by decide), hrunA⟩ t2
    (.step ⟨hD 0xa3bcf8#64 (by decide) (by decide), hrunA⟩ t3 (.step ⟨hD 0xa3bcfc#64 (by decide) (by decide), hrunA⟩ t4
    (.step ⟨hD 0xa3bd00#64 (by decide) (by decide), hrunA⟩ t5 (.step ⟨hD 0xa3bd04#64 (by decide) (by decide), hrunA⟩ t6
    (.step ⟨hD 0xa3bd08#64 (by decide) (by decide), hrunA⟩ t7 (.refl _)))))))),
    rfl, hrunA, rfl, rfl,
    ⟨by simp [u8, r8, r7, r6, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5), read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 13#5), read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 11#5), h8],
     by simp [u8, r8, r7, r6, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5), read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 13#5), read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 11#5), h9],
     by simp [u8, r8],
     by simp [u8, r8, r7, r6, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 10#5), read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 13#5), read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 11#5), h12],
     by simp [u8, r8, r7, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 10#5)],
     fun j h19' _ => by
       have hne10 : j ≠ 10#5 := by intro h; subst h; simp at h19'
       have hne13 : j ≠ 13#5 := by intro h; subst h; simp at h19'
       have hne11 : j ≠ 11#5 := by intro h; subst h; simp at h19'
       simp [u8, r8, r7, r6, read_write_ne _ hne10, read_write_ne _ hne13, read_write_ne _ hne11]⟩,
    ⟨by simp only [State.readVReg64, State.readVReg128, u8, v5, v4, v3, v2, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 4#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5)]; exact hv0,
     by simp only [State.readVReg64, State.readVReg128, u8, v5, v4, v3, v2, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5), vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 4#5), vread64_write_eq]; rfl,
     by simp only [State.readVReg64, State.readVReg128, u8, v5, v4, v3, v2, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5), vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 4#5), vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5)]; exact hv2,
     by simp only [State.readVReg64, State.readVReg128, u8, v5, vread64_write_eq]; rfl,
     by simp only [State.readVReg64, State.readVReg128, u8, v5, v4, v3, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 3#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 5#5), vread64_write_eq],
     by simp only [State.readVReg64, State.readVReg128, u8, v5, v4, vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 3#5), vread64_write_eq],
     by simp only [State.readVReg64, State.readVReg128, u8, v5, v4, v3, v2, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 3#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 4#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5)]; exact hv8,
     by simp only [State.readVReg64, State.readVReg128, u8, v5, v4, v3, v2, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 3#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 4#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5)]; exact hv9⟩⟩

/-- Sub-block 3 of `orig_direct_fwd_step` (`0xa3bd0c..0xa3bd1c`, 5 instructions). -/
private theorem orig_fwd_p3 {Z : Word → Prop} {c : Code} {D : Dom}
    (dc : DirectOrigDec c) (hD : ∀ a : Word, a.toNat ≥ 0xa3bc84 → a.toNat < 0xa3bd74 → D.mem a)
    {sB : State} {x22 x23 : Word} {p : DirectPtrs} {n i : Nat}
    (hn32 : n < 2 ^ 32) (hi : i < n)
    (hpcB : sB.pc = 0xa3bd0c#64) (hrunB : sB.status = .Running) (hloadB : c.LoadedA sB.mem)
    (hfm1 : DirectFastMemOk Z x22 x23 p n sB.mem)
    (h12 : sB.regs.read 12#5 = off8 i) (h13 : sB.regs.read 13#5 = BitVec.ofNat 64 (i + 1))
    (h19 : sB.regs.read 19#5 = p.res) (h24 : sB.regs.read 24#5 = BitVec.ofNat 64 n)
    {a b beta' nl rC prevR : Word}
    (hv0 : sB.readVReg64 0#5 = one64) (hv1 : sB.readVReg64 1#5 = beta')
    (hv2 : sB.readVReg64 2#5 = fpNeg fpFormat64 a) (hv3 : sB.readVReg64 3#5 = nl)
    (hv4 : sB.readVReg64 4#5 = rC) (hv5 : sB.readVReg64 5#5 = prevR)
    (hv8 : sB.readVReg64 8#5 = b) (hv9 : sB.readVReg64 9#5 = a) :
    let rhs : Word := (fp3Op fpFormat64 false false nl prevR rC).1
    let res' := fpMul64 beta' rhs
    ∃ s', Core.Steps HwS (InD D) sB s' ∧
      s'.pc = (if i + 1 < n then 0xa3bcc4#64 else 0xa3bd20#64) ∧
      s'.status = .Running ∧ s'.sp = sB.sp ∧ s'.mem = sB.mem.write64 (p.res + off8 i) res' ∧
      s'.regs = sB.regs ∧
      s'.readVReg64 0#5 = one64 ∧ s'.readVReg64 1#5 = beta' ∧
      s'.readVReg64 2#5 = fpNeg fpFormat64 a ∧ s'.readVReg64 8#5 = b ∧ s'.readVReg64 9#5 = a := by
  let rhs : Word := (fp3Op fpFormat64 false false nl prevR rC).1
  let res' := fpMul64 beta' rhs
  let m2 := sB.mem.write64 (p.res + off8 i) res'
  let psCmp := (AddWithCarry64 (BitVec.ofNat 64 n) (~~~BitVec.ofNat 64 (i + 1)) true).2
  let wv2 := sB.vregs.write 3#5 (rhs.zeroExtend 128)
  let wv3 := wv2.write 3#5 (res'.zeroExtend 128)
  let wf2 := sB.fpsr ||| evalFp3OpFlags64 false false nl prevR rC
  let wf3 := wf2 ||| evalFp2OpFlags64 0#4 beta' rhs
  let w1 : State := { sB with pc := 0xa3bd10#64, pstate := psCmp }
  let w2 : State := { sB with pc := 0xa3bd14#64, pstate := psCmp, vregs := wv2, fpsr := wf2 }
  let w3 : State := { sB with pc := 0xa3bd18#64, pstate := psCmp, vregs := wv3, fpsr := wf3 }
  let w4 : State := { sB with pc := 0xa3bd1c#64, pstate := psCmp, vregs := wv3, fpsr := wf3, mem := m2 }
  have t0 : HwS sB w1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.iee4
    have := hwStep_of_fetch (s := sB) hrunB (fetchMem_of_loaded hloadB (hpcB ▸ hf) hd) (by intro h; cases h)
    rw [exec_cmp_reg sB (by decide) (by decide), h24, h13] at this
    simpa only [w1, psCmp, hpcB, State.advancePC, State.setPState, show (0xa3bd0c#64 : Word) + 4#64 = 0xa3bd10#64 by decide] using this
  have t1 : HwS w1 w2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.iee8
    have := hwStep_of_fetch (s := w1) hrunB (fetchMem_of_loaded hloadB hf hd) (by intro h; cases h)
    rw [exec_fmadd64 w1 3#5 3#5 5#5 4#5] at this
    have h3 : w1.readVReg64 3#5 = nl := hv3
    have h5 : w1.readVReg64 5#5 = prevR := hv5
    have h4 : w1.readVReg64 4#5 = rC := hv4
    rw [h3, h5, h4] at this
    simpa only [w2, w1, wv2, wf2, rhs, fpFma64_eq_fp3Op, State.advancePC, State.orFpsr, setD, show (0xa3bd10#64 : Word) + 4#64 = 0xa3bd14#64 by decide] using this
  have t2 : HwS w2 w3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ieec
    have := hwStep_of_fetch (s := w2) hrunB (fetchMem_of_loaded hloadB hf hd) (by intro h; cases h)
    rw [exec_fmul64 w2 3#5 1#5 3#5] at this
    have hr1 : w2.readVReg64 1#5 = beta' := by simp only [State.readVReg64, State.readVReg128, w2, wv2, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5)]; exact hv1
    have hr3 : w2.readVReg64 3#5 = rhs := by simp only [State.readVReg64, State.readVReg128, w2, wv2, vread64_write_eq]
    rw [hr1, hr3] at this; simpa only [w3, w2, wv3, wf3, res', State.advancePC, State.orFpsr, setD, show (0xa3bd14#64 : Word) + 4#64 = 0xa3bd18#64 by decide] using this
  have t3 : HwS w3 w4 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ief0
    have ha : w3.regs.read 19#5 + w3.regs.read 12#5 = p.res + off8 i := by simp [w3, h19, h12]
    have := hwStep_of_fetch (s := w3) hrunB (fetchMem_of_loaded hloadB hf hd) (by intro h; cases h)
    rw [exec_str_d_reg w3 3#5 (by decide) (by decide) (by rw [ha]; exact hfm1.wrRes i hi)] at this
    have hr3 : w3.readVReg64 3#5 = res' := by simp only [State.readVReg64, State.readVReg128, w3, wv3, vread64_write_eq]
    rw [ha, hr3] at this
    simpa only [w4, w3, m2, State.advancePC, State.setMem, show (0xa3bd18#64 : Word) + 4#64 = 0xa3bd1c#64 by decide] using this
  have hload4 : c.LoadedA m2 := loadedA_write64 hloadB (hfm1.wrRes i hi)
  have hS4 : Core.Steps HwS (InD D) sB w4 :=
    .step ⟨hpcB ▸ hD 0xa3bd0c#64 (by decide) (by decide), hrunB⟩ t0
    (.step ⟨hD 0xa3bd10#64 (by decide) (by decide), hrunB⟩ t1
    (.step ⟨hD 0xa3bd14#64 (by decide) (by decide), hrunB⟩ t2
    (.step ⟨hD 0xa3bd18#64 (by decide) (by decide), hrunB⟩ t3 (.refl _))))
  have hhiCond : ConditionHolds .HI psCmp = decide (i + 1 < n) := by
    rw [condHI_sub_eq]
    by_cases hlt : i + 1 < n
    · rw [decide_eq_true hlt, decide_eq_true]; rw [BitVec.lt_def]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]; omega
    · rw [decide_eq_false hlt, decide_eq_false]; rw [BitVec.lt_def]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]; omega
  obtain ⟨_, hfEf4, hdEf4⟩ := Option.bind_eq_some_iff.mp dc.ief4
  have hvW4 : w4.readVReg64 0#5 = one64 ∧ w4.readVReg64 1#5 = beta' ∧
      w4.readVReg64 2#5 = fpNeg fpFormat64 a ∧ w4.readVReg64 8#5 = b ∧ w4.readVReg64 9#5 = a :=
    ⟨by simp only [State.readVReg64, State.readVReg128, w4, wv3, wv2, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]; exact hv0,
     by simp only [State.readVReg64, State.readVReg128, w4, wv3, wv2, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5)]; exact hv1,
     by simp only [State.readVReg64, State.readVReg128, w4, wv3, wv2, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]; exact hv2,
     by simp only [State.readVReg64, State.readVReg128, w4, wv3, wv2, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 3#5)]; exact hv8,
     by simp only [State.readVReg64, State.readVReg128, w4, wv3, wv2, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 3#5)]; exact hv9⟩
  by_cases hlt : i + 1 < n
  · have hc : ConditionHolds .HI psCmp = true := by rw [hhiCond]; simp [hlt]
    let w5 : State := { w4 with pc := 0xa3bcc4#64 }
    have t4 : HwS w4 w5 := hwStep_bCond_to (s := w4) hrunB (fetchMem_of_loaded hload4 hfEf4 hdEf4) hc (by show (0xa3bd1c#64 : Word) + (0xa3bcc4#64 - 0xa3bd1c#64) = 0xa3bcc4#64; decide)
    exact ⟨w5, Core.Steps.trans hS4 (.step ⟨hD 0xa3bd1c#64 (by decide) (by decide), hrunB⟩ t4 (.refl _)),
      by simp [w5, hlt], hrunB, rfl, rfl, rfl, hvW4.1, hvW4.2.1, hvW4.2.2.1, hvW4.2.2.2.1, hvW4.2.2.2.2⟩
  · have hc : ConditionHolds .HI psCmp = false := by rw [hhiCond]; simp [hlt]
    let w5 : State := { w4 with pc := 0xa3bd20#64 }
    have t4 : HwS w4 w5 := hwStep_bCond_fall (s := w4) hrunB (fetchMem_of_loaded hload4 hfEf4 hdEf4) hc (by show (0xa3bd1c#64 : Word) + 4#64 = 0xa3bd20#64; decide)
    exact ⟨w5, Core.Steps.trans hS4 (.step ⟨hD 0xa3bd1c#64 (by decide) (by decide), hrunB⟩ t4 (.refl _)),
      by simp [w5, hlt], hrunB, rfl, rfl, rfl, hvW4.1, hvW4.2.1, hvW4.2.2.1, hvW4.2.2.2.1, hvW4.2.2.2.2⟩

/-- One iteration of the original forward loop (`0xa3bcc4..0xa3bd1c`) at step `i` (`1 ≤ i < n`). -/
private theorem orig_direct_fwd_step {Z : Word → Prop} {c : Code} {D : Dom}
    (dc : DirectOrigDec c) (hD : ∀ a : Word, a.toNat ≥ 0xa3bc84 → a.toNat < 0xa3bd74 → D.mem a)
    {s : State} {x22 x23 : Word} {p : DirectPtrs} {n i : Nat}
    (hn32 : n < 2 ^ 32) (hi1 : 1 ≤ i) (hi : i < n)
    (hg : directGuards p n = true)
    (hpc : s.pc = 0xa3bcc4#64) (hrun : s.status = .Running) (hload : c.LoadedA s.mem)
    (hfm : DirectFastMemOk Z x22 x23 p n s.mem)
    (h8 : s.regs.read 8#5 = p.tmp) (h9 : s.regs.read 9#5 = p.r)
    (h10 : s.regs.read 10#5 = BitVec.ofNat 64 (i - 1)) (h13 : s.regs.read 13#5 = BitVec.ofNat 64 i)
    (h19 : s.regs.read 19#5 = p.res) (h24 : s.regs.read 24#5 = BitVec.ofNat 64 n)
    (h25 : s.regs.read 25#5 = p.l) (h26 : s.regs.read 26#5 = p.d) (h27 : s.regs.read 27#5 = p.u)
    (hd0 : s.readVReg64 0#5 = one64) (hd2 : s.readVReg64 2#5 = fpNeg fpFormat64 (s.readVReg64 9#5))
    {prevR : Word} (hprevR : s.mem.read64 (p.res + off8 (i - 1)) = prevR) :
    let arr := arrOfMem (s.readVReg64 9#5) (s.readVReg64 8#5) p s.mem
    let beta := s.readVReg64 1#5
    match thomasFwdStep arr.a arr.b (arr.u (i - 1)) (arr.l i) (arr.d i) (arr.r i) beta prevR with
    | none =>
      ∃ s', Core.Steps HwS (InD D) s s' ∧ s'.pc = 0xa3bee4#64 ∧ s'.status = .Running
    | some (tv, beta', res') =>
      ∃ s', Core.Steps HwS (InD D) s s' ∧
        s'.pc = (if i + 1 < n then 0xa3bcc4#64 else 0xa3bd20#64) ∧
        s'.status = .Running ∧ s'.sp = s.sp ∧
        s'.mem = (s.mem.write64 (p.tmp + off8 i) tv).write64 (p.res + off8 i) res' ∧
        s'.regs.read 8#5 = p.tmp ∧ s'.regs.read 9#5 = p.r ∧
        s'.regs.read 10#5 = BitVec.ofNat 64 i ∧ s'.regs.read 13#5 = BitVec.ofNat 64 (i + 1) ∧
        (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → s'.regs.read j = s.regs.read j) ∧
        s'.readVReg64 0#5 = one64 ∧ s'.readVReg64 1#5 = beta' ∧
        s'.readVReg64 2#5 = fpNeg fpFormat64 (s.readVReg64 9#5) ∧
        s'.readVReg64 8#5 = s.readVReg64 8#5 ∧ s'.readVReg64 9#5 = s.readVReg64 9#5 := by
  have hn64 : 8 * n < 2 ^ 64 := by omega
  have hg' := hg; unfold directGuards at hg'; simp only [Bool.and_eq_true] at hg'
  rcases hg' with ⟨⟨⟨⟨⟨⟨⟨⟨gRT, _⟩, _⟩, _⟩, _⟩, gTR⟩, _⟩, _⟩, _⟩
  obtain ⟨sA, hSA, hpcA, hrunA, hspA, hmemA, hloadA, hpsA, hregA, hvA⟩ :=
    orig_fwd_p1 dc hD hn32 hi1 hi hg hpc hrun hload hfm h8 h10 h13 h25 h26 h27 rfl rfl rfl hd0 hd2 rfl rfl rfl
  let a := s.readVReg64 9#5; let b := s.readVReg64 8#5; let beta := s.readVReg64 1#5
  let uP := s.mem.read64 (p.u + off8 (i - 1)); let dC := s.mem.read64 (p.d + off8 i)
  let lC := s.mem.read64 (p.l + off8 i); let rC := s.mem.read64 (p.r + off8 i)
  let tv := fpMul64 beta (fpMul64 uP a)
  let denom : Word := (fp3Op fpFormat64 false false a (fp3Op fpFormat64 false true tv lC dC).1 b).1
  dsimp only [arrOfMem]
  cases hz : (evalFpCmp64 false denom 0#64).z
  · rw [thomasFwdStep_some hz]; dsimp only
    have hfm1 : DirectFastMemOk Z x22 x23 p n sA.mem := hmemA ▸ hfm.writeTmp hi tv
    have hrC1 : sA.mem.read64 (p.r + off8 i) = rC := by
      rw [hmemA]; exact read64_write64_disjoint s.mem (elem8_disjoint_of_ranges hn64 (checkDisjoint_sound _ _ _ _ gTR) hi hi) tv
    have hprevR1 : sA.mem.read64 (p.res + off8 (i - 1)) = prevR := by
      rw [hmemA, read64_write64_disjoint s.mem (disjoint8_symm (elem8_disjoint_of_ranges hn64 (checkDisjoint_sound _ _ _ _ gRT) (by omega) hi)) tv, hprevR]
    obtain ⟨sB, hSB, hpcB, hrunB, hspB, hmemB, hregB, hvB⟩ :=
      orig_fwd_p2 dc hD hn32 hi1 hi hpcA hrunA hloadA hfm1 hpsA hz
        ((hregA.2 8#5 (by decide)).trans h8) ((hregA.2 9#5 (by decide)).trans h9)
        ((hregA.2 10#5 (by decide)).trans h10) hregA.1
        ((hregA.2 13#5 (by decide)).trans h13) ((hregA.2 19#5 (by decide)).trans h19)
        hvA.1 hvA.2.1 hvA.2.2.1 hvA.2.2.2.1 hvA.2.2.2.2.1 hvA.2.2.2.2.2 hrC1 hprevR1
    obtain ⟨s', hS', hpc', hrun', hsp', hmem', hreg', hv0', hv1', hv2', hv8', hv9'⟩ :=
      orig_fwd_p3 dc hD hn32 hi hpcB hrunB (hmemB ▸ hloadA) (hmemB ▸ hfm1)
        hregB.2.2.2.1 hregB.2.2.2.2.1
        ((hregB.2.2.2.2.2 19#5 (by decide) (by decide)).trans ((hregA.2 19#5 (by decide)).trans h19))
        ((hregB.2.2.2.2.2 24#5 (by decide) (by decide)).trans ((hregA.2 24#5 (by decide)).trans h24))
        hvB.1 hvB.2.1 hvB.2.2.1 hvB.2.2.2.1 hvB.2.2.2.2.1 hvB.2.2.2.2.2.1 hvB.2.2.2.2.2.2.1 hvB.2.2.2.2.2.2.2
    exact ⟨s', Core.Steps.trans (Core.Steps.trans hSA hSB) hS', hpc', hrun', hsp'.trans (hspB.trans hspA),
      by rw [hmem', hmemB, hmemA],
      hreg' ▸ hregB.1, hreg' ▸ hregB.2.1, hreg' ▸ hregB.2.2.1, hreg' ▸ hregB.2.2.2.2.1,
      fun j h19' h30' => (by rw [hreg']; exact (hregB.2.2.2.2.2 j h19' h30').trans (hregA.2 j (by intro h; subst h; simp at h19'))),
      hv0', hv1', hv2', hv8', hv9'⟩
  · rw [thomasFwdStep_none hz]; dsimp only
    obtain ⟨_, hfEc4, hdEc4⟩ := Option.bind_eq_some_iff.mp dc.iec4
    let sEx : State := { sA with pc := 0xa3bee4#64 }
    have tEx : HwS sA sEx := hwStep_bCond_to (s := sA) hrunA (fetchMem_of_loaded hloadA (hpcA ▸ hfEc4) hdEc4)
      (by rw [hpsA]; exact hz) (by rw [hpcA]; decide)
    exact ⟨sEx, Core.Steps.trans hSA (.step ⟨hpcA ▸ hD 0xa3bcec#64 (by decide) (by decide), hrunA⟩ tEx (.refl _)), rfl, hrunA⟩

/-- Induction over `k` iterations of the original forward loop (`0xa3bcc4..0xa3bd1c`). -/
private theorem orig_direct_fwd_loop {Z : Word → Prop} {c : Code} {D : Dom}
    (dc : DirectOrigDec c) (hD : ∀ a : Word, a.toNat ≥ 0xa3bc84 → a.toNat < 0xa3bd74 → D.mem a)
    {x22 x23 a b : Word} {p : DirectPtrs} {n : Nat}
    (hn32 : n < 2 ^ 32) (hg : directGuards p n = true) {m0 : Memory}
    (hfm0 : DirectFastMemOk Z x22 x23 p n m0) :
    ∀ (k i : Nat) (s : State) (beta prevR : Word) (resMap tmpMap : Nat → Word),
      1 ≤ i → i + k = n → k ≥ 1 →
      s.pc = 0xa3bcc4#64 → s.status = .Running → c.LoadedA s.mem →
      DirectFastMemOk Z x22 x23 p n s.mem →
      MemModScratch Z p n m0 s.mem →
      (∀ t < i, s.mem.read64 (p.res + off8 t) = resMap t) →
      (∀ t, 1 ≤ t → t < i → s.mem.read64 (p.tmp + off8 t) = tmpMap t) →
      resMap (i - 1) = prevR →
      s.regs.read 8#5 = p.tmp → s.regs.read 9#5 = p.r →
      s.regs.read 10#5 = BitVec.ofNat 64 (i - 1) → s.regs.read 13#5 = BitVec.ofNat 64 i →
      s.regs.read 19#5 = p.res → s.regs.read 22#5 = x22 → s.regs.read 23#5 = x23 →
      s.regs.read 24#5 = BitVec.ofNat 64 n →
      s.regs.read 25#5 = p.l → s.regs.read 26#5 = p.d → s.regs.read 27#5 = p.u →
      s.readVReg64 0#5 = one64 → s.readVReg64 1#5 = beta →
      s.readVReg64 2#5 = fpNeg fpFormat64 a →
      s.readVReg64 8#5 = b → s.readVReg64 9#5 = a →
      match fwdSweep (arrOfMem a b p m0) id i k beta prevR resMap tmpMap with
      | none => ∃ s', Core.Steps HwS (InD D) s s' ∧ s'.pc = 0xa3bee4#64 ∧ s'.status = .Running
      | some (_, _, resOut, tmpOut) =>
        ∃ s', Core.Steps HwS (InD D) s s' ∧ s'.pc = 0xa3bd20#64 ∧ s'.status = .Running ∧
          s'.sp = s.sp ∧ c.LoadedA s'.mem ∧ DirectFastMemOk Z x22 x23 p n s'.mem ∧
          MemMatchesMaps Z p n m0 s'.mem resOut tmpOut ∧
          s'.regs.read 8#5 = p.tmp ∧
          (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → s'.regs.read j = s.regs.read j) ∧
          s'.readVReg64 8#5 = b ∧ s'.readVReg64 9#5 = a := by
  intro k; induction k with
  | zero => intro _ _ _ _ _ _ _ _ hk; omega
  | succ k ih =>
    intro i s beta prevR resMap tmpMap hi1 hik _ hpc hrun hload hfm hscr hresEq htmpEq hprev
      h8 h9 h10 h13 h19 h22 h23 h24 h25 h26 h27 hd0 hd1 hd2 hd8 hd9
    have hn64 : 8 * n < 2 ^ 64 := by omega
    have hi : i < n := by omega
    have hprevM : s.mem.read64 (p.res + off8 (i - 1)) = prevR := (hresEq (i - 1) (by omega)).trans hprev
    have hStep := orig_direct_fwd_step dc hD hn32 hi1 hi hg hpc hrun hload hfm h8 h9 h10 h13 h19 h24 h25 h26 h27 hd0 (hd9 ▸ hd2) hprevM
    have ⟨hrA, hlA, hdA, huA⟩ := arrOfMem_eq_of_scratch hn64 hg hfm0 hscr
    have hStepEq :
        thomasFwdStep (arrOfMem (s.readVReg64 9#5) (s.readVReg64 8#5) p s.mem).a
          (arrOfMem (s.readVReg64 9#5) (s.readVReg64 8#5) p s.mem).b
          ((arrOfMem (s.readVReg64 9#5) (s.readVReg64 8#5) p s.mem).u (i - 1))
          ((arrOfMem (s.readVReg64 9#5) (s.readVReg64 8#5) p s.mem).l i)
          ((arrOfMem (s.readVReg64 9#5) (s.readVReg64 8#5) p s.mem).d i)
          ((arrOfMem (s.readVReg64 9#5) (s.readVReg64 8#5) p s.mem).r i) (s.readVReg64 1#5) prevR =
        thomasFwdStep (arrOfMem a b p m0).a (arrOfMem a b p m0).b
          ((arrOfMem a b p m0).u (i - 1)) ((arrOfMem a b p m0).l i)
          ((arrOfMem a b p m0).d i) ((arrOfMem a b p m0).r i) beta prevR := by
      simp only [arrOfMem, hd9, hd8, hd1, huA (i - 1) (by omega), hlA i hi, hdA i hi, hrA i hi]
    dsimp only at hStep; rw [hStepEq] at hStep
    simp only [fwdSweep, id_eq]
    cases hst : thomasFwdStep (arrOfMem a b p m0).a (arrOfMem a b p m0).b
        ((arrOfMem a b p m0).u (i - 1)) ((arrOfMem a b p m0).l i)
        ((arrOfMem a b p m0).d i) ((arrOfMem a b p m0).r i) beta prevR with
    | none => rw [hst] at hStep; exact hStep
    | some v =>
      rcases v with ⟨tv, beta', res'⟩
      rw [hst] at hStep
      obtain ⟨s1, hS1, hpc1, hrun1, hsp1, hmem1, h8_1, h9_1, h10_1, h13_1, hreg1, hd0_1, hd1_1, hd2_1, hd8_1, hd9_1⟩ := hStep
      have hfm1 : DirectFastMemOk Z x22 x23 p n s1.mem := by
        rw [hmem1]; exact (hfm.writeTmp hi tv).writeRes hi res'
      have hload1 : c.LoadedA s1.mem := by
        rw [hmem1]
        have hl1 : c.LoadedA (s.mem.write64 (p.tmp + off8 i) tv) := loadedA_write64 hload (hfm.wrTmp i hi1 hi)
        exact loadedA_write64 hl1 ((hfm.writeTmp hi tv).wrRes i hi)
      have hscr1 : MemModScratch Z p n m0 s1.mem := by
        rw [hmem1]; exact memModScratch_writeRes (memModScratch_writeTmp hscr hi1 hi tv) hi res'
      have hg' := hg; unfold directGuards at hg'; simp only [Bool.and_eq_true] at hg'
      have gRT := hg'.1.1.1.1.1.1.1.1
      have hDisjRT := checkDisjoint_sound _ _ _ _ gRT
      have hres1 : ∀ t < i + 1, s1.mem.read64 (p.res + off8 t) = (fun x => if x = i then res' else resMap x) t := by
        intro t ht; rw [hmem1]
        by_cases hti : t = i
        · subst hti; simp [read64_write64_eq]
        · simp only [hti, ↓reduceIte]
          rw [read64_write64_disjoint _ (elem8_same_disjoint hn64 hDisjRT.1 (Ne.symm hti) hi (by omega)),
              read64_write64_disjoint _ (disjoint8_symm (elem8_disjoint_of_ranges hn64 hDisjRT (by omega) hi))]
          exact hresEq t (by omega)
      have htmp1 : ∀ t, 1 ≤ t → t < i + 1 → s1.mem.read64 (p.tmp + off8 t) = (fun x => if x = i then tv else tmpMap x) t := by
        intro t ht1 ht; rw [hmem1]
        rw [read64_write64_disjoint _ (elem8_disjoint_of_ranges hn64 hDisjRT hi (by omega))]
        by_cases hti : t = i
        · subst hti; simp [read64_write64_eq]
        · simp only [hti, ↓reduceIte]
          rw [read64_write64_disjoint _ (elem8_same_disjoint hn64 hDisjRT.2.1 (Ne.symm hti) hi (by omega))]
          exact htmpEq t ht1 (by omega)
      cases k with
      | zero =>
        simp only [fwdSweep]
        have hpcEnd : s1.pc = 0xa3bd20#64 := by rw [hpc1]; simp [show ¬ (i + 1 < n) by omega]
        exact ⟨s1, hS1, hpcEnd, hrun1, hsp1, hload1, hfm1,
          ⟨fun t ht => hres1 t (by omega), fun t h1' ht => htmp1 t h1' (by omega), hscr1⟩,
          h8_1, hreg1, hd8_1.trans hd8, hd9_1.trans hd9⟩
      | succ k' =>
        have hlt : i + 1 < n := by omega
        have hpcNext : s1.pc = 0xa3bcc4#64 := by rw [hpc1]; simp [hlt]
        have hRest := ih (i + 1) s1 beta' res' _ _ (by omega) (by omega) (by omega) hpcNext hrun1 hload1 hfm1 hscr1
          hres1 htmp1 (by simp) h8_1 h9_1 h10_1 h13_1
          ((hreg1 19#5 (by decide) (by decide)).trans h19) ((hreg1 22#5 (by decide) (by decide)).trans h22)
          ((hreg1 23#5 (by decide) (by decide)).trans h23) ((hreg1 24#5 (by decide) (by decide)).trans h24)
          ((hreg1 25#5 (by decide) (by decide)).trans h25) ((hreg1 26#5 (by decide) (by decide)).trans h26)
          ((hreg1 27#5 (by decide) (by decide)).trans h27)
          hd0_1 hd1_1 (by rw [hd2_1, hd9]) (hd8_1.trans hd8) (hd9_1.trans hd9)
        cases hfw : fwdSweep (arrOfMem a b p m0) id (i + 1) (k' + 1) beta' res'
            (fun x => if x = i then res' else resMap x) (fun x => if x = i then tv else tmpMap x) with
        | none =>
          dsimp only; rw [hfw] at hRest ⊢; obtain ⟨sEx, hSEx, hpcEx, hrunEx⟩ := hRest
          exact ⟨sEx, Core.Steps.trans hS1 hSEx, hpcEx, hrunEx⟩
        | some out =>
          rcases out with ⟨_, _, resOut, tmpOut⟩
          dsimp only; rw [hfw] at hRest ⊢
          obtain ⟨sEnd, hSEnd, hpcEnd, hrunEnd, hspEnd, hloadEnd, hfmEnd, hmatEnd, h8End, hregEnd, hd8End, hd9End⟩ := hRest
          exact ⟨sEnd, Core.Steps.trans hS1 hSEnd, hpcEnd, hrunEnd, hspEnd.trans hsp1, hloadEnd, hfmEnd, hmatEnd,
            h8End, fun j hj1 hj2 => (hregEnd j hj1 hj2).trans (hreg1 j hj1 hj2), hd8End, hd9End⟩

/-- Original backward loop (`0xa3bd34..0xa3bd54`) for `k` iterations down to `j = 1`. -/
private theorem orig_direct_bwd_loop {Z : Word → Prop} {c : Code} {D : Dom}
    (dc : DirectOrigDec c) (hD : ∀ a : Word, a.toNat ≥ 0xa3bc84 → a.toNat < 0xa3bd74 → D.mem a)
    {x22 x23 : Word} {p : DirectPtrs} {n : Nat}
    (hn32 : n < 2 ^ 32) (hg : directGuards p n = true) {m0 : Memory} {tmpMap : Nat → Word} :
    ∀ (k : Nat) (s : State) (resMap : Nat → Word),
      1 ≤ k → k + 1 < n →
      s.pc = 0xa3bd34#64 → s.status = .Running → c.LoadedA s.mem →
      DirectFastMemOk Z x22 x23 p n s.mem →
      MemMatchesMaps Z p n m0 s.mem resMap tmpMap →
      s.regs.read 8#5 = p.tmp → s.regs.read 9#5 = BitVec.ofNat 64 k →
      s.regs.read 19#5 = p.res →
      ∃ s', Core.Steps HwS (InD D) s s' ∧ s'.pc = 0xa3bd58#64 ∧ s'.status = .Running ∧
        s'.sp = s.sp ∧ c.LoadedA s'.mem ∧ DirectFastMemOk Z x22 x23 p n s'.mem ∧
        MemMatchesMaps Z p n m0 s'.mem (bwdSweep id tmpMap (k + 1) k resMap) tmpMap ∧
        s'.regs.read 8#5 = p.tmp ∧
        (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → s'.regs.read j = s.regs.read j) ∧
        s'.readVReg64 8#5 = s.readVReg64 8#5 ∧ s'.readVReg64 9#5 = s.readVReg64 9#5 := by
  intro k; induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    intro s resMap _ hkN hpc hrun hload hfm hmat h8 h9 h19
    have hn64 : 8 * n < 2 ^ 64 := by omega
    have hg' := hg; unfold directGuards at hg'; simp only [Bool.and_eq_true] at hg'
    have hDisjRT := checkDisjoint_sound _ _ _ _ hg'.1.1.1.1.1.1.1.1
    let off := off8 (k + 1)
    let psSub := (AddWithCarry64 (BitVec.ofNat 64 (k + 1)) (~~~1#64) true).2
    let vCur := resMap (k + 1)
    let vNext := resMap (k + 2)
    let vTmp := tmpMap (k + 2)
    let vNew := thomasBwdStep vTmp vNext vCur
    let m' := s.mem.write64 (p.res + off) vNew
    -- 8 steps: 0xa3bd34..0xa3bd50, flat depth-1 states
    have hsh : BitVec.ofNat 64 (k + 1) <<< 3 = off := ofNat_shl3 (k + 1) (by omega)
    have hsub1 : BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
      have hk1 : k + 1 < 2 ^ 64 := by omega
      have hk0 : k < 2 ^ 64 := by omega
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hk0]
      change (18446744073709551615 + (k + 1)) % 18446744073709551616 = k
      rw [show 18446744073709551615 + (k + 1) = 18446744073709551616 + k by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hk0]
    let r1 := s.regs.write 10#5 off
    let r2 := r1.write 9#5 (BitVec.ofNat 64 k)
    let r3 := r2.write 11#5 (p.tmp + off)
    let r4 := r3.write 10#5 (p.res + off)
    let v5 := (s.vregs.write 2#5 (vCur.zeroExtend 128)).write 1#5 (vNext.zeroExtend 128)
    let v6 := v5.write 0#5 (vTmp.zeroExtend 128)
    let v7 := v6.write 0#5 (vNew.zeroExtend 128)
    let f7 := s.fpsr ||| evalFp3OpFlags64 false true vTmp vNext vCur
    let s1 : State := { s with pc := 0xa3bd38#64, regs := r1 }
    let s2 : State := { s with pc := 0xa3bd3c#64, regs := r2, pstate := psSub }
    let s3 : State := { s with pc := 0xa3bd40#64, regs := r3, pstate := psSub }
    let s4 : State := { s with pc := 0xa3bd44#64, regs := r4, pstate := psSub }
    let s5 : State := { s with pc := 0xa3bd48#64, regs := r4, vregs := v5, pstate := psSub }
    let s6 : State := { s with pc := 0xa3bd4c#64, regs := r4, vregs := v6, pstate := psSub }
    let s7 : State := { s with pc := 0xa3bd50#64, regs := r4, vregs := v7, pstate := psSub, fpsr := f7 }
    let s8 : State := { s with pc := 0xa3bd54#64, regs := r4, vregs := v7, pstate := psSub, fpsr := f7, mem := m' }
    have t0 : HwS s s1 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.if0c
      have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
      rw [exec_lsl3_64 s (by decide) (by decide)] at this
      simpa only [s1, r1, h9, hsh, hpc, State.advancePC, setR, show (0xa3bd34#64 : Word) + 4#64 = 0xa3bd38#64 by decide] using this
    have t1 : HwS s1 s2 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.if10
      have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_sub_imm64_s s1 (by decide) (by decide) 1#12] at this
      have hr9 : s1.regs.read 9#5 = BitVec.ofNat 64 (k + 1) := by simp [s1, r1, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5), h9]
      rw [hr9, show (1#12 : BitVec 12).zeroExtend 64 = 1#64 by decide, hsub1] at this
      simpa only [s2, s1, r2, psSub, State.advancePC, State.setPState, setR, show (0xa3bd38#64 : Word) + 4#64 = 0xa3bd3c#64 by decide] using this
    have t2 : HwS s2 s3 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.if14
      have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_add_reg0 s2 (by decide) (by decide) (by decide)] at this
      have hr8 : s2.regs.read 8#5 = p.tmp := by simp [s2, r2, r1, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5), read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5), h8]
      have hr10 : s2.regs.read 10#5 = off := by simp [s2, r2, r1, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 9#5)]
      rw [hr8, hr10] at this; simpa only [s3, s2, r3, State.advancePC, setR, show (0xa3bd3c#64 : Word) + 4#64 = 0xa3bd40#64 by decide] using this
    have t3 : HwS s3 s4 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.if18
      have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_add_reg0 s3 (by decide) (by decide) (by decide)] at this
      have hr19 : s3.regs.read 19#5 = p.res := by simp [s3, r3, r2, r1, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 11#5), read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 9#5), read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 10#5), h19]
      have hr10 : s3.regs.read 10#5 = off := by simp [s3, r3, r2, r1, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 11#5), read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 9#5)]
      rw [hr19, hr10] at this; simpa only [s4, s3, r4, State.advancePC, setR, show (0xa3bd40#64 : Word) + 4#64 = 0xa3bd44#64 by decide] using this
    have t4 : HwS s4 s5 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.if1c
      have hr10 : s4.regs.read 10#5 = p.res + off := by simp [s4, r4]
      have hcr1 : s4.mem.canRead (s4.regs.read 10#5 + 0#64) 8 = true := by rw [hr10]; simpa [s4] using hfm.rdRes (k + 1) (by omega)
      have hcr2 : s4.mem.canRead (s4.regs.read 10#5 + 0#64 + 8#64) 8 = true := by
        rw [hr10, BitVec.add_zero, show p.res + off + 8#64 = p.res + off8 (k + 2) from (addr_off8_succ p.res (k + 1)).symm]
        exact hfm.rdRes (k + 2) (by omega)
      have := hwStep_of_fetch (s := s4) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_ldp_d_off s4 2#5 1#5 (by decide) 0#64 hcr1 hcr2, hr10, BitVec.add_zero] at this
      have hv1 : s.mem.read64 (p.res + off) = vCur := hmat.resEq (k + 1) (by omega)
      have hv2 : s.mem.read64 (p.res + off + 8#64) = vNext := by
        rw [show p.res + off + 8#64 = p.res + off8 (k + 2) from (addr_off8_succ p.res (k + 1)).symm]
        exact hmat.resEq (k + 2) (by omega)
      simpa only [s5, s4, v5, hv1, hv2, State.advancePC, setD, show (0xa3bd44#64 : Word) + 4#64 = 0xa3bd48#64 by decide] using this
    have t5 : HwS s5 s6 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.if20
      have hr11 : s5.regs.read 11#5 = p.tmp + off := by simp [s5, r4, r3, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 10#5)]
      have ha : s5.regs.read 11#5 + 8#64 = p.tmp + off8 (k + 2) := by rw [hr11, ← addr_off8_succ]
      have := hwStep_of_fetch (s := s5) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_ldr_d_off s5 0#5 (by decide) 8#64 (by rw [ha]; exact hfm.rdTmp (k + 2) (by omega) (by omega)), ha] at this
      have hvt : s.mem.read64 (p.tmp + off8 (k + 2)) = vTmp := hmat.tmpEq (k + 2) (by omega) (by omega)
      simpa only [s6, s5, v6, hvt, State.advancePC, setD, show (0xa3bd48#64 : Word) + 4#64 = 0xa3bd4c#64 by decide] using this
    have t6 : HwS s6 s7 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.if24
      have := hwStep_of_fetch (s := s6) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_fmsub64 s6 0#5 0#5 1#5 2#5] at this
      have h0 : s6.readVReg64 0#5 = vTmp := by simp [State.readVReg64, State.readVReg128, s6, v6, vread64_write_eq]
      have h1 : s6.readVReg64 1#5 = vNext := by simp [State.readVReg64, State.readVReg128, s6, v6, v5, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 0#5), vread64_write_eq]
      have h2 : s6.readVReg64 2#5 = vCur := by simp [State.readVReg64, State.readVReg128, s6, v6, v5, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 0#5), vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5), vread64_write_eq]
      rw [h0, h1, h2] at this; simpa only [s7, s6, v7, f7, vNew, thomasBwdStep, State.advancePC, State.orFpsr, setD, show (0xa3bd4c#64 : Word) + 4#64 = 0xa3bd50#64 by decide] using this
    have t7 : HwS s7 s8 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.if28
      have hr10 : s7.regs.read 10#5 = p.res + off := by simp [s7, r4]
      have := hwStep_of_fetch (s := s7) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_str_d_off s7 0#5 (by decide) 0#64 (by rw [hr10, BitVec.add_zero]; exact hfm.wrRes (k + 1) (by omega)), hr10, BitVec.add_zero] at this
      have h0 : s7.readVReg64 0#5 = vNew := by simp [State.readVReg64, State.readVReg128, s7, v7, vread64_write_eq]
      rw [h0] at this; simpa only [s8, s7, m', State.advancePC, State.setMem, show (0xa3bd50#64 : Word) + 4#64 = 0xa3bd54#64 by decide] using this
    have hload8 : c.LoadedA m' := loadedA_write64 hload (hfm.wrRes (k + 1) (by omega))
    have hfm8 : DirectFastMemOk Z x22 x23 p n m' := hfm.writeRes (by omega) vNew
    let resMap' := fun x => if x = k + 1 then vNew else resMap x
    have hmat8 : MemMatchesMaps Z p n m0 m' resMap' tmpMap := {
      resEq := fun t ht => by
        by_cases htk : t = k + 1
        · subst htk; simp [m', resMap', off, read64_write64_eq]
        · simp only [resMap', htk, ↓reduceIte, m', off]
          rw [read64_write64_disjoint _ (elem8_same_disjoint hn64 hDisjRT.1 (Ne.symm htk) (by omega) ht)]
          exact hmat.resEq t ht
      tmpEq := fun t h1' ht => by
        simp only [m', off]
        rw [read64_write64_disjoint _ (elem8_disjoint_of_ranges hn64 hDisjRT (by omega) ht)]
        exact hmat.tmpEq t h1' ht
      frame := memModScratch_writeRes hmat.frame (by omega) vNew }
    have hS8 : Core.Steps HwS (InD D) s s8 :=
      .step ⟨hpc ▸ hD 0xa3bd34#64 (by decide) (by decide), hrun⟩ t0
      (.step ⟨hD 0xa3bd38#64 (by decide) (by decide), hrun⟩ t1 (.step ⟨hD 0xa3bd3c#64 (by decide) (by decide), hrun⟩ t2
      (.step ⟨hD 0xa3bd40#64 (by decide) (by decide), hrun⟩ t3 (.step ⟨hD 0xa3bd44#64 (by decide) (by decide), hrun⟩ t4
      (.step ⟨hD 0xa3bd48#64 (by decide) (by decide), hrun⟩ t5 (.step ⟨hD 0xa3bd4c#64 (by decide) (by decide), hrun⟩ t6
      (.step ⟨hD 0xa3bd50#64 (by decide) (by decide), hrun⟩ t7 (.refl _))))))))
    have hreg8 : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → s8.regs.read j = s.regs.read j := by
      intro j h19' _
      have h10' : j ≠ 10#5 := by intro h; subst h; simp at h19'
      have h11' : j ≠ 11#5 := by intro h; subst h; simp at h19'
      have h9'  : j ≠ 9#5  := by intro h; subst h; simp at h19'
      simp [s8, r4, r3, r2, r1, read_write_ne _ h10', read_write_ne _ h11', read_write_ne _ h9']
    have hv8_8 : s8.readVReg64 8#5 = s.readVReg64 8#5 := by
      simp [State.readVReg64, State.readVReg128, s8, v7, v6, v5, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 2#5)]
    have hv8_9 : s8.readVReg64 9#5 = s.readVReg64 9#5 := by
      simp [State.readVReg64, State.readVReg128, s8, v7, v6, v5, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 2#5)]
    have h8_8 : s8.regs.read 8#5 = p.tmp := by
      simp [s8, r4, r3, r2, r1, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5), read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 11#5), read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5), h8]
    obtain ⟨_, hfF2c, hdF2c⟩ := Option.bind_eq_some_iff.mp dc.if2c
    cases k with
    | zero =>
      have hne : ConditionHolds .NE psSub = false := by rw [condNE_sub_eq]; decide
      let s9 : State := { s8 with pc := 0xa3bd58#64 }
      have t8 : HwS s8 s9 := hwStep_bCond_fall (s := s8) hrun (fetchMem_of_loaded hload8 hfF2c hdF2c) hne (by show (0xa3bd54#64 : Word) + 4#64 = 0xa3bd58#64; decide)
      refine ⟨s9, Core.Steps.trans hS8 (.step ⟨hD 0xa3bd54#64 (by decide) (by decide), hrun⟩ t8 (.refl _)),
        rfl, hrun, rfl, hload8, hfm8, ?_, h8_8, hreg8, hv8_8, hv8_9⟩
      simpa only [bwdSweep, id_eq, Nat.add_sub_cancel, vNew, vTmp, vNext, vCur] using hmat8
    | succ k' =>
      have hne : ConditionHolds .NE psSub = true := by
        rw [condNE_sub_eq]; simp only [bne_iff_ne, ne_eq]
        intro heq; have ht := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k' + 2 < 2 ^ 64)] at ht
      let s9 : State := { s8 with pc := 0xa3bd34#64 }
      have t8 : HwS s8 s9 := hwStep_bCond_to (s := s8) hrun (fetchMem_of_loaded hload8 hfF2c hdF2c) hne (by show (0xa3bd54#64 : Word) + (0xa3bd34#64 - 0xa3bd54#64) = 0xa3bd34#64; decide)
      have h9_9 : s9.regs.read 9#5 = BitVec.ofNat 64 (k' + 1) := by
        simp [s9, s8, r4, r3, r2, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5), read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 11#5)]
      obtain ⟨sEnd, hSEnd, hpcEnd, hrunEnd, hspEnd, hloadEnd, hfmEnd, hmatEnd, h8End, hregEnd, hd8End, hd9End⟩ :=
        ih s9 resMap' (by omega) (by omega) rfl hrun hload8 hfm8 hmat8 h8_8 h9_9 ((hreg8 19#5 (by decide) (by decide)).trans h19)
      refine ⟨sEnd, Core.Steps.trans (Core.Steps.trans hS8 (.step ⟨hD 0xa3bd54#64 (by decide) (by decide), hrun⟩ t8 (.refl _))) hSEnd,
        hpcEnd, hrunEnd, hspEnd, hloadEnd, hfmEnd, ?_, h8End,
        fun j hj1 hj2 => (hregEnd j hj1 hj2).trans (hreg8 j hj1 hj2), hd8End.trans hv8_8, hd9End.trans hv8_9⟩
      exact hmatEnd

/-- Prologue helper for `orig_direct_run` (`0xa3bc90..0xa3bcc4`, 13 instructions, non-zero initial pivot). -/
private theorem orig_direct_prologue {Z : Word → Prop} {c : Code} {D : Dom}
    (dc : DirectOrigDec c) (hD : ∀ a : Word, a.toNat ≥ 0xa3bc84 → a.toNat < 0xa3bd74 → D.mem a)
    {s2 : State} {x22 x23 : Word} {p : DirectPtrs} {n : Nat}
    (hn8 : n ≥ 8) (hn32 : n < 2 ^ 32)
    (hpc2 : s2.pc = 0xa3bc90#64) (hrun : s2.status = .Running) (hload : c.LoadedA s2.mem)
    (hfm : DirectFastMemOk Z x22 x23 p n s2.mem)
    (h19 : s2.regs.read 19#5 = p.res) (h22 : s2.regs.read 22#5 = x22) (h23 : s2.regs.read 23#5 = x23)
    (h24 : s2.regs.read 24#5 = BitVec.ofNat 64 n)
    {a b denom0 r0 : Word}
    (hps2 : s2.pstate = evalFpCmp64 false denom0 0#64) (hz0 : (evalFpCmp64 false denom0 0#64).z = false)
    (hv1 : s2.readVReg64 1#5 = denom0) (hv8 : s2.readVReg64 8#5 = b) (hv9 : s2.readVReg64 9#5 = a)
    (hr0 : s2.mem.read64 p.r = r0) :
    let beta0 := fpDiv64 one64 denom0
    let res0 := fpMul64 beta0 r0
    ∃ sP, Core.Steps HwS (InD D) s2 sP ∧ sP.pc = 0xa3bcc4#64 ∧ sP.status = .Running ∧
      sP.sp = s2.sp ∧ sP.mem = s2.mem.write64 p.res res0 ∧ c.LoadedA sP.mem ∧
      (sP.regs.read 8#5 = p.tmp ∧ sP.regs.read 9#5 = p.r ∧ sP.regs.read 10#5 = 0#64 ∧ sP.regs.read 13#5 = 1#64 ∧
       ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → sP.regs.read j = s2.regs.read j) ∧
      (sP.readVReg64 0#5 = one64 ∧ sP.readVReg64 1#5 = beta0 ∧ sP.readVReg64 2#5 = fpNeg fpFormat64 a ∧
       sP.readVReg64 8#5 = b ∧ sP.readVReg64 9#5 = a) := by
  let beta0 := fpDiv64 one64 denom0
  let res0 := fpMul64 beta0 r0
  let m1 := s2.mem.write64 p.res res0
  let psN1 := (AddWithCarry64 (BitVec.ofNat 64 n) (~~~1#64) true).2
  let v2 := s2.vregs.write 0#5 (one64.zeroExtend 128)
  let v5 := v2.write 1#5 (beta0.zeroExtend 128)
  let v6 := v5.write 2#5 (r0.zeroExtend 128)
  let v7 := v6.write 2#5 (res0.zeroExtend 128)
  let negA : Word := fpNeg fpFormat64 a
  let v10 := v7.write 2#5 (negA.zeroExtend 128)
  let f5 := s2.fpsr ||| evalFp2OpFlags64 1#4 one64 denom0
  let f7 := f5 ||| evalFp2OpFlags64 0#4 beta0 r0
  let r3 := s2.regs.write 9#5 p.r
  let r11 := r3.write 10#5 0#64
  let r12 := r11.write 8#5 p.tmp
  let r13 := r12.write 13#5 1#64
  let u1 : State := { s2 with pc := 0xa3bc94#64 }
  let u2 : State := { s2 with pc := 0xa3bc98#64, vregs := v2 }
  let u3 : State := { s2 with pc := 0xa3bc9c#64, regs := r3, vregs := v2 }
  let u4 : State := { s2 with pc := 0xa3bca0#64, regs := r3, vregs := v2, pstate := psN1 }
  let u5 : State := { s2 with pc := 0xa3bca4#64, regs := r3, vregs := v5, pstate := psN1, fpsr := f5 }
  let u6 : State := { s2 with pc := 0xa3bca8#64, regs := r3, vregs := v6, pstate := psN1, fpsr := f5 }
  let u7 : State := { s2 with pc := 0xa3bcac#64, regs := r3, vregs := v7, pstate := psN1, fpsr := f7 }
  let u8 : State := { s2 with pc := 0xa3bcb0#64, regs := r3, vregs := v7, pstate := psN1, fpsr := f7, mem := m1 }
  let u9 : State := { s2 with pc := 0xa3bcb4#64, regs := r3, vregs := v7, pstate := psN1, fpsr := f7, mem := m1 }
  let u10 : State := { s2 with pc := 0xa3bcb8#64, regs := r3, vregs := v10, pstate := psN1, fpsr := f7, mem := m1 }
  let u11 : State := { s2 with pc := 0xa3bcbc#64, regs := r11, vregs := v10, pstate := psN1, fpsr := f7, mem := m1 }
  let u12 : State := { s2 with pc := 0xa3bcc0#64, regs := r12, vregs := v10, pstate := psN1, fpsr := f7, mem := m1 }
  let u13 : State := { s2 with pc := 0xa3bcc4#64, regs := r13, vregs := v10, pstate := psN1, fpsr := f7, mem := m1 }
  obtain ⟨_, hfE68, hdE68⟩ := Option.bind_eq_some_iff.mp dc.ie68
  have p0 : HwS s2 u1 := hwStep_bCond_fall (s := s2) hrun (fetchMem_of_loaded hload (hpc2 ▸ hfE68) hdE68) (by rw [hps2]; exact hz0) (by rw [hpc2]; decide)
  have p1 : HwS u1 u2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ie6c
    have := hwStep_of_fetch (s := u1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fmov_one64 u1 0#5] at this; simpa only [u2, u1, v2, one64, State.advancePC, setD, show (0xa3bc94#64 : Word) + 4#64 = 0xa3bc98#64 by decide] using this
  have p2 : HwS u2 u3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ie70
    have := hwStep_of_fetch (s := u2) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_ldr64_off u2 (by decide) (by decide) 0#64 (by simp only [u2, h23, BitVec.add_zero]; exact hfm.rdPtrR)] at this
    simpa only [u3, u2, r3, h23, BitVec.add_zero, hfm.valPtrR, State.advancePC, setR, show (0xa3bc98#64 : Word) + 4#64 = 0xa3bc9c#64 by decide] using this
  have p3 : HwS u3 u4 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ie74
    have := hwStep_of_fetch (s := u3) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_cmp_imm64 u3 (by decide) 1#12] at this
    have h24_3 : u3.regs.read 24#5 = BitVec.ofNat 64 n := by simp [u3, r3, read_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 9#5), h24]
    rw [h24_3, show (1#12 : BitVec 12).zeroExtend 64 = 1#64 by decide] at this
    simpa only [u4, u3, psN1, State.advancePC, State.setPState, show (0xa3bc9c#64 : Word) + 4#64 = 0xa3bca0#64 by decide] using this
  have p4 : HwS u4 u5 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ie78
    have := hwStep_of_fetch (s := u4) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fdiv64 u4 1#5 0#5 1#5] at this
    have h0_4 : u4.readVReg64 0#5 = one64 := by simp only [State.readVReg64, State.readVReg128, u4, v2, vread64_write_eq]
    have h1_4 : u4.readVReg64 1#5 = denom0 := by simp only [State.readVReg64, State.readVReg128, u4, v2, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 0#5)]; exact hv1
    rw [h0_4, h1_4] at this; simpa only [u5, u4, v5, f5, beta0, State.advancePC, State.orFpsr, setD, show (0xa3bca0#64 : Word) + 4#64 = 0xa3bca4#64 by decide] using this
  have p5 : HwS u5 u6 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ie7c
    have hr9 : u5.regs.read 9#5 = p.r := by simp [u5, r3]
    have := hwStep_of_fetch (s := u5) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_ldr_d_off u5 2#5 (by decide) 0#64 (by rw [hr9, BitVec.add_zero]; simpa [off8] using hfm.rdR 0 (by omega)), hr9, BitVec.add_zero] at this
    simpa only [u6, u5, v6, hr0, State.advancePC, setD, show (0xa3bca4#64 : Word) + 4#64 = 0xa3bca8#64 by decide] using this
  have p6 : HwS u6 u7 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ie80
    have := hwStep_of_fetch (s := u6) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fmul64 u6 2#5 1#5 2#5] at this
    have h1_6 : u6.readVReg64 1#5 = beta0 := by simp only [State.readVReg64, State.readVReg128, u6, v6, v5, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5), vread64_write_eq]
    have h2_6 : u6.readVReg64 2#5 = r0 := by simp only [State.readVReg64, State.readVReg128, u6, v6, vread64_write_eq]
    rw [h1_6, h2_6] at this; simpa only [u7, u6, v7, f7, res0, State.advancePC, State.orFpsr, setD, show (0xa3bca8#64 : Word) + 4#64 = 0xa3bcac#64 by decide] using this
  have p7 : HwS u7 u8 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ie84
    have hr19 : u7.regs.read 19#5 = p.res := by simp [u7, r3, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 9#5), h19]
    have := hwStep_of_fetch (s := u7) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_str_d_off u7 2#5 (by decide) 0#64 (by rw [hr19, BitVec.add_zero]; simpa [off8] using hfm.wrRes 0 (by omega)), hr19, BitVec.add_zero] at this
    have h2_7 : u7.readVReg64 2#5 = res0 := by simp only [State.readVReg64, State.readVReg128, u7, v7, vread64_write_eq]
    rw [h2_7] at this; simpa only [u8, u7, m1, State.advancePC, State.setMem, show (0xa3bcac#64 : Word) + 4#64 = 0xa3bcb0#64 by decide] using this
  have hload8 : c.LoadedA m1 := loadedA_write64 hload (by simpa only [off8, Nat.mul_zero, BitVec.add_zero] using hfm.wrRes 0 (by omega))
  have hfm8 : DirectFastMemOk Z x22 x23 p n m1 := by
    simpa only [off8, Nat.mul_zero, BitVec.add_zero] using hfm.writeRes (show 0 < n by omega) res0
  have hlsF : ConditionHolds .LS psN1 = false := by
    rw [condLS_sub_eq, decide_eq_false_iff_not, BitVec.le_def]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]; omega
  have p8 : HwS u8 u9 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ie88
    exact hwStep_bCond_fall (s := u8) hrun (fetchMem_of_loaded hload8 hf hd) hlsF (by show (0xa3bcb0#64 : Word) + 4#64 = 0xa3bcb4#64; decide)
  have p9 : HwS u9 u10 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ie8c
    have := hwStep_of_fetch (s := u9) hrun (fetchMem_of_loaded hload8 hf hd) (by intro h; cases h)
    rw [exec_fneg64 u9 2#5 9#5] at this
    have h9_9 : u9.readVReg64 9#5 = a := by simp only [State.readVReg64, State.readVReg128, u9, v7, v6, v5, v2, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 2#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5)]; exact hv9
    rw [h9_9] at this
    simpa only [u10, u9, v10, negA, State.advancePC, setD, show (0xa3bcb4#64 : Word) + 4#64 = 0xa3bcb8#64 by decide] using this
  have p10 : HwS u10 u11 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ie90
    have := hwStep_of_fetch (s := u10) hrun (fetchMem_of_loaded hload8 hf hd) (by intro h; cases h)
    rw [exec_movz64_reg u10 (by decide)] at this
    simpa only [u11, u10, r11, State.advancePC, setR, show (0xa3bcb8#64 : Word) + 4#64 = 0xa3bcbc#64 by decide] using this
  have p11 : HwS u11 u12 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ie94
    have hr22 : u11.regs.read 22#5 = x22 := by simp [u11, r11, r3, read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 10#5), read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 9#5), h22]
    have := hwStep_of_fetch (s := u11) hrun (fetchMem_of_loaded hload8 hf hd) (by intro h; cases h)
    rw [exec_ldr64_off u11 (by decide) (by decide) 64#64 (by rw [hr22]; exact hfm8.rdPtrTmp), hr22] at this
    have hvt : m1.read64 (x22 + 64#64) = p.tmp := hfm8.valPtrTmp
    simpa only [u12, u11, r12, hvt, State.advancePC, setR, show (0xa3bcbc#64 : Word) + 4#64 = 0xa3bcc0#64 by decide] using this
  have p12 : HwS u12 u13 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ie98
    have := hwStep_of_fetch (s := u12) hrun (fetchMem_of_loaded hload8 hf hd) (by intro h; cases h)
    rw [exec_movz_imm32 u12 (by decide) 1#16] at this
    simpa only [u13, u12, r13, show ((1#16 : BitVec 16).zeroExtend 32).zeroExtend 64 = 1#64 by decide, State.advancePC, setR, show (0xa3bcc0#64 : Word) + 4#64 = 0xa3bcc4#64 by decide] using this
  exact ⟨u13,
    .step ⟨hpc2 ▸ hD 0xa3bc90#64 (by decide) (by decide), hrun⟩ p0 (.step ⟨hD 0xa3bc94#64 (by decide) (by decide), hrun⟩ p1
    (.step ⟨hD 0xa3bc98#64 (by decide) (by decide), hrun⟩ p2 (.step ⟨hD 0xa3bc9c#64 (by decide) (by decide), hrun⟩ p3
    (.step ⟨hD 0xa3bca0#64 (by decide) (by decide), hrun⟩ p4 (.step ⟨hD 0xa3bca4#64 (by decide) (by decide), hrun⟩ p5
    (.step ⟨hD 0xa3bca8#64 (by decide) (by decide), hrun⟩ p6 (.step ⟨hD 0xa3bcac#64 (by decide) (by decide), hrun⟩ p7
    (.step ⟨hD 0xa3bcb0#64 (by decide) (by decide), hrun⟩ p8 (.step ⟨hD 0xa3bcb4#64 (by decide) (by decide), hrun⟩ p9
    (.step ⟨hD 0xa3bcb8#64 (by decide) (by decide), hrun⟩ p10 (.step ⟨hD 0xa3bcbc#64 (by decide) (by decide), hrun⟩ p11
    (.step ⟨hD 0xa3bcc0#64 (by decide) (by decide), hrun⟩ p12 (.refl _))))))))))))),
    rfl, hrun, rfl, rfl, hload8,
    ⟨by simp [u13, r13, r12, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 13#5)],
     by simp [u13, r13, r12, r11, r3, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 13#5), read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5)],
     by simp [u13, r13, r12, r11, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 13#5), read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 8#5)],
     by simp [u13, r13],
     fun j h19' _ => by
       have h13' : j ≠ 13#5 := by intro h; subst h; simp at h19'
       have h8' : j ≠ 8#5 := by intro h; subst h; simp at h19'
       have h10' : j ≠ 10#5 := by intro h; subst h; simp at h19'
       have h9' : j ≠ 9#5 := by intro h; subst h; simp at h19'
       simp [u13, r13, r12, r11, r3, read_write_ne _ h13', read_write_ne _ h8', read_write_ne _ h10', read_write_ne _ h9']⟩,
    ⟨by simp only [State.readVReg64, State.readVReg128, u13, v10, v7, v6, v5, v2, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), vread64_write_eq],
     by simp only [State.readVReg64, State.readVReg128, u13, v10, v7, v6, v5, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5), vread64_write_eq]; rfl,
     by simp only [State.readVReg64, State.readVReg128, u13, v10, vread64_write_eq]; rfl,
     by simp only [State.readVReg64, State.readVReg128, u13, v10, v7, v6, v5, v2, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 2#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5)]; exact hv8,
     by simp only [State.readVReg64, State.readVReg128, u13, v10, v7, v6, v5, v2, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 2#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5)]; exact hv9⟩⟩

/-- Complete functional execution of the original direct Thomas solver (`0xa3bc88..0xa3bd74`)
    for any `n ≥ 8`, `n < 2^32`, `directGuards p n = true`, and `DirectFastMemOk`.
    Works identically on BOTH `solveDirectOrigCode` (`DL`) and `solveDirectHookCode` (`DR`)! -/
private theorem orig_direct_run {Z : Word → Prop} {c : Code} {D : Dom}
    (dc : DirectOrigDec c) (hD : ∀ a : Word, a.toNat ≥ 0xa3bc84 → a.toNat < 0xa3bd74 → D.mem a)
    {s : State} {x22 x23 : Word} {p : DirectPtrs} {n : Nat}
    (hn8 : n ≥ 8) (hn32 : n < 2 ^ 32) (hg : directGuards p n = true)
    (hpc : s.pc = 0xa3bc88#64) (hrun : s.status = .Running) (hload : c.LoadedA s.mem)
    (hfm : DirectFastMemOk Z x22 x23 p n s.mem)
    (h19 : s.regs.read 19#5 = p.res) (h22 : s.regs.read 22#5 = x22) (h23 : s.regs.read 23#5 = x23)
    (h24 : s.regs.read 24#5 = BitVec.ofNat 64 n)
    (h25 : s.regs.read 25#5 = p.l) (h26 : s.regs.read 26#5 = p.d) (h27 : s.regs.read 27#5 = p.u)
    (hd0 : s.readVReg64 0#5 = s.mem.read64 p.d) :
    let arr := arrOfMem (s.readVReg64 9#5) (s.readVReg64 8#5) p s.mem
    match seqFwd arr id n (fun _ => 0#64) (fun _ => 0#64) with
    | none =>
      ∃ s', Core.Steps HwS (InD D) s s' ∧ (s'.pc = 0xa3bdb0#64 ∨ s'.pc = 0xa3bee4#64) ∧ s'.status = .Running
    | some (_, _, resF, tmpF) =>
      ∃ s', Core.Steps HwS (InD D) s s' ∧ s'.pc = 0xa3bd74#64 ∧ s'.status = .Running ∧
        s'.sp = s.sp ∧ MemMatchesMaps Z p n s.mem s'.mem (bwdSweep id tmpF (n - 1) (n - 1) resF) tmpF ∧
        s'.regs.read 20#5 = p.res ∧
        (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → j ≠ 20#5 → s'.regs.read j = s.regs.read j) ∧
        s'.readVReg64 8#5 = s.readVReg64 8#5 ∧ s'.readVReg64 9#5 = s.readVReg64 9#5 := by
  have hn64 : 8 * n < 2 ^ 64 := by omega
  have hg' := hg; unfold directGuards at hg'; simp only [Bool.and_eq_true] at hg'
  have hDisjRT := checkDisjoint_sound _ _ _ _ hg'.1.1.1.1.1.1.1.1
  let a := s.readVReg64 9#5; let b := s.readVReg64 8#5
  let d0 := s.mem.read64 p.d
  let denom0 : Word := (fp3Op fpFormat64 false false a d0 b).1
  let ps0 := evalFpCmp64 false denom0 0#64
  -- e60..e64: fmadd d1, d9, d0, d8; fcmp d1, #0.0
  let s1 : State := { s with pc := 0xa3bc8c#64, vregs := s.vregs.write 1#5 (denom0.zeroExtend 128), fpsr := s.fpsr ||| evalFp3OpFlags64 false false a d0 b }
  let s2 : State := { s1 with pc := 0xa3bc90#64, pstate := ps0, fpsr := s1.fpsr ||| evalFpCmpFlags64 false denom0 0#64 }
  have t0 : HwS s s1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ie60
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
    rw [exec_fmadd64 s 1#5 9#5 0#5 8#5] at this
    simpa only [s1, denom0, a, b, d0, hd0, fpFma64_eq_fp3Op, hpc, State.advancePC, State.orFpsr, setD, show (0xa3bc88#64 : Word) + 4#64 = 0xa3bc8c#64 by decide] using this
  have t1 : HwS s1 s2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ie64
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fcmp_zero64 s1 1#5] at this
    have hr1 : s1.readVReg64 1#5 = denom0 := by simp only [State.readVReg64, State.readVReg128, s1, vread64_write_eq]
    rw [hr1] at this; simpa only [s2, s1, ps0, State.advancePC, State.setPState, State.orFpsr, show (0xa3bc8c#64 : Word) + 4#64 = 0xa3bc90#64 by decide] using this
  have hS2 : Core.Steps HwS (InD D) s s2 :=
    .step ⟨hpc ▸ hD 0xa3bc88#64 (by decide) (by decide), hrun⟩ t0 (.step ⟨hD 0xa3bc8c#64 (by decide) (by decide), hrun⟩ t1 (.refl _))
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  dsimp only; rw [hm]; simp only [seqFwd, id_eq]
  have hd0A : (arrOfMem a b p s.mem).d 0 = d0 := by simp [arrOfMem, off8, d0]
  have hr0A : (arrOfMem a b p s.mem).r 0 = s.mem.read64 p.r := by simp [arrOfMem, off8]
  have haA : (arrOfMem a b p s.mem).a = a := rfl
  have hbA : (arrOfMem a b p s.mem).b = b := rfl
  rw [hd0A, hr0A, haA, hbA]
  obtain ⟨_, hfE68, hdE68⟩ := Option.bind_eq_some_iff.mp dc.ie68
  cases hz0 : ps0.z
  · rw [thomasInit_some hz0]; dsimp only
    let beta0 := fpDiv64 one64 denom0
    let r0 := s.mem.read64 p.r
    let res0 := fpMul64 beta0 r0
    let m1 := s.mem.write64 p.res res0
    obtain ⟨sP, hSP, hpcP, hrunP, hspP, hmemP, hloadP, hregP, hvP⟩ :=
      orig_direct_prologue dc hD hn8 hn32 (s2 := s2) (a := a) (b := b) rfl hrun hload hfm h19 h22 h23 h24 rfl hz0
        (by simp only [State.readVReg64, State.readVReg128, s2, s1, vread64_write_eq])
        (by simp only [State.readVReg64, State.readVReg128, s2, s1, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5)]; rfl)
        (by simp only [State.readVReg64, State.readVReg128, s2, s1, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5)]; rfl)
        rfl
    have hfmP : DirectFastMemOk Z x22 x23 p n sP.mem := by rw [hmemP]; simpa only [off8, Nat.mul_zero, BitVec.add_zero] using hfm.writeRes (show 0 < n by omega) res0
    have hscrP : MemModScratch Z p n s.mem sP.mem := by rw [hmemP]; simpa only [off8, Nat.mul_zero, BitVec.add_zero] using memModScratch_writeRes (memModScratch_refl Z p n s.mem) (show 0 < n by omega) res0
    have hFwd := orig_direct_fwd_loop dc hD hn32 hg hfm m 1 sP beta0 res0 (fun i => if i = 0 then res0 else 0#64) (fun _ => 0#64)
      (by omega) (by omega) (by omega) hpcP hrunP hloadP hfmP hscrP
      (fun t ht => by
        have h0 : t = 0 := by omega
        rw [h0, hmemP]; simp only [off8, Nat.mul_zero, BitVec.add_zero, ↓reduceIte, read64_write64_eq]; rfl)
      (fun _ h1' h2' => by omega) rfl
      hregP.1 hregP.2.1 hregP.2.2.1 hregP.2.2.2.1
      ((hregP.2.2.2.2 19#5 (by decide) (by decide)).trans h19) ((hregP.2.2.2.2 22#5 (by decide) (by decide)).trans h22)
      ((hregP.2.2.2.2 23#5 (by decide) (by decide)).trans h23) ((hregP.2.2.2.2 24#5 (by decide) (by decide)).trans h24)
      ((hregP.2.2.2.2 25#5 (by decide) (by decide)).trans h25) ((hregP.2.2.2.2 26#5 (by decide) (by decide)).trans h26)
      ((hregP.2.2.2.2 27#5 (by decide) (by decide)).trans h27)
      hvP.1 hvP.2.1 hvP.2.2.1 hvP.2.2.2.1 hvP.2.2.2.2
    cases hfw : fwdSweep (arrOfMem a b p s.mem) id 1 m beta0 res0 (fun i => if i = 0 then res0 else 0#64) (fun _ => 0#64) with
    | none =>
      rw [hfw] at hFwd; obtain ⟨sEx, hSEx, hpcEx, hrunEx⟩ := hFwd
      exact ⟨sEx, Core.Steps.trans (Core.Steps.trans hS2 hSP) hSEx, .inr hpcEx, hrunEx⟩
    | some out =>
      rcases out with ⟨_, _, resF, tmpF⟩
      rw [hfw] at hFwd
      obtain ⟨sF, hSF, hpcF, hrunF, hspF, hloadF, hfmF, hmatF, h8F, hregF, hd8F, hd9F⟩ := hFwd
      -- ef8..efc: subs x9, x24, #2; b.ne 0xa3bd34
      have h24F : sF.regs.read 24#5 = BitVec.ofNat 64 n := (hregF 24#5 (by decide) (by decide)).trans ((hregP.2.2.2.2 24#5 (by decide) (by decide)).trans h24)
      have h19F : sF.regs.read 19#5 = p.res := (hregF 19#5 (by decide) (by decide)).trans ((hregP.2.2.2.2 19#5 (by decide) (by decide)).trans h19)
      let psNm2 := (AddWithCarry64 (BitVec.ofNat 64 n) (~~~2#64) true).2
      have hsub2 : BitVec.ofNat 64 n - 2#64 = BitVec.ofNat 64 (n - 2) := by
        have hn0 : n < 2 ^ 64 := by omega
        have hn2 : n - 2 < 2 ^ 64 := by omega
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt hn0, Nat.mod_eq_of_lt hn2]
        change (18446744073709551614 + n) % 18446744073709551616 = n - 2
        rw [show 18446744073709551614 + n = 18446744073709551616 + (n - 2) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hn2]
      let sF1 : State := { sF with pc := 0xa3bd24#64, regs := sF.regs.write 9#5 (BitVec.ofNat 64 (n - 2)), pstate := psNm2 }
      let sF2 : State := { sF1 with pc := 0xa3bd34#64 }
      have tf0 : HwS sF sF1 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.ief8
        have := hwStep_of_fetch (s := sF) hrunF (fetchMem_of_loaded hloadF (hpcF ▸ hf) hd) (by intro h; cases h)
        rw [exec_sub_imm64_s sF (by decide) (by decide) 2#12, h24F, show (2#12 : BitVec 12).zeroExtend 64 = 2#64 by decide, hsub2] at this
        simpa only [sF1, psNm2, hpcF, State.advancePC, State.setPState, setR, show (0xa3bd20#64 : Word) + 4#64 = 0xa3bd24#64 by decide] using this
      have hne2 : ConditionHolds .NE psNm2 = true := by
        rw [condNE_sub_eq]; simp only [bne_iff_ne, ne_eq]
        intro heq; have ht := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at ht; omega
      have tf1 : HwS sF1 sF2 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.iefc
        exact hwStep_bCond_to (s := sF1) hrunF (fetchMem_of_loaded hloadF hf hd) hne2 (by show (0xa3bd24#64 : Word) + (0xa3bd34#64 - 0xa3bd24#64) = 0xa3bd34#64; decide)
      -- Backward loop for n - 2 iterations
      obtain ⟨sB, hSB, hpcB, hrunB, hspB, hloadB, hfmB, hmatB, h8B, hregB, hd8B, hd9B⟩ :=
        orig_direct_bwd_loop dc hD hn32 hg (n - 2) sF2 resF (by omega) (by omega) rfl hrunF hloadF hfmF hmatF
          (by simp [sF2, sF1, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5), h8F])
          (by simp [sF2, sF1])
          (by simp [sF2, sF1, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 9#5), h19F])
      -- Final epilogue 0xa3bd58..0xa3bd70 (7 steps: final bwd step j = 0 + x20 := x19)
      let resB := bwdSweep id tmpF (n - 2 + 1) (n - 2) resF
      let vTmp1 := tmpF 1; let vRes1 := resB 1; let vRes0 := resB 0
      let vFin0 := thomasBwdStep vTmp1 vRes1 vRes0
      let mFin := sB.mem.write64 p.res vFin0
      let er1 := sB.regs.write 9#5 (p.res + 8#64)
      let er2 := er1.write 20#5 p.res
      let ev3 := sB.vregs.write 0#5 (vTmp1.zeroExtend 128)
      let ev4 := ev3.write 1#5 (vRes1.zeroExtend 128)
      let ev5 := ev4.write 2#5 (vRes0.zeroExtend 128)
      let ev6 := ev5.write 0#5 (vFin0.zeroExtend 128)
      let ef6 := sB.fpsr ||| evalFp3OpFlags64 false true vTmp1 vRes1 vRes0
      let e1 : State := { sB with pc := 0xa3bd5c#64, regs := er1 }
      let e2 : State := { sB with pc := 0xa3bd60#64, regs := er2 }
      let e3 : State := { sB with pc := 0xa3bd64#64, regs := er2, vregs := ev3 }
      let e4 : State := { sB with pc := 0xa3bd68#64, regs := er2, vregs := ev4 }
      let e5 : State := { sB with pc := 0xa3bd6c#64, regs := er2, vregs := ev5 }
      let e6 : State := { sB with pc := 0xa3bd70#64, regs := er2, vregs := ev6, fpsr := ef6 }
      let e7 : State := { sB with pc := 0xa3bd74#64, regs := er2, vregs := ev6, fpsr := ef6, mem := mFin }
      have h19B : sB.regs.read 19#5 = p.res := by
        rw [hregB 19#5 (by decide) (by decide)]; simp [sF2, sF1, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 9#5), h19F]
      have te0 : HwS sB e1 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.if30
        have := hwStep_of_fetch (s := sB) hrunB (fetchMem_of_loaded hloadB (hpcB ▸ hf) hd) (by intro h; cases h)
        rw [exec_add_imm64 sB (by decide) (by decide) 8#12, h19B, show (8#12 : BitVec 12).zeroExtend 64 = 8#64 by decide] at this
        simpa only [e1, er1, hpcB, State.advancePC, setR, show (0xa3bd58#64 : Word) + 4#64 = 0xa3bd5c#64 by decide] using this
      have te1 : HwS e1 e2 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.if34
        have := hwStep_of_fetch (s := e1) hrunB (fetchMem_of_loaded hloadB hf hd) (by intro h; cases h)
        rw [exec_mov64 e1 (by decide) (by decide)] at this
        have hr19 : e1.regs.read 19#5 = p.res := by simp [e1, er1, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 9#5), h19B]
        rw [hr19] at this; simpa only [e2, e1, er2, State.advancePC, setR, show (0xa3bd5c#64 : Word) + 4#64 = 0xa3bd60#64 by decide] using this
      have te2 : HwS e2 e3 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.if38
        have hr8 : e2.regs.read 8#5 = p.tmp := by simp [e2, er2, er1, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 20#5), read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5), h8B]
        have := hwStep_of_fetch (s := e2) hrunB (fetchMem_of_loaded hloadB hf hd) (by intro h; cases h)
        rw [exec_ldr_d_off e2 0#5 (by decide) 8#64 (by rw [hr8]; simpa [off8] using hfmB.rdTmp 1 (by omega) (by omega)), hr8] at this
        have hvt : sB.mem.read64 (p.tmp + 8#64) = vTmp1 := by simpa [off8] using hmatB.tmpEq 1 (by omega) (by omega)
        simpa only [e3, e2, ev3, hvt, State.advancePC, setD, show (0xa3bd60#64 : Word) + 4#64 = 0xa3bd64#64 by decide] using this
      have te3 : HwS e3 e4 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.if3c
        have hr9 : e3.regs.read 9#5 = p.res + 8#64 := by simp [e3, er2, er1, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 20#5)]
        have := hwStep_of_fetch (s := e3) hrunB (fetchMem_of_loaded hloadB hf hd) (by intro h; cases h)
        rw [exec_ldr_d_off e3 1#5 (by decide) 0#64 (by rw [hr9, BitVec.add_zero]; simpa [off8] using hfmB.rdRes 1 (by omega)), hr9, BitVec.add_zero] at this
        have hvr : sB.mem.read64 (p.res + 8#64) = vRes1 := by simpa [off8] using hmatB.resEq 1 (by omega)
        simpa only [e4, e3, ev4, hvr, State.advancePC, setD, show (0xa3bd64#64 : Word) + 4#64 = 0xa3bd68#64 by decide] using this
      have te4 : HwS e4 e5 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.if40
        have hr19 : e4.regs.read 19#5 = p.res := by simp [e4, er2, er1, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 20#5), read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 9#5), h19B]
        have := hwStep_of_fetch (s := e4) hrunB (fetchMem_of_loaded hloadB hf hd) (by intro h; cases h)
        rw [exec_ldr_d_off e4 2#5 (by decide) 0#64 (by rw [hr19, BitVec.add_zero]; simpa [off8] using hfmB.rdRes 0 (by omega)), hr19, BitVec.add_zero] at this
        have hvr : sB.mem.read64 p.res = vRes0 := by simpa [off8] using hmatB.resEq 0 (by omega)
        simpa only [e5, e4, ev5, hvr, State.advancePC, setD, show (0xa3bd68#64 : Word) + 4#64 = 0xa3bd6c#64 by decide] using this
      have te5 : HwS e5 e6 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.if44
        have := hwStep_of_fetch (s := e5) hrunB (fetchMem_of_loaded hloadB hf hd) (by intro h; cases h)
        rw [exec_fmsub64 e5 0#5 0#5 1#5 2#5] at this
        have h0 : e5.readVReg64 0#5 = vTmp1 := by simp [State.readVReg64, State.readVReg128, e5, ev5, ev4, ev3, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), vread64_write_eq]
        have h1 : e5.readVReg64 1#5 = vRes1 := by simp [State.readVReg64, State.readVReg128, e5, ev5, ev4, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5), vread64_write_eq]
        have h2 : e5.readVReg64 2#5 = vRes0 := by simp [State.readVReg64, State.readVReg128, e5, ev5, vread64_write_eq]
        rw [h0, h1, h2] at this; simpa only [e6, e5, ev6, ef6, vFin0, thomasBwdStep, State.advancePC, State.orFpsr, setD, show (0xa3bd6c#64 : Word) + 4#64 = 0xa3bd70#64 by decide] using this
      have te6 : HwS e6 e7 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dc.if48
        have hr19 : e6.regs.read 19#5 = p.res := by simp [e6, er2, er1, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 20#5), read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 9#5), h19B]
        have := hwStep_of_fetch (s := e6) hrunB (fetchMem_of_loaded hloadB hf hd) (by intro h; cases h)
        rw [exec_str_d_off e6 0#5 (by decide) 0#64 (by rw [hr19, BitVec.add_zero]; simpa [off8] using hfmB.wrRes 0 (by omega)), hr19, BitVec.add_zero] at this
        have h0 : e6.readVReg64 0#5 = vFin0 := by simp [State.readVReg64, State.readVReg128, e6, ev6, vread64_write_eq]
        rw [h0] at this; simpa only [e7, e6, mFin, State.advancePC, State.setMem, show (0xa3bd70#64 : Word) + 4#64 = 0xa3bd74#64 by decide] using this
      have hSEpi : Core.Steps HwS (InD D) sB e7 :=
        .step ⟨hpcB ▸ hD 0xa3bd58#64 (by decide) (by decide), hrunB⟩ te0
        (.step ⟨hD 0xa3bd5c#64 (by decide) (by decide), hrunB⟩ te1 (.step ⟨hD 0xa3bd60#64 (by decide) (by decide), hrunB⟩ te2
        (.step ⟨hD 0xa3bd64#64 (by decide) (by decide), hrunB⟩ te3 (.step ⟨hD 0xa3bd68#64 (by decide) (by decide), hrunB⟩ te4
        (.step ⟨hD 0xa3bd6c#64 (by decide) (by decide), hrunB⟩ te5 (.step ⟨hD 0xa3bd70#64 (by decide) (by decide), hrunB⟩ te6 (.refl _)))))))
      have hBwdSplit : bwdSweep id tmpF (m + 1 - 1) (m + 1 - 1) resF = fun x => if x = 0 then vFin0 else resB x := by
        have hm1 : m + 1 - 1 = (n - 2) + 1 := by omega
        have hm2 : m + 1 - 1 = n - 2 + 1 := by omega
        rw [hm1, bwdSweep_split, show n - 2 + 1 - (n - 2) = 1 by omega]
        simp only [bwdSweep, id_eq, Nat.sub_self, vFin0, vTmp1, vRes1, vRes0, resB]
      have hmatFin : MemMatchesMaps Z p n s.mem mFin (bwdSweep id tmpF (m + 1 - 1) (m + 1 - 1) resF) tmpF := {
        resEq := fun t ht => by
          rw [hBwdSplit]; by_cases ht0 : t = 0
          · subst ht0; simp [mFin, off8, read64_write64_eq]
          · simp only [ht0, ↓reduceIte, mFin]
            have hdis := elem8_same_disjoint hn64 hDisjRT.1 (Ne.symm ht0) (show 0 < n by omega) (by omega)
            simp only [off8, Nat.mul_zero, BitVec.add_zero] at hdis
            rw [read64_write64_disjoint _ hdis]; exact hmatB.resEq t (by omega)
        tmpEq := fun t h1' ht => by
          simp only [mFin]
          have hdis := elem8_disjoint_of_ranges hn64 hDisjRT (show 0 < n by omega) (by omega)
          simp only [off8, Nat.mul_zero, BitVec.add_zero] at hdis
          rw [read64_write64_disjoint _ hdis]; exact hmatB.tmpEq t h1' (by omega)
        frame := by simpa [off8] using memModScratch_writeRes hmatB.frame (show 0 < n by omega) vFin0 }
      have hAllSteps := Core.Steps.trans (Core.Steps.trans (Core.Steps.trans (Core.Steps.trans hS2 hSP) hSF)
        (.step ⟨hpcF ▸ hD 0xa3bd20#64 (by decide) (by decide), hrunF⟩ tf0 (.step ⟨hD 0xa3bd24#64 (by decide) (by decide), hrunF⟩ tf1 hSB))) hSEpi
      refine ⟨e7, hAllSteps, rfl, hrunB, hspB.trans (hspF.trans hspP), hm ▸ hmatFin,
        by simp [e7, er2],
        fun j hj1 hj2 hj20 => by
          have h9' : j ≠ 9#5 := by intro h; subst h; simp at hj1
          have hb := hregB j hj1 hj2
          simp only [sF2, sF1, read_write_ne _ h9'] at hb
          simp only [e7, er2, er1, read_write_ne _ hj20, read_write_ne _ h9']
          exact hb.trans ((hregF j hj1 hj2).trans (hregP.2.2.2.2 j hj1 hj2)),
        by simp only [State.readVReg64, State.readVReg128, e7, ev6, ev5, ev4, ev3, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 2#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5)]; exact hd8B.trans hd8F,
        by simp only [State.readVReg64, State.readVReg128, e7, ev6, ev5, ev4, ev3, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 2#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5)]; exact hd9B.trans hd9F⟩
  · rw [thomasInit_none hz0]; dsimp only
    let sEx : State := { s2 with pc := 0xa3bdb0#64 }
    have tEx : HwS s2 sEx := hwStep_bCond_to (s := s2) hrun (fetchMem_of_loaded hload hfE68 hdE68) hz0 (by show (0xa3bc90#64 : Word) + (0xa3bdb0#64 - 0xa3bc90#64) = 0xa3bdb0#64; decide)
    exact ⟨sEx, Core.Steps.trans hS2 (.step ⟨hD 0xa3bc90#64 (by decide) (by decide), hrun⟩ tEx (.refl _)), .inl rfl, hrun⟩

/-- **Fallback Overwrite Exactness Theorem (`orig_direct_overwrites_scratch`)**:
    When `nc_solve_direct` branches to `.Ldir_fb` (`0x1f00e8c`) AFTER writing arbitrary intermediate
    scratch values to `result[0..n-1]` and/or `temp_[1..n-1]` (all 9 `CHECK_DISJOINT` guards having
    passed), executing `0x1f00e8c: ldr d0, [x26]; b 0xa3bc88` and re-running the original sequential
    solver (`0xa3bc88..0xa3bd74`) completely overwrites EVERY `result[0..n-1]` and `temp_[1..n-1]`,
    yielding **100% bit-exact parity (`ExitObs Z f g`)** on every normal-return execution! -/
theorem orig_direct_overwrites_scratch {Z : Word → Prop} {x22 x23 : Word} {p : DirectPtrs} {n : Nat}
    (hn8 : n ≥ 8) (hn32 : n < 2 ^ 32) (hg : directGuards p n = true)
    (l1 rFb f : State)
    (hpcL : l1.pc = 0xa3bc88#64) (hpcR : rFb.pc = 0x1f00e8c#64)
    (hrunL : l1.status = .Running) (hrunR : rFb.status = .Running)
    (hspEq : l1.sp = rFb.sp)
    (hloadL : solveDirectOrigCode.LoadedA l1.mem)
    (hloadRH : solveDirectHookCode.LoadedA rFb.mem)
    (hloadRO : solveDirectOptCode.LoadedA rFb.mem)
    (hfmL : DirectFastMemOk Z x22 x23 p n l1.mem)
    (hfmR : DirectFastMemOk Z x22 x23 p n rFb.mem)
    (hscr : MemModScratch Z p n l1.mem rFb.mem)
    (h19L : l1.regs.read 19#5 = p.res) (h22L : l1.regs.read 22#5 = x22) (h23L : l1.regs.read 23#5 = x23)
    (h24L : l1.regs.read 24#5 = BitVec.ofNat 64 n)
    (h25L : l1.regs.read 25#5 = p.l) (h26L : l1.regs.read 26#5 = p.d) (h27L : l1.regs.read 27#5 = p.u)
    (hd0L : l1.readVReg64 0#5 = l1.mem.read64 p.d)
    (hregs : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → j ≠ 20#5 → l1.regs.read j = rFb.regs.read j)
    (hd8Eq : l1.readVReg64 8#5 = rFb.readVReg64 8#5) (hd9Eq : l1.readVReg64 9#5 = rFb.readVReg64 9#5)
    (runL : Core.Run HwS (InD DL) l1 f) (hfExit : f.pc = 0xa3bd74#64) :
    ∃ g, Core.Run HwS (InD DR) rFb g ∧ ExitObs Z f g := by
  have hn64 : 8 * n < 2 ^ 64 := by omega
  have hfe8c : (solveDirectOptCode.fetch 0x1f00e8c#64).bind Arm64.decode = some (.ldrSimd .D64 0#5 (.Offset (.gpr 26#5) 0#64)) := rfl
  have hfe90 : (solveDirectOptCode.fetch 0x1f00e90#64).bind Arm64.decode = some (.b (0xa3bc88#64 - 0x1f00e90#64)) := rfl
  let rA : State := { rFb with pc := 0x1f00e90#64, vregs := rFb.vregs.write 0#5 ((rFb.mem.read64 p.d).zeroExtend 128) }
  let rB : State := { rA with pc := 0xa3bc88#64 }
  have h26R : rFb.regs.read 26#5 = p.d := (hregs 26#5 (by decide) (by decide) (by decide)).symm.trans h26L
  have stA : HwS rFb rA := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hfe8c
    have := hwStep_of_fetch (s := rFb) hrunR (fetchMem_of_loaded hloadRO (hpcR ▸ hf) hd) (by intro h; cases h)
    rw [exec_ldr_d_off rFb 0#5 (by decide) 0#64 (by rw [h26R, BitVec.add_zero]; simpa [off8] using hfmR.rdD 0 (by omega)), h26R, BitVec.add_zero] at this
    simpa only [rA, hpcR, State.advancePC, setD, show (0x1f00e8c#64 : Word) + 4#64 = 0x1f00e90#64 by decide] using this
  have stB : HwS rA rB := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hfe90
    exact hwStep_b_to (s := rA) hrunR (fetchMem_of_loaded hloadRO hf hd)
  have hRunL := orig_direct_run origDirect_dec (fun _ h1 h2 => memDL_range h1 h2) hn8 hn32 hg hpcL hrunL hloadL hfmL
    h19L h22L h23L h24L h25L h26L h27L hd0L
  have hRunR := orig_direct_run hookDirect_dec (fun _ h1 h2 => memDR_orig h1 h2) hn8 hn32 hg
    (s := rB) rfl hrunR hloadRH hfmR
    ((hregs 19#5 (by decide) (by decide) (by decide)).symm.trans h19L)
    ((hregs 22#5 (by decide) (by decide) (by decide)).symm.trans h22L)
    ((hregs 23#5 (by decide) (by decide) (by decide)).symm.trans h23L)
    ((hregs 24#5 (by decide) (by decide) (by decide)).symm.trans h24L)
    ((hregs 25#5 (by decide) (by decide) (by decide)).symm.trans h25L) h26R
    ((hregs 27#5 (by decide) (by decide) (by decide)).symm.trans h27L)
    (by simp [State.readVReg64, State.readVReg128, rB, rA, vread64_write_eq])
  have ⟨hrA, hlA, hdA, huA⟩ := arrOfMem_eq_of_scratch hn64 hg hfmL hscr
  have hd8R : rB.readVReg64 8#5 = l1.readVReg64 8#5 := by
    simp only [State.readVReg64, State.readVReg128, rB, rA, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5)]
    exact hd8Eq.symm
  have hd9R : rB.readVReg64 9#5 = l1.readVReg64 9#5 := by
    simp only [State.readVReg64, State.readVReg128, rB, rA, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5)]
    exact hd9Eq.symm
  have hSeqEq : seqFwd (arrOfMem (rB.readVReg64 9#5) (rB.readVReg64 8#5) p rB.mem) id n (fun _ => 0#64) (fun _ => 0#64) =
      seqFwd (arrOfMem (l1.readVReg64 9#5) (l1.readVReg64 8#5) p l1.mem) id n (fun _ => 0#64) (fun _ => 0#64) :=
    seqFwd_arr_congr _ _ n _ _ hd9R hd8R hrA hlA hdA huA
  dsimp only at hRunL hRunR; rw [hSeqEq] at hRunR
  cases hsf : seqFwd (arrOfMem (l1.readVReg64 9#5) (l1.readVReg64 8#5) p l1.mem) id n (fun _ => 0#64) (fun _ => 0#64) with
  | none =>
    rw [hsf] at hRunL; obtain ⟨sEx, hSEx, hpcEx, _⟩ := hRunL
    have hRest := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) hSEx runL
    have hfEq : f = sEx := run_end_of_not_mem hRest (by rcases hpcEx with h | h <;> rw [h] <;> decide)
    rw [hfEq] at hfExit; rcases hpcEx with h | h <;> rw [h] at hfExit <;> cases hfExit
  | some out =>
    rcases out with ⟨_, _, resF, tmpF⟩
    rw [hsf] at hRunL hRunR
    obtain ⟨f', hSL, hpcL', hrunL', hspL', hmatL, h20L', hregL', hd8L', hd9L'⟩ := hRunL
    obtain ⟨g, hSR, hpcR', hrunR', hspR', hmatR, h20R', hregR', hd8R', hd9R'⟩ := hRunR
    have hRest := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) hSL runL
    have hfEq : f = f' := run_end_of_not_mem hRest (by rw [hpcL']; show ¬ DL.mem 0xa3bd74#64; decide)
    rw [hfEq]
    refine ⟨g, .step ⟨memDR_of (s := rFb) 0x1f00e8c#64 hpcR (by decide), hrunR⟩ stA
      (.step ⟨memDR_of (s := rA) 0x1f00e90#64 rfl (by decide), hrunR⟩ stB
      (steps_trans_run hSR (.done (fun h => absurd (hpcR' ▸ h.1) (by show ¬ DR.mem 0xa3bd74#64; decide))))), ?_⟩
    exact ⟨hpcL', hpcR', hrunL', hrunR', hspL'.trans (hspEq.trans hspR'.symm),
      memMatchesMaps_memZ hmatL hmatR hscr,
      fun j ⟨hj1, hj2⟩ => by
        by_cases h20 : j = 20#5
        · subst h20; rw [h20L', h20R']
        · rw [hregL' j hj1 hj2 h20, hregR' j hj1 hj2 h20]; exact hregs j hj1 hj2 h20,
      hd8L'.trans (hd8R.symm.trans hd8R'.symm), hd9L'.trans (hd9R.symm.trans hd9R'.symm)⟩

/-! ## 4. Pre-Write Fallback Lockstep (`0xa3bc88..0xa3bd74`)

Handles EVERY pre-write fallback path (`n < 8`, `n % 4 ≠ 0`, `n ≥ 2^32`, `¬ isFinite64 a`,
any of the 9 `CHECK_DISJOINT` guard failures, any of the 3 boundary decoupling failures, or
any initial zero-pivot fallback) with ZERO `DirectFastMemOk` requirement — works for arbitrary
`n` and arbitrary pointer aliasing!
-/

/-- Memory access `(addr, byteLen)` performed by the original direct solver at each PC in `[0xa3bc84, 0xa3bd74)`. -/
def origDirectMemAccess (s : State) : Option (Word × Nat) :=
  match s.pc.toNat with
  | 0xa3bc84 => some (s.regs.read 26#5, 8)
  | 0xa3bc98 => some (s.regs.read 23#5, 8)
  | 0xa3bca4 => some (s.regs.read 9#5, 8)
  | 0xa3bcac => some (s.regs.read 19#5, 8)
  | 0xa3bcbc => some (s.regs.read 22#5 + 64#64, 8)
  | 0xa3bcc4 => some (s.regs.read 27#5 + (s.regs.read 10#5 <<< 3), 8)
  | 0xa3bcd4 => some (s.regs.read 8#5 + s.regs.read 12#5, 8)
  | 0xa3bcd8 => some (s.regs.read 26#5 + s.regs.read 12#5, 8)
  | 0xa3bcdc => some (s.regs.read 25#5 + s.regs.read 12#5, 8)
  | 0xa3bcf4 => some (s.regs.read 9#5 + s.regs.read 12#5, 8)
  | 0xa3bcf8 => some (s.regs.read 19#5 + (s.regs.read 10#5 <<< 3), 8)
  | 0xa3bd18 => some (s.regs.read 19#5 + s.regs.read 12#5, 8)
  | 0xa3bd30 => some (s.regs.read 22#5 + 64#64, 8)
  | 0xa3bd44 => some (s.regs.read 10#5, 16)
  | 0xa3bd48 => some (s.regs.read 11#5 + 8#64, 8)
  | 0xa3bd50 => some (s.regs.read 10#5, 8)
  | 0xa3bd60 => some (s.regs.read 8#5 + 8#64, 8)
  | 0xa3bd64 => some (s.regs.read 9#5, 8)
  | 0xa3bd68 => some (s.regs.read 19#5, 8)
  | 0xa3bd70 => some (s.regs.read 19#5, 8)
  | _ => none

private theorem canRead_of_ldr64_off_running {s : State} {rd rn : BitVec 5} {imm : Word}
    (hn : rn ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.ldr .W64 .X64 false (.gpr rd) (.Offset (.gpr rn) imm)) s).status = .Running) :
    s.mem.canRead (s.regs.read rn + imm) 8 = true := by
  cases hcr : s.mem.canRead (s.regs.read rn + imm) 8 with
  | true => rfl
  | false =>
    simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, State.readReg64, hn, hcr, State.setStatus] at h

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
      AddrMode.baseReg, evalAddrMode, extendVal, State.readReg64,
      SimdMemSize.bytes, hn, hm, hcr, State.setStatus] at h

private theorem canRead_of_ldrD_shl3_running {s : State} {vd rn rm : BitVec 5}
    (hn : rn ≠ 31#5) (hm : rm ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.ldrSimd .D64 vd (.RegOffset (.gpr rn) (.gpr rm) .UXTX 3)) s).status = .Running) :
    s.mem.canRead (s.regs.read rn + (s.regs.read rm <<< 3)) 8 = true := by
  cases hcr : s.mem.canRead (s.regs.read rn + (s.regs.read rm <<< 3)) 8 with
  | true => rfl
  | false =>
    simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, extendVal, State.readReg64,
      SimdMemSize.bytes, hn, hm, hcr, State.setStatus] at h

private theorem canRead_of_ldpD_off_running {s : State} {v1 v2 rn : BitVec 5} {imm : Word}
    (hn : rn ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.ldpSimd .D64 v1 v2 (.Offset (.gpr rn) imm)) s).status = .Running) :
    s.mem.canRead (s.regs.read rn + imm) 8 = true ∧
    s.mem.canRead (s.regs.read rn + imm + 8#64) 8 = true := by
  cases h1 : s.mem.canRead (s.regs.read rn + imm) 8 with
  | false =>
    simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, State.readReg64, SimdMemSize.bytes, hn, h1, State.setStatus] at h
  | true =>
    cases h2 : s.mem.canRead (s.regs.read rn + imm + 8#64) 8 with
    | true => exact ⟨rfl, rfl⟩
    | false =>
      simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
        AddrMode.baseReg, evalAddrMode, State.readReg64, SimdMemSize.bytes, hn, h1, h2, State.setStatus] at h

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
      AddrMode.baseReg, evalAddrMode, extendVal, State.readReg64,
      SimdMemSize.bytes, hn, hm, hcw, State.setStatus] at h

/-- Exact live-register agreement across `[0xa3bc88, 0xa3bd74]` during pre-write fallback lockstep. -/
private structure DirectLive (pc : Word) (l r : State) : Prop where
  callee : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → l.regs.read j = r.regs.read j
  d8 : l.readVReg64 8#5 = r.readVReg64 8#5
  d9 : l.readVReg64 9#5 = r.readVReg64 9#5
  r8  : (0xa3bcc0 ≤ pc.toNat ∧ pc.toNat < 0xa3bd2c ∨ 0xa3bd34 ≤ pc.toNat) → l.regs.read 8#5 = r.regs.read 8#5
  r9  : (0xa3bc9c ≤ pc.toNat ∧ pc.toNat < 0xa3bd2c ∨ 0xa3bd30 ≤ pc.toNat ∧ pc.toNat < 0xa3bd58 ∨ 0xa3bd5c ≤ pc.toNat) → l.regs.read 9#5 = r.regs.read 9#5
  r10 : (0xa3bcbc ≤ pc.toNat ∧ pc.toNat < 0xa3bd20 ∨ 0xa3bd38 ≤ pc.toNat ∧ pc.toNat < 0xa3bd58) → l.regs.read 10#5 = r.regs.read 10#5
  r11 : (0xa3bd04 ≤ pc.toNat ∧ pc.toNat < 0xa3bd20 ∨ 0xa3bd40 ≤ pc.toNat ∧ pc.toNat < 0xa3bd58) → l.regs.read 11#5 = r.regs.read 11#5
  r12 : (0xa3bccc ≤ pc.toNat ∧ pc.toNat < 0xa3bd20) → l.regs.read 12#5 = r.regs.read 12#5
  r13 : (0xa3bcc4 ≤ pc.toNat ∧ pc.toNat < 0xa3bd20) → l.regs.read 13#5 = r.regs.read 13#5
  d0  : (0xa3bc88 ≤ pc.toNat ∧ pc.toNat < 0xa3bd20 ∨ 0xa3bd4c ≤ pc.toNat ∧ pc.toNat < 0xa3bd58 ∨ 0xa3bd64 ≤ pc.toNat) → l.readVReg64 0#5 = r.readVReg64 0#5
  d1  : (0xa3bc8c ≤ pc.toNat ∧ pc.toNat < 0xa3bd20 ∨ 0xa3bd48 ≤ pc.toNat ∧ pc.toNat < 0xa3bd58 ∨ 0xa3bd68 ≤ pc.toNat) → l.readVReg64 1#5 = r.readVReg64 1#5
  d2  : (0xa3bca8 ≤ pc.toNat ∧ pc.toNat < 0xa3bd20 ∨ 0xa3bd48 ≤ pc.toNat ∧ pc.toNat < 0xa3bd58 ∨ 0xa3bd6c ≤ pc.toNat) → l.readVReg64 2#5 = r.readVReg64 2#5
  d3  : (0xa3bcc8 ≤ pc.toNat ∧ pc.toNat < 0xa3bd20) → l.readVReg64 3#5 = r.readVReg64 3#5
  d4  : (0xa3bcdc ≤ pc.toNat ∧ pc.toNat < 0xa3bd20) → l.readVReg64 4#5 = r.readVReg64 4#5
  d5  : (0xa3bcfc ≤ pc.toNat ∧ pc.toNat < 0xa3bd20) → l.readVReg64 5#5 = r.readVReg64 5#5
  ps  : (0xa3bc90 ≤ pc.toNat ∧ pc.toNat < 0xa3bcb4 ∨ 0xa3bcec ≤ pc.toNat ∧ pc.toNat < 0xa3bcf0 ∨ 0xa3bd10 ≤ pc.toNat ∧ pc.toNat < 0xa3bd20 ∨ 0xa3bd24 ≤ pc.toNat ∧ pc.toNat < 0xa3bd28 ∨ 0xa3bd3c ≤ pc.toNat ∧ pc.toNat < 0xa3bd58) → l.pstate = r.pstate

/-- Full lockstep relation across `[0xa3bc88, 0xa3bd74]` (including aligned PC in range). -/
private structure DirectLSRel (Z : Word → Prop) (l r : State) : Prop where
  pcEq : l.pc = r.pc
  pcLo : 0xa3bc88 ≤ l.pc.toNat
  pcHi : l.pc.toNat ≤ 0xa3bd74
  pcAl : l.pc.toNat % 4 = 0
  liveL : l.status = .Running
  liveR : r.status = .Running
  spEq : l.sp = r.sp
  memZ : MemZ Z l.mem r.mem
  perm : PermEqZ Z l.mem r.mem
  loadL : solveDirectOrigCode.LoadedA l.mem
  loadR : solveDirectHookCode.LoadedA r.mem
  live : DirectLive l.pc l r
  avoidsZ : ∀ s', Core.Steps HwS (InD DL) l s' →
    ∀ a k, origDirectMemAccess s' = some (a, k) → ∀ j < k, ¬ Z (a + BitVec.ofNat 64 j)

private theorem avoidsZ_step {Z : Word → Prop} {l l' : State}
    (hin : InD DL l) (hst : HwS l l')
    (hav : ∀ s', Core.Steps HwS (InD DL) l s' → ∀ a k, origDirectMemAccess s' = some (a, k) → ∀ j < k, ¬ Z (a + BitVec.ofNat 64 j)) :
    ∀ s', Core.Steps HwS (InD DL) l' s' → ∀ a k, origDirectMemAccess s' = some (a, k) → ∀ j < k, ¬ Z (a + BitVec.ofNat 64 j) :=
  fun s' hs => hav s' (.step hin hst hs)

private theorem direct_ls_step_exec {Z : Word → Prop} {l l' r : State} {pc : Word} {i : Instr}
    (hr : DirectLSRel Z l r) (hpc : l.pc = pc)
    (hdecL : (solveDirectOrigCode.fetch pc).bind Arm64.decode = some i)
    (hdecR : (solveDirectHookCode.fetch pc).bind Arm64.decode = some i)
    (hnsvc : i ≠ .system false 0#16)
    (hst : HwS l l') :
    l' = NoCompiler.ISA.AArch64.exec i l ∧ HwS r (NoCompiler.ISA.AArch64.exec i r) := by
  obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp hdecL
  obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp hdecR
  have h1 := hwStep_inv_fetch (fetchMem_of_loaded hr.loadL (hpc ▸ hfL) hdL) hnsvc hst
  have h2 := hwStep_of_fetch hr.liveR (fetchMem_of_loaded hr.loadR ((hr.pcEq ▸ hpc) ▸ hfR) hdR) hnsvc
  exact ⟨h1, h2⟩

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
private theorem readVReg64_setD_ne (s : State) {r1 r2 : BitVec 5} (h : r1 ≠ r2) (v : Word) :
    (setD s r2 v).readVReg64 r1 = s.readVReg64 r1 := by simp [State.readVReg64, State.readVReg128, vread64_write_ne _ h]
private theorem readVReg64_adv (s : State) (r : BitVec 5) : s.advancePC.readVReg64 r = s.readVReg64 r := rfl
private theorem readVReg64_fpsr (s : State) (f : BitVec 32) (r : BitVec 5) : (s.orFpsr f).readVReg64 r = s.readVReg64 r := rfl
private theorem pc_setD (s : State) (r : BitVec 5) (v : Word) : (setD s r v).pc = s.pc := rfl
private theorem pc_setR (s : State) (r : BitVec 5) (v : Word) : (setR s r v).pc = s.pc := rfl
private theorem pc_fpsr (s : State) (f : BitVec 32) : (s.orFpsr f).pc = s.pc := rfl
private theorem pc_ps (s : State) (ps : PState) : (s.setPState ps).pc = s.pc := rfl
private theorem pc_mem (s : State) (m : Memory) : (s.setMem m).pc = s.pc := rfl
private theorem pc_adv (s : State) : s.advancePC.pc = s.pc + 4#64 := rfl
private theorem pc_set (s : State) (a : Word) : (s.setPC a).pc = a := rfl

/-- Phase-1 lockstep (`0xa3bc88..0xa3bcc0`, 15 instructions). -/
private theorem direct_ls_step_1 {Z : Word → Prop} {l l' r : State}
    (hr : DirectLSRel Z l r) (hlive' : l'.status = .Running)
    (hin : InD DL l) (hst : HwS l l') (hhi : l.pc.toNat ≤ 0xa3bcc0) :
    ∃ r', HwS r r' ∧ (r'.pc = l'.pc ∧ (l'.pc = 0xa3bdb0#64 ∨ DirectLSRel Z l' r')) := by
  have hav' := avoidsZ_step hin hst hr.avoidsZ
  have hpcCases : l.pc = 0xa3bc88#64 ∨ l.pc = 0xa3bc8c#64 ∨ l.pc = 0xa3bc90#64 ∨ l.pc = 0xa3bc94#64 ∨
      l.pc = 0xa3bc98#64 ∨ l.pc = 0xa3bc9c#64 ∨ l.pc = 0xa3bca0#64 ∨ l.pc = 0xa3bca4#64 ∨
      l.pc = 0xa3bca8#64 ∨ l.pc = 0xa3bcac#64 ∨ l.pc = 0xa3bcb0#64 ∨ l.pc = 0xa3bcb4#64 ∨
      l.pc = 0xa3bcb8#64 ∨ l.pc = 0xa3bcbc#64 ∨ l.pc = 0xa3bcc0#64 := by
    have h1 := hr.pcLo; have h3 := hr.pcAl
    have ht : l.pc.toNat = 0xa3bc88 ∨ l.pc.toNat = 0xa3bc8c ∨ l.pc.toNat = 0xa3bc90 ∨ l.pc.toNat = 0xa3bc94 ∨
        l.pc.toNat = 0xa3bc98 ∨ l.pc.toNat = 0xa3bc9c ∨ l.pc.toNat = 0xa3bca0 ∨ l.pc.toNat = 0xa3bca4 ∨
        l.pc.toNat = 0xa3bca8 ∨ l.pc.toNat = 0xa3bcac ∨ l.pc.toNat = 0xa3bcb0 ∨ l.pc.toNat = 0xa3bcb4 ∨
        l.pc.toNat = 0xa3bcb8 ∨ l.pc.toNat = 0xa3bcbc ∨ l.pc.toNat = 0xa3bcc0 := by omega
    rcases ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))))))))))))))
  rcases hpcCases with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- e60: fmadd d1, d9, d0, d8
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ie60 hookDirect_dec.ie60 (by intro h; cases h) hst
    rw [exec_fmadd64] at hl' hr'; subst hl'
    have hd0 := hr.live.d0 (by left; rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, pc_fpsr, hr.pcEq], .inr ⟨by simp only [pc_adv, pc_fpsr, hr.pcEq], by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by rw [readVReg64_adv, readVReg64_fpsr, readVReg64_setD_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d8,
      by rw [readVReg64_adv, readVReg64_fpsr, readVReg64_setD_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d9,
      ?_, ?_, ?_, ?_, ?_, ?_,
      fun _ => by rw [readVReg64_adv, readVReg64_fpsr, readVReg64_setD_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5)]; exact hd0,
      fun _ => by simp only [readVReg64_adv, readVReg64_fpsr, readVReg64_setD_eq, hr.live.d8, hr.live.d9, hd0],
      ?_, ?_, ?_, ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, pc_fpsr, hpc] at h; exact absurd h (by decide))
  · -- e64: fcmp d1, #0.0
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ie64 hookDirect_dec.ie64 (by intro h; cases h) hst
    rw [exec_fcmp_zero64] at hl' hr'; subst hl'
    have hd0 := hr.live.d0 (by left; rw [hpc]; decide)
    have hd1 := hr.live.d1 (by left; rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, pc_fpsr, pc_ps, hr.pcEq], .inr ⟨by simp only [pc_adv, pc_fpsr, pc_ps, hr.pcEq], by simp only [pc_adv, pc_fpsr, pc_ps, hpc]; decide, by simp only [pc_adv, pc_fpsr, pc_ps, hpc]; decide, by simp only [pc_adv, pc_fpsr, pc_ps, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee, hr.live.d8, hr.live.d9, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => hd0, fun _ => hd1, ?_, ?_, ?_, ?_, fun _ => by simp only [State.advancePC, State.setPState, State.orFpsr, hd1]⟩
    all_goals (intro h; simp only [pc_adv, pc_fpsr, pc_ps, hpc] at h; exact absurd h (by decide))
  · -- e68: b.eq 0xa3bdb0
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ie68 hookDirect_dec.ie68 (by intro h; cases h) hst
    rw [exec_bCond] at hl' hr'; subst hl'
    have hps := hr.live.ps (by left; rw [hpc]; decide)
    cases hcond : ConditionHolds .EQ l.pstate
    · simp only [hcond, ← hps, Bool.false_eq_true, ↓reduceIte] at hr' hav' ⊢
      have hd0 := hr.live.d0 (by left; rw [hpc]; decide)
      have hd1 := hr.live.d1 (by left; rw [hpc]; decide)
      refine ⟨_, hr', by simp only [pc_adv, hr.pcEq], .inr ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
      refine ⟨hr.live.callee, hr.live.d8, hr.live.d9, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => hd0, fun _ => hd1, ?_, ?_, ?_, ?_, fun _ => hps⟩
      all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
    · simp only [hcond, ← hps, ↓reduceIte] at hr' hav' ⊢
      exact ⟨_, hr', by simp only [pc_set, hr.pcEq], .inl (by rw [pc_set, hpc, add_sub_cancel_bv])⟩
  · -- e6c: fmov d0, #1.0
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ie6c hookDirect_dec.ie6c (by intro h; cases h) hst
    rw [exec_fmov_one64] at hl' hr'; subst hl'
    have hd1 := hr.live.d1 (by left; rw [hpc]; decide)
    have hps := hr.live.ps (by left; rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, hr.pcEq], .inr ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by rw [readVReg64_adv, readVReg64_setD_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d8,
      by rw [readVReg64_adv, readVReg64_setD_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d9,
      ?_, ?_, ?_, ?_, ?_, ?_,
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq],
      fun _ => by rw [readVReg64_adv, readVReg64_setD_ne _ (by decide : (1#5 : BitVec 5) ≠ 0#5)]; exact hd1,
      ?_, ?_, ?_, ?_, fun _ => hps⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- e70: ldr x9, [x23]
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ie70 hookDirect_dec.ie70 (by intro h; cases h) hst
    have hcrL := canRead_of_ldr64_off_running (by decide) (hl' ▸ hlive')
    have h23 := hr.live.callee 23#5 (by decide) (by decide)
    have hz : ∀ j < 8, ¬ Z (l.regs.read 23#5 + 0#64 + BitVec.ofNat 64 j) := by
      simpa [BitVec.add_zero] using hr.avoidsZ l (.refl _) (l.regs.read 23#5) 8 (by simp [origDirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 23#5 + 0#64) 8 = true := by
      rw [← h23, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 23#5 + 0#64) = r.mem.read64 (r.regs.read 23#5 + 0#64) := by
      rw [← h23]; exact read64_memZ hr.memZ hz
    rw [exec_ldr64_off l (by decide) (by decide) 0#64 hcrL] at hl'
    rw [exec_ldr64_off r (by decide) (by decide) 0#64 hcrR] at hr'
    subst hl'
    have hd0 := hr.live.d0 (by left; rw [hpc]; decide)
    have hd1 := hr.live.d1 (by left; rw [hpc]; decide)
    have hps := hr.live.ps (by left; rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, hr.pcEq], .inr ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨fun j h1 h2 => by have hne : j ≠ 9#5 := by intro h; subst h; simp at h1
                              simp [State.advancePC, read_write_ne _ hne, hr.live.callee j h1 h2],
      hr.live.d8, hr.live.d9, ?_, fun _ => by simp only [State.advancePC, read_write_eq]; exact hvEq, ?_, ?_, ?_, ?_,
      fun _ => hd0, fun _ => hd1, ?_, ?_, ?_, ?_, fun _ => hps⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- e74: cmp x24, #1
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ie74 hookDirect_dec.ie74 (by intro h; cases h) hst
    rw [exec_cmp_imm64 l (by decide) 1#12] at hl'; rw [exec_cmp_imm64 r (by decide) 1#12] at hr'; subst hl'
    have h24 := hr.live.callee 24#5 (by decide) (by decide)
    have h9 := hr.live.r9 (by left; rw [hpc]; decide)
    have hd0 := hr.live.d0 (by left; rw [hpc]; decide)
    have hd1 := hr.live.d1 (by left; rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, pc_ps, hr.pcEq], .inr ⟨by simp only [pc_adv, pc_ps, hr.pcEq], by simp only [pc_adv, pc_ps, hpc]; decide, by simp only [pc_adv, pc_ps, hpc]; decide, by simp only [pc_adv, pc_ps, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee, hr.live.d8, hr.live.d9, ?_, fun _ => h9, ?_, ?_, ?_, ?_, fun _ => hd0, fun _ => hd1, ?_, ?_, ?_, ?_, fun _ => by simp [State.advancePC, State.setPState, h24]⟩
    all_goals (intro h; simp only [pc_adv, pc_ps, hpc] at h; exact absurd h (by decide))
  · -- e78: fdiv d1, d0, d1
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ie78 hookDirect_dec.ie78 (by intro h; cases h) hst
    rw [exec_fdiv64] at hl' hr'; subst hl'
    have h9 := hr.live.r9 (by left; rw [hpc]; decide)
    have hd0 := hr.live.d0 (by left; rw [hpc]; decide)
    have hd1 := hr.live.d1 (by left; rw [hpc]; decide)
    have hps := hr.live.ps (by left; rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, pc_fpsr, hr.pcEq], .inr ⟨by simp only [pc_adv, pc_fpsr, hr.pcEq], by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d9,
      ?_, fun _ => h9, ?_, ?_, ?_, ?_,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5)]; exact hd0,
      fun _ => by simp only [readVReg64_adv, readVReg64_fpsr, readVReg64_setD_eq, hd0, hd1],
      ?_, ?_, ?_, ?_, fun _ => hps⟩
    all_goals (intro h; simp only [pc_adv, pc_fpsr, hpc] at h; exact absurd h (by decide))
  · -- e7c: ldr d2, [x9]
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ie7c hookDirect_dec.ie7c (by intro h; cases h) hst
    have hcrL := canRead_of_ldrD_off_running (by decide) (hl' ▸ hlive')
    have h9 := hr.live.r9 (by left; rw [hpc]; decide)
    have hz : ∀ j < 8, ¬ Z (l.regs.read 9#5 + 0#64 + BitVec.ofNat 64 j) := by
      simpa [BitVec.add_zero] using hr.avoidsZ l (.refl _) (l.regs.read 9#5) 8 (by simp [origDirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 9#5 + 0#64) 8 = true := by rw [← h9, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 9#5 + 0#64) = r.mem.read64 (r.regs.read 9#5 + 0#64) := by rw [← h9]; exact read64_memZ hr.memZ hz
    rw [exec_ldr_d_off l 2#5 (by decide) 0#64 hcrL] at hl'
    rw [exec_ldr_d_off r 2#5 (by decide) 0#64 hcrR] at hr'; subst hl'
    have hd0 := hr.live.d0 (by left; rw [hpc]; decide)
    have hd1 := hr.live.d1 (by left; rw [hpc]; decide)
    have hps := hr.live.ps (by left; rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, hr.pcEq], .inr ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d9,
      ?_, fun _ => h9, ?_, ?_, ?_, ?_,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5)]; exact hd0,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5)]; exact hd1,
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hvEq],
      ?_, ?_, ?_, fun _ => hps⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- e80: fmul d2, d1, d2
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ie80 hookDirect_dec.ie80 (by intro h; cases h) hst
    rw [exec_fmul64] at hl' hr'; subst hl'
    have h9 := hr.live.r9 (by left; rw [hpc]; decide)
    have hd0 := hr.live.d0 (by left; rw [hpc]; decide)
    have hd1 := hr.live.d1 (by left; rw [hpc]; decide)
    have hd2 := hr.live.d2 (by left; rw [hpc]; decide)
    have hps := hr.live.ps (by left; rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, pc_fpsr, hr.pcEq], .inr ⟨by simp only [pc_adv, pc_fpsr, hr.pcEq], by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d9,
      ?_, fun _ => h9, ?_, ?_, ?_, ?_,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5)]; exact hd0,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5)]; exact hd1,
      fun _ => by simp only [readVReg64_adv, readVReg64_fpsr, readVReg64_setD_eq, hd1, hd2],
      ?_, ?_, ?_, fun _ => hps⟩
    all_goals (intro h; simp only [pc_adv, pc_fpsr, hpc] at h; exact absurd h (by decide))
  · -- e84: str d2, [x19]
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ie84 hookDirect_dec.ie84 (by intro h; cases h) hst
    have hcwL := canWrite_of_strD_off_running (by decide) (hl' ▸ hlive')
    have h19 := hr.live.callee 19#5 (by decide) (by decide)
    have hz : ∀ j < 8, ¬ Z (l.regs.read 19#5 + 0#64 + BitVec.ofNat 64 j) := by
      simpa [BitVec.add_zero] using hr.avoidsZ l (.refl _) (l.regs.read 19#5) 8 (by simp [origDirectMemAccess, hpc])
    have hcwR : r.mem.canWrite (r.regs.read 19#5 + 0#64) 8 = true := by rw [← h19, ← permEqZ_canWrite hr.perm hz]; exact hcwL
    rw [exec_str_d_off l 2#5 (by decide) 0#64 hcwL] at hl'
    rw [exec_str_d_off r 2#5 (by decide) 0#64 hcwR] at hr'; subst hl'
    have h9 := hr.live.r9 (by left; rw [hpc]; decide)
    have hd0 := hr.live.d0 (by left; rw [hpc]; decide)
    have hd1 := hr.live.d1 (by left; rw [hpc]; decide)
    have hd2 := hr.live.d2 (by left; rw [hpc]; decide)
    have hps := hr.live.ps (by left; rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, pc_mem, hr.pcEq], .inr ⟨by simp only [pc_adv, pc_mem, hr.pcEq], by simp only [pc_adv, pc_mem, hpc]; decide, by simp only [pc_adv, pc_mem, hpc]; decide, by simp only [pc_adv, pc_mem, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, ?_, ?_, loadedA_write64 hr.loadL hcwL, loadedA_write64 hr.loadR hcwR, ?_, hav'⟩⟩
    · simp only [State.advancePC, State.setMem, ← h19, ← hd2]; exact write64_memZ hr.memZ _ _
    · simp only [State.advancePC, State.setMem, ← h19]; exact permEqZ_write64 hr.perm _ _ _
    · refine ⟨hr.live.callee, hr.live.d8, hr.live.d9, ?_, fun _ => h9, ?_, ?_, ?_, ?_, fun _ => hd0, fun _ => hd1, fun _ => hd2, ?_, ?_, ?_, fun _ => hps⟩
      all_goals (intro h; simp only [pc_adv, pc_mem, hpc] at h; exact absurd h (by decide))
  · -- e88: b.ls 0xa3bd2c
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ie88 hookDirect_dec.ie88 (by intro h; cases h) hst
    rw [exec_bCond] at hl' hr'; subst hl'
    have hps := hr.live.ps (by left; rw [hpc]; decide)
    cases hcond : ConditionHolds .LS l.pstate
    · simp only [hcond, ← hps, Bool.false_eq_true, ↓reduceIte] at hr' hav' ⊢
      have h9 := hr.live.r9 (by left; rw [hpc]; decide)
      have hd0 := hr.live.d0 (by left; rw [hpc]; decide)
      have hd1 := hr.live.d1 (by left; rw [hpc]; decide)
      have hd2 := hr.live.d2 (by left; rw [hpc]; decide)
      refine ⟨_, hr', by simp only [pc_adv, hr.pcEq], .inr ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
      refine ⟨hr.live.callee, hr.live.d8, hr.live.d9, ?_, fun _ => h9, ?_, ?_, ?_, ?_, fun _ => hd0, fun _ => hd1, fun _ => hd2, ?_, ?_, ?_, ?_⟩
      all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
    · simp only [hcond, ← hps, ↓reduceIte] at hr' hav' ⊢
      refine ⟨_, hr', by simp only [pc_set, hr.pcEq], .inr ⟨by simp only [pc_set, hr.pcEq], by rw [pc_set, hpc, add_sub_cancel_bv]; decide, by rw [pc_set, hpc, add_sub_cancel_bv]; decide, by rw [pc_set, hpc, add_sub_cancel_bv]; rfl, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
      refine ⟨hr.live.callee, hr.live.d8, hr.live.d9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (intro h; rw [pc_set, hpc, add_sub_cancel_bv] at h; exact absurd h (by decide))
  · -- e8c: fneg d2, d9
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ie8c hookDirect_dec.ie8c (by intro h; cases h) hst
    rw [exec_fneg64] at hl' hr'; subst hl'
    have h9 := hr.live.r9 (by left; rw [hpc]; decide)
    have hd0 := hr.live.d0 (by left; rw [hpc]; decide)
    have hd1 := hr.live.d1 (by left; rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, hr.pcEq], .inr ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d9,
      ?_, fun _ => h9, ?_, ?_, ?_, ?_,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5)]; exact hd0,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5)]; exact hd1,
      fun _ => by rw [readVReg64_adv]; exact setD_readVReg64_eq_of_eq _ _ _ _ _ (by rw [hr.live.d9]),
      ?_, ?_, ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- e90: mov x10, xzr
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ie90 hookDirect_dec.ie90 (by intro h; cases h) hst
    rw [exec_movz64_reg l (by decide)] at hl'; rw [exec_movz64_reg r (by decide)] at hr'; subst hl'
    have h9 := hr.live.r9 (by left; rw [hpc]; decide)
    have hd0 := hr.live.d0 (by left; rw [hpc]; decide)
    have hd1 := hr.live.d1 (by left; rw [hpc]; decide)
    have hd2 := hr.live.d2 (by left; rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, hr.pcEq], .inr ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨fun j h1 h2 => by have hne : j ≠ 10#5 := by intro h; subst h; simp at h1
                              simp [State.advancePC, read_write_ne _ hne, hr.live.callee j h1 h2],
      hr.live.d8, hr.live.d9, ?_, fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5), h9],
      fun _ => by simp [State.advancePC], ?_, ?_, ?_, fun _ => hd0, fun _ => hd1, fun _ => hd2, ?_, ?_, ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- e94: ldr x8, [x22, #64]
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ie94 hookDirect_dec.ie94 (by intro h; cases h) hst
    have hcrL := canRead_of_ldr64_off_running (by decide) (hl' ▸ hlive')
    have h22 := hr.live.callee 22#5 (by decide) (by decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 22#5 + 64#64) 8 (by simp [origDirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 22#5 + 64#64) 8 = true := by rw [← h22, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 22#5 + 64#64) = r.mem.read64 (r.regs.read 22#5 + 64#64) := by rw [← h22]; exact read64_memZ hr.memZ hz
    rw [exec_ldr64_off l (by decide) (by decide) 64#64 hcrL] at hl'
    rw [exec_ldr64_off r (by decide) (by decide) 64#64 hcrR] at hr'; subst hl'
    have h9 := hr.live.r9 (by left; rw [hpc]; decide)
    have h10 := hr.live.r10 (by left; rw [hpc]; decide)
    have hd0 := hr.live.d0 (by left; rw [hpc]; decide)
    have hd1 := hr.live.d1 (by left; rw [hpc]; decide)
    have hd2 := hr.live.d2 (by left; rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, hr.pcEq], .inr ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨fun j h1 h2 => by have hne : j ≠ 8#5 := by intro h; subst h; simp at h1
                              simp [State.advancePC, read_write_ne _ hne, hr.live.callee j h1 h2],
      hr.live.d8, hr.live.d9,
      fun _ => by simp only [State.advancePC, read_write_eq]; exact hvEq,
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5), h9],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 8#5), h10],
      ?_, ?_, ?_, fun _ => hd0, fun _ => hd1, fun _ => hd2, ?_, ?_, ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- e98: mov w13, #1
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ie98 hookDirect_dec.ie98 (by intro h; cases h) hst
    rw [exec_movz_imm32 l (by decide) 1#16] at hl'; rw [exec_movz_imm32 r (by decide) 1#16] at hr'; subst hl'
    have h8 := hr.live.r8 (by left; rw [hpc]; decide)
    have h9 := hr.live.r9 (by left; rw [hpc]; decide)
    have h10 := hr.live.r10 (by left; rw [hpc]; decide)
    have hd0 := hr.live.d0 (by left; rw [hpc]; decide)
    have hd1 := hr.live.d1 (by left; rw [hpc]; decide)
    have hd2 := hr.live.d2 (by left; rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, hr.pcEq], .inr ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨fun j h1 h2 => by have hne : j ≠ 13#5 := by intro h; subst h; simp at h1
                              simp [State.advancePC, read_write_ne _ hne, hr.live.callee j h1 h2],
      hr.live.d8, hr.live.d9,
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 13#5), h8],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 13#5), h9],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 13#5), h10],
      ?_, ?_, fun _ => by simp [State.advancePC], fun _ => hd0, fun _ => hd1, fun _ => hd2, ?_, ?_, ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))

/-- Phase-2 lockstep (`0xa3bcc4..0xa3bd1c`, 23 instructions — forward loop). -/
private theorem direct_ls_step_2 {Z : Word → Prop} {l l' r : State}
    (hr : DirectLSRel Z l r) (hlive' : l'.status = .Running)
    (hin : InD DL l) (hst : HwS l l') (hlo : 0xa3bcc4 ≤ l.pc.toNat) (hhi : l.pc.toNat ≤ 0xa3bd1c) :
    ∃ r', HwS r r' ∧ (r'.pc = l'.pc ∧ (l'.pc = 0xa3bee4#64 ∨ DirectLSRel Z l' r')) := by
  have hav' := avoidsZ_step hin hst hr.avoidsZ
  have h8 := hr.live.r8 (by left; omega)
  have h9 := hr.live.r9 (by left; omega)
  have h10 := hr.live.r10 (by left; omega)
  have h13 := hr.live.r13 (by omega)
  have hd0 := hr.live.d0 (by left; omega)
  have hd1 := hr.live.d1 (by left; omega)
  have hd2 := hr.live.d2 (by left; omega)
  have hpcCases : l.pc = 0xa3bcc4#64 ∨ l.pc = 0xa3bcc8#64 ∨ l.pc = 0xa3bccc#64 ∨ l.pc = 0xa3bcd0#64 ∨
      l.pc = 0xa3bcd4#64 ∨ l.pc = 0xa3bcd8#64 ∨ l.pc = 0xa3bcdc#64 ∨ l.pc = 0xa3bce0#64 ∨
      l.pc = 0xa3bce4#64 ∨ l.pc = 0xa3bce8#64 ∨ l.pc = 0xa3bcec#64 ∨ l.pc = 0xa3bcf0#64 ∨
      l.pc = 0xa3bcf4#64 ∨ l.pc = 0xa3bcf8#64 ∨ l.pc = 0xa3bcfc#64 ∨ l.pc = 0xa3bd00#64 ∨
      l.pc = 0xa3bd04#64 ∨ l.pc = 0xa3bd08#64 ∨ l.pc = 0xa3bd0c#64 ∨ l.pc = 0xa3bd10#64 ∨
      l.pc = 0xa3bd14#64 ∨ l.pc = 0xa3bd18#64 ∨ l.pc = 0xa3bd1c#64 := by
    have h3 := hr.pcAl
    have ht : l.pc.toNat = 0xa3bcc4 ∨ l.pc.toNat = 0xa3bcc8 ∨ l.pc.toNat = 0xa3bccc ∨ l.pc.toNat = 0xa3bcd0 ∨
        l.pc.toNat = 0xa3bcd4 ∨ l.pc.toNat = 0xa3bcd8 ∨ l.pc.toNat = 0xa3bcdc ∨ l.pc.toNat = 0xa3bce0 ∨
        l.pc.toNat = 0xa3bce4 ∨ l.pc.toNat = 0xa3bce8 ∨ l.pc.toNat = 0xa3bcec ∨ l.pc.toNat = 0xa3bcf0 ∨
        l.pc.toNat = 0xa3bcf4 ∨ l.pc.toNat = 0xa3bcf8 ∨ l.pc.toNat = 0xa3bcfc ∨ l.pc.toNat = 0xa3bd00 ∨
        l.pc.toNat = 0xa3bd04 ∨ l.pc.toNat = 0xa3bd08 ∨ l.pc.toNat = 0xa3bd0c ∨ l.pc.toNat = 0xa3bd10 ∨
        l.pc.toNat = 0xa3bd14 ∨ l.pc.toNat = 0xa3bd18 ∨ l.pc.toNat = 0xa3bd1c := by omega
    rcases ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))))))))))))))))))))))
  rcases hpcCases with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- e9c: ldr d3, [x27, x10, lsl #3]
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ie9c hookDirect_dec.ie9c (by intro h; cases h) hst
    have hcrL := canRead_of_ldrD_shl3_running (by decide) (by decide) (hl' ▸ hlive')
    have h27 := hr.live.callee 27#5 (by decide) (by decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 27#5 + (l.regs.read 10#5 <<< 3)) 8 (by simp [origDirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 27#5 + (r.regs.read 10#5 <<< 3)) 8 = true := by rw [← h27, ← h10, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 27#5 + (l.regs.read 10#5 <<< 3)) = r.mem.read64 (r.regs.read 27#5 + (r.regs.read 10#5 <<< 3)) := by rw [← h27, ← h10]; exact read64_memZ hr.memZ hz
    rw [exec_ldr_d_reg_lsl3 l 3#5 (by decide) (by decide) hcrL] at hl'
    rw [exec_ldr_d_reg_lsl3 r 3#5 (by decide) (by decide) hcrR] at hr'; subst hl'
    refine ⟨_, hr', by simp only [pc_adv, hr.pcEq], .inr ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d9,
      fun _ => h8, fun _ => h9, fun _ => h10, ?_, ?_, fun _ => h13,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]; exact hd0,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5)]; exact hd1,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]; exact hd2,
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hvEq], ?_, ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- ea0: lsl x12, x13, #3
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.iea0 hookDirect_dec.iea0 (by intro h; cases h) hst
    rw [exec_lsl3_64 l (by decide) (by decide)] at hl'; rw [exec_lsl3_64 r (by decide) (by decide)] at hr'; subst hl'
    have hd3 := hr.live.d3 (by rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, hr.pcEq], .inr ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨fun j h1 h2 => by have hne : j ≠ 12#5 := by intro h; subst h; simp at h1
                              simp [State.advancePC, read_write_ne _ hne, hr.live.callee j h1 h2],
      hr.live.d8, hr.live.d9,
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 12#5), h8],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 12#5), h9],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 12#5), h10],
      ?_, fun _ => by simp [State.advancePC, h13],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 12#5), h13],
      fun _ => hd0, fun _ => hd1, fun _ => hd2, fun _ => hd3, ?_, ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- ea4: fmul d3, d3, d9
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.iea4 hookDirect_dec.iea4 (by intro h; cases h) hst
    rw [exec_fmul64] at hl' hr'; subst hl'
    have h12 := hr.live.r12 (by rw [hpc]; decide); have hd3 := hr.live.d3 (by rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, pc_fpsr, hr.pcEq], .inr ⟨by simp only [pc_adv, pc_fpsr, hr.pcEq], by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d9,
      fun _ => h8, fun _ => h9, fun _ => h10, ?_, fun _ => h12, fun _ => h13,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]; exact hd0,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5)]; exact hd1,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]; exact hd2,
      fun _ => by simp only [readVReg64_adv, readVReg64_fpsr, readVReg64_setD_eq, hd3, hr.live.d9], ?_, ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, pc_fpsr, hpc] at h; exact absurd h (by decide))
  · -- ea8: fmul d1, d1, d3
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.iea8 hookDirect_dec.iea8 (by intro h; cases h) hst
    rw [exec_fmul64] at hl' hr'; subst hl'
    have h12 := hr.live.r12 (by rw [hpc]; decide); have hd3 := hr.live.d3 (by rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, pc_fpsr, hr.pcEq], .inr ⟨by simp only [pc_adv, pc_fpsr, hr.pcEq], by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d9,
      fun _ => h8, fun _ => h9, fun _ => h10, ?_, fun _ => h12, fun _ => h13,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5)]; exact hd0,
      fun _ => by simp only [readVReg64_adv, readVReg64_fpsr, readVReg64_setD_eq, hd1, hd3],
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5)]; exact hd2,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 1#5)]; exact hd3,
      ?_, ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, pc_fpsr, hpc] at h; exact absurd h (by decide))
  · -- eac: str d1, [x8, x12]
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ieac hookDirect_dec.ieac (by intro h; cases h) hst
    have hcwL := canWrite_of_strD_reg_running (by decide) (by decide) (hl' ▸ hlive')
    have h12 := hr.live.r12 (by rw [hpc]; decide); have hd3 := hr.live.d3 (by rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 8#5 + l.regs.read 12#5) 8 (by simp [origDirectMemAccess, hpc])
    have hcwR : r.mem.canWrite (r.regs.read 8#5 + r.regs.read 12#5) 8 = true := by rw [← h8, ← h12, ← permEqZ_canWrite hr.perm hz]; exact hcwL
    rw [exec_str_d_reg l 1#5 (by decide) (by decide) hcwL] at hl'
    rw [exec_str_d_reg r 1#5 (by decide) (by decide) hcwR] at hr'; subst hl'
    refine ⟨_, hr', by simp only [pc_adv, pc_mem, hr.pcEq], .inr ⟨by simp only [pc_adv, pc_mem, hr.pcEq], by simp only [pc_adv, pc_mem, hpc]; decide, by simp only [pc_adv, pc_mem, hpc]; decide, by simp only [pc_adv, pc_mem, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, ?_, ?_, loadedA_write64 hr.loadL hcwL, loadedA_write64 hr.loadR hcwR, ?_, hav'⟩⟩
    · simp only [State.advancePC, State.setMem, ← h8, ← h12, ← hd1]; exact write64_memZ hr.memZ _ _
    · simp only [State.advancePC, State.setMem, ← h8, ← h12]; exact permEqZ_write64 hr.perm _ _ _
    · refine ⟨hr.live.callee, hr.live.d8, hr.live.d9, fun _ => h8, fun _ => h9, fun _ => h10, ?_, fun _ => h12, fun _ => h13, fun _ => hd0, fun _ => hd1, fun _ => hd2, fun _ => hd3, ?_, ?_, ?_⟩
      all_goals (intro h; simp only [pc_adv, pc_mem, hpc] at h; exact absurd h (by decide))
  · -- eb0: ldr d4, [x26, x12]
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ieb0 hookDirect_dec.ieb0 (by intro h; cases h) hst
    have hcrL := canRead_of_ldrD_reg_running (by decide) (by decide) (hl' ▸ hlive')
    have h26 := hr.live.callee 26#5 (by decide) (by decide); have h12 := hr.live.r12 (by rw [hpc]; decide); have hd3 := hr.live.d3 (by rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 26#5 + l.regs.read 12#5) 8 (by simp [origDirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 26#5 + r.regs.read 12#5) 8 = true := by rw [← h26, ← h12, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 26#5 + l.regs.read 12#5) = r.mem.read64 (r.regs.read 26#5 + r.regs.read 12#5) := by rw [← h26, ← h12]; exact read64_memZ hr.memZ hz
    rw [exec_ldr_d_reg l 4#5 (by decide) (by decide) hcrL] at hl'
    rw [exec_ldr_d_reg r 4#5 (by decide) (by decide) hcrR] at hr'; subst hl'
    refine ⟨_, hr', by simp only [pc_adv, hr.pcEq], .inr ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 4#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 4#5)]; exact hr.live.d9,
      fun _ => h8, fun _ => h9, fun _ => h10, ?_, fun _ => h12, fun _ => h13,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 4#5)]; exact hd0,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 4#5)]; exact hd1,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 4#5)]; exact hd2,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 4#5)]; exact hd3,
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hvEq], ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- eb4: ldr d3, [x25, x12]
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ieb4 hookDirect_dec.ieb4 (by intro h; cases h) hst
    have hcrL := canRead_of_ldrD_reg_running (by decide) (by decide) (hl' ▸ hlive')
    have h25 := hr.live.callee 25#5 (by decide) (by decide); have h12 := hr.live.r12 (by rw [hpc]; decide); have hd4 := hr.live.d4 (by rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 25#5 + l.regs.read 12#5) 8 (by simp [origDirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 25#5 + r.regs.read 12#5) 8 = true := by rw [← h25, ← h12, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 25#5 + l.regs.read 12#5) = r.mem.read64 (r.regs.read 25#5 + r.regs.read 12#5) := by rw [← h25, ← h12]; exact read64_memZ hr.memZ hz
    rw [exec_ldr_d_reg l 3#5 (by decide) (by decide) hcrL] at hl'
    rw [exec_ldr_d_reg r 3#5 (by decide) (by decide) hcrR] at hr'; subst hl'
    refine ⟨_, hr', by simp only [pc_adv, hr.pcEq], .inr ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d9,
      fun _ => h8, fun _ => h9, fun _ => h10, ?_, fun _ => h12, fun _ => h13,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]; exact hd0,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5)]; exact hd1,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]; exact hd2,
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hvEq],
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 3#5)]; exact hd4, ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- eb8: fmsub d1, d1, d3, d4
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ieb8 hookDirect_dec.ieb8 (by intro h; cases h) hst
    rw [exec_fmsub64] at hl' hr'; subst hl'
    have h12 := hr.live.r12 (by rw [hpc]; decide); have hd3 := hr.live.d3 (by rw [hpc]; decide); have hd4 := hr.live.d4 (by rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, pc_fpsr, hr.pcEq], .inr ⟨by simp only [pc_adv, pc_fpsr, hr.pcEq], by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d9,
      fun _ => h8, fun _ => h9, fun _ => h10, ?_, fun _ => h12, fun _ => h13,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5)]; exact hd0,
      fun _ => by rw [readVReg64_adv, readVReg64_fpsr]; exact setD_readVReg64_eq_of_eq _ _ _ _ _ (by rw [hd1, hd3, hd4]),
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5)]; exact hd2,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 1#5)]; exact hd3,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 1#5)]; exact hd4, ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, pc_fpsr, hpc] at h; exact absurd h (by decide))
  · -- ebc: fmadd d1, d9, d1, d8
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.iebc hookDirect_dec.iebc (by intro h; cases h) hst
    rw [exec_fmadd64] at hl' hr'; subst hl'
    have h12 := hr.live.r12 (by rw [hpc]; decide); have hd3 := hr.live.d3 (by rw [hpc]; decide); have hd4 := hr.live.d4 (by rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, pc_fpsr, hr.pcEq], .inr ⟨by simp only [pc_adv, pc_fpsr, hr.pcEq], by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d9,
      fun _ => h8, fun _ => h9, fun _ => h10, ?_, fun _ => h12, fun _ => h13,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5)]; exact hd0,
      fun _ => by simp only [readVReg64_adv, readVReg64_fpsr, readVReg64_setD_eq, hr.live.d8, hr.live.d9, hd1],
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5)]; exact hd2,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 1#5)]; exact hd3,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 1#5)]; exact hd4, ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, pc_fpsr, hpc] at h; exact absurd h (by decide))
  · -- ec0: fcmp d1, #0.0
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.iec0 hookDirect_dec.iec0 (by intro h; cases h) hst
    rw [exec_fcmp_zero64] at hl' hr'; subst hl'
    have h12 := hr.live.r12 (by rw [hpc]; decide); have hd3 := hr.live.d3 (by rw [hpc]; decide); have hd4 := hr.live.d4 (by rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, pc_fpsr, pc_ps, hr.pcEq], .inr ⟨by simp only [pc_adv, pc_fpsr, pc_ps, hr.pcEq], by simp only [pc_adv, pc_fpsr, pc_ps, hpc]; decide, by simp only [pc_adv, pc_fpsr, pc_ps, hpc]; decide, by simp only [pc_adv, pc_fpsr, pc_ps, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee, hr.live.d8, hr.live.d9, fun _ => h8, fun _ => h9, fun _ => h10, ?_, fun _ => h12, fun _ => h13, fun _ => hd0, fun _ => hd1, fun _ => hd2, fun _ => hd3, fun _ => hd4, ?_, fun _ => by simp only [State.advancePC, State.setPState, State.orFpsr, hd1]⟩
    all_goals (intro h; simp only [pc_adv, pc_fpsr, pc_ps, hpc] at h; exact absurd h (by decide))
  · -- ec4: b.eq 0xa3bee4
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.iec4 hookDirect_dec.iec4 (by intro h; cases h) hst
    rw [exec_bCond] at hl' hr'; subst hl'
    have hps := hr.live.ps (by right; left; rw [hpc]; decide)
    cases hcond : ConditionHolds .EQ l.pstate
    · simp only [hcond, ← hps, Bool.false_eq_true, ↓reduceIte] at hr' hav' ⊢
      have h12 := hr.live.r12 (by rw [hpc]; decide); have hd3 := hr.live.d3 (by rw [hpc]; decide); have hd4 := hr.live.d4 (by rw [hpc]; decide)
      refine ⟨_, hr', by simp only [pc_adv, hr.pcEq], .inr ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
      refine ⟨hr.live.callee, hr.live.d8, hr.live.d9, fun _ => h8, fun _ => h9, fun _ => h10, ?_, fun _ => h12, fun _ => h13, fun _ => hd0, fun _ => hd1, fun _ => hd2, fun _ => hd3, fun _ => hd4, ?_, ?_⟩
      all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
    · simp only [hcond, ← hps, ↓reduceIte] at hr' hav' ⊢
      exact ⟨_, hr', by simp only [pc_set, hr.pcEq], .inl (by rw [pc_set, hpc, add_sub_cancel_bv])⟩
  · -- ec8: fdiv d1, d0, d1
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.iec8 hookDirect_dec.iec8 (by intro h; cases h) hst
    rw [exec_fdiv64] at hl' hr'; subst hl'
    have h12 := hr.live.r12 (by rw [hpc]; decide); have hd3 := hr.live.d3 (by rw [hpc]; decide); have hd4 := hr.live.d4 (by rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, pc_fpsr, hr.pcEq], .inr ⟨by simp only [pc_adv, pc_fpsr, hr.pcEq], by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d9,
      fun _ => h8, fun _ => h9, fun _ => h10, ?_, fun _ => h12, fun _ => h13,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5)]; exact hd0,
      fun _ => by simp only [readVReg64_adv, readVReg64_fpsr, readVReg64_setD_eq, hd0, hd1],
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5)]; exact hd2,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 1#5)]; exact hd3,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 1#5)]; exact hd4, ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, pc_fpsr, hpc] at h; exact absurd h (by decide))
  · -- ecc: ldr d4, [x9, x12]
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.iecc hookDirect_dec.iecc (by intro h; cases h) hst
    have hcrL := canRead_of_ldrD_reg_running (by decide) (by decide) (hl' ▸ hlive')
    have h12 := hr.live.r12 (by rw [hpc]; decide); have hd3 := hr.live.d3 (by rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 9#5 + l.regs.read 12#5) 8 (by simp [origDirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 9#5 + r.regs.read 12#5) 8 = true := by rw [← h9, ← h12, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 9#5 + l.regs.read 12#5) = r.mem.read64 (r.regs.read 9#5 + r.regs.read 12#5) := by rw [← h9, ← h12]; exact read64_memZ hr.memZ hz
    rw [exec_ldr_d_reg l 4#5 (by decide) (by decide) hcrL] at hl'
    rw [exec_ldr_d_reg r 4#5 (by decide) (by decide) hcrR] at hr'; subst hl'
    refine ⟨_, hr', by simp only [pc_adv, hr.pcEq], .inr ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 4#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 4#5)]; exact hr.live.d9,
      fun _ => h8, fun _ => h9, fun _ => h10, ?_, fun _ => h12, fun _ => h13,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 4#5)]; exact hd0,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 4#5)]; exact hd1,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 4#5)]; exact hd2,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 4#5)]; exact hd3,
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hvEq], ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- ed0: ldr d5, [x19, x10, lsl #3]
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ied0 hookDirect_dec.ied0 (by intro h; cases h) hst
    have hcrL := canRead_of_ldrD_shl3_running (by decide) (by decide) (hl' ▸ hlive')
    have h19 := hr.live.callee 19#5 (by decide) (by decide); have h12 := hr.live.r12 (by rw [hpc]; decide)
    have hd3 := hr.live.d3 (by rw [hpc]; decide); have hd4 := hr.live.d4 (by rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 19#5 + (l.regs.read 10#5 <<< 3)) 8 (by simp [origDirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 19#5 + (r.regs.read 10#5 <<< 3)) 8 = true := by rw [← h19, ← h10, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 19#5 + (l.regs.read 10#5 <<< 3)) = r.mem.read64 (r.regs.read 19#5 + (r.regs.read 10#5 <<< 3)) := by rw [← h19, ← h10]; exact read64_memZ hr.memZ hz
    rw [exec_ldr_d_reg_lsl3 l 5#5 (by decide) (by decide) hcrL] at hl'
    rw [exec_ldr_d_reg_lsl3 r 5#5 (by decide) (by decide) hcrR] at hr'; subst hl'
    refine ⟨_, hr', by simp only [pc_adv, hr.pcEq], .inr ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 5#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 5#5)]; exact hr.live.d9,
      fun _ => h8, fun _ => h9, fun _ => h10, ?_, fun _ => h12, fun _ => h13,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 5#5)]; exact hd0,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 5#5)]; exact hd1,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 5#5)]; exact hd2,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 5#5)]; exact hd3,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 5#5)]; exact hd4,
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hvEq], ?_⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- ed4: fmul d3, d3, d2
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ied4 hookDirect_dec.ied4 (by intro h; cases h) hst
    rw [exec_fmul64] at hl' hr'; subst hl'
    have h12 := hr.live.r12 (by rw [hpc]; decide); have hd3 := hr.live.d3 (by rw [hpc]; decide)
    have hd4 := hr.live.d4 (by rw [hpc]; decide); have hd5 := hr.live.d5 (by rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, pc_fpsr, hr.pcEq], .inr ⟨by simp only [pc_adv, pc_fpsr, hr.pcEq], by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d9,
      fun _ => h8, fun _ => h9, fun _ => h10, ?_, fun _ => h12, fun _ => h13,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]; exact hd0,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5)]; exact hd1,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]; exact hd2,
      fun _ => by simp only [readVReg64_adv, readVReg64_fpsr, readVReg64_setD_eq, hd3, hd2],
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 3#5)]; exact hd4,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 3#5)]; exact hd5, ?_⟩
    all_goals (intro h; simp only [pc_adv, pc_fpsr, hpc] at h; exact absurd h (by decide))
  · -- ed8: mov x11, x13
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ied8 hookDirect_dec.ied8 (by intro h; cases h) hst
    rw [exec_mov64 l (by decide) (by decide)] at hl'; rw [exec_mov64 r (by decide) (by decide)] at hr'; subst hl'
    have h12 := hr.live.r12 (by rw [hpc]; decide); have hd3 := hr.live.d3 (by rw [hpc]; decide)
    have hd4 := hr.live.d4 (by rw [hpc]; decide); have hd5 := hr.live.d5 (by rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, hr.pcEq], .inr ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨fun j h1 h2 => by have hne : j ≠ 11#5 := by intro h; subst h; simp at h1
                              simp [State.advancePC, read_write_ne _ hne, hr.live.callee j h1 h2],
      hr.live.d8, hr.live.d9,
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 11#5), h8],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 11#5), h9],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 11#5), h10],
      fun _ => by simp [State.advancePC, h13],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 11#5), h12],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 11#5), h13],
      fun _ => hd0, fun _ => hd1, fun _ => hd2, fun _ => hd3, fun _ => hd4, fun _ => hd5, ?_⟩
    intro h; simp [State.advancePC, hpc] at h
  · -- edc: add w13, w11, #1
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.iedc hookDirect_dec.iedc (by intro h; cases h) hst
    rw [exec_add_imm32 l (by decide) (by decide) 1#12] at hl'; rw [exec_add_imm32 r (by decide) (by decide) 1#12] at hr'; subst hl'
    have h11 := hr.live.r11 (by left; rw [hpc]; decide); have h12 := hr.live.r12 (by rw [hpc]; decide)
    have hd3 := hr.live.d3 (by rw [hpc]; decide); have hd4 := hr.live.d4 (by rw [hpc]; decide); have hd5 := hr.live.d5 (by rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, hr.pcEq], .inr ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨fun j h1 h2 => by have hne : j ≠ 13#5 := by intro h; subst h; simp at h1
                              simp [State.advancePC, read_write_ne _ hne, hr.live.callee j h1 h2],
      hr.live.d8, hr.live.d9,
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 13#5), h8],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 13#5), h9],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 13#5), h10],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 13#5), h11],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 13#5), h12],
      fun _ => by simp [State.advancePC, h11],
      fun _ => hd0, fun _ => hd1, fun _ => hd2, fun _ => hd3, fun _ => hd4, fun _ => hd5, ?_⟩
    intro h; simp [State.advancePC, hpc] at h
  · -- ee0: mov x10, x11
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.iee0 hookDirect_dec.iee0 (by intro h; cases h) hst
    rw [exec_mov64 l (by decide) (by decide)] at hl'; rw [exec_mov64 r (by decide) (by decide)] at hr'; subst hl'
    have h11 := hr.live.r11 (by left; rw [hpc]; decide); have h12 := hr.live.r12 (by rw [hpc]; decide)
    have hd3 := hr.live.d3 (by rw [hpc]; decide); have hd4 := hr.live.d4 (by rw [hpc]; decide); have hd5 := hr.live.d5 (by rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, hr.pcEq], .inr ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨fun j h1 h2 => by have hne : j ≠ 10#5 := by intro h; subst h; simp at h1
                              simp [State.advancePC, read_write_ne _ hne, hr.live.callee j h1 h2],
      hr.live.d8, hr.live.d9,
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5), h8],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5), h9],
      fun _ => by simp [State.advancePC, h11],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 10#5), h11],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 10#5), h12],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 10#5), h13],
      fun _ => hd0, fun _ => hd1, fun _ => hd2, fun _ => hd3, fun _ => hd4, fun _ => hd5, ?_⟩
    intro h; simp [State.advancePC, hpc] at h
  · -- ee4: cmp x24, x13
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.iee4 hookDirect_dec.iee4 (by intro h; cases h) hst
    rw [exec_cmp_reg l (by decide) (by decide)] at hl'; rw [exec_cmp_reg r (by decide) (by decide)] at hr'; subst hl'
    have h24 := hr.live.callee 24#5 (by decide) (by decide)
    have h11 := hr.live.r11 (by left; rw [hpc]; decide); have h12 := hr.live.r12 (by rw [hpc]; decide)
    have hd3 := hr.live.d3 (by rw [hpc]; decide); have hd4 := hr.live.d4 (by rw [hpc]; decide); have hd5 := hr.live.d5 (by rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, pc_ps, hr.pcEq], .inr ⟨by simp only [pc_adv, pc_ps, hr.pcEq], by simp only [pc_adv, pc_ps, hpc]; decide, by simp only [pc_adv, pc_ps, hpc]; decide, by simp only [pc_adv, pc_ps, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    exact ⟨hr.live.callee, hr.live.d8, hr.live.d9, fun _ => h8, fun _ => h9, fun _ => h10, fun _ => h11, fun _ => h12, fun _ => h13, fun _ => hd0, fun _ => hd1, fun _ => hd2, fun _ => hd3, fun _ => hd4, fun _ => hd5, fun _ => by simp [State.advancePC, State.setPState, h24, h13]⟩
  · -- ee8: fmadd d3, d3, d5, d4
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.iee8 hookDirect_dec.iee8 (by intro h; cases h) hst
    rw [exec_fmadd64] at hl' hr'; subst hl'
    have h11 := hr.live.r11 (by left; rw [hpc]; decide); have h12 := hr.live.r12 (by rw [hpc]; decide)
    have hd3 := hr.live.d3 (by rw [hpc]; decide); have hd4 := hr.live.d4 (by rw [hpc]; decide); have hd5 := hr.live.d5 (by rw [hpc]; decide)
    have hps := hr.live.ps (by right; right; left; rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, pc_fpsr, hr.pcEq], .inr ⟨by simp only [pc_adv, pc_fpsr, hr.pcEq], by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    exact ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d9,
      fun _ => h8, fun _ => h9, fun _ => h10, fun _ => h11, fun _ => h12, fun _ => h13,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]; exact hd0,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5)]; exact hd1,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]; exact hd2,
      fun _ => by simp only [readVReg64_adv, readVReg64_fpsr, readVReg64_setD_eq, hd3, hd4, hd5],
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 3#5)]; exact hd4,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 3#5)]; exact hd5,
      fun _ => hps⟩
  · -- eec: fmul d3, d1, d3
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ieec hookDirect_dec.ieec (by intro h; cases h) hst
    rw [exec_fmul64] at hl' hr'; subst hl'
    have h11 := hr.live.r11 (by left; rw [hpc]; decide); have h12 := hr.live.r12 (by rw [hpc]; decide)
    have hd3 := hr.live.d3 (by rw [hpc]; decide); have hd4 := hr.live.d4 (by rw [hpc]; decide); have hd5 := hr.live.d5 (by rw [hpc]; decide)
    have hps := hr.live.ps (by right; right; left; rw [hpc]; decide)
    refine ⟨_, hr', by simp only [pc_adv, pc_fpsr, hr.pcEq], .inr ⟨by simp only [pc_adv, pc_fpsr, hr.pcEq], by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    exact ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 3#5)]; exact hr.live.d9,
      fun _ => h8, fun _ => h9, fun _ => h10, fun _ => h11, fun _ => h12, fun _ => h13,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]; exact hd0,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5)]; exact hd1,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]; exact hd2,
      fun _ => by simp only [readVReg64_adv, readVReg64_fpsr, readVReg64_setD_eq, hd1, hd3],
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 3#5)]; exact hd4,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 3#5)]; exact hd5,
      fun _ => hps⟩
  · -- ef0: str d3, [x19, x12]
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ief0 hookDirect_dec.ief0 (by intro h; cases h) hst
    have hcwL := canWrite_of_strD_reg_running (by decide) (by decide) (hl' ▸ hlive')
    have h19 := hr.live.callee 19#5 (by decide) (by decide)
    have h11 := hr.live.r11 (by left; rw [hpc]; decide); have h12 := hr.live.r12 (by rw [hpc]; decide)
    have hd3 := hr.live.d3 (by rw [hpc]; decide); have hd4 := hr.live.d4 (by rw [hpc]; decide); have hd5 := hr.live.d5 (by rw [hpc]; decide)
    have hps := hr.live.ps (by right; right; left; rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 19#5 + l.regs.read 12#5) 8 (by simp [origDirectMemAccess, hpc])
    have hcwR : r.mem.canWrite (r.regs.read 19#5 + r.regs.read 12#5) 8 = true := by rw [← h19, ← h12, ← permEqZ_canWrite hr.perm hz]; exact hcwL
    rw [exec_str_d_reg l 3#5 (by decide) (by decide) hcwL] at hl'
    rw [exec_str_d_reg r 3#5 (by decide) (by decide) hcwR] at hr'; subst hl'
    refine ⟨_, hr', by simp only [pc_adv, pc_mem, hr.pcEq], .inr ⟨by simp only [pc_adv, pc_mem, hr.pcEq], by simp only [pc_adv, pc_mem, hpc]; decide, by simp only [pc_adv, pc_mem, hpc]; decide, by simp only [pc_adv, pc_mem, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, ?_, ?_, loadedA_write64 hr.loadL hcwL, loadedA_write64 hr.loadR hcwR, ?_, hav'⟩⟩
    · simp only [State.advancePC, State.setMem, ← h19, ← h12, ← hd3]; exact write64_memZ hr.memZ _ _
    · simp only [State.advancePC, State.setMem, ← h19, ← h12]; exact permEqZ_write64 hr.perm _ _ _
    · exact ⟨hr.live.callee, hr.live.d8, hr.live.d9, fun _ => h8, fun _ => h9, fun _ => h10, fun _ => h11, fun _ => h12, fun _ => h13, fun _ => hd0, fun _ => hd1, fun _ => hd2, fun _ => hd3, fun _ => hd4, fun _ => hd5, fun _ => hps⟩
  · -- ef4: b.hi 0xa3bcc4
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ief4 hookDirect_dec.ief4 (by intro h; cases h) hst
    rw [exec_bCond] at hl' hr'; subst hl'
    have hps := hr.live.ps (by right; right; left; rw [hpc]; decide)
    cases hcond : ConditionHolds .HI l.pstate
    · simp only [hcond, ← hps, Bool.false_eq_true, ↓reduceIte] at hr' hav' ⊢
      refine ⟨_, hr', by simp only [pc_adv, hr.pcEq], .inr ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
      refine ⟨hr.live.callee, hr.live.d8, hr.live.d9, fun _ => h8, fun _ => h9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
    · simp only [hcond, ← hps, ↓reduceIte] at hr' hav' ⊢
      have hpcT : l.pc + (0xa3bcc4#64 - 0xa3bd1c#64) = 0xa3bcc4#64 := by rw [hpc, add_sub_cancel_bv]
      have hpcTR : r.pc + (0xa3bcc4#64 - 0xa3bd1c#64) = 0xa3bcc4#64 := by rw [← hr.pcEq, hpcT]
      rw [hpcT] at hav' ⊢; rw [hpcTR] at hr'
      refine ⟨_, hr', rfl, .inr ⟨rfl, by rw [pc_set]; decide, by rw [pc_set]; decide, by rw [pc_set]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
      refine ⟨hr.live.callee, hr.live.d8, hr.live.d9, fun _ => h8, fun _ => h9, fun _ => h10, ?_, ?_, fun _ => h13, fun _ => hd0, fun _ => hd1, fun _ => hd2, ?_, ?_, ?_, ?_⟩
      all_goals (intro h; rw [pc_set] at h; exact absurd h (by decide))

/-- Phase-3 lockstep (`0xa3bd20..0xa3bd70`, 21 instructions — backward loop + epilogue). -/
private theorem direct_ls_step_3 {Z : Word → Prop} {l l' r : State}
    (hr : DirectLSRel Z l r) (hlive' : l'.status = .Running)
    (hin : InD DL l) (hst : HwS l l') (hlo : 0xa3bd20 ≤ l.pc.toNat) (hhi : l.pc.toNat ≤ 0xa3bd70) :
    ∃ r', HwS r r' ∧ DirectLSRel Z l' r' := by
  have hav' := avoidsZ_step hin hst hr.avoidsZ
  have hpcCases : l.pc = 0xa3bd20#64 ∨ l.pc = 0xa3bd24#64 ∨ l.pc = 0xa3bd28#64 ∨ l.pc = 0xa3bd2c#64 ∨
      l.pc = 0xa3bd30#64 ∨ l.pc = 0xa3bd34#64 ∨ l.pc = 0xa3bd38#64 ∨ l.pc = 0xa3bd3c#64 ∨
      l.pc = 0xa3bd40#64 ∨ l.pc = 0xa3bd44#64 ∨ l.pc = 0xa3bd48#64 ∨ l.pc = 0xa3bd4c#64 ∨
      l.pc = 0xa3bd50#64 ∨ l.pc = 0xa3bd54#64 ∨ l.pc = 0xa3bd58#64 ∨ l.pc = 0xa3bd5c#64 ∨
      l.pc = 0xa3bd60#64 ∨ l.pc = 0xa3bd64#64 ∨ l.pc = 0xa3bd68#64 ∨ l.pc = 0xa3bd6c#64 ∨
      l.pc = 0xa3bd70#64 := by
    have h3 := hr.pcAl
    have ht : l.pc.toNat = 0xa3bd20 ∨ l.pc.toNat = 0xa3bd24 ∨ l.pc.toNat = 0xa3bd28 ∨ l.pc.toNat = 0xa3bd2c ∨
        l.pc.toNat = 0xa3bd30 ∨ l.pc.toNat = 0xa3bd34 ∨ l.pc.toNat = 0xa3bd38 ∨ l.pc.toNat = 0xa3bd3c ∨
        l.pc.toNat = 0xa3bd40 ∨ l.pc.toNat = 0xa3bd44 ∨ l.pc.toNat = 0xa3bd48 ∨ l.pc.toNat = 0xa3bd4c ∨
        l.pc.toNat = 0xa3bd50 ∨ l.pc.toNat = 0xa3bd54 ∨ l.pc.toNat = 0xa3bd58 ∨ l.pc.toNat = 0xa3bd5c ∨
        l.pc.toNat = 0xa3bd60 ∨ l.pc.toNat = 0xa3bd64 ∨ l.pc.toNat = 0xa3bd68 ∨ l.pc.toNat = 0xa3bd6c ∨
        l.pc.toNat = 0xa3bd70 := by omega
    rcases ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))))))))))))))))))))
  rcases hpcCases with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- ef8: subs x9, x24, #2
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.ief8 hookDirect_dec.ief8 (by intro h; cases h) hst
    rw [exec_sub_imm64_s l (by decide) (by decide) 2#12] at hl'; rw [exec_sub_imm64_s r (by decide) (by decide) 2#12] at hr'; subst hl'
    have h8 := hr.live.r8 (by left; rw [hpc]; decide); have h24 := hr.live.callee 24#5 (by decide) (by decide)
    refine ⟨_, hr', ⟨by simp only [pc_adv, pc_ps, hr.pcEq], by simp only [pc_adv, pc_ps, hpc]; decide, by simp only [pc_adv, pc_ps, hpc]; decide, by simp only [pc_adv, pc_ps, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨fun j h1 h2 => by have hne : j ≠ 9#5 := by intro h; subst h; simp at h1
                              simp [State.advancePC, State.setPState, read_write_ne _ hne, hr.live.callee j h1 h2],
      hr.live.d8, hr.live.d9,
      fun _ => by simp [State.advancePC, State.setPState, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5), h8],
      fun _ => by simp only [State.advancePC, State.setPState, read_write_eq, h24],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => by simp only [State.advancePC, State.setPState, h24]⟩
    all_goals (intro h; simp only [pc_adv, pc_ps, hpc] at h; exact absurd h (by decide))
  · -- efc: b.ne 0xa3bd34
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.iefc hookDirect_dec.iefc (by intro h; cases h) hst
    rw [exec_bCond] at hl' hr'; subst hl'
    have h8 := hr.live.r8 (by left; rw [hpc]; decide); have h9 := hr.live.r9 (by left; rw [hpc]; decide)
    have hps := hr.live.ps (by right; right; right; left; rw [hpc]; decide)
    cases hcond : ConditionHolds .NE l.pstate
    · simp only [hcond, ← hps, Bool.false_eq_true, ↓reduceIte] at hr' hav' ⊢
      refine ⟨_, hr', ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
      refine ⟨hr.live.callee, hr.live.d8, hr.live.d9, fun _ => h8, fun _ => h9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
    · simp only [hcond, ← hps, ↓reduceIte] at hr' hav' ⊢
      have hpcT : l.pc + (0xa3bd34#64 - 0xa3bd24#64) = 0xa3bd34#64 := by rw [hpc, add_sub_cancel_bv]
      have hpcTR : r.pc + (0xa3bd34#64 - 0xa3bd24#64) = 0xa3bd34#64 := by rw [← hr.pcEq, hpcT]
      rw [hpcT] at hav' ⊢; rw [hpcTR] at hr'
      refine ⟨_, hr', ⟨rfl, by rw [pc_set]; decide, by rw [pc_set]; decide, by rw [pc_set]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
      refine ⟨hr.live.callee, hr.live.d8, hr.live.d9, fun _ => h8, fun _ => h9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (intro h; rw [pc_set] at h; exact absurd h (by decide))
  · -- f00: b 0xa3bd58
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.if00 hookDirect_dec.if00 (by intro h; cases h) hst
    rw [exec_b] at hl' hr'; subst hl'
    have h8 := hr.live.r8 (by left; rw [hpc]; decide)
    refine ⟨_, hr', ⟨by simp only [pc_set, hr.pcEq], by rw [pc_set, hpc, add_sub_cancel_bv]; decide, by rw [pc_set, hpc, add_sub_cancel_bv]; decide, by rw [pc_set, hpc, add_sub_cancel_bv]; rfl, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee, hr.live.d8, hr.live.d9, fun _ => h8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (intro h; rw [pc_set, hpc, add_sub_cancel_bv] at h; exact absurd h (by decide))
  · -- f04: sub x9, x24, #2
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.if04 hookDirect_dec.if04 (by intro h; cases h) hst
    rw [exec_sub_imm64 l (by decide) (by decide) 2#12] at hl'; rw [exec_sub_imm64 r (by decide) (by decide) 2#12] at hr'; subst hl'
    have h24 := hr.live.callee 24#5 (by decide) (by decide)
    refine ⟨_, hr', ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨fun j h1 h2 => by have hne : j ≠ 9#5 := by intro h; subst h; simp at h1
                              simp [State.advancePC, read_write_ne _ hne, hr.live.callee j h1 h2],
      hr.live.d8, hr.live.d9, ?_, fun _ => by simp [State.advancePC, h24], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- f08: ldr x8, [x22, #64]
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.if08 hookDirect_dec.if08 (by intro h; cases h) hst
    have hcrL := canRead_of_ldr64_off_running (by decide) (hl' ▸ hlive')
    have h22 := hr.live.callee 22#5 (by decide) (by decide); have h9 := hr.live.r9 (by right; left; rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 22#5 + 64#64) 8 (by simp [origDirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 22#5 + 64#64) 8 = true := by rw [← h22, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 22#5 + 64#64) = r.mem.read64 (r.regs.read 22#5 + 64#64) := by rw [← h22]; exact read64_memZ hr.memZ hz
    rw [exec_ldr64_off l (by decide) (by decide) 64#64 hcrL] at hl'
    rw [exec_ldr64_off r (by decide) (by decide) 64#64 hcrR] at hr'; subst hl'
    refine ⟨_, hr', ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨fun j h1 h2 => by have hne : j ≠ 8#5 := by intro h; subst h; simp at h1
                              simp [State.advancePC, read_write_ne _ hne, hr.live.callee j h1 h2],
      hr.live.d8, hr.live.d9, fun _ => by simp only [State.advancePC, read_write_eq]; exact hvEq,
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5), h9],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- f0c: lsl x10, x9, #3
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.if0c hookDirect_dec.if0c (by intro h; cases h) hst
    rw [exec_lsl3_64 l (by decide) (by decide)] at hl'; rw [exec_lsl3_64 r (by decide) (by decide)] at hr'; subst hl'
    have h8 := hr.live.r8 (by right; rw [hpc]; decide); have h9 := hr.live.r9 (by right; left; rw [hpc]; decide)
    refine ⟨_, hr', ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨fun j h1 h2 => by have hne : j ≠ 10#5 := by intro h; subst h; simp at h1
                              simp [State.advancePC, read_write_ne _ hne, hr.live.callee j h1 h2],
      hr.live.d8, hr.live.d9,
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5), h8],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5), h9],
      fun _ => by simp [State.advancePC, h9], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- f10: subs x9, x9, #1
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.if10 hookDirect_dec.if10 (by intro h; cases h) hst
    rw [exec_sub_imm64_s l (by decide) (by decide) 1#12] at hl'; rw [exec_sub_imm64_s r (by decide) (by decide) 1#12] at hr'; subst hl'
    have h8 := hr.live.r8 (by right; rw [hpc]; decide); have h9 := hr.live.r9 (by right; left; rw [hpc]; decide); have h10 := hr.live.r10 (by right; rw [hpc]; decide)
    refine ⟨_, hr', ⟨by simp only [pc_adv, pc_ps, hr.pcEq], by simp only [pc_adv, pc_ps, hpc]; decide, by simp only [pc_adv, pc_ps, hpc]; decide, by simp only [pc_adv, pc_ps, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨fun j h1 h2 => by have hne : j ≠ 9#5 := by intro h; subst h; simp at h1
                              simp [State.advancePC, State.setPState, read_write_ne _ hne, hr.live.callee j h1 h2],
      hr.live.d8, hr.live.d9,
      fun _ => by simp [State.advancePC, State.setPState, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5), h8],
      fun _ => by simp [State.advancePC, State.setPState, h9],
      fun _ => by simp [State.advancePC, State.setPState, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 9#5), h10],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => by simp [State.advancePC, State.setPState, h9]⟩
    all_goals (intro h; simp only [pc_adv, pc_ps, hpc] at h; exact absurd h (by decide))
  · -- f14: add x11, x8, x10
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.if14 hookDirect_dec.if14 (by intro h; cases h) hst
    rw [exec_add_reg0 l (by decide) (by decide) (by decide)] at hl'; rw [exec_add_reg0 r (by decide) (by decide) (by decide)] at hr'; subst hl'
    have h8 := hr.live.r8 (by right; rw [hpc]; decide); have h9 := hr.live.r9 (by right; left; rw [hpc]; decide)
    have h10 := hr.live.r10 (by right; rw [hpc]; decide); have hps := hr.live.ps (by right; right; right; right; rw [hpc]; decide)
    refine ⟨_, hr', ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨fun j h1 h2 => by have hne : j ≠ 11#5 := by intro h; subst h; simp at h1
                              simp [State.advancePC, read_write_ne _ hne, hr.live.callee j h1 h2],
      hr.live.d8, hr.live.d9,
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 11#5), h8],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 11#5), h9],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 11#5), h10],
      fun _ => by simp [State.advancePC, h8, h10], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => hps⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- f18: add x10, x19, x10
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.if18 hookDirect_dec.if18 (by intro h; cases h) hst
    rw [exec_add_reg0 l (by decide) (by decide) (by decide)] at hl'; rw [exec_add_reg0 r (by decide) (by decide) (by decide)] at hr'; subst hl'
    have h19 := hr.live.callee 19#5 (by decide) (by decide)
    have h8 := hr.live.r8 (by right; rw [hpc]; decide); have h9 := hr.live.r9 (by right; left; rw [hpc]; decide)
    have h10 := hr.live.r10 (by right; rw [hpc]; decide); have h11 := hr.live.r11 (by right; rw [hpc]; decide)
    have hps := hr.live.ps (by right; right; right; right; rw [hpc]; decide)
    refine ⟨_, hr', ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨fun j h1 h2 => by have hne : j ≠ 10#5 := by intro h; subst h; simp at h1
                              simp [State.advancePC, read_write_ne _ hne, hr.live.callee j h1 h2],
      hr.live.d8, hr.live.d9,
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5), h8],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5), h9],
      fun _ => by simp [State.advancePC, h19, h10],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 10#5), h11],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => hps⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- f1c: ldp d2, d1, [x10]
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.if1c hookDirect_dec.if1c (by intro h; cases h) hst
    have ⟨hcr1L, hcr2L⟩ := canRead_of_ldpD_off_running (by decide) (hl' ▸ hlive')
    have h8 := hr.live.r8 (by right; rw [hpc]; decide); have h9 := hr.live.r9 (by right; left; rw [hpc]; decide)
    have h10 := hr.live.r10 (by right; rw [hpc]; decide); have h11 := hr.live.r11 (by right; rw [hpc]; decide)
    have hps := hr.live.ps (by right; right; right; right; rw [hpc]; decide)
    have hz16 := hr.avoidsZ l (.refl _) (l.regs.read 10#5) 16 (by simp [origDirectMemAccess, hpc])
    have hz1 : ∀ j < 8, ¬ Z (l.regs.read 10#5 + 0#64 + BitVec.ofNat 64 j) := fun j hj => by simpa [BitVec.add_zero] using hz16 j (by omega)
    have hz2 : ∀ j < 8, ¬ Z (l.regs.read 10#5 + 0#64 + 8#64 + BitVec.ofNat 64 j) := fun j hj => by
      have ha : l.regs.read 10#5 + 0#64 + 8#64 + BitVec.ofNat 64 j = l.regs.read 10#5 + BitVec.ofNat 64 (8 + j) := by
        rw [BitVec.add_zero, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [ha]; exact hz16 (8 + j) (by omega)
    have hcr1R : r.mem.canRead (r.regs.read 10#5 + 0#64) 8 = true := by rw [← h10, ← permEqZ_canRead hr.perm hz1]; exact hcr1L
    have hcr2R : r.mem.canRead (r.regs.read 10#5 + 0#64 + 8#64) 8 = true := by rw [← h10, ← permEqZ_canRead hr.perm hz2]; exact hcr2L
    have hv1Eq : l.mem.read64 (l.regs.read 10#5 + 0#64) = r.mem.read64 (r.regs.read 10#5 + 0#64) := by rw [← h10]; exact read64_memZ hr.memZ hz1
    have hv2Eq : l.mem.read64 (l.regs.read 10#5 + 0#64 + 8#64) = r.mem.read64 (r.regs.read 10#5 + 0#64 + 8#64) := by rw [← h10]; exact read64_memZ hr.memZ hz2
    rw [exec_ldp_d_off l 2#5 1#5 (by decide) 0#64 hcr1L hcr2L] at hl'
    rw [exec_ldp_d_off r 2#5 1#5 (by decide) 0#64 hcr1R hcr2R] at hr'; subst hl'
    refine ⟨_, hr', ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d9,
      fun _ => h8, fun _ => h9, fun _ => h10, fun _ => h11, ?_, ?_, ?_,
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hv2Eq],
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5), readVReg64_setD_eq, hv1Eq],
      ?_, ?_, ?_, fun _ => hps⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- f20: ldr d0, [x11, #8]
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.if20 hookDirect_dec.if20 (by intro h; cases h) hst
    have hcrL := canRead_of_ldrD_off_running (by decide) (hl' ▸ hlive')
    have h8 := hr.live.r8 (by right; rw [hpc]; decide); have h9 := hr.live.r9 (by right; left; rw [hpc]; decide)
    have h10 := hr.live.r10 (by right; rw [hpc]; decide); have h11 := hr.live.r11 (by right; rw [hpc]; decide)
    have hd1 := hr.live.d1 (by right; left; rw [hpc]; decide); have hd2 := hr.live.d2 (by right; left; rw [hpc]; decide)
    have hps := hr.live.ps (by right; right; right; right; rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 11#5 + 8#64) 8 (by simp [origDirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 11#5 + 8#64) 8 = true := by rw [← h11, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 11#5 + 8#64) = r.mem.read64 (r.regs.read 11#5 + 8#64) := by rw [← h11]; exact read64_memZ hr.memZ hz
    rw [exec_ldr_d_off l 0#5 (by decide) 8#64 hcrL] at hl'
    rw [exec_ldr_d_off r 0#5 (by decide) 8#64 hcrR] at hr'; subst hl'
    refine ⟨_, hr', ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d9,
      fun _ => h8, fun _ => h9, fun _ => h10, fun _ => h11, ?_, ?_,
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hvEq],
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 0#5)]; exact hd1,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 0#5)]; exact hd2,
      ?_, ?_, ?_, fun _ => hps⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- f24: fmsub d0, d0, d1, d2
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.if24 hookDirect_dec.if24 (by intro h; cases h) hst
    rw [exec_fmsub64] at hl' hr'; subst hl'
    have h8 := hr.live.r8 (by right; rw [hpc]; decide); have h9 := hr.live.r9 (by right; left; rw [hpc]; decide)
    have h10 := hr.live.r10 (by right; rw [hpc]; decide); have h11 := hr.live.r11 (by right; rw [hpc]; decide)
    have hd0 := hr.live.d0 (by right; left; rw [hpc]; decide); have hd1 := hr.live.d1 (by right; left; rw [hpc]; decide)
    have hd2 := hr.live.d2 (by right; left; rw [hpc]; decide); have hps := hr.live.ps (by right; right; right; right; rw [hpc]; decide)
    refine ⟨_, hr', ⟨by simp only [pc_adv, pc_fpsr, hr.pcEq], by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d9,
      fun _ => h8, fun _ => h9, fun _ => h10, fun _ => h11, ?_, ?_,
      fun _ => by rw [readVReg64_adv, readVReg64_fpsr]; exact setD_readVReg64_eq_of_eq _ _ _ _ _ (by rw [hd0, hd1, hd2]),
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 0#5)]; exact hd1,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 0#5)]; exact hd2,
      ?_, ?_, ?_, fun _ => hps⟩
    all_goals (intro h; simp only [pc_adv, pc_fpsr, hpc] at h; exact absurd h (by decide))
  · -- f28: str d0, [x10]
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.if28 hookDirect_dec.if28 (by intro h; cases h) hst
    have hcwL := canWrite_of_strD_off_running (by decide) (hl' ▸ hlive')
    have h8 := hr.live.r8 (by right; rw [hpc]; decide); have h9 := hr.live.r9 (by right; left; rw [hpc]; decide)
    have h10 := hr.live.r10 (by right; rw [hpc]; decide); have h11 := hr.live.r11 (by right; rw [hpc]; decide)
    have hd0 := hr.live.d0 (by right; left; rw [hpc]; decide); have hd1 := hr.live.d1 (by right; left; rw [hpc]; decide)
    have hd2 := hr.live.d2 (by right; left; rw [hpc]; decide); have hps := hr.live.ps (by right; right; right; right; rw [hpc]; decide)
    have hz : ∀ j < 8, ¬ Z (l.regs.read 10#5 + 0#64 + BitVec.ofNat 64 j) := by
      simpa [BitVec.add_zero] using hr.avoidsZ l (.refl _) (l.regs.read 10#5) 8 (by simp [origDirectMemAccess, hpc])
    have hcwR : r.mem.canWrite (r.regs.read 10#5 + 0#64) 8 = true := by rw [← h10, ← permEqZ_canWrite hr.perm hz]; exact hcwL
    rw [exec_str_d_off l 0#5 (by decide) 0#64 hcwL] at hl'
    rw [exec_str_d_off r 0#5 (by decide) 0#64 hcwR] at hr'; subst hl'
    refine ⟨_, hr', ⟨by simp only [pc_adv, pc_mem, hr.pcEq], by simp only [pc_adv, pc_mem, hpc]; decide, by simp only [pc_adv, pc_mem, hpc]; decide, by simp only [pc_adv, pc_mem, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, ?_, ?_, loadedA_write64 hr.loadL hcwL, loadedA_write64 hr.loadR hcwR, ?_, hav'⟩⟩
    · simp only [State.advancePC, State.setMem, ← h10, ← hd0]; exact write64_memZ hr.memZ _ _
    · simp only [State.advancePC, State.setMem, ← h10]; exact permEqZ_write64 hr.perm _ _ _
    · refine ⟨hr.live.callee, hr.live.d8, hr.live.d9, fun _ => h8, fun _ => h9, fun _ => h10, fun _ => h11, ?_, ?_, fun _ => hd0, fun _ => hd1, fun _ => hd2, ?_, ?_, ?_, fun _ => hps⟩
      all_goals (intro h; simp only [pc_adv, pc_mem, hpc] at h; exact absurd h (by decide))
  · -- f2c: b.ne 0xa3bd34
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.if2c hookDirect_dec.if2c (by intro h; cases h) hst
    rw [exec_bCond] at hl' hr'; subst hl'
    have h8 := hr.live.r8 (by right; rw [hpc]; decide); have h9 := hr.live.r9 (by right; left; rw [hpc]; decide)
    have hps := hr.live.ps (by right; right; right; right; rw [hpc]; decide)
    cases hcond : ConditionHolds .NE l.pstate
    · simp only [hcond, ← hps, Bool.false_eq_true, ↓reduceIte] at hr' hav' ⊢
      refine ⟨_, hr', ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
      refine ⟨hr.live.callee, hr.live.d8, hr.live.d9, fun _ => h8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
    · simp only [hcond, ← hps, ↓reduceIte] at hr' hav' ⊢
      have hpcT : l.pc + (0xa3bd34#64 - 0xa3bd54#64) = 0xa3bd34#64 := by rw [hpc, add_sub_cancel_bv]
      have hpcTR : r.pc + (0xa3bd34#64 - 0xa3bd54#64) = 0xa3bd34#64 := by rw [← hr.pcEq, hpcT]
      rw [hpcT] at hav' ⊢; rw [hpcTR] at hr'
      refine ⟨_, hr', ⟨rfl, by rw [pc_set]; decide, by rw [pc_set]; decide, by rw [pc_set]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
      refine ⟨hr.live.callee, hr.live.d8, hr.live.d9, fun _ => h8, fun _ => h9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (intro h; rw [pc_set] at h; exact absurd h (by decide))
  · -- f30: add x9, x19, #8
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.if30 hookDirect_dec.if30 (by intro h; cases h) hst
    rw [exec_add_imm64 l (by decide) (by decide) 8#12] at hl'; rw [exec_add_imm64 r (by decide) (by decide) 8#12] at hr'; subst hl'
    have h8 := hr.live.r8 (by right; rw [hpc]; decide); have h19 := hr.live.callee 19#5 (by decide) (by decide)
    refine ⟨_, hr', ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨fun j h1 h2 => by have hne : j ≠ 9#5 := by intro h; subst h; simp at h1
                              simp [State.advancePC, read_write_ne _ hne, hr.live.callee j h1 h2],
      hr.live.d8, hr.live.d9,
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5), h8],
      fun _ => by simp [State.advancePC, h19], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- f34: mov x20, x19
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.if34 hookDirect_dec.if34 (by intro h; cases h) hst
    rw [exec_mov64 l (by decide) (by decide)] at hl'; rw [exec_mov64 r (by decide) (by decide)] at hr'; subst hl'
    have h8 := hr.live.r8 (by right; rw [hpc]; decide); have h9 := hr.live.r9 (by right; right; rw [hpc]; decide)
    have h19 := hr.live.callee 19#5 (by decide) (by decide)
    refine ⟨_, hr', ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨fun j h1 h2 => by
        by_cases h20 : j = 20#5
        · subst h20; simp [State.advancePC, h19]
        · simp [State.advancePC, read_write_ne _ h20, hr.live.callee j h1 h2],
      hr.live.d8, hr.live.d9,
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 20#5), h8],
      fun _ => by simp [State.advancePC, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 20#5), h9],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- f38: ldr d0, [x8, #8]
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.if38 hookDirect_dec.if38 (by intro h; cases h) hst
    have hcrL := canRead_of_ldrD_off_running (by decide) (hl' ▸ hlive')
    have h8 := hr.live.r8 (by right; rw [hpc]; decide); have h9 := hr.live.r9 (by right; right; rw [hpc]; decide)
    have hz := hr.avoidsZ l (.refl _) (l.regs.read 8#5 + 8#64) 8 (by simp [origDirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 8#5 + 8#64) 8 = true := by rw [← h8, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 8#5 + 8#64) = r.mem.read64 (r.regs.read 8#5 + 8#64) := by rw [← h8]; exact read64_memZ hr.memZ hz
    rw [exec_ldr_d_off l 0#5 (by decide) 8#64 hcrL] at hl'
    rw [exec_ldr_d_off r 0#5 (by decide) 8#64 hcrR] at hr'; subst hl'
    refine ⟨_, hr', ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d9,
      fun _ => h8, fun _ => h9, ?_, ?_, ?_, ?_,
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hvEq],
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- f3c: ldr d1, [x9]
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.if3c hookDirect_dec.if3c (by intro h; cases h) hst
    have hcrL := canRead_of_ldrD_off_running (by decide) (hl' ▸ hlive')
    have h8 := hr.live.r8 (by right; rw [hpc]; decide); have h9 := hr.live.r9 (by right; right; rw [hpc]; decide)
    have hd0 := hr.live.d0 (by right; right; rw [hpc]; decide)
    have hz : ∀ j < 8, ¬ Z (l.regs.read 9#5 + 0#64 + BitVec.ofNat 64 j) := by
      simpa [BitVec.add_zero] using hr.avoidsZ l (.refl _) (l.regs.read 9#5) 8 (by simp [origDirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 9#5 + 0#64) 8 = true := by rw [← h9, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 9#5 + 0#64) = r.mem.read64 (r.regs.read 9#5 + 0#64) := by rw [← h9]; exact read64_memZ hr.memZ hz
    rw [exec_ldr_d_off l 1#5 (by decide) 0#64 hcrL] at hl'
    rw [exec_ldr_d_off r 1#5 (by decide) 0#64 hcrR] at hr'; subst hl'
    refine ⟨_, hr', ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5)]; exact hr.live.d9,
      fun _ => h8, fun _ => h9, ?_, ?_, ?_, ?_,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5)]; exact hd0,
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hvEq],
      ?_, ?_, ?_, ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- f40: ldr d2, [x19]
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.if40 hookDirect_dec.if40 (by intro h; cases h) hst
    have hcrL := canRead_of_ldrD_off_running (by decide) (hl' ▸ hlive')
    have h19 := hr.live.callee 19#5 (by decide) (by decide)
    have h8 := hr.live.r8 (by right; rw [hpc]; decide); have h9 := hr.live.r9 (by right; right; rw [hpc]; decide)
    have hd0 := hr.live.d0 (by right; right; rw [hpc]; decide); have hd1 := hr.live.d1 (by right; right; rw [hpc]; decide)
    have hz : ∀ j < 8, ¬ Z (l.regs.read 19#5 + 0#64 + BitVec.ofNat 64 j) := by
      simpa [BitVec.add_zero] using hr.avoidsZ l (.refl _) (l.regs.read 19#5) 8 (by simp [origDirectMemAccess, hpc])
    have hcrR : r.mem.canRead (r.regs.read 19#5 + 0#64) 8 = true := by rw [← h19, ← permEqZ_canRead hr.perm hz]; exact hcrL
    have hvEq : l.mem.read64 (l.regs.read 19#5 + 0#64) = r.mem.read64 (r.regs.read 19#5 + 0#64) := by rw [← h19]; exact read64_memZ hr.memZ hz
    rw [exec_ldr_d_off l 2#5 (by decide) 0#64 hcrL] at hl'
    rw [exec_ldr_d_off r 2#5 (by decide) 0#64 hcrR] at hr'; subst hl'
    refine ⟨_, hr', ⟨by simp only [pc_adv, hr.pcEq], by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, by simp only [pc_adv, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 2#5)]; exact hr.live.d9,
      fun _ => h8, fun _ => h9, ?_, ?_, ?_, ?_,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5)]; exact hd0,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5)]; exact hd1,
      fun _ => by simp only [readVReg64_adv, readVReg64_setD_eq, hvEq],
      ?_, ?_, ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, hpc] at h; exact absurd h (by decide))
  · -- f44: fmsub d0, d0, d1, d2
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.if44 hookDirect_dec.if44 (by intro h; cases h) hst
    rw [exec_fmsub64] at hl' hr'; subst hl'
    have h8 := hr.live.r8 (by right; rw [hpc]; decide); have h9 := hr.live.r9 (by right; right; rw [hpc]; decide)
    have hd0 := hr.live.d0 (by right; right; rw [hpc]; decide); have hd1 := hr.live.d1 (by right; right; rw [hpc]; decide)
    have hd2 := hr.live.d2 (by right; right; rw [hpc]; decide)
    refine ⟨_, hr', ⟨by simp only [pc_adv, pc_fpsr, hr.pcEq], by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, by simp only [pc_adv, pc_fpsr, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, hr.memZ, hr.perm, hr.loadL, hr.loadR, ?_, hav'⟩⟩
    refine ⟨hr.live.callee,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d8,
      by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5)]; exact hr.live.d9,
      fun _ => h8, fun _ => h9, ?_, ?_, ?_, ?_,
      fun _ => by rw [readVReg64_adv, readVReg64_fpsr]; exact setD_readVReg64_eq_of_eq _ _ _ _ _ (by rw [hd0, hd1, hd2]),
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 0#5)]; exact hd1,
      fun _ => by simp [State.readVReg64, State.readVReg128, State.advancePC, State.orFpsr, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 0#5)]; exact hd2,
      ?_, ?_, ?_, ?_⟩
    all_goals (intro h; simp only [pc_adv, pc_fpsr, hpc] at h; exact absurd h (by decide))
  · -- f48: str d0, [x19] -> exits to 0xa3bd74!
    obtain ⟨hl', hr'⟩ := direct_ls_step_exec hr hpc origDirect_dec.if48 hookDirect_dec.if48 (by intro h; cases h) hst
    have hcwL := canWrite_of_strD_off_running (by decide) (hl' ▸ hlive')
    have h19 := hr.live.callee 19#5 (by decide) (by decide)
    have h8 := hr.live.r8 (by right; rw [hpc]; decide); have h9 := hr.live.r9 (by right; right; rw [hpc]; decide)
    have hd0 := hr.live.d0 (by right; right; rw [hpc]; decide); have hd1 := hr.live.d1 (by right; right; rw [hpc]; decide)
    have hd2 := hr.live.d2 (by right; right; rw [hpc]; decide)
    have hz : ∀ j < 8, ¬ Z (l.regs.read 19#5 + 0#64 + BitVec.ofNat 64 j) := by
      simpa [BitVec.add_zero] using hr.avoidsZ l (.refl _) (l.regs.read 19#5) 8 (by simp [origDirectMemAccess, hpc])
    have hcwR : r.mem.canWrite (r.regs.read 19#5 + 0#64) 8 = true := by rw [← h19, ← permEqZ_canWrite hr.perm hz]; exact hcwL
    rw [exec_str_d_off l 0#5 (by decide) 0#64 hcwL] at hl'
    rw [exec_str_d_off r 0#5 (by decide) 0#64 hcwR] at hr'; subst hl'
    refine ⟨_, hr', ⟨by simp only [pc_adv, pc_mem, hr.pcEq], by simp only [pc_adv, pc_mem, hpc]; decide, by simp only [pc_adv, pc_mem, hpc]; decide, by simp only [pc_adv, pc_mem, hpc]; decide, hr.liveL, hr.liveR, hr.spEq, ?_, ?_, loadedA_write64 hr.loadL hcwL, loadedA_write64 hr.loadR hcwR, ?_, hav'⟩⟩
    · simp only [State.advancePC, State.setMem, ← h19, ← hd0]; exact write64_memZ hr.memZ _ _
    · simp only [State.advancePC, State.setMem, ← h19]; exact permEqZ_write64 hr.perm _ _ _
    · refine ⟨hr.live.callee, hr.live.d8, hr.live.d9, fun _ => h8, fun _ => h9, ?_, ?_, ?_, ?_, fun _ => hd0, fun _ => hd1, fun _ => hd2, ?_, ?_, ?_, ?_⟩
      all_goals (intro h; simp only [pc_adv, pc_mem, hpc] at h; exact absurd h (by decide))

/-- Full pre-write lockstep from ANY state in `[0xa3bc88, 0xa3bd74]` by direct induction on `Core.Run`! -/
private theorem lockstep_direct {Z : Word → Prop} {l f : State}
    (runL : Core.Run HwS (InD DL) l f) (hfExit : f.pc = 0xa3bd74#64) (hfRun : f.status = .Running) :
    ∀ r, DirectLSRel Z l r → ∃ g, Core.Run HwS (InD DR) r g ∧ ExitObs Z f g := by
  induction runL with
  | done hnot =>
    intro r hr
    have hpcL : _ = 0xa3bd74#64 := hfExit
    have hpcR : r.pc = 0xa3bd74#64 := hr.pcEq.symm.trans hpcL
    refine ⟨r, .done (fun h => absurd (hpcR ▸ h.1) (by show ¬ DR.mem 0xa3bd74#64; decide)),
      hpcL, hpcR, hr.liveL, hr.liveR, hr.spEq, hr.memZ,
      fun j ⟨h1, h2⟩ => hr.live.callee j h1 h2, hr.live.d8, hr.live.d9⟩
  | @step s0 s1 _ hin hst rest ih =>
    intro r hr
    have hlive1 := run_next_running rest hfRun
    have hlt : s0.pc.toNat < 0xa3bd74 := by
      have hm := hin.1; unfold DL Machine.Dom.mem at hm
      simp only [List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq] at hm
      have hlo := hr.pcLo
      have hsub : (s0.pc - 0xa3bc84#64).toNat = s0.pc.toNat - 0xa3bc84 := by
        rw [BitVec.toNat_sub]; simp; omega
      omega
    have hlo0 := hr.pcLo; have hal0 := hr.pcAl
    have hinR : InD DR r := ⟨hr.pcEq ▸ memDR_orig (by omega) hlt, hr.liveR⟩
    by_cases h1 : s0.pc.toNat ≤ 0xa3bcc0
    · obtain ⟨r1, hstR, hpc1, hcase⟩ := direct_ls_step_1 hr hlive1 hin hst h1
      rcases hcase with hEx | hr1
      · have hEq := run_end_of_not_mem rest (by rw [hEx]; show ¬ DL.mem 0xa3bdb0#64; decide)
        rw [hEq, hEx] at hfExit; cases hfExit
      · obtain ⟨g, hrunR, hobs⟩ := ih hfExit hfRun r1 hr1
        exact ⟨g, .step hinR hstR hrunR, hobs⟩
    · by_cases h2 : s0.pc.toNat ≤ 0xa3bd1c
      · obtain ⟨r1, hstR, hpc1, hcase⟩ := direct_ls_step_2 hr hlive1 hin hst (by omega) h2
        rcases hcase with hEx | hr1
        · have hEq := run_end_of_not_mem rest (by rw [hEx]; show ¬ DL.mem 0xa3bee4#64; decide)
          rw [hEq, hEx] at hfExit; cases hfExit
        · obtain ⟨g, hrunR, hobs⟩ := ih hfExit hfRun r1 hr1
          exact ⟨g, .step hinR hstR hrunR, hobs⟩
      · have h3 : s0.pc.toNat ≤ 0xa3bd70 := by have := hr.pcAl; omega
        obtain ⟨r1, hstR, hr1⟩ := direct_ls_step_3 hr hlive1 hin hst (by omega) h3
        obtain ⟨g, hrunR, hobs⟩ := ih hfExit hfRun r1 hr1
        exact ⟨g, .step hinR hstR hrunR, hobs⟩

/-- Pre-write fallback from `.Ldir_fb` (`0x1f00e8c: ldr d0, [x26]; b 0xa3bc88`) when `rFb.mem`
    still matches `l1.mem` (`MemZ Z` & `PermEqZ Z`, zero writes made yet). -/
private theorem prewrite_fallback {Z : Word → Prop} {l1 rFb f : State}
    (hpcL : l1.pc = 0xa3bc88#64) (hpcR : rFb.pc = 0x1f00e8c#64)
    (hrunL : l1.status = .Running) (hrunR : rFb.status = .Running)
    (hspEq : l1.sp = rFb.sp)
    (hmemZ : MemZ Z l1.mem rFb.mem) (hperm : PermEqZ Z l1.mem rFb.mem)
    (hloadL : solveDirectOrigCode.LoadedA l1.mem)
    (hloadRH : solveDirectHookCode.LoadedA rFb.mem)
    (hloadRO : solveDirectOptCode.LoadedA rFb.mem)
    (hcrD0 : l1.mem.canRead (l1.regs.read 26#5) 8 = true)
    (hzD0 : ∀ j < 8, ¬ Z (l1.regs.read 26#5 + BitVec.ofNat 64 j))
    (hd0L : l1.readVReg64 0#5 = l1.mem.read64 (l1.regs.read 26#5))
    (hcallee : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → l1.regs.read j = rFb.regs.read j)
    (hd8Eq : l1.readVReg64 8#5 = rFb.readVReg64 8#5) (hd9Eq : l1.readVReg64 9#5 = rFb.readVReg64 9#5)
    (hav : ∀ s', Core.Steps HwS (InD DL) l1 s' → ∀ a k, origDirectMemAccess s' = some (a, k) → ∀ j < k, ¬ Z (a + BitVec.ofNat 64 j))
    (runL : Core.Run HwS (InD DL) l1 f) (hfExit : f.pc = 0xa3bd74#64) (hfRun : f.status = .Running) :
    ∃ g, Core.Run HwS (InD DR) rFb g ∧ ExitObs Z f g := by
  have hfe8c : (solveDirectOptCode.fetch 0x1f00e8c#64).bind Arm64.decode = some (.ldrSimd .D64 0#5 (.Offset (.gpr 26#5) 0#64)) := rfl
  have hfe90 : (solveDirectOptCode.fetch 0x1f00e90#64).bind Arm64.decode = some (.b (0xa3bc88#64 - 0x1f00e90#64)) := rfl
  have h26 := hcallee 26#5 (by decide) (by decide)
  have hcrR : rFb.mem.canRead (rFb.regs.read 26#5 + 0#64) 8 = true := by
    rw [BitVec.add_zero, ← h26, ← permEqZ_canRead hperm hzD0]; exact hcrD0
  have hvEq : l1.mem.read64 (l1.regs.read 26#5) = rFb.mem.read64 (rFb.regs.read 26#5) := by
    rw [← h26]; exact read64_memZ hmemZ hzD0
  let rA : State := { rFb with pc := 0x1f00e90#64, vregs := rFb.vregs.write 0#5 ((rFb.mem.read64 (rFb.regs.read 26#5)).zeroExtend 128) }
  let rB : State := { rA with pc := 0xa3bc88#64 }
  have stA : HwS rFb rA := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hfe8c
    have := hwStep_of_fetch (s := rFb) hrunR (fetchMem_of_loaded hloadRO (hpcR ▸ hf) hd) (by intro h; cases h)
    rw [exec_ldr_d_off rFb 0#5 (by decide) 0#64 hcrR, BitVec.add_zero] at this
    simpa only [rA, hpcR, State.advancePC, setD, show (0x1f00e8c#64 : Word) + 4#64 = 0x1f00e90#64 by decide] using this
  have stB : HwS rA rB := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hfe90
    exact hwStep_b_to (s := rA) hrunR (fetchMem_of_loaded hloadRO hf hd)
  have hRel : DirectLSRel Z l1 rB := {
    pcEq := hpcL, pcLo := by rw [hpcL]; decide, pcHi := by rw [hpcL]; decide, pcAl := by rw [hpcL]; decide
    liveL := hrunL, liveR := hrunR, spEq := hspEq, memZ := hmemZ, perm := hperm
    loadL := hloadL, loadR := hloadRH
    live := {
      callee := hcallee
      d8 := by simp only [State.readVReg64, State.readVReg128, rB, rA, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5)]; exact hd8Eq
      d9 := by simp only [State.readVReg64, State.readVReg128, rB, rA, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5)]; exact hd9Eq
      r8 := fun h => by simp [hpcL] at h
      r9 := fun h => by simp [hpcL] at h
      r10 := fun h => by simp [hpcL] at h
      r11 := fun h => by simp [hpcL] at h
      r12 := fun h => by simp [hpcL] at h
      r13 := fun h => by simp [hpcL] at h
      d0 := fun _ => by simp only [State.readVReg64, State.readVReg128, rB, rA, vread64_write_eq]; exact hd0L.trans hvEq
      d1 := fun h => by simp [hpcL] at h
      d2 := fun h => by simp [hpcL] at h
      d3 := fun h => by simp [hpcL] at h
      d4 := fun h => by simp [hpcL] at h
      d5 := fun h => by simp [hpcL] at h
      ps := fun h => by simp [hpcL] at h }
    avoidsZ := hav }
  obtain ⟨g, hrunRg, hobs⟩ := lockstep_direct runL hfExit hfRun rB hRel
  exact ⟨g, .step ⟨memDR_of 0x1f00e8c#64 hpcR (by decide), hrunR⟩ stA
    (.step ⟨memDR_of 0x1f00e90#64 rfl (by decide), hrunR⟩ stB hrunRg), hobs⟩

/-! ## 5. `nc_solve_direct` Entry Checks, 9 `CHECK_DISJOINT` Guards, & 3 Boundary Checks (`0x1f00920..0x1f00b98`) -/

/-- Decoded 8-word `CHECK_DISJOINT` block in `solveDirectOptCode` (using `x0` as len, `x1`/`x2` as scratch, fail `0x1f00e8c`). -/
private structure DirectGuardDec (pc : Word) (a b : BitVec 5) : Prop where
  i0 : (solveDirectOptCode.fetch pc).bind Arm64.decode = some (.addSubShift .W64 .ADDS (.gpr 1#5) (.gpr a) (.gpr 0#5) .LSL 0)
  i1 : (solveDirectOptCode.fetch (pc + 4#64)).bind Arm64.decode = some (.bCond .CS (0x1f00e8c#64 - (pc + 4#64)))
  i2 : (solveDirectOptCode.fetch (pc + 8#64)).bind Arm64.decode = some (.addSubShift .W64 .ADDS (.gpr 2#5) (.gpr b) (.gpr 0#5) .LSL 0)
  i3 : (solveDirectOptCode.fetch (pc + 12#64)).bind Arm64.decode = some (.bCond .CS (0x1f00e8c#64 - (pc + 12#64)))
  i4 : (solveDirectOptCode.fetch (pc + 16#64)).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr b) .LSL 0)
  i5 : (solveDirectOptCode.fetch (pc + 20#64)).bind Arm64.decode = some (.bCond .LS 12#64)
  i6 : (solveDirectOptCode.fetch (pc + 24#64)).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr a) .LSL 0)
  i7 : (solveDirectOptCode.fetch (pc + 28#64)).bind Arm64.decode = some (.bCond .HI (0x1f00e8c#64 - (pc + 28#64)))

private theorem run_1_guard {s0 s : State} {pc : Word} {a b : BitVec 5}
    (ha : a ≠ 31#5) (hb : b ≠ 31#5)
    (hdisj : 1#5 ≠ a ∧ 1#5 ≠ 0#5 ∧ 1#5 ≠ b ∧ 2#5 ≠ a ∧ 2#5 ≠ 0#5 ∧ 2#5 ≠ b)
    (gd : DirectGuardDec pc a b)
    (hD : ∀ k < 8, DR.mem (pc + BitVec.ofNat 64 (4 * k)))
    (hsteps : Core.Steps HwS (InD DR) s0 s) (hpc : s.pc = pc)
    (hrun : s.status = .Running) (hload : solveDirectOptCode.LoadedA s.mem)
    (hmem : s.mem = s0.mem) (hsp : s.sp = s0.sp) (hvregs : s.vregs = s0.vregs)
    (hkeep : ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → s.regs.read j = s0.regs.read j) :
    if checkDisjointPasses (s0.regs.read a) (s0.regs.read 0#5) (s0.regs.read b) (s0.regs.read 0#5) then
      ∃ s', Core.Steps HwS (InD DR) s0 s' ∧ s'.pc = pc + 32#64 ∧ s'.status = .Running ∧
        s'.mem = s0.mem ∧ s'.sp = s0.sp ∧ s'.vregs = s0.vregs ∧
        ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → s'.regs.read j = s0.regs.read j
    else
      ∃ s', Core.Steps HwS (InD DR) s0 s' ∧ s'.pc = 0x1f00e8c#64 ∧ s'.status = .Running ∧
        s'.mem = s0.mem ∧ s'.sp = s0.sp ∧ s'.vregs = s0.vregs ∧
        ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → s'.regs.read j = s0.regs.read j := by
  have hst := steps_check_disjoint (D := DR) (c := solveDirectOptCode) (s := s) (pc := pc) (failPc := 0x1f00e8c#64)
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

private theorem dirGuard1 : DirectGuardDec 0x1f00954#64 19#5 8#5  := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem dirGuard2 : DirectGuardDec 0x1f00974#64 19#5 9#5  := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem dirGuard3 : DirectGuardDec 0x1f00994#64 19#5 25#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem dirGuard4 : DirectGuardDec 0x1f009b4#64 19#5 26#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem dirGuard5 : DirectGuardDec 0x1f009d4#64 19#5 27#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem dirGuard6 : DirectGuardDec 0x1f009f4#64 8#5 9#5   := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem dirGuard7 : DirectGuardDec 0x1f00a14#64 8#5 25#5  := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem dirGuard8 : DirectGuardDec 0x1f00a34#64 8#5 26#5  := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem dirGuard9 : DirectGuardDec 0x1f00a54#64 8#5 27#5  := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem run_9_guards {s0 : State} {p : DirectPtrs} {n : Nat}
    (hpc : s0.pc = 0x1f00954#64) (hrun : s0.status = .Running) (hload : solveDirectOptCode.LoadedA s0.mem)
    (h0 : s0.regs.read 0#5 = BitVec.ofNat 64 (8 * n))
    (h8 : s0.regs.read 8#5 = p.tmp) (h9 : s0.regs.read 9#5 = p.r)
    (h19 : s0.regs.read 19#5 = p.res) (h25 : s0.regs.read 25#5 = p.l)
    (h26 : s0.regs.read 26#5 = p.d) (h27 : s0.regs.read 27#5 = p.u) :
    if directGuards p n then
      ∃ s', Core.Steps HwS (InD DR) s0 s' ∧ s'.pc = 0x1f00a74#64 ∧ s'.status = .Running ∧
        s'.mem = s0.mem ∧ s'.sp = s0.sp ∧ s'.vregs = s0.vregs ∧
        ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → s'.regs.read j = s0.regs.read j
    else
      ∃ s', Core.Steps HwS (InD DR) s0 s' ∧ s'.pc = 0x1f00e8c#64 ∧ s'.status = .Running ∧
        s'.mem = s0.mem ∧ s'.sp = s0.sp ∧ s'.vregs = s0.vregs ∧
        ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → s'.regs.read j = s0.regs.read j := by
  have hd : ∀ pc : Word, 0x1f00954 ≤ pc.toNat → pc.toNat ≤ 0x1f00a54 → ∀ k < 8, DR.mem (pc + BitVec.ofNat 64 (4 * k)) := by
    intro pc h1 h2 k hk
    apply memDR_opt <;> (rw [BitVec.toNat_add]; simp [BitVec.toNat_ofNat]; omega)
  unfold directGuards; dsimp only
  have hg1 := run_1_guard (s0 := s0) (s := s0) (pc := 0x1f00954#64) (a := 19#5) (b := 8#5) (by decide) (by decide) (by decide) dirGuard1 (hd 0x1f00954#64 (by decide) (by decide)) (.refl _) hpc hrun hload rfl rfl rfl (fun _ _ _ => rfl)
  rw [h19, h8, h0] at hg1
  by_cases c1 : checkDisjointPasses p.res (BitVec.ofNat 64 (8 * n)) p.tmp (BitVec.ofNat 64 (8 * n)) = true
  · simp only [c1, Bool.true_and, ↓reduceIte] at hg1 ⊢
    obtain ⟨s1, hs1, hpc1, hrun1, hmem1, hsp1, hv1, hk1⟩ := hg1
    have hg2 := run_1_guard (pc := 0x1f00974#64) (a := 19#5) (b := 9#5) (by decide) (by decide) (by decide) dirGuard2 (hd 0x1f00974#64 (by decide) (by decide)) hs1 (hpc1.trans (by decide)) hrun1 (hmem1 ▸ hload) hmem1 hsp1 hv1 hk1
    rw [h19, h9, h0] at hg2
    by_cases c2 : checkDisjointPasses p.res (BitVec.ofNat 64 (8 * n)) p.r (BitVec.ofNat 64 (8 * n)) = true
    · simp only [c2, Bool.true_and, ↓reduceIte] at hg2 ⊢
      obtain ⟨s2, hs2, hpc2, hrun2, hmem2, hsp2, hv2, hk2⟩ := hg2
      have hg3 := run_1_guard (pc := 0x1f00994#64) (a := 19#5) (b := 25#5) (by decide) (by decide) (by decide) dirGuard3 (hd 0x1f00994#64 (by decide) (by decide)) hs2 (hpc2.trans (by decide)) hrun2 (hmem2 ▸ hload) hmem2 hsp2 hv2 hk2
      rw [h19, h25, h0] at hg3
      by_cases c3 : checkDisjointPasses p.res (BitVec.ofNat 64 (8 * n)) p.l (BitVec.ofNat 64 (8 * n)) = true
      · simp only [c3, Bool.true_and, ↓reduceIte] at hg3 ⊢
        obtain ⟨s3, hs3, hpc3, hrun3, hmem3, hsp3, hv3, hk3⟩ := hg3
        have hg4 := run_1_guard (pc := 0x1f009b4#64) (a := 19#5) (b := 26#5) (by decide) (by decide) (by decide) dirGuard4 (hd 0x1f009b4#64 (by decide) (by decide)) hs3 (hpc3.trans (by decide)) hrun3 (hmem3 ▸ hload) hmem3 hsp3 hv3 hk3
        rw [h19, h26, h0] at hg4
        by_cases c4 : checkDisjointPasses p.res (BitVec.ofNat 64 (8 * n)) p.d (BitVec.ofNat 64 (8 * n)) = true
        · simp only [c4, Bool.true_and, ↓reduceIte] at hg4 ⊢
          obtain ⟨s4, hs4, hpc4, hrun4, hmem4, hsp4, hv4, hk4⟩ := hg4
          have hg5 := run_1_guard (pc := 0x1f009d4#64) (a := 19#5) (b := 27#5) (by decide) (by decide) (by decide) dirGuard5 (hd 0x1f009d4#64 (by decide) (by decide)) hs4 (hpc4.trans (by decide)) hrun4 (hmem4 ▸ hload) hmem4 hsp4 hv4 hk4
          rw [h19, h27, h0] at hg5
          by_cases c5 : checkDisjointPasses p.res (BitVec.ofNat 64 (8 * n)) p.u (BitVec.ofNat 64 (8 * n)) = true
          · simp only [c5, Bool.true_and, ↓reduceIte] at hg5 ⊢
            obtain ⟨s5, hs5, hpc5, hrun5, hmem5, hsp5, hv5, hk5⟩ := hg5
            have hg6 := run_1_guard (pc := 0x1f009f4#64) (a := 8#5) (b := 9#5) (by decide) (by decide) (by decide) dirGuard6 (hd 0x1f009f4#64 (by decide) (by decide)) hs5 (hpc5.trans (by decide)) hrun5 (hmem5 ▸ hload) hmem5 hsp5 hv5 hk5
            rw [h8, h9, h0] at hg6
            by_cases c6 : checkDisjointPasses p.tmp (BitVec.ofNat 64 (8 * n)) p.r (BitVec.ofNat 64 (8 * n)) = true
            · simp only [c6, Bool.true_and, ↓reduceIte] at hg6 ⊢
              obtain ⟨s6, hs6, hpc6, hrun6, hmem6, hsp6, hv6, hk6⟩ := hg6
              have hg7 := run_1_guard (pc := 0x1f00a14#64) (a := 8#5) (b := 25#5) (by decide) (by decide) (by decide) dirGuard7 (hd 0x1f00a14#64 (by decide) (by decide)) hs6 (hpc6.trans (by decide)) hrun6 (hmem6 ▸ hload) hmem6 hsp6 hv6 hk6
              rw [h8, h25, h0] at hg7
              by_cases c7 : checkDisjointPasses p.tmp (BitVec.ofNat 64 (8 * n)) p.l (BitVec.ofNat 64 (8 * n)) = true
              · simp only [c7, Bool.true_and, ↓reduceIte] at hg7 ⊢
                obtain ⟨s7, hs7, hpc7, hrun7, hmem7, hsp7, hv7, hk7⟩ := hg7
                have hg8 := run_1_guard (pc := 0x1f00a34#64) (a := 8#5) (b := 26#5) (by decide) (by decide) (by decide) dirGuard8 (hd 0x1f00a34#64 (by decide) (by decide)) hs7 (hpc7.trans (by decide)) hrun7 (hmem7 ▸ hload) hmem7 hsp7 hv7 hk7
                rw [h8, h26, h0] at hg8
                by_cases c8 : checkDisjointPasses p.tmp (BitVec.ofNat 64 (8 * n)) p.d (BitVec.ofNat 64 (8 * n)) = true
                · simp only [c8, Bool.true_and, ↓reduceIte] at hg8 ⊢
                  obtain ⟨s8, hs8, hpc8, hrun8, hmem8, hsp8, hv8, hk8⟩ := hg8
                  have hg9 := run_1_guard (pc := 0x1f00a54#64) (a := 8#5) (b := 27#5) (by decide) (by decide) (by decide) dirGuard9 (hd 0x1f00a54#64 (by decide) (by decide)) hs8 (hpc8.trans (by decide)) hrun8 (hmem8 ▸ hload) hmem8 hsp8 hv8 hk8
                  rw [h8, h27, h0] at hg9
                  by_cases c9 : checkDisjointPasses p.tmp (BitVec.ofNat 64 (8 * n)) p.u (BitVec.ofNat 64 (8 * n)) = true
                  · simp only [c9, ↓reduceIte] at hg9 ⊢
                    obtain ⟨s9, hs9, hpc9, hrest⟩ := hg9
                    exact ⟨s9, hs9, hpc9.trans (by decide), hrest⟩
                  · have c9f : checkDisjointPasses p.tmp (BitVec.ofNat 64 (8 * n)) p.u (BitVec.ofNat 64 (8 * n)) = false := Bool.eq_false_iff.mpr c9
                    simp only [c9f, Bool.false_eq_true, ↓reduceIte] at hg9 ⊢; exact hg9
                · have c8f : checkDisjointPasses p.tmp (BitVec.ofNat 64 (8 * n)) p.d (BitVec.ofNat 64 (8 * n)) = false := Bool.eq_false_iff.mpr c8
                  simp only [c8f, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hg8 ⊢; exact hg8
              · have c7f : checkDisjointPasses p.tmp (BitVec.ofNat 64 (8 * n)) p.l (BitVec.ofNat 64 (8 * n)) = false := Bool.eq_false_iff.mpr c7
                simp only [c7f, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hg7 ⊢; exact hg7
            · have c6f : checkDisjointPasses p.tmp (BitVec.ofNat 64 (8 * n)) p.r (BitVec.ofNat 64 (8 * n)) = false := Bool.eq_false_iff.mpr c6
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

/-- Decoded 23-word boundary decoupling check block at `pc ∈ {0x1f00a84, 0x1f00ae0, 0x1f00b3c}` (for `offReg ∈ {11, 12, 13}`). -/
private structure DirectBndDec (pc : Word) (offReg : BitVec 5) : Prop where
  i0  : (solveDirectOptCode.fetch pc).bind Arm64.decode = some (.addSubImm .W64 .SUB (.gpr 1#5) (.gpr offReg) 8#12 false)
  i1  : (solveDirectOptCode.fetch (pc + 4#64)).bind Arm64.decode = some (.ldrSimd .D64 0#5 (.RegOffset (.gpr 27#5) (.gpr 1#5) .UXTX 0))
  i2  : (solveDirectOptCode.fetch (pc + 8#64)).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 0#5 8#5)
  i3  : (solveDirectOptCode.fetch (pc + 12#64)).bind Arm64.decode = some (.bCond .NE (0x1f00e8c#64 - (pc + 12#64)))
  i4  : (solveDirectOptCode.fetch (pc + 16#64)).bind Arm64.decode = some (.ldrSimd .D64 0#5 (.RegOffset (.gpr 25#5) (.gpr offReg) .UXTX 0))
  i5  : (solveDirectOptCode.fetch (pc + 20#64)).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 0#5 8#5)
  i6  : (solveDirectOptCode.fetch (pc + 24#64)).bind Arm64.decode = some (.bCond .NE (0x1f00e8c#64 - (pc + 24#64)))
  i7  : (solveDirectOptCode.fetch (pc + 28#64)).bind Arm64.decode = some (.ldrSimd .D64 0#5 (.RegOffset (.gpr 26#5) (.gpr offReg) .UXTX 0))
  i8  : (solveDirectOptCode.fetch (pc + 32#64)).bind Arm64.decode = some (.fmovGprVec true 1#2 0#2 6#3 0#5 2#5)
  i9  : (solveDirectOptCode.fetch (pc + 36#64)).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 2#5) (.gpr 2#5) 52 62)
  i10 : (solveDirectOptCode.fetch (pc + 40#64)).bind Arm64.decode = some (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x7ff#12 false)
  i11 : (solveDirectOptCode.fetch (pc + 44#64)).bind Arm64.decode = some (.bCond .EQ (0x1f00e8c#64 - (pc + 44#64)))
  i12 : (solveDirectOptCode.fetch (pc + 48#64)).bind Arm64.decode = some (.fmovGprVec true 1#2 0#2 6#3 0#5 2#5)
  i13 : (solveDirectOptCode.fetch (pc + 52#64)).bind Arm64.decode = some (.logicalImm .W64 .EOR (.gpr 2#5) (.gpr 2#5) 0x8000000000000000#64)
  i14 : (solveDirectOptCode.fetch (pc + 56#64)).bind Arm64.decode = some (.cbz .W64 false (.gpr 2#5) (0x1f00e8c#64 - (pc + 56#64)))
  i15 : (solveDirectOptCode.fetch (pc + 60#64)).bind Arm64.decode = some (.ldrSimd .D64 0#5 (.RegOffset (.gpr 9#5) (.gpr offReg) .UXTX 0))
  i16 : (solveDirectOptCode.fetch (pc + 64#64)).bind Arm64.decode = some (.fmovGprVec true 1#2 0#2 6#3 0#5 2#5)
  i17 : (solveDirectOptCode.fetch (pc + 68#64)).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 2#5) (.gpr 2#5) 52 62)
  i18 : (solveDirectOptCode.fetch (pc + 72#64)).bind Arm64.decode = some (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x7ff#12 false)
  i19 : (solveDirectOptCode.fetch (pc + 76#64)).bind Arm64.decode = some (.bCond .EQ (0x1f00e8c#64 - (pc + 76#64)))
  i20 : (solveDirectOptCode.fetch (pc + 80#64)).bind Arm64.decode = some (.fmovGprVec true 1#2 0#2 6#3 0#5 2#5)
  i21 : (solveDirectOptCode.fetch (pc + 84#64)).bind Arm64.decode = some (.logicalImm .W64 .EOR (.gpr 2#5) (.gpr 2#5) 0x8000000000000000#64)
  i22 : (solveDirectOptCode.fetch (pc + 88#64)).bind Arm64.decode = some (.cbz .W64 false (.gpr 2#5) (0x1f00e8c#64 - (pc + 88#64)))

private theorem pc_add_eq (pc : Word) (k1 k2 : Nat) :
    pc + BitVec.ofNat 64 k1 + BitVec.ofNat 64 k2 = pc + BitVec.ofNat 64 (k1 + k2) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]

/-- Executes one 23-instruction boundary decoupling check at `m` (`1 ≤ m < n`), yielding either
    pre-write fallback at `0x1f00e8c` or `DirectBoundaryOk (arrOfMem a b p s.mem) m` at `pc + 92#64`! -/
private theorem steps_direct_bnd_check {Z : Word → Prop} {x22 x23 : Word} {p : DirectPtrs} {n m : Nat}
    {s : State} {pc : Word} {offReg : BitVec 5}
    (hoffNe1 : offReg ≠ 1#5) (hoffNe2 : offReg ≠ 2#5) (hoffNe31 : offReg ≠ 31#5)
    (bd : DirectBndDec pc offReg)
    (hD : ∀ k < 23, DR.mem (pc + BitVec.ofNat 64 (4 * k)))
    (hm1 : 1 ≤ m) (hmN : m < n) (_hn32 : n < 2 ^ 32)
    (hpc : s.pc = pc) (hrun : s.status = .Running) (hload : solveDirectOptCode.LoadedA s.mem)
    (hfm : DirectFastMemOk Z x22 x23 p n s.mem)
    (h9 : s.regs.read 9#5 = p.r) (h25 : s.regs.read 25#5 = p.l)
    (h26 : s.regs.read 26#5 = p.d) (h27 : s.regs.read 27#5 = p.u)
    (hoff : s.regs.read offReg = off8 m) :
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧
      (∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → s'.regs.read j = s.regs.read j) ∧
      (∀ v : BitVec 5, v ≠ 0#5 → s'.readVReg64 v = s.readVReg64 v) ∧
      (s'.pc = 0x1f00e8c#64 ∨
       (s'.pc = pc + 92#64 ∧ DirectBoundaryOk (arrOfMem (s.readVReg64 9#5) (s.readVReg64 8#5) p s.mem) m)) := by
  have hsub : off8 m - 8#64 = off8 (m - 1) := off8_sub8 hm1
  have hD0 : DR.mem pc := by simpa using hD 0 (by omega)
  -- Sub-block A: check upper[m-1] == 0 (4 steps: sub, ldr, fcmp, b.ne)
  let uV := s.mem.read64 (p.u + off8 (m - 1))
  let psU := evalFpCmp64 false uV 0#64
  let r1 := s.regs.write 1#5 (off8 (m - 1))
  let v1 := s.vregs.write 0#5 (uV.zeroExtend 128)
  let f1 := s.fpsr ||| evalFpCmpFlags64 false uV 0#64
  let a1 : State := { s with pc := pc + 4#64, regs := r1 }
  let a2 : State := { s with pc := pc + 8#64, regs := r1, vregs := v1 }
  let a3 : State := { s with pc := pc + 12#64, regs := r1, vregs := v1, pstate := psU, fpsr := f1 }
  have ta0 : HwS s a1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp bd.i0
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
    rw [exec_sub_imm64 s (by decide) hoffNe31 8#12, hoff, show (8#12 : BitVec 12).zeroExtend 64 = 8#64 by decide, hsub] at this
    simpa only [a1, r1, hpc, State.advancePC, setR] using this
  have ta1 : HwS a1 a2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp bd.i1
    have ha : a1.regs.read 27#5 + a1.regs.read 1#5 = p.u + off8 (m - 1) := by
      simp [a1, r1, read_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 1#5), h27]
    have := hwStep_of_fetch (s := a1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_ldr_d_reg a1 0#5 (by decide) (by decide) (by rw [ha]; exact hfm.rdU (m - 1) (by omega)), ha] at this
    simpa only [a2, a1, v1, uV, State.advancePC, setD, pc_add_eq] using this
  have ta2 : HwS a2 a3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp bd.i2
    have := hwStep_of_fetch (s := a2) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_fcmp_zero64 a2 0#5] at this
    have hv0 : a2.readVReg64 0#5 = uV := by simp only [State.readVReg64, State.readVReg128, a2, v1, vread64_write_eq]
    rw [hv0] at this; simpa only [a3, a2, psU, f1, State.advancePC, State.setPState, State.orFpsr, pc_add_eq] using this
  have hSa3 : Core.Steps HwS (InD DR) s a3 :=
    .step ⟨hpc ▸ hD0, hrun⟩ ta0 (.step ⟨hD 1 (by omega), hrun⟩ ta1 (.step ⟨hD 2 (by omega), hrun⟩ ta2 (.refl _)))
  obtain ⟨_, hfI3, hdI3⟩ := Option.bind_eq_some_iff.mp bd.i3
  cases huZ : psU.z
  · have hne : ConditionHolds .NE psU = true := by simp [ConditionHolds, huZ]
    let aFb : State := { a3 with pc := 0x1f00e8c#64 }
    have ta3 : HwS a3 aFb := hwStep_bCond_to (s := a3) hrun (fetchMem_of_loaded hload hfI3 hdI3) hne (by show (pc + 12#64) + (0x1f00e8c#64 - (pc + 12#64)) = 0x1f00e8c#64; exact add_sub_cancel_bv _ _)
    exact ⟨aFb, Core.Steps.trans hSa3 (.step ⟨hD 3 (by omega), hrun⟩ ta3 (.refl _)), hrun, rfl, rfl,
      fun j h1 _ => by simp [aFb, a3, r1, read_write_ne _ h1],
      fun v hv => by simp [State.readVReg64, State.readVReg128, aFb, a3, v1, vread64_write_ne _ hv], .inl rfl⟩
  · have hne : ConditionHolds .NE psU = false := by simp [ConditionHolds, huZ]
    let a4 : State := { s with pc := pc + 16#64, regs := r1, vregs := v1, pstate := psU, fpsr := f1 }
    have ta3 : HwS a3 a4 := hwStep_bCond_fall (s := a3) hrun (fetchMem_of_loaded hload hfI3 hdI3) hne (pc_add_eq pc 12 4)
    -- Sub-block B: check lower[m] == 0 (3 steps: ldr, fcmp, b.ne)
    let lV := s.mem.read64 (p.l + off8 m)
    let psL := evalFpCmp64 false lV 0#64
    let v2 := v1.write 0#5 (lV.zeroExtend 128)
    let f2 := f1 ||| evalFpCmpFlags64 false lV 0#64
    let b1 : State := { s with pc := pc + 20#64, regs := r1, vregs := v2, pstate := psU, fpsr := f1 }
    let b2 : State := { s with pc := pc + 24#64, regs := r1, vregs := v2, pstate := psL, fpsr := f2 }
    have tb0 : HwS a4 b1 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp bd.i4
      have ha : a4.regs.read 25#5 + a4.regs.read offReg = p.l + off8 m := by
        simp [a4, r1, read_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 1#5), read_write_ne _ hoffNe1, h25, hoff]
      have := hwStep_of_fetch (s := a4) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_ldr_d_reg a4 0#5 (by decide) hoffNe31 (by rw [ha]; exact hfm.rdL m hmN), ha] at this
      simpa only [b1, a4, a3, v2, lV, State.advancePC, setD, pc_add_eq] using this
    have tb1 : HwS b1 b2 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp bd.i5
      have := hwStep_of_fetch (s := b1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_fcmp_zero64 b1 0#5] at this
      have hv0 : b1.readVReg64 0#5 = lV := by simp only [State.readVReg64, State.readVReg128, b1, v2, vread64_write_eq]
      rw [hv0] at this; simpa only [b2, b1, a4, a3, psL, f2, State.advancePC, State.setPState, State.orFpsr, pc_add_eq] using this
    have hSb2 : Core.Steps HwS (InD DR) s b2 :=
      Core.Steps.trans hSa3 (.step ⟨hD 3 (by omega), hrun⟩ ta3
        (.step ⟨hD 4 (by omega), hrun⟩ tb0 (.step ⟨hD 5 (by omega), hrun⟩ tb1 (.refl _))))
    obtain ⟨_, hfI6, hdI6⟩ := Option.bind_eq_some_iff.mp bd.i6
    cases hlZ : psL.z
    · have hneL : ConditionHolds .NE psL = true := by simp [ConditionHolds, hlZ]
      let bFb : State := { b2 with pc := 0x1f00e8c#64 }
      have tb2 : HwS b2 bFb := hwStep_bCond_to (s := b2) hrun (fetchMem_of_loaded hload hfI6 hdI6) hneL (by show (pc + 24#64) + (0x1f00e8c#64 - (pc + 24#64)) = 0x1f00e8c#64; exact add_sub_cancel_bv _ _)
      exact ⟨bFb, Core.Steps.trans hSb2 (.step ⟨hD 6 (by omega), hrun⟩ tb2 (.refl _)), hrun, rfl, rfl,
        fun j h1 _ => by simp [bFb, b2, r1, read_write_ne _ h1],
        fun v hv => by simp [State.readVReg64, State.readVReg128, bFb, b2, v2, v1, vread64_write_ne _ hv], .inl rfl⟩
    · have hneL : ConditionHolds .NE psL = false := by simp [ConditionHolds, hlZ]
      let b3 : State := { s with pc := pc + 28#64, regs := r1, vregs := v2, pstate := psL, fpsr := f2 }
      have tb2 : HwS b2 b3 := hwStep_bCond_fall (s := b2) hrun (fetchMem_of_loaded hload hfI6 hdI6) hneL (pc_add_eq pc 24 4)
      -- Sub-block C: ldr d0, [x26, offReg] + finite + notNegZero
      let dV := s.mem.read64 (p.d + off8 m)
      let v3 := v2.write 0#5 (dV.zeroExtend 128)
      let c1 : State := { s with pc := pc + 32#64, regs := r1, vregs := v3, pstate := psL, fpsr := f2 }
      have tc0 : HwS b3 c1 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp bd.i7
        have ha : b3.regs.read 26#5 + b3.regs.read offReg = p.d + off8 m := by
          simp [b3, r1, read_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 1#5), read_write_ne _ hoffNe1, h26, hoff]
        have := hwStep_of_fetch (s := b3) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
        rw [exec_ldr_d_reg b3 0#5 (by decide) hoffNe31 (by rw [ha]; exact hfm.rdD m hmN), ha] at this
        simpa only [c1, b3, v3, dV, State.advancePC, setD, pc_add_eq] using this
      have hSc1 := Core.Steps.trans hSb2 (.step ⟨hD 6 (by omega), hrun⟩ tb2 (.step ⟨hD 7 (by omega), hrun⟩ tc0 (.refl _)))
      have hc1v0 : c1.readVReg64 0#5 = dV := by simp only [State.readVReg64, State.readVReg128, c1, v3, vread64_write_eq]
      have hFinD := steps_check_finite (D := DR) (c := solveDirectOptCode) (s := c1) (pc := pc + 32#64) (failPc := 0x1f00e8c#64)
        (dreg := 0#5) (tmp := 2#5) (by decide) rfl hrun hload
        (fun k hk => by rw [pc_add_eq]; simpa [show 32 + 4 * k = 4 * (8 + k) by omega] using hD (8 + k) (by omega))
        bd.i8 (by simpa only [pc_add_eq] using bd.i9) (by simpa only [pc_add_eq] using bd.i10) (by simpa only [pc_add_eq] using bd.i11)
      dsimp only at hFinD; rw [hc1v0] at hFinD
      obtain ⟨vt1, ps1, hFinD⟩ := hFinD
      cases hfd : isFinite64 dV
      · simp only [hfd, Bool.false_eq_true, ↓reduceIte] at hFinD
        exact ⟨_, Core.Steps.trans hSc1 hFinD, hrun, rfl, rfl,
          fun j h1 h2 => by simp [c1, r1, read_write_ne _ h2, read_write_ne _ h1],
          fun v hv => by simp [State.readVReg64, State.readVReg128, c1, v3, v2, v1, vread64_write_ne _ hv], .inl rfl⟩
      · simp only [hfd, ↓reduceIte] at hFinD
        let r2 := r1.write 2#5 vt1
        let c2 : State := { s with pc := pc + 32#64 + 16#64, regs := r2, vregs := v3, pstate := ps1, fpsr := f2 }
        have hSc2 := Core.Steps.trans hSc1 hFinD
        have hNzD := steps_check_not_negzero (D := DR) (c := solveDirectOptCode) (s := c2) (pc := pc + 48#64) (failPc := 0x1f00e8c#64)
          (dreg := 0#5) (tmp := 2#5) (by decide) (pc_add_eq pc 32 16) hrun hload
          (fun k hk => by rw [pc_add_eq]; simpa [show 48 + 4 * k = 4 * (12 + k) by omega] using hD (12 + k) (by omega))
          bd.i12 (by simpa only [pc_add_eq] using bd.i13) (by simpa only [pc_add_eq] using bd.i14)
        dsimp only at hNzD; rw [show c2.readVReg64 0#5 = dV from hc1v0] at hNzD
        obtain ⟨vt2, hNzD⟩ := hNzD
        cases hnzd : notNegZero64 dV
        · simp only [hnzd, Bool.false_eq_true, ↓reduceIte] at hNzD
          exact ⟨_, Core.Steps.trans hSc2 hNzD, hrun, rfl, rfl,
            fun j h1 h2 => by simp [c2, r2, r1, read_write_ne _ h2, read_write_ne _ h1],
            fun v hv => by simp [State.readVReg64, State.readVReg128, c2, v3, v2, v1, vread64_write_ne _ hv], .inl rfl⟩
        · simp only [hnzd, ↓reduceIte] at hNzD
          let r3 := r2.write 2#5 vt2
          let c3 : State := { s with pc := pc + 48#64 + 12#64, regs := r3, vregs := v3, pstate := ps1, fpsr := f2 }
          have hSc3 := Core.Steps.trans hSc2 hNzD
          -- Sub-block D: ldr d0, [x9, offReg] + finite + notNegZero
          let rV := s.mem.read64 (p.r + off8 m)
          let v4 := v3.write 0#5 (rV.zeroExtend 128)
          let d1 : State := { s with pc := pc + 64#64, regs := r3, vregs := v4, pstate := ps1, fpsr := f2 }
          have td0 : HwS c3 d1 := by
            obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp bd.i15
            have hpc3 : c3.pc = pc + 60#64 := pc_add_eq pc 48 12
            have ha : c3.regs.read 9#5 + c3.regs.read offReg = p.r + off8 m := by
              simp [c3, r3, r2, r1, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 2#5), read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 1#5), read_write_ne _ hoffNe2, read_write_ne _ hoffNe1, h9, hoff]
            have := hwStep_of_fetch (s := c3) hrun (fetchMem_of_loaded hload (hpc3 ▸ hf) hd) (by intro h; cases h)
            rw [exec_ldr_d_reg c3 0#5 (by decide) hoffNe31 (by rw [ha]; exact hfm.rdR m hmN), ha] at this
            simpa only [d1, c3, v4, rV, hpc3, State.advancePC, setD, pc_add_eq] using this
          have hSd1 := Core.Steps.trans hSc3 (.step ⟨by rw [show c3.pc = pc + 60#64 from pc_add_eq pc 48 12]; exact hD 15 (by omega), hrun⟩ td0 (.refl _))
          have hd1v0 : d1.readVReg64 0#5 = rV := by simp only [State.readVReg64, State.readVReg128, d1, v4, vread64_write_eq]
          have hFinR := steps_check_finite (D := DR) (c := solveDirectOptCode) (s := d1) (pc := pc + 64#64) (failPc := 0x1f00e8c#64)
            (dreg := 0#5) (tmp := 2#5) (by decide) rfl hrun hload
            (fun k hk => by rw [pc_add_eq]; simpa [show 64 + 4 * k = 4 * (16 + k) by omega] using hD (16 + k) (by omega))
            bd.i16 (by simpa only [pc_add_eq] using bd.i17) (by simpa only [pc_add_eq] using bd.i18) (by simpa only [pc_add_eq] using bd.i19)
          dsimp only at hFinR; rw [hd1v0] at hFinR
          obtain ⟨vt3, ps3, hFinR⟩ := hFinR
          cases hfr : isFinite64 rV
          · simp only [hfr, Bool.false_eq_true, ↓reduceIte] at hFinR
            exact ⟨_, Core.Steps.trans hSd1 hFinR, hrun, rfl, rfl,
              fun j h1 h2 => by simp [d1, r3, r2, r1, read_write_ne _ h2, read_write_ne _ h1],
              fun v hv => by simp [State.readVReg64, State.readVReg128, d1, v4, v3, v2, v1, vread64_write_ne _ hv], .inl rfl⟩
          · simp only [hfr, ↓reduceIte] at hFinR
            let r4 := r3.write 2#5 vt3
            let d2 : State := { s with pc := pc + 64#64 + 16#64, regs := r4, vregs := v4, pstate := ps3, fpsr := f2 }
            have hSd2 := Core.Steps.trans hSd1 hFinR
            have hNzR := steps_check_not_negzero (D := DR) (c := solveDirectOptCode) (s := d2) (pc := pc + 80#64) (failPc := 0x1f00e8c#64)
              (dreg := 0#5) (tmp := 2#5) (by decide) (pc_add_eq pc 64 16) hrun hload
              (fun k hk => by rw [pc_add_eq]; simpa [show 80 + 4 * k = 4 * (20 + k) by omega] using hD (20 + k) (by omega))
              bd.i20 (by simpa only [pc_add_eq] using bd.i21) (by simpa only [pc_add_eq] using bd.i22)
            dsimp only at hNzR; rw [show d2.readVReg64 0#5 = rV from hd1v0] at hNzR
            obtain ⟨vt4, hNzR⟩ := hNzR
            cases hnzr : notNegZero64 rV
            · simp only [hnzr, Bool.false_eq_true, ↓reduceIte] at hNzR
              exact ⟨_, Core.Steps.trans hSd2 hNzR, hrun, rfl, rfl,
                fun j h1 h2 => by simp [d2, r4, r3, r2, r1, read_write_ne _ h2, read_write_ne _ h1],
                fun v hv => by simp [State.readVReg64, State.readVReg128, d2, v4, v3, v2, v1, vread64_write_ne _ hv], .inl rfl⟩
            · simp only [hnzr, ↓reduceIte] at hNzR
              exact ⟨_, Core.Steps.trans hSd2 hNzR, hrun, rfl, rfl,
                fun j h1 h2 => by simp [d2, r4, r3, r2, r1, read_write_ne _ h2, read_write_ne _ h1],
                fun v hv => by simp [State.readVReg64, State.readVReg128, d2, v4, v3, v2, v1, vread64_write_ne _ hv],
                .inr ⟨pc_add_eq pc 80 12, ⟨huZ, hlZ, hfd, hnzd, hfr, hnzr⟩⟩⟩

private theorem tst_3_eq_zero (x : Word) :
    (x &&& 3#64 == 0#64) = decide (x.toNat % 4 = 0) := by
  have h1 : (x &&& 3#64).toNat = x.toNat % 4 := by
    have hlt : x.toNat % 4 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)
    have : x &&& 3#64 = BitVec.ofNat 64 (x.toNat % 4) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and]
      have : x.toNat &&& 3 = x.toNat % 4 := by
        have h := Nat.and_two_pow_sub_one_eq_mod x.toNat 2; simpa using h
      rw [this, Nat.mod_eq_of_lt hlt]
    rw [this]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  by_cases hm : x.toNat % 4 = 0
  · simp [hm]; apply BitVec.eq_of_toNat_eq; simp [h1, hm]
  · simp [hm]; intro heq; have ht := congrArg BitVec.toNat heq; simp [h1] at ht; exact hm ht

private theorem lsr32_eq_zero (x : Word) :
    (x >>> 32 == 0#64) = decide (x.toNat < 2 ^ 32) := by
  have h1 : (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases hlt : x.toNat < 2 ^ 32
  · simp [hlt]; apply BitVec.eq_of_toNat_eq; simp [h1, Nat.div_eq_of_lt hlt]
  · simp [hlt]; intro heq; have ht := congrArg BitVec.toNat heq; simp [h1] at ht; omega

private theorem lsr2_eq_div4 (n : Nat) (hn : n < 2 ^ 32) :
    BitVec.ofNat 64 n >>> 2 = BitVec.ofNat 64 (n / 4) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n / 4 < 2 ^ 64)]

private theorem lsl4_eq_off8_2q (q : Nat) (hq : 8 * (4 * q) < 2 ^ 64) :
    BitVec.ofNat 64 q <<< 4 = off8 (2 * q) := by
  apply BitVec.eq_of_toNat_eq
  simp [off8, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : q < 2 ^ 64)]
  omega

private theorem add_off8_2q_q (q : Nat) : off8 (2 * q) + off8 q = off8 (3 * q) := by
  rw [off8_add_off8]; congr 1; omega

/-- Entry checks (`0x1f00920..0x1f00948`: `n ≥ 8`, `n % 4 = 0`, `n < 2^32`, `isFinite64 a`). -/
private theorem nc_direct_entry_checks {s : State}
    (hpc : s.pc = 0x1f00920#64) (hrun : s.status = .Running) (hload : solveDirectOptCode.LoadedA s.mem) :
    let n := (s.regs.read 24#5).toNat
    let a := s.readVReg64 9#5
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.vregs = s.vregs ∧
      (∀ j : BitVec 5, j ≠ 0#5 → s'.regs.read j = s.regs.read j) ∧
      if (8 ≤ n ∧ n % 4 = 0 ∧ n < 2 ^ 32 ∧ isFinite64 a = true) then s'.pc = 0x1f00948#64
      else s'.pc = 0x1f00e8c#64 := by
  have hd920 : (solveDirectOptCode.fetch 0x1f00920#64).bind Arm64.decode = some (.addSubImm .W64 .SUBS .xzr (.gpr 24#5) 8#12 false) := rfl
  have hd924 : (solveDirectOptCode.fetch 0x1f00924#64).bind Arm64.decode = some (.bCond .CC (0x1f00e8c#64 - 0x1f00924#64)) := rfl
  have hd928 : (solveDirectOptCode.fetch 0x1f00928#64).bind Arm64.decode = some (.logicalImm .W64 .ANDS .xzr (.gpr 24#5) 3#64) := rfl
  have hd92c : (solveDirectOptCode.fetch 0x1f0092c#64).bind Arm64.decode = some (.bCond .NE (0x1f00e8c#64 - 0x1f0092c#64)) := rfl
  have hd930 : (solveDirectOptCode.fetch 0x1f00930#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 24#5) 32 63) := rfl
  have hd934 : (solveDirectOptCode.fetch 0x1f00934#64).bind Arm64.decode = some (.cbz .W64 true (.gpr 0#5) (0x1f00e8c#64 - 0x1f00934#64)) := rfl
  have hd938 : (solveDirectOptCode.fetch 0x1f00938#64).bind Arm64.decode = some (.fmovGprVec true 1#2 0#2 6#3 9#5 0#5) := rfl
  have hd93c : (solveDirectOptCode.fetch 0x1f0093c#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 0#5) 52 62) := rfl
  have hd940 : (solveDirectOptCode.fetch 0x1f00940#64).bind Arm64.decode = some (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0x7ff#12 false) := rfl
  have hd944 : (solveDirectOptCode.fetch 0x1f00944#64).bind Arm64.decode = some (.bCond .EQ (0x1f00e8c#64 - 0x1f00944#64)) := rfl
  let x24 := s.regs.read 24#5
  let ps8 := (AddWithCarry64 x24 (~~~8#64) true).2
  let s1 : State := { s with pc := 0x1f00924#64, pstate := ps8 }
  have t0 : HwS s s1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hd920
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
    rw [exec_cmp_imm64 s (by decide) 8#12, show (8#12 : BitVec 12).zeroExtend 64 = 8#64 by decide] at this
    simpa only [s1, ps8, x24, hpc, State.advancePC, State.setPState, show (0x1f00920#64 : Word) + 4#64 = 0x1f00924#64 by decide] using this
  have hcc8 : ConditionHolds .CC ps8 = decide (x24.toNat < 8) := by
    rw [condCC_sub_eq]; simp [BitVec.lt_def]
  obtain ⟨_, hf924, hd924'⟩ := Option.bind_eq_some_iff.mp hd924
  by_cases h8 : 8 ≤ x24.toNat
  · have hccF : ConditionHolds .CC ps8 = false := by rw [hcc8]; simp [show ¬ (x24.toNat < 8) by omega]
    let s2 : State := { s1 with pc := 0x1f00928#64 }
    have t1 : HwS s1 s2 := hwStep_bCond_fall (s := s1) hrun (fetchMem_of_loaded hload hf924 hd924') hccF (by show (0x1f00924#64 : Word) + 4#64 = 0x1f00928#64; decide)
    -- 928: tst x24, #3
    let psT := { n := (x24 &&& 3#64).msb, z := (x24 &&& 3#64) == 0#64, c := false, v := false : PState }
    let s3 : State := { s with pc := 0x1f0092c#64, pstate := psT }
    have t2 : HwS s2 s3 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hd928
      have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
      rw [exec_tst_imm64 s2 (by decide) 3#64] at this
      simpa only [s3, s2, s1, psT, x24, State.advancePC, State.setPState, show (0x1f00928#64 : Word) + 4#64 = 0x1f0092c#64 by decide] using this
    obtain ⟨_, hf92c, hd92c'⟩ := Option.bind_eq_some_iff.mp hd92c
    by_cases hmod : x24.toNat % 4 = 0
    · have hneF : ConditionHolds .NE psT = false := by
        simp [ConditionHolds, psT, tst_3_eq_zero, hmod]
      let s4 : State := { s3 with pc := 0x1f00930#64 }
      have t3 : HwS s3 s4 := hwStep_bCond_fall (s := s3) hrun (fetchMem_of_loaded hload hf92c hd92c') hneF (by show (0x1f0092c#64 : Word) + 4#64 = 0x1f00930#64; decide)
      -- 930: lsr x0, x24, #32
      let s5 : State := { s3 with pc := 0x1f00934#64, regs := s.regs.write 0#5 (x24 >>> 32) }
      have t4 : HwS s4 s5 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hd930
        have := hwStep_of_fetch (s := s4) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
        rw [exec_lsr32_64 s4 (by decide) (by decide)] at this
        simpa only [s5, s4, s3, x24, State.advancePC, setR, show (0x1f00930#64 : Word) + 4#64 = 0x1f00934#64 by decide] using this
      obtain ⟨_, hf934, hd934'⟩ := Option.bind_eq_some_iff.mp hd934
      by_cases h32 : x24.toNat < 2 ^ 32
      · have hnzF : (x24 >>> 32 != 0#64) = false := by simp [bne, lsr32_eq_zero, h32]
        let s6 : State := { s5 with pc := 0x1f00938#64 }
        have t5 : HwS s5 s6 := by
          have := hwStep_of_fetch (s := s5) hrun (fetchMem_of_loaded hload hf934 hd934') (by intro h; cases h)
          rw [exec_cbz64 s5 true (by decide)] at this
          simpa only [s6, s5, read_write_eq, ↓reduceIte, hnzF, Bool.false_eq_true, State.advancePC, show (0x1f00934#64 : Word) + 4#64 = 0x1f00938#64 by decide] using this
        have hS6 : Core.Steps HwS (InD DR) s s6 :=
          .step ⟨memDR_of 0x1f00920#64 hpc (by decide), hrun⟩ t0
          (.step ⟨memDR_of 0x1f00924#64 rfl (by decide), hrun⟩ t1 (.step ⟨memDR_of 0x1f00928#64 rfl (by decide), hrun⟩ t2
          (.step ⟨memDR_of 0x1f0092c#64 rfl (by decide), hrun⟩ t3 (.step ⟨memDR_of 0x1f00930#64 rfl (by decide), hrun⟩ t4
          (.step ⟨memDR_of 0x1f00934#64 rfl (by decide), hrun⟩ t5 (.refl _))))))
        -- 938..944: check finite d9
        have hFinA := steps_check_finite (D := DR) (c := solveDirectOptCode) (s := s6) (pc := 0x1f00938#64) (failPc := 0x1f00e8c#64)
          (dreg := 9#5) (tmp := 0#5) (by decide) rfl hrun hload
          (fun k hk => by apply memDR_opt <;> (rw [BitVec.toNat_add]; simp [BitVec.toNat_ofNat]; omega))
          hd938 hd93c hd940 hd944
        dsimp only at hFinA
        obtain ⟨vt, psA, hFinA⟩ := hFinA
        cases hfa : isFinite64 (s.readVReg64 9#5)
        · simp only [show s6.readVReg64 9#5 = s.readVReg64 9#5 from rfl, hfa, Bool.false_eq_true, ↓reduceIte] at hFinA
          exact ⟨_, Core.Steps.trans hS6 hFinA, hrun, rfl, rfl, rfl,
            fun j hj => by simp [s6, s5, read_write_ne _ hj], by simp [hfa]⟩
        · simp only [show s6.readVReg64 9#5 = s.readVReg64 9#5 from rfl, hfa, ↓reduceIte] at hFinA
          exact ⟨_, Core.Steps.trans hS6 hFinA, hrun, rfl, rfl, rfl,
            fun j hj => by simp [s6, s5, read_write_ne _ hj], by simp [x24, h8, hmod, h32, hfa]⟩
      · have hnzT : (x24 >>> 32 != 0#64) = true := by simp [bne, lsr32_eq_zero, h32]
        let sFb : State := { s5 with pc := 0x1f00e8c#64 }
        have t5 : HwS s5 sFb := by
          have := hwStep_of_fetch (s := s5) hrun (fetchMem_of_loaded hload hf934 hd934') (by intro h; cases h)
          rw [exec_cbz64 s5 true (by decide)] at this
          simpa only [sFb, s5, read_write_eq, ↓reduceIte, hnzT, State.setPC, show (0x1f00934#64 : Word) + (0x1f00e8c#64 - 0x1f00934#64) = 0x1f00e8c#64 by decide] using this
        have hS : Core.Steps HwS (InD DR) s sFb := .step ⟨memDR_of 0x1f00920#64 hpc (by decide), hrun⟩ t0
          (.step ⟨memDR_of 0x1f00924#64 rfl (by decide), hrun⟩ t1 (.step ⟨memDR_of 0x1f00928#64 rfl (by decide), hrun⟩ t2
          (.step ⟨memDR_of 0x1f0092c#64 rfl (by decide), hrun⟩ t3 (.step ⟨memDR_of 0x1f00930#64 rfl (by decide), hrun⟩ t4
          (.step ⟨memDR_of 0x1f00934#64 rfl (by decide), hrun⟩ t5 (.refl _))))))
        exact ⟨sFb, hS, hrun, rfl, rfl, rfl, fun j hj => by simp [sFb, s5, read_write_ne _ hj], by simp [sFb, x24, h32]⟩
    · have hneT : ConditionHolds .NE psT = true := by simp [ConditionHolds, psT, tst_3_eq_zero, hmod]
      let sFb : State := { s3 with pc := 0x1f00e8c#64 }
      have t3 : HwS s3 sFb := hwStep_bCond_to (s := s3) hrun (fetchMem_of_loaded hload hf92c hd92c') hneT (by show (0x1f0092c#64 : Word) + (0x1f00e8c#64 - 0x1f0092c#64) = 0x1f00e8c#64; decide)
      exact ⟨sFb, .step ⟨memDR_of 0x1f00920#64 hpc (by decide), hrun⟩ t0
        (.step ⟨memDR_of 0x1f00924#64 rfl (by decide), hrun⟩ t1 (.step ⟨memDR_of 0x1f00928#64 rfl (by decide), hrun⟩ t2
        (.step ⟨memDR_of 0x1f0092c#64 rfl (by decide), hrun⟩ t3 (.refl _)))),
        hrun, rfl, rfl, rfl, fun _ _ => rfl, by simp [sFb, x24, hmod]⟩
  · have hccT : ConditionHolds .CC ps8 = true := by rw [hcc8]; simp [show x24.toNat < 8 by omega]
    let sFb : State := { s1 with pc := 0x1f00e8c#64 }
    have t1 : HwS s1 sFb := hwStep_bCond_to (s := s1) hrun (fetchMem_of_loaded hload hf924 hd924') hccT (by show (0x1f00924#64 : Word) + (0x1f00e8c#64 - 0x1f00924#64) = 0x1f00e8c#64; decide)
    exact ⟨sFb, .step ⟨memDR_of 0x1f00920#64 hpc (by decide), hrun⟩ t0 (.step ⟨memDR_of 0x1f00924#64 rfl (by decide), hrun⟩ t1 (.refl _)),
      hrun, rfl, rfl, rfl, fun _ _ => rfl, by simp [sFb, x24, h8]⟩


/-! ## 6. `nc_solve_direct` Fast Path (`0x1f00948..0x1f00e88`): Flat Sub-Blocks & 4-Way Equivalence -/

private theorem memDR_opt' (a : Word) (h1 : a.toNat ≥ 0x1f00920 := by decide) (h2 : a.toNat < 0x1f00ea0 := by decide) : DR.mem a := memDR_opt h1 h2

private theorem exec_lsr2_64 (s : State) {d n : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 2 63) s =
      (setR s d (s.regs.read n >>> 2)).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    execBitfield, evalBitfield, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, hd, hn]

private theorem exec_lsl4_64 (s : State) {d n : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 60 59) s =
      (setR s d (s.regs.read n <<< 4)).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    execBitfield, evalBitfield, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, hd, hn]

private theorem dirBnd1 : DirectBndDec 0x1f00a84#64 11#5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem dirBnd2 : DirectBndDec 0x1f00ae0#64 12#5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem dirBnd3 : DirectBndDec 0x1f00b3c#64 13#5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `0x1f00948..0x1f00a74`: load `x9 = [x23]`, `x8 = [x22+64]`, `x0 = n<<3`, run 9 `CHECK_DISJOINT` guards. -/
private theorem nc_direct_ptrs_and_guards {s : State} {n : Nat}
    (hpc : s.pc = 0x1f00948#64) (hrun : s.status = .Running) (hload : solveDirectOptCode.LoadedA s.mem)
    (h24 : s.regs.read 24#5 = BitVec.ofNat 64 n) (hn32 : n < 2 ^ 32)
    (hcrR : s.mem.canRead (s.regs.read 23#5) 8 = true)
    (hcrT : s.mem.canRead (s.regs.read 22#5 + 64#64) 8 = true) :
    let p : DirectPtrs := ⟨s.regs.read 19#5, s.mem.read64 (s.regs.read 22#5 + 64#64),
      s.mem.read64 (s.regs.read 23#5), s.regs.read 25#5, s.regs.read 26#5, s.regs.read 27#5⟩
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.vregs = s.vregs ∧
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → s'.regs.read j = s.regs.read j) ∧
      if directGuards p n then
        s'.pc = 0x1f00a74#64 ∧ s'.regs.read 8#5 = p.tmp ∧ s'.regs.read 9#5 = p.r ∧
        s'.regs.read 0#5 = BitVec.ofNat 64 (8 * n)
      else s'.pc = 0x1f00e8c#64 := by
  have hd948 : (solveDirectOptCode.fetch 0x1f00948#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 23#5) 0#64)) := rfl
  have hd94c : (solveDirectOptCode.fetch 0x1f0094c#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 22#5) 64#64)) := rfl
  have hd950 : (solveDirectOptCode.fetch 0x1f00950#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 24#5) 61 60) := rfl
  let pR := s.mem.read64 (s.regs.read 23#5)
  let pT := s.mem.read64 (s.regs.read 22#5 + 64#64)
  let r1 := s.regs.write 9#5 pR
  let r2 := r1.write 8#5 pT
  let r3 := r2.write 0#5 (BitVec.ofNat 64 (8 * n))
  let s1 : State := { s with pc := 0x1f0094c#64, regs := r1 }
  let s2 : State := { s with pc := 0x1f00950#64, regs := r2 }
  let s3 : State := { s with pc := 0x1f00954#64, regs := r3 }
  have t0 : HwS s s1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hd948
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
    rw [exec_ldr64_off s (by decide) (by decide) 0#64 (by simpa [BitVec.add_zero] using hcrR), BitVec.add_zero] at this
    simpa only [s1, r1, pR, hpc, State.advancePC, setR, show (0x1f00948#64 : Word) + 4#64 = 0x1f0094c#64 by decide] using this
  have t1 : HwS s1 s2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hd94c
    have h22 : s1.regs.read 22#5 = s.regs.read 22#5 := by simp [s1, r1, read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 9#5)]
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_ldr64_off s1 (by decide) (by decide) 64#64 (by rw [h22]; exact hcrT), h22] at this
    simpa only [s2, s1, r2, pT, State.advancePC, setR, show (0x1f0094c#64 : Word) + 4#64 = 0x1f00950#64 by decide] using this
  have t2 : HwS s2 s3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hd950
    have h24' : s2.regs.read 24#5 = BitVec.ofNat 64 n := by
      simp [s2, r2, r1, read_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 9#5), h24]
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_lsl3_64 s2 (by decide) (by decide), h24', ofNat_shl3 n (by omega)] at this
    simpa only [s3, s2, r3, State.advancePC, setR, show (0x1f00950#64 : Word) + 4#64 = 0x1f00954#64 by decide] using this
  have hS3 : Core.Steps HwS (InD DR) s s3 :=
    .step ⟨memDR_of 0x1f00948#64 hpc (by decide), hrun⟩ t0
    (.step ⟨memDR_of 0x1f0094c#64 rfl (by decide), hrun⟩ t1
    (.step ⟨memDR_of 0x1f00950#64 rfl (by decide), hrun⟩ t2 (.refl _)))
  dsimp only
  let p : DirectPtrs := ⟨s.regs.read 19#5, pT, pR, s.regs.read 25#5, s.regs.read 26#5, s.regs.read 27#5⟩
  have hG := run_9_guards (s0 := s3) (p := p) (n := n) rfl hrun hload
    (by simp [s3, r3]) (by simp [s3, r3, r2, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5), p])
    (by simp [s3, r3, r2, r1, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5), p])
    (by simp [s3, r3, r2, r1, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 9#5), p])
    (by simp [s3, r3, r2, r1, read_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 9#5), p])
    (by simp [s3, r3, r2, r1, read_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 9#5), p])
    (by simp [s3, r3, r2, r1, read_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 9#5), p])
  by_cases hg : directGuards p n = true
  · simp only [hg, ↓reduceIte] at hG
    change ∃ s', _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ if directGuards p n = true then _ else _
    simp only [hg, ↓reduceIte]
    obtain ⟨s', hs', hpc', hrun', hmem', hsp', hv', hk'⟩ := hG
    refine ⟨s', Core.Steps.trans hS3 hs', hrun', hmem', hsp', hv', fun j h1 h2 => ?_, hpc', ?_, ?_, ?_⟩
    · have hne1 : j ≠ 1#5 := by intro h; subst h; simp at h1
      have hne2 : j ≠ 2#5 := by intro h; subst h; simp at h1
      have hne0 : j ≠ 0#5 := by intro h; subst h; simp at h1
      have hne8 : j ≠ 8#5 := by intro h; subst h; simp at h1
      have hne9 : j ≠ 9#5 := by intro h; subst h; simp at h1
      rw [hk' j hne1 hne2]; simp [s3, r3, r2, r1, read_write_ne _ hne0, read_write_ne _ hne8, read_write_ne _ hne9]
    · rw [hk' 8#5 (by decide) (by decide)]; simp [s3, r3, r2, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5), pT]
    · rw [hk' 9#5 (by decide) (by decide)]; simp [s3, r3, r2, r1, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5), pR]
    · rw [hk' 0#5 (by decide) (by decide)]; simp [s3, r3]
  · have hgf : directGuards p n = false := Bool.eq_false_iff.mpr hg
    simp only [hgf, Bool.false_eq_true, ↓reduceIte] at hG
    change ∃ s', _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ if directGuards p n = true then _ else _
    simp only [hgf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨s', hs', hpc', hrun', hmem', hsp', hv', hk'⟩ := hG
    refine ⟨s', Core.Steps.trans hS3 hs', hrun', hmem', hsp', hv', fun j h1 h2 => ?_, hpc'⟩
    have hne1 : j ≠ 1#5 := by intro h; subst h; simp at h1
    have hne2 : j ≠ 2#5 := by intro h; subst h; simp at h1
    have hne0 : j ≠ 0#5 := by intro h; subst h; simp at h1
    have hne8 : j ≠ 8#5 := by intro h; subst h; simp at h1
    have hne9 : j ≠ 9#5 := by intro h; subst h; simp at h1
    rw [hk' j hne1 hne2]; simp [s3, r3, r2, r1, read_write_ne _ hne0, read_write_ne _ hne8, read_write_ne _ hne9]

/-- `0x1f00a74..0x1f00b98`: compute quarter byte offsets `x11=8q, x12=16q, x13=24q` and run all 3 boundary checks. -/
private theorem nc_direct_offs_and_bnds {Z : Word → Prop} {x22 x23 : Word} {p : DirectPtrs} {q : Nat} {s : State}
    (hq : 2 ≤ q) (hq32 : 4 * q < 2 ^ 32)
    (hpc : s.pc = 0x1f00a74#64) (hrun : s.status = .Running) (hload : solveDirectOptCode.LoadedA s.mem)
    (hfm : DirectFastMemOk Z x22 x23 p (4 * q) s.mem)
    (h8 : s.regs.read 8#5 = p.tmp) (h9 : s.regs.read 9#5 = p.r)
    (_h19 : s.regs.read 19#5 = p.res) (h24 : s.regs.read 24#5 = BitVec.ofNat 64 (4 * q))
    (h25 : s.regs.read 25#5 = p.l) (h26 : s.regs.read 26#5 = p.d) (h27 : s.regs.read 27#5 = p.u) :
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → s'.regs.read j = s.regs.read j) ∧
      (∀ v : BitVec 5, v ≠ 0#5 → s'.readVReg64 v = s.readVReg64 v) ∧
      (s'.pc = 0x1f00e8c#64 ∨
       (s'.pc = 0x1f00b98#64 ∧
        s'.regs.read 8#5 = p.tmp ∧ s'.regs.read 9#5 = p.r ∧
        s'.regs.read 11#5 = off8 q ∧ s'.regs.read 12#5 = off8 (2 * q) ∧ s'.regs.read 13#5 = off8 (3 * q) ∧
        DirectBoundaryOk (arrOfMem (s.readVReg64 9#5) (s.readVReg64 8#5) p s.mem) q ∧
        DirectBoundaryOk (arrOfMem (s.readVReg64 9#5) (s.readVReg64 8#5) p s.mem) (2 * q) ∧
        DirectBoundaryOk (arrOfMem (s.readVReg64 9#5) (s.readVReg64 8#5) p s.mem) (3 * q))) := by
  have hda74 : (solveDirectOptCode.fetch 0x1f00a74#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 10#5) (.gpr 24#5) 2 63) := rfl
  have hda78 : (solveDirectOptCode.fetch 0x1f00a78#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 11#5) (.gpr 10#5) 61 60) := rfl
  have hda7c : (solveDirectOptCode.fetch 0x1f00a7c#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 12#5) (.gpr 10#5) 60 59) := rfl
  have hda80 : (solveDirectOptCode.fetch 0x1f00a80#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 13#5) (.gpr 12#5) (.gpr 11#5) .LSL 0) := rfl
  let r1 := s.regs.write 10#5 (BitVec.ofNat 64 q)
  let r2 := r1.write 11#5 (off8 q)
  let r3 := r2.write 12#5 (off8 (2 * q))
  let r4 := r3.write 13#5 (off8 (3 * q))
  let s1 : State := { s with pc := 0x1f00a78#64, regs := r1 }
  let s2 : State := { s with pc := 0x1f00a7c#64, regs := r2 }
  let s3 : State := { s with pc := 0x1f00a80#64, regs := r3 }
  let s4 : State := { s with pc := 0x1f00a84#64, regs := r4 }
  have t0 : HwS s s1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hda74
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
    rw [exec_lsr2_64 s (by decide) (by decide), h24, lsr2_eq_div4 (4 * q) hq32, show 4 * q / 4 = q by omega] at this
    simpa only [s1, r1, hpc, State.advancePC, setR, show (0x1f00a74#64 : Word) + 4#64 = 0x1f00a78#64 by decide] using this
  have t1 : HwS s1 s2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hda78
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_lsl3_64 s1 (by decide) (by decide), show s1.regs.read 10#5 = BitVec.ofNat 64 q by simp [s1, r1], ofNat_shl3 q (by omega)] at this
    simpa only [s2, s1, r2, off8, State.advancePC, setR, show (0x1f00a78#64 : Word) + 4#64 = 0x1f00a7c#64 by decide] using this
  have t2 : HwS s2 s3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hda7c
    have h10 : s2.regs.read 10#5 = BitVec.ofNat 64 q := by simp [s2, r2, r1, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 11#5)]
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_lsl4_64 s2 (by decide) (by decide), h10, lsl4_eq_off8_2q q (by omega)] at this
    simpa only [s3, s2, r3, State.advancePC, setR, show (0x1f00a7c#64 : Word) + 4#64 = 0x1f00a80#64 by decide] using this
  have t3 : HwS s3 s4 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hda80
    have h12 : s3.regs.read 12#5 = off8 (2 * q) := by simp [s3, r3]
    have h11 : s3.regs.read 11#5 = off8 q := by simp [s3, r3, r2, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 12#5)]
    have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_add_shift s3 (d := 13#5) (n := 12#5) (m := 11#5) (by decide) (by decide) (by decide) 0, h12, h11, show off8 q <<< (0 % 64) = off8 q by simp, add_off8_2q_q q] at this
    simpa only [s4, s3, r4, State.advancePC, setR, show (0x1f00a80#64 : Word) + 4#64 = 0x1f00a84#64 by decide] using this
  have hS4 : Core.Steps HwS (InD DR) s s4 :=
    .step ⟨memDR_of 0x1f00a74#64 hpc (by decide), hrun⟩ t0
    (.step ⟨memDR_of 0x1f00a78#64 rfl (by decide), hrun⟩ t1
    (.step ⟨memDR_of 0x1f00a7c#64 rfl (by decide), hrun⟩ t2
    (.step ⟨memDR_of 0x1f00a80#64 rfl (by decide), hrun⟩ t3 (.refl _))))
  have hr4_keep : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → s4.regs.read j = s.regs.read j := by
    intro j ha hb hc hd; simp [s4, r4, r3, r2, r1, read_write_ne _ hd, read_write_ne _ hc, read_write_ne _ hb, read_write_ne _ ha]
  have hdD : ∀ pc : Word, 0x1f00a84 ≤ pc.toNat → pc.toNat ≤ 0x1f00b3c → ∀ k < 23, DR.mem (pc + BitVec.ofNat 64 (4 * k)) := by
    intro pc h1 h2 k hk; apply memDR_opt <;> (rw [BitVec.toNat_add]; simp [BitVec.toNat_ofNat]; omega)
  -- Boundary 1: q (0x1f00a84 -> 0x1f00ae0)
  obtain ⟨b1, hSb1, hrunB1, hmemB1, hspB1, hregB1, hvB1, hresB1⟩ :=
    steps_direct_bnd_check (Z := Z) (x22 := x22) (x23 := x23) (p := p) (n := 4 * q) (m := q) (s := s4)
      (pc := 0x1f00a84#64) (offReg := 11#5) (by decide) (by decide) (by decide) dirBnd1
      (hdD 0x1f00a84#64 (by decide) (by decide)) (by omega) (by omega) hq32 rfl hrun hload hfm
      (by rw [hr4_keep 9#5 (by decide) (by decide) (by decide) (by decide), h9])
      (by rw [hr4_keep 25#5 (by decide) (by decide) (by decide) (by decide), h25])
      (by rw [hr4_keep 26#5 (by decide) (by decide) (by decide) (by decide), h26])
      (by rw [hr4_keep 27#5 (by decide) (by decide) (by decide) (by decide), h27])
      (by simp [s4, r4, r3, r2, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 13#5), read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 12#5)])
  rcases hresB1 with hfb1 | ⟨hpcB1, hBnd1⟩
  · exact ⟨b1, Core.Steps.trans hS4 hSb1, hrunB1, hmemB1, hspB1,
      fun j h1 h2 => by rw [hregB1 j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1), hr4_keep j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)],
      hvB1, .inl hfb1⟩
  · -- Boundary 2: 2*q (0x1f00ae0 -> 0x1f00b3c)
    have hpcB1' : b1.pc = 0x1f00ae0#64 := hpcB1.trans (by decide)
    obtain ⟨b2, hSb2, hrunB2, hmemB2, hspB2, hregB2, hvB2, hresB2⟩ :=
      steps_direct_bnd_check (Z := Z) (x22 := x22) (x23 := x23) (p := p) (n := 4 * q) (m := 2 * q) (s := b1)
        (pc := 0x1f00ae0#64) (offReg := 12#5) (by decide) (by decide) (by decide) dirBnd2
        (hdD 0x1f00ae0#64 (by decide) (by decide)) (by omega) (by omega) hq32 hpcB1' hrunB1 (hmemB1 ▸ hload) (hmemB1 ▸ hfm)
        (by rw [hregB1 9#5 (by decide) (by decide), hr4_keep 9#5 (by decide) (by decide) (by decide) (by decide), h9])
        (by rw [hregB1 25#5 (by decide) (by decide), hr4_keep 25#5 (by decide) (by decide) (by decide) (by decide), h25])
        (by rw [hregB1 26#5 (by decide) (by decide), hr4_keep 26#5 (by decide) (by decide) (by decide) (by decide), h26])
        (by rw [hregB1 27#5 (by decide) (by decide), hr4_keep 27#5 (by decide) (by decide) (by decide) (by decide), h27])
        (by rw [hregB1 12#5 (by decide) (by decide)]; simp [s4, r4, r3, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 13#5)])
    rcases hresB2 with hfb2 | ⟨hpcB2, hBnd2⟩
    · exact ⟨b2, Core.Steps.trans (Core.Steps.trans hS4 hSb1) hSb2, hrunB2, hmemB2.trans hmemB1, hspB2.trans hspB1,
        fun j h1 h2 => by rw [hregB2 j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1), hregB1 j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1), hr4_keep j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)],
        fun v hv => (hvB2 v hv).trans (hvB1 v hv), .inl hfb2⟩
    · -- Boundary 3: 3*q (0x1f00b3c -> 0x1f00b98)
      have hpcB2' : b2.pc = 0x1f00b3c#64 := hpcB2.trans (by decide)
      obtain ⟨b3, hSb3, hrunB3, hmemB3, hspB3, hregB3, hvB3, hresB3⟩ :=
        steps_direct_bnd_check (Z := Z) (x22 := x22) (x23 := x23) (p := p) (n := 4 * q) (m := 3 * q) (s := b2)
          (pc := 0x1f00b3c#64) (offReg := 13#5) (by decide) (by decide) (by decide) dirBnd3
          (hdD 0x1f00b3c#64 (by decide) (by decide)) (by omega) (by omega) hq32 hpcB2' hrunB2 ((hmemB2.trans hmemB1) ▸ hload) ((hmemB2.trans hmemB1) ▸ hfm)
          (by rw [hregB2 9#5 (by decide) (by decide), hregB1 9#5 (by decide) (by decide), hr4_keep 9#5 (by decide) (by decide) (by decide) (by decide), h9])
          (by rw [hregB2 25#5 (by decide) (by decide), hregB1 25#5 (by decide) (by decide), hr4_keep 25#5 (by decide) (by decide) (by decide) (by decide), h25])
          (by rw [hregB2 26#5 (by decide) (by decide), hregB1 26#5 (by decide) (by decide), hr4_keep 26#5 (by decide) (by decide) (by decide) (by decide), h26])
          (by rw [hregB2 27#5 (by decide) (by decide), hregB1 27#5 (by decide) (by decide), hr4_keep 27#5 (by decide) (by decide) (by decide) (by decide), h27])
          (by rw [hregB2 13#5 (by decide) (by decide), hregB1 13#5 (by decide) (by decide)]; simp [s4, r4])
      have hkeepAll : ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → b3.regs.read j = s4.regs.read j :=
        fun j h1 h2 => (hregB3 j h1 h2).trans ((hregB2 j h1 h2).trans (hregB1 j h1 h2))
      have hvAll : ∀ v : BitVec 5, v ≠ 0#5 → b3.readVReg64 v = s.readVReg64 v :=
        fun v hv => (hvB3 v hv).trans ((hvB2 v hv).trans (hvB1 v hv))
      have hmemAll : b3.mem = s.mem := hmemB3.trans (hmemB2.trans hmemB1)
      have hspAll : b3.sp = s.sp := hspB3.trans (hspB2.trans hspB1)
      have hSall := Core.Steps.trans (Core.Steps.trans (Core.Steps.trans hS4 hSb1) hSb2) hSb3
      rcases hresB3 with hfb3 | ⟨hpcB3, hBnd3⟩
      · exact ⟨b3, hSall, hrunB3, hmemAll, hspAll,
          fun j h1 h2 => by rw [hkeepAll j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1), hr4_keep j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)],
          hvAll, .inl hfb3⟩
      · rw [hmemB1, hvB1 9#5 (by decide), hvB1 8#5 (by decide)] at hBnd2
        rw [hmemB2, hmemB1, hvB2 9#5 (by decide), hvB1 9#5 (by decide), hvB2 8#5 (by decide), hvB1 8#5 (by decide)] at hBnd3
        exact ⟨b3, hSall, hrunB3, hmemAll, hspAll,
          fun j h1 h2 => by rw [hkeepAll j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1), hr4_keep j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)],
          hvAll, .inr ⟨hpcB3.trans (by decide),
            by rw [hkeepAll 8#5 (by decide) (by decide), hr4_keep 8#5 (by decide) (by decide) (by decide) (by decide), h8],
            by rw [hkeepAll 9#5 (by decide) (by decide), hr4_keep 9#5 (by decide) (by decide) (by decide) (by decide), h9],
            by rw [hkeepAll 11#5 (by decide) (by decide)]; simp [s4, r4, r3, r2, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 13#5), read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 12#5)],
            by rw [hkeepAll 12#5 (by decide) (by decide)]; simp [s4, r4, r3, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 13#5)],
            by rw [hkeepAll 13#5 (by decide) (by decide)]; simp [s4, r4],
            hBnd1, hBnd2, hBnd3⟩⟩

/-- Compact 1-step helper for `fmul`, `fdiv`, `fmadd`, `fmsub`, `ldrSimd`, `strSimd`, `add_imm`, `sub_imm` in the 4-way loop! -/
private theorem step_ldrD_reg {s : State} {pc next : Word} {t n m : BitVec 5} {addr val : Word}
    (hn : n ≠ 31#5) (hm : m ≠ 31#5) (hpc : s.pc = pc) (hnext : pc + 4#64 = next)
    (hrun : s.status = .Running) (hD : DR.mem pc) (hload : solveDirectOptCode.LoadedA s.mem)
    (hdec : (solveDirectOptCode.fetch pc).bind Arm64.decode = some (.ldrSimd .D64 t (.RegOffset (.gpr n) (.gpr m) .UXTX 0)))
    (haddr : s.regs.read n + s.regs.read m = addr) (hcr : s.mem.canRead addr 8 = true) (hval : s.mem.read64 addr = val) :
    Core.Steps HwS (InD DR) s { s with pc := next, vregs := s.vregs.write t (val.zeroExtend 128) } := by
  obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hdec
  have hst := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
  rw [exec_ldr_d_reg s t hn hm (haddr.symm ▸ hcr), haddr, hval] at hst
  have heq : (setD s t val).advancePC = { s with pc := next, vregs := s.vregs.write t (val.zeroExtend 128) } := by
    simp only [State.advancePC, hpc, hnext]
  rw [heq] at hst
  exact .step ⟨hpc ▸ hD, hrun⟩ hst (.refl _)

private theorem step_ldrD_off0 {s : State} {pc next : Word} {t n : BitVec 5} {addr val : Word}
    (hn : n ≠ 31#5) (hpc : s.pc = pc) (hnext : pc + 4#64 = next)
    (hrun : s.status = .Running) (hD : DR.mem pc) (hload : solveDirectOptCode.LoadedA s.mem)
    (hdec : (solveDirectOptCode.fetch pc).bind Arm64.decode = some (.ldrSimd .D64 t (.Offset (.gpr n) 0#64)))
    (haddr : s.regs.read n = addr) (hcr : s.mem.canRead addr 8 = true) (hval : s.mem.read64 addr = val) :
    Core.Steps HwS (InD DR) s { s with pc := next, vregs := s.vregs.write t (val.zeroExtend 128) } := by
  obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hdec
  have hst := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
  rw [exec_ldr_d_off s t hn 0#64 (by simpa [BitVec.add_zero, haddr] using hcr), BitVec.add_zero, haddr, hval] at hst
  have heq : (setD s t val).advancePC = { s with pc := next, vregs := s.vregs.write t (val.zeroExtend 128) } := by
    simp only [State.advancePC, hpc, hnext]
  rw [heq] at hst
  exact .step ⟨hpc ▸ hD, hrun⟩ hst (.refl _)

private theorem step_strD_reg {s : State} {pc next : Word} {t n m : BitVec 5} {addr val : Word}
    (hn : n ≠ 31#5) (hm : m ≠ 31#5) (hpc : s.pc = pc) (hnext : pc + 4#64 = next)
    (hrun : s.status = .Running) (hD : DR.mem pc) (hload : solveDirectOptCode.LoadedA s.mem)
    (hdec : (solveDirectOptCode.fetch pc).bind Arm64.decode = some (.strSimd .D64 t (.RegOffset (.gpr n) (.gpr m) .UXTX 0)))
    (haddr : s.regs.read n + s.regs.read m = addr) (hcw : s.mem.canWrite addr 8 = true) (hval : s.readVReg64 t = val) :
    Core.Steps HwS (InD DR) s { s with pc := next, mem := s.mem.write64 addr val } := by
  obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hdec
  have hst := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
  rw [exec_str_d_reg s t hn hm (haddr.symm ▸ hcw), haddr, hval] at hst
  have heq : (s.setMem (s.mem.write64 addr val)).advancePC = { s with pc := next, mem := s.mem.write64 addr val } := by
    simp only [State.advancePC, State.setMem, hpc, hnext]
  rw [heq] at hst
  exact .step ⟨hpc ▸ hD, hrun⟩ hst (.refl _)

private theorem step_strD_off0 {s : State} {pc next : Word} {t n : BitVec 5} {addr val : Word}
    (hn : n ≠ 31#5) (hpc : s.pc = pc) (hnext : pc + 4#64 = next)
    (hrun : s.status = .Running) (hD : DR.mem pc) (hload : solveDirectOptCode.LoadedA s.mem)
    (hdec : (solveDirectOptCode.fetch pc).bind Arm64.decode = some (.strSimd .D64 t (.Offset (.gpr n) 0#64)))
    (haddr : s.regs.read n = addr) (hcw : s.mem.canWrite addr 8 = true) (hval : s.readVReg64 t = val) :
    Core.Steps HwS (InD DR) s { s with pc := next, mem := s.mem.write64 addr val } := by
  obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hdec
  have hst := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
  rw [exec_str_d_off s t hn 0#64 (by simpa [BitVec.add_zero, haddr] using hcw), BitVec.add_zero, haddr, hval] at hst
  have heq : (s.setMem (s.mem.write64 addr val)).advancePC = { s with pc := next, mem := s.mem.write64 addr val } := by
    simp only [State.advancePC, State.setMem, hpc, hnext]
  rw [heq] at hst
  exact .step ⟨hpc ▸ hD, hrun⟩ hst (.refl _)

private theorem step_fmul64 {s : State} {pc next : Word} {d n m : BitVec 5} {vn vm res : Word}
    (hpc : s.pc = pc) (hnext : pc + 4#64 = next)
    (hrun : s.status = .Running) (hD : DR.mem pc) (hload : solveDirectOptCode.LoadedA s.mem)
    (hdec : (solveDirectOptCode.fetch pc).bind Arm64.decode = some (.fpDataProc2 1#2 m 0#4 n d))
    (hvn : s.readVReg64 n = vn) (hvm : s.readVReg64 m = vm) (hres : fpMul64 vn vm = res) :
    ∃ f', Core.Steps HwS (InD DR) s { s with pc := next, vregs := s.vregs.write d (res.zeroExtend 128), fpsr := f' } := by
  obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hdec
  have hst := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
  rw [exec_fmul64, hvn, hvm, hres] at hst
  refine ⟨s.fpsr ||| evalFp2OpFlags64 0#4 vn vm, .step ⟨hpc ▸ hD, hrun⟩ ?_ (.refl _)⟩
  simpa only [State.advancePC, State.orFpsr, setD, hpc, hnext] using hst

private theorem step_fdiv64 {s : State} {pc next : Word} {d n m : BitVec 5} {vn vm res : Word}
    (hpc : s.pc = pc) (hnext : pc + 4#64 = next)
    (hrun : s.status = .Running) (hD : DR.mem pc) (hload : solveDirectOptCode.LoadedA s.mem)
    (hdec : (solveDirectOptCode.fetch pc).bind Arm64.decode = some (.fpDataProc2 1#2 m 1#4 n d))
    (hvn : s.readVReg64 n = vn) (hvm : s.readVReg64 m = vm) (hres : fpDiv64 vn vm = res) :
    ∃ f', Core.Steps HwS (InD DR) s { s with pc := next, vregs := s.vregs.write d (res.zeroExtend 128), fpsr := f' } := by
  obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hdec
  have hst := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
  rw [exec_fdiv64, hvn, hvm, hres] at hst
  refine ⟨s.fpsr ||| evalFp2OpFlags64 1#4 vn vm, .step ⟨hpc ▸ hD, hrun⟩ ?_ (.refl _)⟩
  simpa only [State.advancePC, State.orFpsr, setD, hpc, hnext] using hst

private theorem step_fmadd64 {s : State} {pc next : Word} {d n m a : BitVec 5} {vn vm va res : Word}
    (hpc : s.pc = pc) (hnext : pc + 4#64 = next)
    (hrun : s.status = .Running) (hD : DR.mem pc) (hload : solveDirectOptCode.LoadedA s.mem)
    (hdec : (solveDirectOptCode.fetch pc).bind Arm64.decode = some (.fpDataProc3 1#2 false m false a n d))
    (hvn : s.readVReg64 n = vn) (hvm : s.readVReg64 m = vm) (hva : s.readVReg64 a = va)
    (hres : (fp3Op fpFormat64 false false vn vm va).1 = res) :
    ∃ f', Core.Steps HwS (InD DR) s { s with pc := next, vregs := s.vregs.write d (res.zeroExtend 128), fpsr := f' } := by
  obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hdec
  have hst := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
  rw [exec_fmadd64, hvn, hvm, hva, fpFma64_eq_fp3Op, hres] at hst
  refine ⟨s.fpsr ||| evalFp3OpFlags64 false false vn vm va, .step ⟨hpc ▸ hD, hrun⟩ ?_ (.refl _)⟩
  simpa only [State.advancePC, State.orFpsr, setD, hpc, hnext] using hst

private theorem step_fmsub64 {s : State} {pc next : Word} {d n m a : BitVec 5} {vn vm va res : Word}
    (hpc : s.pc = pc) (hnext : pc + 4#64 = next)
    (hrun : s.status = .Running) (hD : DR.mem pc) (hload : solveDirectOptCode.LoadedA s.mem)
    (hdec : (solveDirectOptCode.fetch pc).bind Arm64.decode = some (.fpDataProc3 1#2 false m true a n d))
    (hvn : s.readVReg64 n = vn) (hvm : s.readVReg64 m = vm) (hva : s.readVReg64 a = va)
    (hres : (fp3Op fpFormat64 false true vn vm va).1 = res) :
    ∃ f', Core.Steps HwS (InD DR) s { s with pc := next, vregs := s.vregs.write d (res.zeroExtend 128), fpsr := f' } := by
  obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hdec
  have hst := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
  rw [exec_fmsub64, hvn, hvm, hva] at hst
  have hres' : (fp3Op fpFormat64 false true vn vm va).1 = res := hres
  rw [hres'] at hst
  refine ⟨s.fpsr ||| evalFp3OpFlags64 false true vn vm va, .step ⟨hpc ▸ hD, hrun⟩ ?_ (.refl _)⟩
  simpa only [State.advancePC, State.orFpsr, setD, hpc, hnext] using hst

private theorem step_fcmp_beq_fb {s : State} {pc next : Word} {n : BitVec 5} {vn : Word}
    (hpc : s.pc = pc) (hnext : pc + 8#64 = next)
    (hrun : s.status = .Running) (hD0 : DR.mem pc) (hD1 : DR.mem (pc + 4#64))
    (hload : solveDirectOptCode.LoadedA s.mem)
    (hd0 : (solveDirectOptCode.fetch pc).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 n 8#5))
    (hd1 : (solveDirectOptCode.fetch (pc + 4#64)).bind Arm64.decode = some (.bCond .EQ (0x1f00e8c#64 - (pc + 4#64))))
    (hvn : s.readVReg64 n = vn) :
    ∃ ps' f', Core.Steps HwS (InD DR) s
      { s with pc := if (evalFpCmp64 false vn 0#64).z then 0x1f00e8c#64 else next, pstate := ps', fpsr := f' } := by
  obtain ⟨_, hf0, hdec0⟩ := Option.bind_eq_some_iff.mp hd0
  obtain ⟨_, hf1, hdec1⟩ := Option.bind_eq_some_iff.mp hd1
  let ps1 := evalFpCmp64 false vn 0#64
  let f1 := s.fpsr ||| evalFpCmpFlags64 false vn 0#64
  let s1 : State := { s with pc := pc + 4#64, pstate := ps1, fpsr := f1 }
  have t0 : HwS s s1 := by
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf0) hdec0) (by intro h; cases h)
    rw [exec_fcmp_zero64, hvn] at this
    simpa only [s1, ps1, f1, hpc, State.advancePC, State.setPState, State.orFpsr] using this
  cases hz : ps1.z
  · have hcf : ConditionHolds .EQ ps1 = false := by simp [ConditionHolds, hz]
    let s2 : State := { s with pc := next, pstate := ps1, fpsr := f1 }
    have t1 : HwS s1 s2 := hwStep_bCond_fall (s := s1) hrun (fetchMem_of_loaded hload hf1 hdec1) hcf (by rw [← hnext, BitVec.add_assoc]; congr 1)
    exact ⟨ps1, f1, by simp only [ps1] at hz; simp only [Bool.false_eq_true, ↓reduceIte]; exact .step ⟨hpc ▸ hD0, hrun⟩ t0 (.step ⟨hD1, hrun⟩ t1 (.refl _))⟩
  · have hct : ConditionHolds .EQ ps1 = true := by simp [ConditionHolds, hz]
    let s2 : State := { s with pc := 0x1f00e8c#64, pstate := ps1, fpsr := f1 }
    have t1 : HwS s1 s2 := hwStep_bCond_to (s := s1) hrun (fetchMem_of_loaded hload hf1 hdec1) hct (add_sub_cancel_bv _ _)
    exact ⟨ps1, f1, by simp only [ps1] at hz; simp only [↓reduceIte]; exact .step ⟨hpc ▸ hD0, hrun⟩ t0 (.step ⟨hD1, hrun⟩ t1 (.refl _))⟩

/-- `0x1f00bc0..0x1f00be0` OR `0x1f00cc4..0x1f00ce4`: 4× zero-pivot check (`d16, d17, d18, d19`). -/
private theorem steps_4_pivot_checks {s : State} {pc next : Word} {v0 v1 v2 v3 : Word}
    (hpc : s.pc = pc) (hnext : pc + 32#64 = next)
    (hrun : s.status = .Running) (hload : solveDirectOptCode.LoadedA s.mem)
    (hD : ∀ k < 8, DR.mem (pc + BitVec.ofNat 64 (4 * k)))
    (hd0 : (solveDirectOptCode.fetch pc).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 16#5 8#5))
    (hd1 : (solveDirectOptCode.fetch (pc + 4#64)).bind Arm64.decode = some (.bCond .EQ (0x1f00e8c#64 - (pc + 4#64))))
    (hd2 : (solveDirectOptCode.fetch (pc + 8#64)).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 17#5 8#5))
    (hd3 : (solveDirectOptCode.fetch (pc + 12#64)).bind Arm64.decode = some (.bCond .EQ (0x1f00e8c#64 - (pc + 12#64))))
    (hd4 : (solveDirectOptCode.fetch (pc + 16#64)).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 18#5 8#5))
    (hd5 : (solveDirectOptCode.fetch (pc + 20#64)).bind Arm64.decode = some (.bCond .EQ (0x1f00e8c#64 - (pc + 20#64))))
    (hd6 : (solveDirectOptCode.fetch (pc + 24#64)).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 19#5 8#5))
    (hd7 : (solveDirectOptCode.fetch (pc + 28#64)).bind Arm64.decode = some (.bCond .EQ (0x1f00e8c#64 - (pc + 28#64))))
    (hv0 : s.readVReg64 16#5 = v0) (hv1 : s.readVReg64 17#5 = v1)
    (hv2 : s.readVReg64 18#5 = v2) (hv3 : s.readVReg64 19#5 = v3) :
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.regs = s.regs ∧ s'.vregs = s.vregs ∧
      (s'.pc = 0x1f00e8c#64 ∨
       (s'.pc = next ∧ (evalFpCmp64 false v0 0#64).z = false ∧ (evalFpCmp64 false v1 0#64).z = false ∧
        (evalFpCmp64 false v2 0#64).z = false ∧ (evalFpCmp64 false v3 0#64).z = false)) := by
  obtain ⟨ps0, f0, hS0⟩ := step_fcmp_beq_fb (s := s) (pc := pc) (next := pc + 8#64) (n := 16#5) (vn := v0)
    hpc rfl hrun (by simpa using hD 0 (by omega)) (by simpa using hD 1 (by omega)) hload hd0 hd1 hv0
  cases hz0 : (evalFpCmp64 false v0 0#64).z
  · simp only [hz0, Bool.false_eq_true, ↓reduceIte] at hS0
    let s1 : State := { s with pc := pc + 8#64, pstate := ps0, fpsr := f0 }
    obtain ⟨ps1, f1, hS1⟩ := step_fcmp_beq_fb (s := s1) (pc := pc + 8#64) (next := pc + 16#64) (n := 17#5) (vn := v1)
      rfl (pc_add_eq pc 8 8) hrun (by simpa using hD 2 (by omega)) (by rw [pc_add_eq]; exact hD 3 (by omega)) hload
      hd2 (by simpa only [pc_add_eq] using hd3) hv1
    cases hz1 : (evalFpCmp64 false v1 0#64).z
    · simp only [hz1, Bool.false_eq_true, ↓reduceIte] at hS1
      let s2 : State := { s with pc := pc + 16#64, pstate := ps1, fpsr := f1 }
      obtain ⟨ps2, f2, hS2⟩ := step_fcmp_beq_fb (s := s2) (pc := pc + 16#64) (next := pc + 24#64) (n := 18#5) (vn := v2)
        rfl (pc_add_eq pc 16 8) hrun (by simpa using hD 4 (by omega)) (by rw [pc_add_eq]; exact hD 5 (by omega)) hload
        hd4 (by simpa only [pc_add_eq] using hd5) hv2
      cases hz2 : (evalFpCmp64 false v2 0#64).z
      · simp only [hz2, Bool.false_eq_true, ↓reduceIte] at hS2
        let s3 : State := { s with pc := pc + 24#64, pstate := ps2, fpsr := f2 }
        obtain ⟨ps3, f3, hS3⟩ := step_fcmp_beq_fb (s := s3) (pc := pc + 24#64) (next := next) (n := 19#5) (vn := v3)
          rfl (by rw [pc_add_eq]; exact hnext) hrun (by simpa using hD 6 (by omega)) (by rw [pc_add_eq]; exact hD 7 (by omega)) hload
          hd6 (by simpa only [pc_add_eq] using hd7) hv3
        cases hz3 : (evalFpCmp64 false v3 0#64).z
        · simp only [hz3, Bool.false_eq_true, ↓reduceIte] at hS3
          exact ⟨_, Core.Steps.trans (Core.Steps.trans (Core.Steps.trans hS0 hS1) hS2) hS3, hrun, rfl, rfl, rfl, rfl, .inr ⟨rfl, by simp, by simp, by simp, by simp⟩⟩
        · simp only [hz3, ↓reduceIte] at hS3
          exact ⟨_, Core.Steps.trans (Core.Steps.trans (Core.Steps.trans hS0 hS1) hS2) hS3, hrun, rfl, rfl, rfl, rfl, .inl rfl⟩
      · simp only [hz2, ↓reduceIte] at hS2
        exact ⟨_, Core.Steps.trans (Core.Steps.trans hS0 hS1) hS2, hrun, rfl, rfl, rfl, rfl, .inl rfl⟩
    · simp only [hz1, ↓reduceIte] at hS1
      exact ⟨_, Core.Steps.trans hS0 hS1, hrun, rfl, rfl, rfl, rfl, .inl rfl⟩
  · simp only [hz0, ↓reduceIte] at hS0
    exact ⟨_, hS0, hrun, rfl, rfl, rfl, rfl, .inl rfl⟩

/-- `0x1f00b98..0x1f00c34`: 4-way quarter initialization (either pre-write fallback at `0x1f00e8c`, or writes `res[0,q,2q,3q]` and enters loop at `0x1f00c34`). -/
private theorem opt_init_p1 {Z : Word → Prop} {x22 x23 : Word} {p : DirectPtrs} {q : Nat} {s : State}
    (hq : 2 ≤ q) (hpc : s.pc = 0x1f00b98#64) (hrun : s.status = .Running) (hload : solveDirectOptCode.LoadedA s.mem)
    (hfm : DirectFastMemOk Z x22 x23 p (4 * q) s.mem)
    (h11 : s.regs.read 11#5 = off8 q) (h12 : s.regs.read 12#5 = off8 (2 * q)) (h13 : s.regs.read 13#5 = off8 (3 * q))
    (h26 : s.regs.read 26#5 = p.d)
    (a b d0 d1 d2 d3 : Word)
    (ha : s.readVReg64 9#5 = a) (hb : s.readVReg64 8#5 = b)
    (hd0v : s.mem.read64 p.d = d0) (hd1v : s.mem.read64 (p.d + off8 q) = d1)
    (hd2v : s.mem.read64 (p.d + off8 (2 * q)) = d2) (hd3v : s.mem.read64 (p.d + off8 (3 * q)) = d3) :
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.pc = 0x1f00bc0#64 ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.regs = s.regs ∧
      s'.readVReg64 0#5 = one64 ∧ s'.readVReg64 2#5 = fpNeg fpFormat64 a ∧
      s'.readVReg64 8#5 = b ∧ s'.readVReg64 9#5 = a ∧
      s'.readVReg64 16#5 = (fp3Op fpFormat64 false false a d0 b).1 ∧
      s'.readVReg64 17#5 = (fp3Op fpFormat64 false false a d1 b).1 ∧
      s'.readVReg64 18#5 = (fp3Op fpFormat64 false false a d2 b).1 ∧
      s'.readVReg64 19#5 = (fp3Op fpFormat64 false false a d3 b).1 := by
  have i0 : (solveDirectOptCode.fetch 0x1f00b98#64).bind Arm64.decode = some (.fpImm 1#2 0x70#8 0#5) := rfl
  have i1 : (solveDirectOptCode.fetch 0x1f00b9c#64).bind Arm64.decode = some (.fpDataProc1 1#2 2#6 9#5 2#5) := rfl
  have i2 : (solveDirectOptCode.fetch 0x1f00ba0#64).bind Arm64.decode = some (.ldrSimd .D64 16#5 (.Offset (.gpr 26#5) 0#64)) := rfl
  have i3 : (solveDirectOptCode.fetch 0x1f00ba4#64).bind Arm64.decode = some (.ldrSimd .D64 17#5 (.RegOffset (.gpr 26#5) (.gpr 11#5) .UXTX 0)) := rfl
  have i4 : (solveDirectOptCode.fetch 0x1f00ba8#64).bind Arm64.decode = some (.ldrSimd .D64 18#5 (.RegOffset (.gpr 26#5) (.gpr 12#5) .UXTX 0)) := rfl
  have i5 : (solveDirectOptCode.fetch 0x1f00bac#64).bind Arm64.decode = some (.ldrSimd .D64 19#5 (.RegOffset (.gpr 26#5) (.gpr 13#5) .UXTX 0)) := rfl
  have i6 : (solveDirectOptCode.fetch 0x1f00bb0#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 16#5 false 8#5 9#5 16#5) := rfl
  have i7 : (solveDirectOptCode.fetch 0x1f00bb4#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 17#5 false 8#5 9#5 17#5) := rfl
  have i8 : (solveDirectOptCode.fetch 0x1f00bb8#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 18#5 false 8#5 9#5 18#5) := rfl
  have i9 : (solveDirectOptCode.fetch 0x1f00bbc#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 19#5 false 8#5 9#5 19#5) := rfl
  let negA : Word := fpNeg fpFormat64 a
  let dn0 : Word := (fp3Op fpFormat64 false false a d0 b).1
  let dn1 : Word := (fp3Op fpFormat64 false false a d1 b).1
  let dn2 : Word := (fp3Op fpFormat64 false false a d2 b).1
  let dn3 : Word := (fp3Op fpFormat64 false false a d3 b).1
  let v0 := s.vregs.write 0#5 (one64.zeroExtend 128)
  let s1 : State := { s with pc := 0x1f00b9c#64, vregs := v0 }
  have t0 : Core.Steps HwS (InD DR) s s1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i0
    have hst := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
    rw [exec_fmov_one64] at hst
    exact .step ⟨memDR_of 0x1f00b98#64 hpc (by decide), hrun⟩ (by simpa only [s1, v0, one64, hpc, State.advancePC, setD, show (0x1f00b98#64 : Word) + 4#64 = 0x1f00b9c#64 by decide] using hst) (.refl _)
  let v1 := v0.write 2#5 (negA.zeroExtend 128)
  let s2 : State := { s with pc := 0x1f00ba0#64, vregs := v1 }
  have t1 : Core.Steps HwS (InD DR) s1 s2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i1
    have hst := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    have h9 : s1.readVReg64 9#5 = a := by simp only [State.readVReg64, State.readVReg128, s1, v0, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5)]; exact ha
    rw [exec_fneg64, h9] at hst
    exact .step ⟨memDR_of 0x1f00b9c#64 rfl (by decide), hrun⟩ (by simpa only [s2, s1, v1, negA, State.advancePC, setD, show (0x1f00b9c#64 : Word) + 4#64 = 0x1f00ba0#64 by decide] using hst) (.refl _)
  have hcrD0 : s.mem.canRead p.d 8 = true := by simpa [off8] using hfm.rdD 0 (by omega)
  have t2 := step_ldrD_off0 (s := s2) (pc := 0x1f00ba0#64) (next := 0x1f00ba4#64) (t := 16#5) (n := 26#5) (addr := p.d) (val := d0)
    (by decide) rfl (by decide) hrun (memDR_opt (by decide) (by decide)) hload i2 h26 hcrD0 hd0v
  let v2 := v1.write 16#5 (d0.zeroExtend 128); let s3 : State := { s with pc := 0x1f00ba4#64, vregs := v2 }
  have t3 := step_ldrD_reg (s := s3) (pc := 0x1f00ba4#64) (next := 0x1f00ba8#64) (t := 17#5) (n := 26#5) (m := 11#5) (addr := p.d + off8 q) (val := d1)
    (by decide) (by decide) rfl (by decide) hrun (memDR_opt (by decide) (by decide)) hload i3 (by rw [h26, h11]) (hfm.rdD q (by omega)) hd1v
  let v3 := v2.write 17#5 (d1.zeroExtend 128); let s4 : State := { s with pc := 0x1f00ba8#64, vregs := v3 }
  have t4 := step_ldrD_reg (s := s4) (pc := 0x1f00ba8#64) (next := 0x1f00bac#64) (t := 18#5) (n := 26#5) (m := 12#5) (addr := p.d + off8 (2 * q)) (val := d2)
    (by decide) (by decide) rfl (by decide) hrun (memDR_opt (by decide) (by decide)) hload i4 (by rw [h26, h12]) (hfm.rdD (2 * q) (by omega)) hd2v
  let v4 := v3.write 18#5 (d2.zeroExtend 128); let s5 : State := { s with pc := 0x1f00bac#64, vregs := v4 }
  have t5 := step_ldrD_reg (s := s5) (pc := 0x1f00bac#64) (next := 0x1f00bb0#64) (t := 19#5) (n := 26#5) (m := 13#5) (addr := p.d + off8 (3 * q)) (val := d3)
    (by decide) (by decide) rfl (by decide) hrun (memDR_opt (by decide) (by decide)) hload i5 (by rw [h26, h13]) (hfm.rdD (3 * q) (by omega)) hd3v
  let v5 := v4.write 19#5 (d3.zeroExtend 128); let s6 : State := { s with pc := 0x1f00bb0#64, vregs := v5 }
  have hs6_9 : s6.readVReg64 9#5 = a := by simp only [State.readVReg64, State.readVReg128, s6, v5, v4, v3, v2, v1, v0, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 16#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 2#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5)]; exact ha
  have hs6_8 : s6.readVReg64 8#5 = b := by simp only [State.readVReg64, State.readVReg128, s6, v5, v4, v3, v2, v1, v0, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 2#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5)]; exact hb
  obtain ⟨f6, t6⟩ := step_fmadd64 (s := s6) (pc := 0x1f00bb0#64) (next := 0x1f00bb4#64) (d := 16#5) (n := 9#5) (m := 16#5) (a := 8#5)
    (vn := a) (vm := d0) (va := b) (res := dn0) rfl (by decide) hrun (memDR_opt (by decide) (by decide)) hload i6 hs6_9
    (by simp only [State.readVReg64, State.readVReg128, s6, v5, v4, v3, v2, vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 17#5), vread64_write_eq]) hs6_8 rfl
  let v6 := v5.write 16#5 (dn0.zeroExtend 128); let s7 : State := { s with pc := 0x1f00bb4#64, vregs := v6, fpsr := f6 }
  obtain ⟨f7, t7⟩ := step_fmadd64 (s := s7) (pc := 0x1f00bb4#64) (next := 0x1f00bb8#64) (d := 17#5) (n := 9#5) (m := 17#5) (a := 8#5)
    (vn := a) (vm := d1) (va := b) (res := dn1) rfl (by decide) hrun (memDR_opt (by decide) (by decide)) hload i7
    (by simp only [State.readVReg64, State.readVReg128, s7, v6, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 16#5)]; exact hs6_9)
    (by simp only [State.readVReg64, State.readVReg128, s7, v6, v5, v4, v3, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 16#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 18#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, s7, v6, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5)]; exact hs6_8) rfl
  let v7 := v6.write 17#5 (dn1.zeroExtend 128); let s8 : State := { s with pc := 0x1f00bb8#64, vregs := v7, fpsr := f7 }
  obtain ⟨f8, t8⟩ := step_fmadd64 (s := s8) (pc := 0x1f00bb8#64) (next := 0x1f00bbc#64) (d := 18#5) (n := 9#5) (m := 18#5) (a := 8#5)
    (vn := a) (vm := d2) (va := b) (res := dn2) rfl (by decide) hrun (memDR_opt (by decide) (by decide)) hload i8
    (by simp only [State.readVReg64, State.readVReg128, s8, v7, v6, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 16#5)]; exact hs6_9)
    (by simp only [State.readVReg64, State.readVReg128, s8, v7, v6, v5, v4, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 16#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 19#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, s8, v7, v6, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5)]; exact hs6_8) rfl
  let v8 := v7.write 18#5 (dn2.zeroExtend 128); let s9 : State := { s with pc := 0x1f00bbc#64, vregs := v8, fpsr := f8 }
  obtain ⟨f9, t9⟩ := step_fmadd64 (s := s9) (pc := 0x1f00bbc#64) (next := 0x1f00bc0#64) (d := 19#5) (n := 9#5) (m := 19#5) (a := 8#5)
    (vn := a) (vm := d3) (va := b) (res := dn3) rfl (by decide) hrun (memDR_opt (by decide) (by decide)) hload i9
    (by simp only [State.readVReg64, State.readVReg128, s9, v8, v7, v6, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 16#5)]; exact hs6_9)
    (by simp only [State.readVReg64, State.readVReg128, s9, v8, v7, v6, v5, vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 16#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, s9, v8, v7, v6, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5)]; exact hs6_8) rfl
  let v9 := v8.write 19#5 (dn3.zeroExtend 128); let s10 : State := { s with pc := 0x1f00bc0#64, vregs := v9, fpsr := f9 }
  refine ⟨s10, Core.Steps.trans t0 (Core.Steps.trans t1 (Core.Steps.trans t2 (Core.Steps.trans t3 (Core.Steps.trans t4 (Core.Steps.trans t5 (Core.Steps.trans t6 (Core.Steps.trans t7 (Core.Steps.trans t8 t9)))))))),
    rfl, hrun, rfl, rfl, rfl,
    by simp only [State.readVReg64, State.readVReg128, s10, v9, v8, v7, v6, v5, v4, v3, v2, v1, v0, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 16#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5), vread64_write_eq],
    by simp only [State.readVReg64, State.readVReg128, s10, v9, v8, v7, v6, v5, v4, v3, v2, v1, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 16#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s10, v9, v8, v7, v6, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5)]; exact hs6_8,
    by simp only [State.readVReg64, State.readVReg128, s10, v9, v8, v7, v6, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 16#5)]; exact hs6_9,
    by simp only [State.readVReg64, State.readVReg128, s10, v9, v8, v7, v6, vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 17#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s10, v9, v8, v7, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 18#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s10, v9, v8, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 19#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s10, v9, vread64_write_eq]; rfl⟩

private theorem opt_init_p3a {Z : Word → Prop} {x22 x23 : Word} {p : DirectPtrs} {q : Nat} {s : State}
    (hq : 2 ≤ q) (hpc : s.pc = 0x1f00be0#64) (hrun : s.status = .Running) (hload : solveDirectOptCode.LoadedA s.mem)
    (hfm : DirectFastMemOk Z x22 x23 p (4 * q) s.mem)
    (h9 : s.regs.read 9#5 = p.r) (h11 : s.regs.read 11#5 = off8 q) (h12 : s.regs.read 12#5 = off8 (2 * q)) (h13 : s.regs.read 13#5 = off8 (3 * q))
    (dn0 dn1 dn2 dn3 r0 r1 r2 r3 : Word)
    (hd0 : s.readVReg64 0#5 = one64)
    (h16 : s.readVReg64 16#5 = dn0) (h17 : s.readVReg64 17#5 = dn1)
    (h18 : s.readVReg64 18#5 = dn2) (h19 : s.readVReg64 19#5 = dn3)
    (hr0v : s.mem.read64 p.r = r0) (hr1v : s.mem.read64 (p.r + off8 q) = r1)
    (hr2v : s.mem.read64 (p.r + off8 (2 * q)) = r2) (hr3v : s.mem.read64 (p.r + off8 (3 * q)) = r3) :
    let b0 := fpDiv64 one64 dn0; let b1 := fpDiv64 one64 dn1
    let b2 := fpDiv64 one64 dn2; let b3 := fpDiv64 one64 dn3
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.pc = 0x1f00c10#64 ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.regs = s.regs ∧
      (∀ v : BitVec 5, v ≠ 16#5 → v ≠ 17#5 → v ≠ 18#5 → v ≠ 19#5 → v ≠ 20#5 → v ≠ 21#5 → v ≠ 22#5 → v ≠ 23#5 → s'.readVReg64 v = s.readVReg64 v) ∧
      s'.readVReg64 16#5 = b0 ∧ s'.readVReg64 17#5 = b1 ∧ s'.readVReg64 18#5 = b2 ∧ s'.readVReg64 19#5 = b3 ∧
      s'.readVReg64 20#5 = fpMul64 b0 r0 ∧ s'.readVReg64 21#5 = fpMul64 b1 r1 ∧
      s'.readVReg64 22#5 = fpMul64 b2 r2 ∧ s'.readVReg64 23#5 = fpMul64 b3 r3 := by
  have i0 : (solveDirectOptCode.fetch 0x1f00be0#64).bind Arm64.decode = some (.fpDataProc2 1#2 16#5 1#4 0#5 16#5) := rfl
  have i1 : (solveDirectOptCode.fetch 0x1f00be4#64).bind Arm64.decode = some (.fpDataProc2 1#2 17#5 1#4 0#5 17#5) := rfl
  have i2 : (solveDirectOptCode.fetch 0x1f00be8#64).bind Arm64.decode = some (.fpDataProc2 1#2 18#5 1#4 0#5 18#5) := rfl
  have i3 : (solveDirectOptCode.fetch 0x1f00bec#64).bind Arm64.decode = some (.fpDataProc2 1#2 19#5 1#4 0#5 19#5) := rfl
  have i4 : (solveDirectOptCode.fetch 0x1f00bf0#64).bind Arm64.decode = some (.ldrSimd .D64 20#5 (.Offset (.gpr 9#5) 0#64)) := rfl
  have i5 : (solveDirectOptCode.fetch 0x1f00bf4#64).bind Arm64.decode = some (.ldrSimd .D64 21#5 (.RegOffset (.gpr 9#5) (.gpr 11#5) .UXTX 0)) := rfl
  have i6 : (solveDirectOptCode.fetch 0x1f00bf8#64).bind Arm64.decode = some (.ldrSimd .D64 22#5 (.RegOffset (.gpr 9#5) (.gpr 12#5) .UXTX 0)) := rfl
  have i7 : (solveDirectOptCode.fetch 0x1f00bfc#64).bind Arm64.decode = some (.ldrSimd .D64 23#5 (.RegOffset (.gpr 9#5) (.gpr 13#5) .UXTX 0)) := rfl
  have i8 : (solveDirectOptCode.fetch 0x1f00c00#64).bind Arm64.decode = some (.fpDataProc2 1#2 20#5 0#4 16#5 20#5) := rfl
  have i9 : (solveDirectOptCode.fetch 0x1f00c04#64).bind Arm64.decode = some (.fpDataProc2 1#2 21#5 0#4 17#5 21#5) := rfl
  have i10 : (solveDirectOptCode.fetch 0x1f00c08#64).bind Arm64.decode = some (.fpDataProc2 1#2 22#5 0#4 18#5 22#5) := rfl
  have i11 : (solveDirectOptCode.fetch 0x1f00c0c#64).bind Arm64.decode = some (.fpDataProc2 1#2 23#5 0#4 19#5 23#5) := rfl
  let b0 := fpDiv64 one64 dn0; let b1 := fpDiv64 one64 dn1; let b2 := fpDiv64 one64 dn2; let b3 := fpDiv64 one64 dn3
  let y0 := fpMul64 b0 r0; let y1 := fpMul64 b1 r1; let y2 := fpMul64 b2 r2; let y3 := fpMul64 b3 r3
  obtain ⟨f0, t0⟩ := step_fdiv64 (s := s) (pc := 0x1f00be0#64) (next := 0x1f00be4#64) (d := 16#5) (n := 0#5) (m := 16#5) hpc (by decide) hrun (memDR_opt' 0x1f00be0#64) hload i0 hd0 h16 (rfl : fpDiv64 one64 dn0 = b0)
  let v0 := s.vregs.write 16#5 (b0.zeroExtend 128); let s1 : State := { s with pc := 0x1f00be4#64, vregs := v0, fpsr := f0 }
  obtain ⟨f1, t1⟩ := step_fdiv64 (s := s1) (pc := 0x1f00be4#64) (next := 0x1f00be8#64) (d := 17#5) (n := 0#5) (m := 17#5) rfl (by decide) hrun (memDR_opt' 0x1f00be4#64) hload i1
    (by simp only [State.readVReg64, State.readVReg128, s1, v0, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 16#5)]; exact hd0)
    (by simp only [State.readVReg64, State.readVReg128, s1, v0, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 16#5)]; exact h17) rfl
  let v1 := v0.write 17#5 (b1.zeroExtend 128); let s2 : State := { s with pc := 0x1f00be8#64, vregs := v1, fpsr := f1 }
  obtain ⟨f2, t2⟩ := step_fdiv64 (s := s2) (pc := 0x1f00be8#64) (next := 0x1f00bec#64) (d := 18#5) (n := 0#5) (m := 18#5) rfl (by decide) hrun (memDR_opt' 0x1f00be8#64) hload i2
    (by simp only [State.readVReg64, State.readVReg128, s2, v1, v0, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 16#5)]; exact hd0)
    (by simp only [State.readVReg64, State.readVReg128, s2, v1, v0, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 16#5)]; exact h18) rfl
  let v2 := v1.write 18#5 (b2.zeroExtend 128); let s3 : State := { s with pc := 0x1f00bec#64, vregs := v2, fpsr := f2 }
  obtain ⟨f3, t3⟩ := step_fdiv64 (s := s3) (pc := 0x1f00bec#64) (next := 0x1f00bf0#64) (d := 19#5) (n := 0#5) (m := 19#5) rfl (by decide) hrun (memDR_opt' 0x1f00bec#64) hload i3
    (by simp only [State.readVReg64, State.readVReg128, s3, v2, v1, v0, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 16#5)]; exact hd0)
    (by simp only [State.readVReg64, State.readVReg128, s3, v2, v1, v0, vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 16#5)]; exact h19) rfl
  let v3 := v2.write 19#5 (b3.zeroExtend 128); let s4 : State := { s with pc := 0x1f00bf0#64, vregs := v3, fpsr := f3 }
  have hcrR0 : s.mem.canRead p.r 8 = true := by simpa [off8] using hfm.rdR 0 (by omega)
  have t4 := step_ldrD_off0 (s := s4) (pc := 0x1f00bf0#64) (next := 0x1f00bf4#64) (t := 20#5) (n := 9#5) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00bf0#64) hload i4 h9 hcrR0 hr0v
  let v4 := v3.write 20#5 (r0.zeroExtend 128); let s5 : State := { s with pc := 0x1f00bf4#64, vregs := v4, fpsr := f3 }
  have t5 := step_ldrD_reg (s := s5) (pc := 0x1f00bf4#64) (next := 0x1f00bf8#64) (t := 21#5) (n := 9#5) (m := 11#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00bf4#64) hload i5 (by rw [h9, h11]) (hfm.rdR q (by omega)) hr1v
  let v5 := v4.write 21#5 (r1.zeroExtend 128); let s6 : State := { s with pc := 0x1f00bf8#64, vregs := v5, fpsr := f3 }
  have t6 := step_ldrD_reg (s := s6) (pc := 0x1f00bf8#64) (next := 0x1f00bfc#64) (t := 22#5) (n := 9#5) (m := 12#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00bf8#64) hload i6 (by rw [h9, h12]) (hfm.rdR (2 * q) (by omega)) hr2v
  let v6 := v5.write 22#5 (r2.zeroExtend 128); let s7 : State := { s with pc := 0x1f00bfc#64, vregs := v6, fpsr := f3 }
  have t7 := step_ldrD_reg (s := s7) (pc := 0x1f00bfc#64) (next := 0x1f00c00#64) (t := 23#5) (n := 9#5) (m := 13#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00bfc#64) hload i7 (by rw [h9, h13]) (hfm.rdR (3 * q) (by omega)) hr3v
  let v7 := v6.write 23#5 (r3.zeroExtend 128); let s8 : State := { s with pc := 0x1f00c00#64, vregs := v7, fpsr := f3 }
  obtain ⟨f8, t8⟩ := step_fmul64 (s := s8) (pc := 0x1f00c00#64) (next := 0x1f00c04#64) (d := 20#5) (n := 16#5) (m := 20#5) rfl (by decide) hrun (memDR_opt' 0x1f00c00#64) hload i8
    (by simp only [State.readVReg64, State.readVReg128, s8, v7, v6, v5, v4, v3, v2, v1, v0, vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 20#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 17#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, s8, v7, v6, v5, v4, vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 21#5), vread64_write_eq]) (rfl : fpMul64 b0 r0 = y0)
  let v8 := v7.write 20#5 (y0.zeroExtend 128); let s9 : State := { s with pc := 0x1f00c04#64, vregs := v8, fpsr := f8 }
  obtain ⟨f9, t9⟩ := step_fmul64 (s := s9) (pc := 0x1f00c04#64) (next := 0x1f00c08#64) (d := 21#5) (n := 17#5) (m := 21#5) rfl (by decide) hrun (memDR_opt' 0x1f00c04#64) hload i9
    (by simp only [State.readVReg64, State.readVReg128, s9, v8, v7, v6, v5, v4, v3, v2, v1, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 20#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 18#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, s9, v8, v7, v6, v5, vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 20#5), vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 22#5), vread64_write_eq]) (rfl : fpMul64 b1 r1 = y1)
  let v9 := v8.write 21#5 (y1.zeroExtend 128); let s10 : State := { s with pc := 0x1f00c08#64, vregs := v9, fpsr := f9 }
  obtain ⟨f10, t10⟩ := step_fmul64 (s := s10) (pc := 0x1f00c08#64) (next := 0x1f00c0c#64) (d := 22#5) (n := 18#5) (m := 22#5) rfl (by decide) hrun (memDR_opt' 0x1f00c08#64) hload i10
    (by simp only [State.readVReg64, State.readVReg128, s10, v9, v8, v7, v6, v5, v4, v3, v2, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 20#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 19#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, s10, v9, v8, v7, v6, vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 20#5), vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 23#5), vread64_write_eq]) (rfl : fpMul64 b2 r2 = y2)
  let v10 := v9.write 22#5 (y2.zeroExtend 128); let s11 : State := { s with pc := 0x1f00c0c#64, vregs := v10, fpsr := f10 }
  obtain ⟨f11, t11⟩ := step_fmul64 (s := s11) (pc := 0x1f00c0c#64) (next := 0x1f00c10#64) (d := 23#5) (n := 19#5) (m := 23#5) rfl (by decide) hrun (memDR_opt' 0x1f00c0c#64) hload i11
    (by simp only [State.readVReg64, State.readVReg128, s11, v10, v9, v8, v7, v6, v5, v4, v3, vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 20#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 23#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, s11, v10, v9, v8, v7, vread64_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 20#5), vread64_write_eq]) (rfl : fpMul64 b3 r3 = y3)
  let v11 := v10.write 23#5 (y3.zeroExtend 128); let s12 : State := { s with pc := 0x1f00c10#64, vregs := v11, fpsr := f11 }
  refine ⟨s12, Core.Steps.trans t0 (Core.Steps.trans t1 (Core.Steps.trans t2 (Core.Steps.trans t3 (Core.Steps.trans t4 (Core.Steps.trans t5 (Core.Steps.trans t6 (Core.Steps.trans t7 (Core.Steps.trans t8 (Core.Steps.trans t9 (Core.Steps.trans t10 t11)))))))))),
    rfl, hrun, rfl, rfl, rfl,
    fun v h16 h17 h18 h19 h20 h21 h22 h23 => by
      simp only [State.readVReg64, State.readVReg128, s12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, v0,
        vread64_write_ne _ h23, vread64_write_ne _ h22, vread64_write_ne _ h21, vread64_write_ne _ h20,
        vread64_write_ne _ h19, vread64_write_ne _ h18, vread64_write_ne _ h17, vread64_write_ne _ h16],
    by simp only [State.readVReg64, State.readVReg128, s12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, v0, vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 20#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 17#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 20#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 18#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 20#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 19#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s12, v11, v10, v9, v8, v7, v6, v5, v4, v3, vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 20#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s12, v11, v10, v9, v8, vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 21#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s12, v11, v10, v9, vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 22#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s12, v11, v10, vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 23#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s12, v11, vread64_write_eq]; rfl⟩

private theorem opt_init_p3b {Z : Word → Prop} {x22 x23 : Word} {p : DirectPtrs} {q : Nat} {s : State}
    (hq : 2 ≤ q) (hpc : s.pc = 0x1f00c10#64) (hrun : s.status = .Running) (hload : solveDirectOptCode.LoadedA s.mem)
    (hfm : DirectFastMemOk Z x22 x23 p (4 * q) s.mem)
    (h11 : s.regs.read 11#5 = off8 q) (h12 : s.regs.read 12#5 = off8 (2 * q))
    (h13 : s.regs.read 13#5 = off8 (3 * q)) (h19 : s.regs.read 19#5 = p.res)
    (y0 y1 y2 y3 : Word)
    (h20 : s.readVReg64 20#5 = y0) (h21 : s.readVReg64 21#5 = y1)
    (h22 : s.readVReg64 22#5 = y2) (h23 : s.readVReg64 23#5 = y3) :
    let m1 := s.mem.write64 (p.res + off8 0) y0
    let m2 := m1.write64 (p.res + off8 q) y1
    let m3 := m2.write64 (p.res + off8 (2 * q)) y2
    let m4 := m3.write64 (p.res + off8 (3 * q)) y3
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.pc = 0x1f00c34#64 ∧ s'.status = .Running ∧
      s'.mem = m4 ∧ s'.sp = s.sp ∧ s'.vregs = s.vregs ∧
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 14#5 → s'.regs.read j = s.regs.read j) ∧
      s'.regs.read 0#5 = off8 0 ∧ s'.regs.read 1#5 = off8 q ∧ s'.regs.read 2#5 = off8 (2 * q) ∧
      s'.regs.read 3#5 = off8 (3 * q) ∧ s'.regs.read 14#5 = off8 (q - 1) := by
  have i0 : (solveDirectOptCode.fetch 0x1f00c10#64).bind Arm64.decode = some (.strSimd .D64 20#5 (.Offset (.gpr 19#5) 0#64)) := rfl
  have i1 : (solveDirectOptCode.fetch 0x1f00c14#64).bind Arm64.decode = some (.strSimd .D64 21#5 (.RegOffset (.gpr 19#5) (.gpr 11#5) .UXTX 0)) := rfl
  have i2 : (solveDirectOptCode.fetch 0x1f00c18#64).bind Arm64.decode = some (.strSimd .D64 22#5 (.RegOffset (.gpr 19#5) (.gpr 12#5) .UXTX 0)) := rfl
  have i3 : (solveDirectOptCode.fetch 0x1f00c1c#64).bind Arm64.decode = some (.strSimd .D64 23#5 (.RegOffset (.gpr 19#5) (.gpr 13#5) .UXTX 0)) := rfl
  have i4 : (solveDirectOptCode.fetch 0x1f00c20#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr .xzr .LSL 0) := rfl
  have i5 : (solveDirectOptCode.fetch 0x1f00c24#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 11#5) .LSL 0) := rfl
  have i6 : (solveDirectOptCode.fetch 0x1f00c28#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 12#5) .LSL 0) := rfl
  have i7 : (solveDirectOptCode.fetch 0x1f00c2c#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 13#5) .LSL 0) := rfl
  have i8 : (solveDirectOptCode.fetch 0x1f00c30#64).bind Arm64.decode = some (.addSubImm .W64 .SUB (.gpr 14#5) (.gpr 11#5) 8#12 false) := rfl
  have hcw0 : s.mem.canWrite p.res 8 = true := by simpa [off8] using hfm.wrRes 0 (by omega)
  have t0 := step_strD_off0 (s := s) (pc := 0x1f00c10#64) (next := 0x1f00c14#64) (t := 20#5) (n := 19#5) (by decide) hpc (by decide) hrun (memDR_opt' 0x1f00c10#64) hload i0 h19 hcw0 h20
  have hres0 : p.res = p.res + off8 0 := by simp [off8]
  rw [hres0] at t0
  let m1 := s.mem.write64 (p.res + off8 0) y0
  have hload1 : solveDirectOptCode.LoadedA m1 := loadedA_write64 hload (hres0 ▸ hcw0)
  have hfm1 : DirectFastMemOk Z x22 x23 p (4 * q) m1 := hfm.writeRes (show 0 < 4 * q by omega) y0
  let s1 : State := { s with pc := 0x1f00c14#64, mem := m1 }
  have t1 := step_strD_reg (s := s1) (pc := 0x1f00c14#64) (next := 0x1f00c18#64) (t := 21#5) (n := 19#5) (m := 11#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00c14#64) hload1 i1 (by rw [h19, h11]) (hfm1.wrRes q (by omega)) h21
  let m2 := m1.write64 (p.res + off8 q) y1
  have hload2 : solveDirectOptCode.LoadedA m2 := loadedA_write64 hload1 (hfm1.wrRes q (by omega))
  have hfm2 : DirectFastMemOk Z x22 x23 p (4 * q) m2 := hfm1.writeRes (show q < 4 * q by omega) y1
  let s2 : State := { s with pc := 0x1f00c18#64, mem := m2 }
  have t2 := step_strD_reg (s := s2) (pc := 0x1f00c18#64) (next := 0x1f00c1c#64) (t := 22#5) (n := 19#5) (m := 12#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00c18#64) hload2 i2 (by rw [h19, h12]) (hfm2.wrRes (2 * q) (by omega)) h22
  let m3 := m2.write64 (p.res + off8 (2 * q)) y2
  have hload3 : solveDirectOptCode.LoadedA m3 := loadedA_write64 hload2 (hfm2.wrRes (2 * q) (by omega))
  have hfm3 : DirectFastMemOk Z x22 x23 p (4 * q) m3 := hfm2.writeRes (show 2 * q < 4 * q by omega) y2
  let s3 : State := { s with pc := 0x1f00c1c#64, mem := m3 }
  have t3 := step_strD_reg (s := s3) (pc := 0x1f00c1c#64) (next := 0x1f00c20#64) (t := 23#5) (n := 19#5) (m := 13#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00c1c#64) hload3 i3 (by rw [h19, h13]) (hfm3.wrRes (3 * q) (by omega)) h23
  let m4 := m3.write64 (p.res + off8 (3 * q)) y3
  have hload4 : solveDirectOptCode.LoadedA m4 := loadedA_write64 hload3 (hfm3.wrRes (3 * q) (by omega))
  let s4 : State := { s with pc := 0x1f00c20#64, mem := m4 }
  let r0 := s.regs.write 0#5 (off8 0)
  let r1 := r0.write 1#5 (off8 q)
  let r2 := r1.write 2#5 (off8 (2 * q))
  let r3 := r2.write 3#5 (off8 (3 * q))
  let r4 := r3.write 14#5 (off8 (q - 1))
  let s5 : State := { s with pc := 0x1f00c24#64, mem := m4, regs := r0 }
  let s6 : State := { s with pc := 0x1f00c28#64, mem := m4, regs := r1 }
  let s7 : State := { s with pc := 0x1f00c2c#64, mem := m4, regs := r2 }
  let s8 : State := { s with pc := 0x1f00c30#64, mem := m4, regs := r3 }
  let s9 : State := { s with pc := 0x1f00c34#64, mem := m4, regs := r4 }
  have t4 : HwS s4 s5 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i4
    have := hwStep_of_fetch (s := s4) hrun (fetchMem_of_loaded hload4 hf hd) (by intro h; cases h)
    rw [exec_movz64_reg s4 (by decide)] at this
    simpa only [s5, s4, r0, off8, State.advancePC, setR, show (0x1f00c20#64 : Word) + 4#64 = 0x1f00c24#64 by decide] using this
  have t5 : HwS s5 s6 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i5
    have := hwStep_of_fetch (s := s5) hrun (fetchMem_of_loaded hload4 hf hd) (by intro h; cases h)
    rw [exec_mov64 s5 (by decide) (by decide), show s5.regs.read 11#5 = off8 q by simp [s5, r0, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 0#5), h11]] at this
    simpa only [s6, s5, r1, State.advancePC, setR, show (0x1f00c24#64 : Word) + 4#64 = 0x1f00c28#64 by decide] using this
  have t6 : HwS s6 s7 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i6
    have := hwStep_of_fetch (s := s6) hrun (fetchMem_of_loaded hload4 hf hd) (by intro h; cases h)
    rw [exec_mov64 s6 (by decide) (by decide), show s6.regs.read 12#5 = off8 (2 * q) by simp [s6, r1, r0, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 1#5), read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 0#5), h12]] at this
    simpa only [s7, s6, r2, State.advancePC, setR, show (0x1f00c28#64 : Word) + 4#64 = 0x1f00c2c#64 by decide] using this
  have t7 : HwS s7 s8 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i7
    have := hwStep_of_fetch (s := s7) hrun (fetchMem_of_loaded hload4 hf hd) (by intro h; cases h)
    rw [exec_mov64 s7 (by decide) (by decide), show s7.regs.read 13#5 = off8 (3 * q) by simp [s7, r2, r1, r0, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 2#5), read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 1#5), read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 0#5), h13]] at this
    simpa only [s8, s7, r3, State.advancePC, setR, show (0x1f00c2c#64 : Word) + 4#64 = 0x1f00c30#64 by decide] using this
  have t8 : HwS s8 s9 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i8
    have := hwStep_of_fetch (s := s8) hrun (fetchMem_of_loaded hload4 hf hd) (by intro h; cases h)
    rw [exec_sub_imm64 s8 (by decide) (by decide) 8#12, show (8#12 : BitVec 12).zeroExtend 64 = 8#64 by decide,
      show s8.regs.read 11#5 = off8 q by simp [s8, r3, r2, r1, r0, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 3#5), read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 2#5), read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 1#5), read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 0#5), h11],
      off8_sub8 (show 1 ≤ q by omega)] at this
    simpa only [s9, s8, r4, State.advancePC, setR, show (0x1f00c30#64 : Word) + 4#64 = 0x1f00c34#64 by decide] using this
  have hSreg : Core.Steps HwS (InD DR) s4 s9 :=
    .step ⟨memDR_of 0x1f00c20#64 rfl (by decide), hrun⟩ t4
    (.step ⟨memDR_of 0x1f00c24#64 rfl (by decide), hrun⟩ t5
    (.step ⟨memDR_of 0x1f00c28#64 rfl (by decide), hrun⟩ t6
    (.step ⟨memDR_of 0x1f00c2c#64 rfl (by decide), hrun⟩ t7
    (.step ⟨memDR_of 0x1f00c30#64 rfl (by decide), hrun⟩ t8 (.refl _)))))
  exact ⟨s9, Core.Steps.trans t0 (Core.Steps.trans t1 (Core.Steps.trans t2 (Core.Steps.trans t3 hSreg))),
    rfl, hrun, rfl, rfl, rfl,
    fun j h0' h1' h2' h3' h14' => by simp [s9, r4, r3, r2, r1, r0, read_write_ne _ h14', read_write_ne _ h3', read_write_ne _ h2', read_write_ne _ h1', read_write_ne _ h0'],
    by simp [s9, r4, r3, r2, r1, r0, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 14#5), read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5), read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5), read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5)],
    by simp [s9, r4, r3, r2, r1, read_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 14#5), read_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5), read_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5)],
    by simp [s9, r4, r3, r2, read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 14#5), read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5)],
    by simp [s9, r4, r3, read_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 14#5)],
    by simp [s9, r4]⟩


/-- Helper: 4-way `add x0..x3, #8` or `sub x0..x3, #8` step. -/
private theorem step_add_imm8 {s : State} {pc next : Word} {d : BitVec 5} {v : Word}
    (hd : d ≠ 31#5) (hpc : s.pc = pc) (hnext : pc + 4#64 = next)
    (hrun : s.status = .Running) (hD : DR.mem pc) (hload : solveDirectOptCode.LoadedA s.mem)
    (hdec : (solveDirectOptCode.fetch pc).bind Arm64.decode = some (.addSubImm .W64 .ADD (.gpr d) (.gpr d) 8#12 false))
    (hv : s.regs.read d = v) :
    Core.Steps HwS (InD DR) s { s with pc := next, regs := s.regs.write d (v + 8#64) } := by
  obtain ⟨_, hf, hd'⟩ := Option.bind_eq_some_iff.mp hdec
  have hst := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd') (by intro h; cases h)
  rw [exec_add_imm64 s hd hd 8#12, hv, show (8#12 : BitVec 12).zeroExtend 64 = 8#64 by decide] at hst
  exact .step ⟨hpc ▸ hD, hrun⟩ (by simpa only [State.advancePC, setR, hpc, hnext] using hst) (.refl _)

private theorem step_sub_imm8 {s : State} {pc next : Word} {d : BitVec 5} {v : Word}
    (hd : d ≠ 31#5) (hpc : s.pc = pc) (hnext : pc + 4#64 = next)
    (hrun : s.status = .Running) (hD : DR.mem pc) (hload : solveDirectOptCode.LoadedA s.mem)
    (hdec : (solveDirectOptCode.fetch pc).bind Arm64.decode = some (.addSubImm .W64 .SUB (.gpr d) (.gpr d) 8#12 false))
    (hv : s.regs.read d = v) :
    Core.Steps HwS (InD DR) s { s with pc := next, regs := s.regs.write d (v - 8#64) } := by
  obtain ⟨_, hf, hd'⟩ := Option.bind_eq_some_iff.mp hdec
  have hst := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd') (by intro h; cases h)
  rw [exec_sub_imm64 s hd hd 8#12, hv, show (8#12 : BitVec 12).zeroExtend 64 = 8#64 by decide] at hst
  exact .step ⟨hpc ▸ hD, hrun⟩ (by simpa only [State.advancePC, setR, hpc, hnext] using hst) (.refl _)

/-- `0x1f00c34..0x1f00c64`: load `u[k, q+k, 2q+k, 3q+k]`, advance `x0..x3` by `+8`, multiply by `d9 = a`. -/
private theorem opt_fwd_p1a {Z : Word → Prop} {x22 x23 : Word} {p : DirectPtrs} {q k : Nat} {s : State}
    (hk : k + 1 < q) (hpc : s.pc = 0x1f00c34#64) (hrun : s.status = .Running) (hload : solveDirectOptCode.LoadedA s.mem)
    (hfm : DirectFastMemOk Z x22 x23 p (4 * q) s.mem)
    (h0 : s.regs.read 0#5 = off8 k) (h1 : s.regs.read 1#5 = off8 (q + k))
    (h2 : s.regs.read 2#5 = off8 (2 * q + k)) (h3 : s.regs.read 3#5 = off8 (3 * q + k))
    (h27 : s.regs.read 27#5 = p.u)
    (a u0 u1 u2 u3 : Word) (ha : s.readVReg64 9#5 = a)
    (hu0 : s.mem.read64 (p.u + off8 k) = u0) (hu1 : s.mem.read64 (p.u + off8 (q + k)) = u1)
    (hu2 : s.mem.read64 (p.u + off8 (2 * q + k)) = u2) (hu3 : s.mem.read64 (p.u + off8 (3 * q + k)) = u3) :
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.pc = 0x1f00c64#64 ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → s'.regs.read j = s.regs.read j) ∧
      s'.regs.read 0#5 = off8 (k + 1) ∧ s'.regs.read 1#5 = off8 (q + k + 1) ∧
      s'.regs.read 2#5 = off8 (2 * q + k + 1) ∧ s'.regs.read 3#5 = off8 (3 * q + k + 1) ∧
      (∀ v : BitVec 5, v ≠ 4#5 → v ≠ 5#5 → v ≠ 6#5 → v ≠ 7#5 → s'.readVReg64 v = s.readVReg64 v) ∧
      s'.readVReg64 4#5 = fpMul64 u0 a ∧ s'.readVReg64 5#5 = fpMul64 u1 a ∧
      s'.readVReg64 6#5 = fpMul64 u2 a ∧ s'.readVReg64 7#5 = fpMul64 u3 a := by
  have i0 : (solveDirectOptCode.fetch 0x1f00c34#64).bind Arm64.decode = some (.ldrSimd .D64 4#5 (.RegOffset (.gpr 27#5) (.gpr 0#5) .UXTX 0)) := rfl
  have i1 : (solveDirectOptCode.fetch 0x1f00c38#64).bind Arm64.decode = some (.ldrSimd .D64 5#5 (.RegOffset (.gpr 27#5) (.gpr 1#5) .UXTX 0)) := rfl
  have i2 : (solveDirectOptCode.fetch 0x1f00c3c#64).bind Arm64.decode = some (.ldrSimd .D64 6#5 (.RegOffset (.gpr 27#5) (.gpr 2#5) .UXTX 0)) := rfl
  have i3 : (solveDirectOptCode.fetch 0x1f00c40#64).bind Arm64.decode = some (.ldrSimd .D64 7#5 (.RegOffset (.gpr 27#5) (.gpr 3#5) .UXTX 0)) := rfl
  have i4 : (solveDirectOptCode.fetch 0x1f00c44#64).bind Arm64.decode = some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 8#12 false) := rfl
  have i5 : (solveDirectOptCode.fetch 0x1f00c48#64).bind Arm64.decode = some (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 1#5) 8#12 false) := rfl
  have i6 : (solveDirectOptCode.fetch 0x1f00c4c#64).bind Arm64.decode = some (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) 8#12 false) := rfl
  have i7 : (solveDirectOptCode.fetch 0x1f00c50#64).bind Arm64.decode = some (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 8#12 false) := rfl
  have i8 : (solveDirectOptCode.fetch 0x1f00c54#64).bind Arm64.decode = some (.fpDataProc2 1#2 9#5 0#4 4#5 4#5) := rfl
  have i9 : (solveDirectOptCode.fetch 0x1f00c58#64).bind Arm64.decode = some (.fpDataProc2 1#2 9#5 0#4 5#5 5#5) := rfl
  have i10 : (solveDirectOptCode.fetch 0x1f00c5c#64).bind Arm64.decode = some (.fpDataProc2 1#2 9#5 0#4 6#5 6#5) := rfl
  have i11 : (solveDirectOptCode.fetch 0x1f00c60#64).bind Arm64.decode = some (.fpDataProc2 1#2 9#5 0#4 7#5 7#5) := rfl
  let ua0 := fpMul64 u0 a; let ua1 := fpMul64 u1 a; let ua2 := fpMul64 u2 a; let ua3 := fpMul64 u3 a
  have t0 := step_ldrD_reg (s := s) (pc := 0x1f00c34#64) (next := 0x1f00c38#64) (t := 4#5) (n := 27#5) (m := 0#5) (by decide) (by decide) hpc (by decide) hrun (memDR_opt' 0x1f00c34#64) hload i0 (by rw [h27, h0]) (hfm.rdU k (by omega)) hu0
  let v0 := s.vregs.write 4#5 (u0.zeroExtend 128); let s1 : State := { s with pc := 0x1f00c38#64, vregs := v0 }
  have t1 := step_ldrD_reg (s := s1) (pc := 0x1f00c38#64) (next := 0x1f00c3c#64) (t := 5#5) (n := 27#5) (m := 1#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00c38#64) hload i1 (by rw [h27, h1]) (hfm.rdU (q + k) (by omega)) hu1
  let v1 := v0.write 5#5 (u1.zeroExtend 128); let s2 : State := { s with pc := 0x1f00c3c#64, vregs := v1 }
  have t2 := step_ldrD_reg (s := s2) (pc := 0x1f00c3c#64) (next := 0x1f00c40#64) (t := 6#5) (n := 27#5) (m := 2#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00c3c#64) hload i2 (by rw [h27, h2]) (hfm.rdU (2 * q + k) (by omega)) hu2
  let v2 := v1.write 6#5 (u2.zeroExtend 128); let s3 : State := { s with pc := 0x1f00c40#64, vregs := v2 }
  have t3 := step_ldrD_reg (s := s3) (pc := 0x1f00c40#64) (next := 0x1f00c44#64) (t := 7#5) (n := 27#5) (m := 3#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00c40#64) hload i3 (by rw [h27, h3]) (hfm.rdU (3 * q + k) (by omega)) hu3
  let v3 := v2.write 7#5 (u3.zeroExtend 128); let s4 : State := { s with pc := 0x1f00c44#64, vregs := v3 }
  have t4 := step_add_imm8 (s := s4) (pc := 0x1f00c44#64) (next := 0x1f00c48#64) (d := 0#5) (v := off8 k) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00c44#64) hload i4 h0
  rw [off8_add8] at t4
  let r0 := s.regs.write 0#5 (off8 (k + 1)); let s5 : State := { s with pc := 0x1f00c48#64, regs := r0, vregs := v3 }
  have t5 := step_add_imm8 (s := s5) (pc := 0x1f00c48#64) (next := 0x1f00c4c#64) (d := 1#5) (v := off8 (q + k)) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00c48#64) hload i5 (by simp [s5, r0, read_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 0#5), h1])
  rw [off8_add8] at t5
  let r1 := r0.write 1#5 (off8 (q + k + 1)); let s6 : State := { s with pc := 0x1f00c4c#64, regs := r1, vregs := v3 }
  have t6 := step_add_imm8 (s := s6) (pc := 0x1f00c4c#64) (next := 0x1f00c50#64) (d := 2#5) (v := off8 (2 * q + k)) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00c4c#64) hload i6 (by simp [s6, r1, r0, read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5), read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 0#5), h2])
  rw [off8_add8] at t6
  let r2 := r1.write 2#5 (off8 (2 * q + k + 1)); let s7 : State := { s with pc := 0x1f00c50#64, regs := r2, vregs := v3 }
  have t7 := step_add_imm8 (s := s7) (pc := 0x1f00c50#64) (next := 0x1f00c54#64) (d := 3#5) (v := off8 (3 * q + k)) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00c50#64) hload i7 (by simp [s7, r2, r1, r0, read_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 2#5), read_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 1#5), read_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 0#5), h3])
  rw [off8_add8] at t7
  let r3 := r2.write 3#5 (off8 (3 * q + k + 1)); let s8 : State := { s with pc := 0x1f00c54#64, regs := r3, vregs := v3 }
  have hs8_9 : s8.readVReg64 9#5 = a := by simp only [State.readVReg64, State.readVReg128, s8, v3, v2, v1, v0, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 7#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 4#5)]; exact ha
  obtain ⟨f8, t8⟩ := step_fmul64 (s := s8) (pc := 0x1f00c54#64) (next := 0x1f00c58#64) (d := 4#5) (n := 4#5) (m := 9#5) rfl (by decide) hrun (memDR_opt' 0x1f00c54#64) hload i8
    (by simp only [State.readVReg64, State.readVReg128, s8, v3, v2, v1, v0, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 7#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 5#5), vread64_write_eq]) hs8_9 (rfl : fpMul64 u0 a = ua0)
  let v4 := v3.write 4#5 (ua0.zeroExtend 128); let s9 : State := { s with pc := 0x1f00c58#64, regs := r3, vregs := v4, fpsr := f8 }
  obtain ⟨f9, t9⟩ := step_fmul64 (s := s9) (pc := 0x1f00c58#64) (next := 0x1f00c5c#64) (d := 5#5) (n := 5#5) (m := 9#5) rfl (by decide) hrun (memDR_opt' 0x1f00c58#64) hload i9
    (by simp only [State.readVReg64, State.readVReg128, s9, v4, v3, v2, v1, vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 4#5), vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 7#5), vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 6#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, s9, v4, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 4#5)]; exact hs8_9) (rfl : fpMul64 u1 a = ua1)
  let v5 := v4.write 5#5 (ua1.zeroExtend 128); let s10 : State := { s with pc := 0x1f00c5c#64, regs := r3, vregs := v5, fpsr := f9 }
  obtain ⟨f10, t10⟩ := step_fmul64 (s := s10) (pc := 0x1f00c5c#64) (next := 0x1f00c60#64) (d := 6#5) (n := 6#5) (m := 9#5) rfl (by decide) hrun (memDR_opt' 0x1f00c5c#64) hload i10
    (by simp only [State.readVReg64, State.readVReg128, s10, v5, v4, v3, v2, vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 4#5), vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 7#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, s10, v5, v4, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 4#5)]; exact hs8_9) (rfl : fpMul64 u2 a = ua2)
  let v6 := v5.write 6#5 (ua2.zeroExtend 128); let s11 : State := { s with pc := 0x1f00c60#64, regs := r3, vregs := v6, fpsr := f10 }
  obtain ⟨f11, t11⟩ := step_fmul64 (s := s11) (pc := 0x1f00c60#64) (next := 0x1f00c64#64) (d := 7#5) (n := 7#5) (m := 9#5) rfl (by decide) hrun (memDR_opt' 0x1f00c60#64) hload i11
    (by simp only [State.readVReg64, State.readVReg128, s11, v6, v5, v4, v3, vread64_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 4#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, s11, v6, v5, v4, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 4#5)]; exact hs8_9) (rfl : fpMul64 u3 a = ua3)
  let v7 := v6.write 7#5 (ua3.zeroExtend 128); let s12 : State := { s with pc := 0x1f00c64#64, regs := r3, vregs := v7, fpsr := f11 }
  refine ⟨s12, Core.Steps.trans t0 (Core.Steps.trans t1 (Core.Steps.trans t2 (Core.Steps.trans t3 (Core.Steps.trans t4 (Core.Steps.trans t5 (Core.Steps.trans t6 (Core.Steps.trans t7 (Core.Steps.trans t8 (Core.Steps.trans t9 (Core.Steps.trans t10 t11)))))))))),
    rfl, hrun, rfl, rfl,
    fun j h0' h1' h2' h3' => by simp [s12, r3, r2, r1, r0, read_write_ne _ h3', read_write_ne _ h2', read_write_ne _ h1', read_write_ne _ h0'],
    by simp [s12, r3, r2, r1, r0, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5), read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5), read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5)],
    by simp [s12, r3, r2, r1, read_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5), read_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5)],
    by simp [s12, r3, r2, read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5)],
    by simp [s12, r3],
    fun v h4' h5' h6' h7' => by simp only [State.readVReg64, State.readVReg128, s12, v7, v6, v5, v4, v3, v2, v1, v0, vread64_write_ne _ h7', vread64_write_ne _ h6', vread64_write_ne _ h5', vread64_write_ne _ h4'],
    by simp only [State.readVReg64, State.readVReg128, s12, v7, v6, v5, v4, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 7#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 5#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s12, v7, v6, v5, vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 7#5), vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 6#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s12, v7, v6, vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 7#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s12, v7, vread64_write_eq]; rfl⟩

/-- `0x1f00c64..0x1f00c84`: compute `tv_c = beta_c * ua_c` and store `tmp[c*q + k + 1]`. -/
private theorem opt_fwd_p1b {Z : Word → Prop} {x22 x23 : Word} {p : DirectPtrs} {q k : Nat} {s : State}
    (hk : k + 1 < q) (hpc : s.pc = 0x1f00c64#64) (hrun : s.status = .Running) (hload : solveDirectOptCode.LoadedA s.mem)
    (hfm : DirectFastMemOk Z x22 x23 p (4 * q) s.mem)
    (h0 : s.regs.read 0#5 = off8 (k + 1)) (h1 : s.regs.read 1#5 = off8 (q + k + 1))
    (h2 : s.regs.read 2#5 = off8 (2 * q + k + 1)) (h3 : s.regs.read 3#5 = off8 (3 * q + k + 1))
    (h8 : s.regs.read 8#5 = p.tmp)
    (b0 b1 b2 b3 ua0 ua1 ua2 ua3 : Word)
    (hb0 : s.readVReg64 16#5 = b0) (hb1 : s.readVReg64 17#5 = b1) (hb2 : s.readVReg64 18#5 = b2) (hb3 : s.readVReg64 19#5 = b3)
    (hu0 : s.readVReg64 4#5 = ua0) (hu1 : s.readVReg64 5#5 = ua1) (hu2 : s.readVReg64 6#5 = ua2) (hu3 : s.readVReg64 7#5 = ua3) :
    let tv0 := fpMul64 b0 ua0; let tv1 := fpMul64 b1 ua1; let tv2 := fpMul64 b2 ua2; let tv3 := fpMul64 b3 ua3
    let m1 := s.mem.write64 (p.tmp + off8 (k + 1)) tv0
    let m2 := m1.write64 (p.tmp + off8 (q + k + 1)) tv1
    let m3 := m2.write64 (p.tmp + off8 (2 * q + k + 1)) tv2
    let m4 := m3.write64 (p.tmp + off8 (3 * q + k + 1)) tv3
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.pc = 0x1f00c84#64 ∧ s'.status = .Running ∧
      s'.mem = m4 ∧ s'.sp = s.sp ∧ s'.regs = s.regs ∧
      (∀ v : BitVec 5, v ≠ 16#5 → v ≠ 17#5 → v ≠ 18#5 → v ≠ 19#5 → s'.readVReg64 v = s.readVReg64 v) ∧
      s'.readVReg64 16#5 = tv0 ∧ s'.readVReg64 17#5 = tv1 ∧ s'.readVReg64 18#5 = tv2 ∧ s'.readVReg64 19#5 = tv3 := by
  have i0 : (solveDirectOptCode.fetch 0x1f00c64#64).bind Arm64.decode = some (.fpDataProc2 1#2 4#5 0#4 16#5 16#5) := rfl
  have i1 : (solveDirectOptCode.fetch 0x1f00c68#64).bind Arm64.decode = some (.fpDataProc2 1#2 5#5 0#4 17#5 17#5) := rfl
  have i2 : (solveDirectOptCode.fetch 0x1f00c6c#64).bind Arm64.decode = some (.fpDataProc2 1#2 6#5 0#4 18#5 18#5) := rfl
  have i3 : (solveDirectOptCode.fetch 0x1f00c70#64).bind Arm64.decode = some (.fpDataProc2 1#2 7#5 0#4 19#5 19#5) := rfl
  have i4 : (solveDirectOptCode.fetch 0x1f00c74#64).bind Arm64.decode = some (.strSimd .D64 16#5 (.RegOffset (.gpr 8#5) (.gpr 0#5) .UXTX 0)) := rfl
  have i5 : (solveDirectOptCode.fetch 0x1f00c78#64).bind Arm64.decode = some (.strSimd .D64 17#5 (.RegOffset (.gpr 8#5) (.gpr 1#5) .UXTX 0)) := rfl
  have i6 : (solveDirectOptCode.fetch 0x1f00c7c#64).bind Arm64.decode = some (.strSimd .D64 18#5 (.RegOffset (.gpr 8#5) (.gpr 2#5) .UXTX 0)) := rfl
  have i7 : (solveDirectOptCode.fetch 0x1f00c80#64).bind Arm64.decode = some (.strSimd .D64 19#5 (.RegOffset (.gpr 8#5) (.gpr 3#5) .UXTX 0)) := rfl
  let tv0 := fpMul64 b0 ua0; let tv1 := fpMul64 b1 ua1; let tv2 := fpMul64 b2 ua2; let tv3 := fpMul64 b3 ua3
  obtain ⟨f0, t0⟩ := step_fmul64 (s := s) (pc := 0x1f00c64#64) (next := 0x1f00c68#64) (d := 16#5) (n := 16#5) (m := 4#5) hpc (by decide) hrun (memDR_opt' 0x1f00c64#64) hload i0 hb0 hu0 (rfl : fpMul64 b0 ua0 = tv0)
  let v0 := s.vregs.write 16#5 (tv0.zeroExtend 128); let s1 : State := { s with pc := 0x1f00c68#64, vregs := v0, fpsr := f0 }
  obtain ⟨f1, t1⟩ := step_fmul64 (s := s1) (pc := 0x1f00c68#64) (next := 0x1f00c6c#64) (d := 17#5) (n := 17#5) (m := 5#5) rfl (by decide) hrun (memDR_opt' 0x1f00c68#64) hload i1
    (by simp only [State.readVReg64, State.readVReg128, s1, v0, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 16#5)]; exact hb1)
    (by simp only [State.readVReg64, State.readVReg128, s1, v0, vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 16#5)]; exact hu1) (rfl : fpMul64 b1 ua1 = tv1)
  let v1 := v0.write 17#5 (tv1.zeroExtend 128); let s2 : State := { s with pc := 0x1f00c6c#64, vregs := v1, fpsr := f1 }
  obtain ⟨f2, t2⟩ := step_fmul64 (s := s2) (pc := 0x1f00c6c#64) (next := 0x1f00c70#64) (d := 18#5) (n := 18#5) (m := 6#5) rfl (by decide) hrun (memDR_opt' 0x1f00c6c#64) hload i2
    (by simp only [State.readVReg64, State.readVReg128, s2, v1, v0, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 16#5)]; exact hb2)
    (by simp only [State.readVReg64, State.readVReg128, s2, v1, v0, vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 16#5)]; exact hu2) (rfl : fpMul64 b2 ua2 = tv2)
  let v2 := v1.write 18#5 (tv2.zeroExtend 128); let s3 : State := { s with pc := 0x1f00c70#64, vregs := v2, fpsr := f2 }
  obtain ⟨f3, t3⟩ := step_fmul64 (s := s3) (pc := 0x1f00c70#64) (next := 0x1f00c74#64) (d := 19#5) (n := 19#5) (m := 7#5) rfl (by decide) hrun (memDR_opt' 0x1f00c70#64) hload i3
    (by simp only [State.readVReg64, State.readVReg128, s3, v2, v1, v0, vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 16#5)]; exact hb3)
    (by simp only [State.readVReg64, State.readVReg128, s3, v2, v1, v0, vread64_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 16#5)]; exact hu3) (rfl : fpMul64 b3 ua3 = tv3)
  let v3 := v2.write 19#5 (tv3.zeroExtend 128); let s4 : State := { s with pc := 0x1f00c74#64, vregs := v3, fpsr := f3 }
  have hv16 : s4.readVReg64 16#5 = tv0 := by simp only [State.readVReg64, State.readVReg128, s4, v3, v2, v1, v0, vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 17#5), vread64_write_eq]
  have hv17 : s4.readVReg64 17#5 = tv1 := by simp only [State.readVReg64, State.readVReg128, s4, v3, v2, v1, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 18#5), vread64_write_eq]
  have hv18 : s4.readVReg64 18#5 = tv2 := by simp only [State.readVReg64, State.readVReg128, s4, v3, v2, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 19#5), vread64_write_eq]
  have hv19 : s4.readVReg64 19#5 = tv3 := by simp only [State.readVReg64, State.readVReg128, s4, v3, vread64_write_eq]
  have t4 := step_strD_reg (s := s4) (pc := 0x1f00c74#64) (next := 0x1f00c78#64) (t := 16#5) (n := 8#5) (m := 0#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00c74#64) hload i4 (by rw [h8, h0]) (hfm.wrTmp (k + 1) (by omega) (by omega)) hv16
  let m1 := s.mem.write64 (p.tmp + off8 (k + 1)) tv0
  have hload1 : solveDirectOptCode.LoadedA m1 := loadedA_write64 hload (hfm.wrTmp (k + 1) (by omega) (by omega))
  have hfm1 := hfm.writeTmp (show k + 1 < 4 * q by omega) tv0
  let s5 : State := { s with pc := 0x1f00c78#64, mem := m1, vregs := v3, fpsr := f3 }
  have t5 := step_strD_reg (s := s5) (pc := 0x1f00c78#64) (next := 0x1f00c7c#64) (t := 17#5) (n := 8#5) (m := 1#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00c78#64) hload1 i5 (by rw [h8, h1]) (hfm1.wrTmp (q + k + 1) (by omega) (by omega)) hv17
  let m2 := m1.write64 (p.tmp + off8 (q + k + 1)) tv1
  have hload2 : solveDirectOptCode.LoadedA m2 := loadedA_write64 hload1 (hfm1.wrTmp (q + k + 1) (by omega) (by omega))
  have hfm2 := hfm1.writeTmp (show q + k + 1 < 4 * q by omega) tv1
  let s6 : State := { s with pc := 0x1f00c7c#64, mem := m2, vregs := v3, fpsr := f3 }
  have t6 := step_strD_reg (s := s6) (pc := 0x1f00c7c#64) (next := 0x1f00c80#64) (t := 18#5) (n := 8#5) (m := 2#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00c7c#64) hload2 i6 (by rw [h8, h2]) (hfm2.wrTmp (2 * q + k + 1) (by omega) (by omega)) hv18
  let m3 := m2.write64 (p.tmp + off8 (2 * q + k + 1)) tv2
  have hload3 : solveDirectOptCode.LoadedA m3 := loadedA_write64 hload2 (hfm2.wrTmp (2 * q + k + 1) (by omega) (by omega))
  have hfm3 := hfm2.writeTmp (show 2 * q + k + 1 < 4 * q by omega) tv2
  let s7 : State := { s with pc := 0x1f00c80#64, mem := m3, vregs := v3, fpsr := f3 }
  have t7 := step_strD_reg (s := s7) (pc := 0x1f00c80#64) (next := 0x1f00c84#64) (t := 19#5) (n := 8#5) (m := 3#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00c80#64) hload3 i7 (by rw [h8, h3]) (hfm3.wrTmp (3 * q + k + 1) (by omega) (by omega)) hv19
  let m4 := m3.write64 (p.tmp + off8 (3 * q + k + 1)) tv3
  let s8 : State := { s with pc := 0x1f00c84#64, mem := m4, vregs := v3, fpsr := f3 }
  exact ⟨s8, Core.Steps.trans t0 (Core.Steps.trans t1 (Core.Steps.trans t2 (Core.Steps.trans t3 (Core.Steps.trans t4 (Core.Steps.trans t5 (Core.Steps.trans t6 t7)))))),
    rfl, hrun, rfl, rfl, rfl,
    fun v h16 h17 h18 h19 => by simp only [State.readVReg64, State.readVReg128, s8, v3, v2, v1, v0, vread64_write_ne _ h19, vread64_write_ne _ h18, vread64_write_ne _ h17, vread64_write_ne _ h16],
    hv16, hv17, hv18, hv19⟩

/-- `0x1f00c84..0x1f00cc4`: load `d[c*q+k+1]`, `l[c*q+k+1]`, compute `sub_c` and `denom_c`. -/
private theorem opt_fwd_p2 {Z : Word → Prop} {x22 x23 : Word} {p : DirectPtrs} {q k : Nat} {s : State}
    (hk : k + 1 < q) (hpc : s.pc = 0x1f00c84#64) (hrun : s.status = .Running) (hload : solveDirectOptCode.LoadedA s.mem)
    (hfm : DirectFastMemOk Z x22 x23 p (4 * q) s.mem)
    (h0 : s.regs.read 0#5 = off8 (k + 1)) (h1 : s.regs.read 1#5 = off8 (q + k + 1))
    (h2 : s.regs.read 2#5 = off8 (2 * q + k + 1)) (h3 : s.regs.read 3#5 = off8 (3 * q + k + 1))
    (h25 : s.regs.read 25#5 = p.l) (h26 : s.regs.read 26#5 = p.d)
    (a b tv0 tv1 tv2 tv3 d0 d1 d2 d3 l0 l1 l2 l3 : Word)
    (ha : s.readVReg64 9#5 = a) (hb : s.readVReg64 8#5 = b)
    (ht0 : s.readVReg64 16#5 = tv0) (ht1 : s.readVReg64 17#5 = tv1)
    (ht2 : s.readVReg64 18#5 = tv2) (ht3 : s.readVReg64 19#5 = tv3)
    (hd0 : s.mem.read64 (p.d + off8 (k + 1)) = d0) (hd1 : s.mem.read64 (p.d + off8 (q + k + 1)) = d1)
    (hd2 : s.mem.read64 (p.d + off8 (2 * q + k + 1)) = d2) (hd3 : s.mem.read64 (p.d + off8 (3 * q + k + 1)) = d3)
    (hl0 : s.mem.read64 (p.l + off8 (k + 1)) = l0) (hl1 : s.mem.read64 (p.l + off8 (q + k + 1)) = l1)
    (hl2 : s.mem.read64 (p.l + off8 (2 * q + k + 1)) = l2) (hl3 : s.mem.read64 (p.l + off8 (3 * q + k + 1)) = l3) :
    let sub0 : Word := (fp3Op fpFormat64 false true tv0 l0 d0).1
    let sub1 : Word := (fp3Op fpFormat64 false true tv1 l1 d1).1
    let sub2 : Word := (fp3Op fpFormat64 false true tv2 l2 d2).1
    let sub3 : Word := (fp3Op fpFormat64 false true tv3 l3 d3).1
    let dn0 : Word := (fp3Op fpFormat64 false false a sub0 b).1
    let dn1 : Word := (fp3Op fpFormat64 false false a sub1 b).1
    let dn2 : Word := (fp3Op fpFormat64 false false a sub2 b).1
    let dn3 : Word := (fp3Op fpFormat64 false false a sub3 b).1
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.pc = 0x1f00cc4#64 ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.regs = s.regs ∧
      (∀ v : BitVec 5, v ≠ 16#5 → v ≠ 17#5 → v ≠ 18#5 → v ≠ 19#5 → v ≠ 24#5 → v ≠ 25#5 → v ≠ 26#5 → v ≠ 27#5 → v ≠ 28#5 → v ≠ 29#5 → v ≠ 30#5 → v ≠ 31#5 → s'.readVReg64 v = s.readVReg64 v) ∧
      s'.readVReg64 16#5 = dn0 ∧ s'.readVReg64 17#5 = dn1 ∧ s'.readVReg64 18#5 = dn2 ∧ s'.readVReg64 19#5 = dn3 ∧
      s'.readVReg64 28#5 = l0 ∧ s'.readVReg64 29#5 = l1 ∧ s'.readVReg64 30#5 = l2 ∧ s'.readVReg64 31#5 = l3 := by
  have i0 : (solveDirectOptCode.fetch 0x1f00c84#64).bind Arm64.decode = some (.ldrSimd .D64 24#5 (.RegOffset (.gpr 26#5) (.gpr 0#5) .UXTX 0)) := rfl
  have i1 : (solveDirectOptCode.fetch 0x1f00c88#64).bind Arm64.decode = some (.ldrSimd .D64 25#5 (.RegOffset (.gpr 26#5) (.gpr 1#5) .UXTX 0)) := rfl
  have i2 : (solveDirectOptCode.fetch 0x1f00c8c#64).bind Arm64.decode = some (.ldrSimd .D64 26#5 (.RegOffset (.gpr 26#5) (.gpr 2#5) .UXTX 0)) := rfl
  have i3 : (solveDirectOptCode.fetch 0x1f00c90#64).bind Arm64.decode = some (.ldrSimd .D64 27#5 (.RegOffset (.gpr 26#5) (.gpr 3#5) .UXTX 0)) := rfl
  have i4 : (solveDirectOptCode.fetch 0x1f00c94#64).bind Arm64.decode = some (.ldrSimd .D64 28#5 (.RegOffset (.gpr 25#5) (.gpr 0#5) .UXTX 0)) := rfl
  have i5 : (solveDirectOptCode.fetch 0x1f00c98#64).bind Arm64.decode = some (.ldrSimd .D64 29#5 (.RegOffset (.gpr 25#5) (.gpr 1#5) .UXTX 0)) := rfl
  have i6 : (solveDirectOptCode.fetch 0x1f00c9c#64).bind Arm64.decode = some (.ldrSimd .D64 30#5 (.RegOffset (.gpr 25#5) (.gpr 2#5) .UXTX 0)) := rfl
  have i7 : (solveDirectOptCode.fetch 0x1f00ca0#64).bind Arm64.decode = some (.ldrSimd .D64 31#5 (.RegOffset (.gpr 25#5) (.gpr 3#5) .UXTX 0)) := rfl
  have i8 : (solveDirectOptCode.fetch 0x1f00ca4#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 28#5 true 24#5 16#5 16#5) := rfl
  have i9 : (solveDirectOptCode.fetch 0x1f00ca8#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 29#5 true 25#5 17#5 17#5) := rfl
  have i10 : (solveDirectOptCode.fetch 0x1f00cac#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 30#5 true 26#5 18#5 18#5) := rfl
  have i11 : (solveDirectOptCode.fetch 0x1f00cb0#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 31#5 true 27#5 19#5 19#5) := rfl
  have i12 : (solveDirectOptCode.fetch 0x1f00cb4#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 16#5 false 8#5 9#5 16#5) := rfl
  have i13 : (solveDirectOptCode.fetch 0x1f00cb8#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 17#5 false 8#5 9#5 17#5) := rfl
  have i14 : (solveDirectOptCode.fetch 0x1f00cbc#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 18#5 false 8#5 9#5 18#5) := rfl
  have i15 : (solveDirectOptCode.fetch 0x1f00cc0#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 19#5 false 8#5 9#5 19#5) := rfl
  let sub0 : Word := (fp3Op fpFormat64 false true tv0 l0 d0).1
  let sub1 : Word := (fp3Op fpFormat64 false true tv1 l1 d1).1
  let sub2 : Word := (fp3Op fpFormat64 false true tv2 l2 d2).1
  let sub3 : Word := (fp3Op fpFormat64 false true tv3 l3 d3).1
  let dn0 : Word := (fp3Op fpFormat64 false false a sub0 b).1
  let dn1 : Word := (fp3Op fpFormat64 false false a sub1 b).1
  let dn2 : Word := (fp3Op fpFormat64 false false a sub2 b).1
  let dn3 : Word := (fp3Op fpFormat64 false false a sub3 b).1
  have t0 := step_ldrD_reg (s := s) (pc := 0x1f00c84#64) (next := 0x1f00c88#64) (t := 24#5) (n := 26#5) (m := 0#5) (by decide) (by decide) hpc (by decide) hrun (memDR_opt' 0x1f00c84#64) hload i0 (by rw [h26, h0]) (hfm.rdD (k + 1) (by omega)) hd0
  let v0 := s.vregs.write 24#5 (d0.zeroExtend 128); let s1 : State := { s with pc := 0x1f00c88#64, vregs := v0 }
  have t1 := step_ldrD_reg (s := s1) (pc := 0x1f00c88#64) (next := 0x1f00c8c#64) (t := 25#5) (n := 26#5) (m := 1#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00c88#64) hload i1 (by rw [h26, h1]) (hfm.rdD (q + k + 1) (by omega)) hd1
  let v1 := v0.write 25#5 (d1.zeroExtend 128); let s2 : State := { s with pc := 0x1f00c8c#64, vregs := v1 }
  have t2 := step_ldrD_reg (s := s2) (pc := 0x1f00c8c#64) (next := 0x1f00c90#64) (t := 26#5) (n := 26#5) (m := 2#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00c8c#64) hload i2 (by rw [h26, h2]) (hfm.rdD (2 * q + k + 1) (by omega)) hd2
  let v2 := v1.write 26#5 (d2.zeroExtend 128); let s3 : State := { s with pc := 0x1f00c90#64, vregs := v2 }
  have t3 := step_ldrD_reg (s := s3) (pc := 0x1f00c90#64) (next := 0x1f00c94#64) (t := 27#5) (n := 26#5) (m := 3#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00c90#64) hload i3 (by rw [h26, h3]) (hfm.rdD (3 * q + k + 1) (by omega)) hd3
  let v3 := v2.write 27#5 (d3.zeroExtend 128); let s4 : State := { s with pc := 0x1f00c94#64, vregs := v3 }
  have t4 := step_ldrD_reg (s := s4) (pc := 0x1f00c94#64) (next := 0x1f00c98#64) (t := 28#5) (n := 25#5) (m := 0#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00c94#64) hload i4 (by rw [h25, h0]) (hfm.rdL (k + 1) (by omega)) hl0
  let v4 := v3.write 28#5 (l0.zeroExtend 128); let s5 : State := { s with pc := 0x1f00c98#64, vregs := v4 }
  have t5 := step_ldrD_reg (s := s5) (pc := 0x1f00c98#64) (next := 0x1f00c9c#64) (t := 29#5) (n := 25#5) (m := 1#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00c98#64) hload i5 (by rw [h25, h1]) (hfm.rdL (q + k + 1) (by omega)) hl1
  let v5 := v4.write 29#5 (l1.zeroExtend 128); let s6 : State := { s with pc := 0x1f00c9c#64, vregs := v5 }
  have t6 := step_ldrD_reg (s := s6) (pc := 0x1f00c9c#64) (next := 0x1f00ca0#64) (t := 30#5) (n := 25#5) (m := 2#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00c9c#64) hload i6 (by rw [h25, h2]) (hfm.rdL (2 * q + k + 1) (by omega)) hl2
  let v6 := v5.write 30#5 (l2.zeroExtend 128); let s7 : State := { s with pc := 0x1f00ca0#64, vregs := v6 }
  have t7 := step_ldrD_reg (s := s7) (pc := 0x1f00ca0#64) (next := 0x1f00ca4#64) (t := 31#5) (n := 25#5) (m := 3#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00ca0#64) hload i7 (by rw [h25, h3]) (hfm.rdL (3 * q + k + 1) (by omega)) hl3
  let v7 := v6.write 31#5 (l3.zeroExtend 128); let s8 : State := { s with pc := 0x1f00ca4#64, vregs := v7 }
  have hkeep8 : ∀ v : BitVec 5, v.toNat < 24 → s8.readVReg64 v = s.readVReg64 v := fun v hv => by
    have hne : ∀ r : BitVec 5, 24 ≤ r.toNat → v ≠ r := fun r hr heq => by subst heq; omega
    simp only [State.readVReg64, State.readVReg128, s8, v7, v6, v5, v4, v3, v2, v1, v0,
      vread64_write_ne _ (hne 31#5 (by decide)), vread64_write_ne _ (hne 30#5 (by decide)),
      vread64_write_ne _ (hne 29#5 (by decide)), vread64_write_ne _ (hne 28#5 (by decide)),
      vread64_write_ne _ (hne 27#5 (by decide)), vread64_write_ne _ (hne 26#5 (by decide)),
      vread64_write_ne _ (hne 25#5 (by decide)), vread64_write_ne _ (hne 24#5 (by decide))]
  obtain ⟨f8, t8⟩ := step_fmsub64 (s := s8) (pc := 0x1f00ca4#64) (next := 0x1f00ca8#64) (d := 16#5) (n := 16#5) (m := 28#5) (a := 24#5) rfl (by decide) hrun (memDR_opt' 0x1f00ca4#64) hload i8
    ((hkeep8 16#5 (by decide)).trans ht0)
    (by simp only [State.readVReg64, State.readVReg128, s8, v7, v6, v5, v4, vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 29#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, s8, v7, v6, v5, v4, v3, v2, v1, v0, vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 28#5), vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 27#5), vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 26#5), vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 25#5), vread64_write_eq]) (rfl : (fp3Op fpFormat64 false true tv0 l0 d0).1 = sub0)
  let v8 := v7.write 16#5 (sub0.zeroExtend 128); let s9 : State := { s with pc := 0x1f00ca8#64, vregs := v8, fpsr := f8 }
  obtain ⟨f9, t9⟩ := step_fmsub64 (s := s9) (pc := 0x1f00ca8#64) (next := 0x1f00cac#64) (d := 17#5) (n := 17#5) (m := 29#5) (a := 25#5) rfl (by decide) hrun (memDR_opt' 0x1f00ca8#64) hload i9
    (by simp only [State.readVReg64, State.readVReg128, s9, v8, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 16#5)]; exact (hkeep8 17#5 (by decide)).trans ht1)
    (by simp only [State.readVReg64, State.readVReg128, s9, v8, v7, v6, v5, vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 16#5), vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 30#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, s9, v8, v7, v6, v5, v4, v3, v2, v1, vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 16#5), vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 28#5), vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 27#5), vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 26#5), vread64_write_eq]) (rfl : (fp3Op fpFormat64 false true tv1 l1 d1).1 = sub1)
  let v9 := v8.write 17#5 (sub1.zeroExtend 128); let s10 : State := { s with pc := 0x1f00cac#64, vregs := v9, fpsr := f9 }
  obtain ⟨f10, t10⟩ := step_fmsub64 (s := s10) (pc := 0x1f00cac#64) (next := 0x1f00cb0#64) (d := 18#5) (n := 18#5) (m := 30#5) (a := 26#5) rfl (by decide) hrun (memDR_opt' 0x1f00cac#64) hload i10
    (by simp only [State.readVReg64, State.readVReg128, s10, v9, v8, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 16#5)]; exact (hkeep8 18#5 (by decide)).trans ht2)
    (by simp only [State.readVReg64, State.readVReg128, s10, v9, v8, v7, v6, vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 16#5), vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 31#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, s10, v9, v8, v7, v6, v5, v4, v3, v2, vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 16#5), vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 28#5), vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 27#5), vread64_write_eq]) (rfl : (fp3Op fpFormat64 false true tv2 l2 d2).1 = sub2)
  let v10 := v9.write 18#5 (sub2.zeroExtend 128); let s11 : State := { s with pc := 0x1f00cb0#64, vregs := v10, fpsr := f10 }
  obtain ⟨f11, t11⟩ := step_fmsub64 (s := s11) (pc := 0x1f00cb0#64) (next := 0x1f00cb4#64) (d := 19#5) (n := 19#5) (m := 31#5) (a := 27#5) rfl (by decide) hrun (memDR_opt' 0x1f00cb0#64) hload i11
    (by simp only [State.readVReg64, State.readVReg128, s11, v10, v9, v8, vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 16#5)]; exact (hkeep8 19#5 (by decide)).trans ht3)
    (by simp only [State.readVReg64, State.readVReg128, s11, v10, v9, v8, v7, vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 16#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, s11, v10, v9, v8, v7, v6, v5, v4, v3, vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 16#5), vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 28#5), vread64_write_eq]) (rfl : (fp3Op fpFormat64 false true tv3 l3 d3).1 = sub3)
  let v11 := v10.write 19#5 (sub3.zeroExtend 128); let s12 : State := { s with pc := 0x1f00cb4#64, vregs := v11, fpsr := f11 }
  have hkeep12 : ∀ v : BitVec 5, v.toNat < 16 → s12.readVReg64 v = s.readVReg64 v := fun v hv => by
    have hne : ∀ r : BitVec 5, 16 ≤ r.toNat → v ≠ r := fun r hr heq => by subst heq; omega
    simp only [State.readVReg64, State.readVReg128, s12, v11, v10, v9, v8,
      vread64_write_ne _ (hne 19#5 (by decide)), vread64_write_ne _ (hne 18#5 (by decide)),
      vread64_write_ne _ (hne 17#5 (by decide)), vread64_write_ne _ (hne 16#5 (by decide))]
    exact hkeep8 v (by omega)
  obtain ⟨f12, t12⟩ := step_fmadd64 (s := s12) (pc := 0x1f00cb4#64) (next := 0x1f00cb8#64) (d := 16#5) (n := 9#5) (m := 16#5) (a := 8#5) rfl (by decide) hrun (memDR_opt' 0x1f00cb4#64) hload i12
    ((hkeep12 9#5 (by decide)).trans ha)
    (by simp only [State.readVReg64, State.readVReg128, s12, v11, v10, v9, v8, vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 17#5), vread64_write_eq])
    ((hkeep12 8#5 (by decide)).trans hb) (rfl : (fp3Op fpFormat64 false false a sub0 b).1 = dn0)
  let v12 := v11.write 16#5 (dn0.zeroExtend 128); let s13 : State := { s with pc := 0x1f00cb8#64, vregs := v12, fpsr := f12 }
  obtain ⟨f13, t13⟩ := step_fmadd64 (s := s13) (pc := 0x1f00cb8#64) (next := 0x1f00cbc#64) (d := 17#5) (n := 9#5) (m := 17#5) (a := 8#5) rfl (by decide) hrun (memDR_opt' 0x1f00cb8#64) hload i13
    (by simp only [State.readVReg64, State.readVReg128, s13, v12, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 16#5)]; exact (hkeep12 9#5 (by decide)).trans ha)
    (by simp only [State.readVReg64, State.readVReg128, s13, v12, v11, v10, v9, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 16#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 18#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, s13, v12, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5)]; exact (hkeep12 8#5 (by decide)).trans hb) (rfl : (fp3Op fpFormat64 false false a sub1 b).1 = dn1)
  let v13 := v12.write 17#5 (dn1.zeroExtend 128); let s14 : State := { s with pc := 0x1f00cbc#64, vregs := v13, fpsr := f13 }
  obtain ⟨f14, t14⟩ := step_fmadd64 (s := s14) (pc := 0x1f00cbc#64) (next := 0x1f00cc0#64) (d := 18#5) (n := 9#5) (m := 18#5) (a := 8#5) rfl (by decide) hrun (memDR_opt' 0x1f00cbc#64) hload i14
    (by simp only [State.readVReg64, State.readVReg128, s14, v13, v12, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 16#5)]; exact (hkeep12 9#5 (by decide)).trans ha)
    (by simp only [State.readVReg64, State.readVReg128, s14, v13, v12, v11, v10, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 16#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 19#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, s14, v13, v12, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5)]; exact (hkeep12 8#5 (by decide)).trans hb) (rfl : (fp3Op fpFormat64 false false a sub2 b).1 = dn2)
  let v14 := v13.write 18#5 (dn2.zeroExtend 128); let s15 : State := { s with pc := 0x1f00cc0#64, vregs := v14, fpsr := f14 }
  obtain ⟨f15, t15⟩ := step_fmadd64 (s := s15) (pc := 0x1f00cc0#64) (next := 0x1f00cc4#64) (d := 19#5) (n := 9#5) (m := 19#5) (a := 8#5) rfl (by decide) hrun (memDR_opt' 0x1f00cc0#64) hload i15
    (by simp only [State.readVReg64, State.readVReg128, s15, v14, v13, v12, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 16#5)]; exact (hkeep12 9#5 (by decide)).trans ha)
    (by simp only [State.readVReg64, State.readVReg128, s15, v14, v13, v12, v11, vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 16#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, s15, v14, v13, v12, vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5)]; exact (hkeep12 8#5 (by decide)).trans hb) (rfl : (fp3Op fpFormat64 false false a sub3 b).1 = dn3)
  let v15 := v14.write 19#5 (dn3.zeroExtend 128); let s16 : State := { s with pc := 0x1f00cc4#64, vregs := v15, fpsr := f15 }
  have hS1 := Core.Steps.trans t0 (Core.Steps.trans t1 (Core.Steps.trans t2 (Core.Steps.trans t3 (Core.Steps.trans t4 (Core.Steps.trans t5 (Core.Steps.trans t6 t7))))))
  have hS2 := Core.Steps.trans t8 (Core.Steps.trans t9 (Core.Steps.trans t10 (Core.Steps.trans t11 (Core.Steps.trans t12 (Core.Steps.trans t13 (Core.Steps.trans t14 t15))))))
  exact ⟨s16, Core.Steps.trans hS1 hS2, rfl, hrun, rfl, rfl, rfl,
    fun v h16 h17 h18 h19 h24 h25' h26' h27' h28 h29 h30 h31 => by
      simp only [State.readVReg64, State.readVReg128, s16, v15, v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, v0,
        vread64_write_ne _ h19, vread64_write_ne _ h18, vread64_write_ne _ h17, vread64_write_ne _ h16,
        vread64_write_ne _ h31, vread64_write_ne _ h30, vread64_write_ne _ h29, vread64_write_ne _ h28,
        vread64_write_ne _ h27', vread64_write_ne _ h26', vread64_write_ne _ h25', vread64_write_ne _ h24],
    by simp only [State.readVReg64, State.readVReg128, s16, v15, v14, v13, v12, vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 17#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s16, v15, v14, v13, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 18#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s16, v15, v14, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 19#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s16, v15, vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s16, v15, v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 16#5), vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 29#5), vread64_write_eq],
    by simp only [State.readVReg64, State.readVReg128, s16, v15, v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 16#5), vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 30#5), vread64_write_eq],
    by simp only [State.readVReg64, State.readVReg128, s16, v15, v14, v13, v12, v11, v10, v9, v8, v7, v6, vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 16#5), vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 31#5), vread64_write_eq],
    by simp only [State.readVReg64, State.readVReg128, s16, v15, v14, v13, v12, v11, v10, v9, v8, v7, vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 16#5), vread64_write_eq]⟩

/-- `0x1f00ce4..0x1f00d24`: `fdiv d16..d19`, load `r[c*q+k+1]`, compute `nl_c = l_c * (-a)` and `rhs_c = nl_c * prevR_c + r_c`. -/
private theorem opt_fwd_p3a {Z : Word → Prop} {x22 x23 : Word} {p : DirectPtrs} {q k : Nat} {s : State}
    (hk : k + 1 < q) (hpc : s.pc = 0x1f00ce4#64) (hrun : s.status = .Running) (hload : solveDirectOptCode.LoadedA s.mem)
    (hfm : DirectFastMemOk Z x22 x23 p (4 * q) s.mem)
    (h0 : s.regs.read 0#5 = off8 (k + 1)) (h1 : s.regs.read 1#5 = off8 (q + k + 1))
    (h2 : s.regs.read 2#5 = off8 (2 * q + k + 1)) (h3 : s.regs.read 3#5 = off8 (3 * q + k + 1))
    (h9 : s.regs.read 9#5 = p.r)
    (negA dn0 dn1 dn2 dn3 pr0 pr1 pr2 pr3 l0 l1 l2 l3 r0 r1 r2 r3 : Word)
    (hd0 : s.readVReg64 0#5 = one64) (hd2 : s.readVReg64 2#5 = negA)
    (h16 : s.readVReg64 16#5 = dn0) (h17 : s.readVReg64 17#5 = dn1)
    (h18 : s.readVReg64 18#5 = dn2) (h19 : s.readVReg64 19#5 = dn3)
    (h20 : s.readVReg64 20#5 = pr0) (h21 : s.readVReg64 21#5 = pr1)
    (h22 : s.readVReg64 22#5 = pr2) (h23 : s.readVReg64 23#5 = pr3)
    (h28 : s.readVReg64 28#5 = l0) (h29 : s.readVReg64 29#5 = l1)
    (h30 : s.readVReg64 30#5 = l2) (h31 : s.readVReg64 31#5 = l3)
    (hr0 : s.mem.read64 (p.r + off8 (k + 1)) = r0) (hr1 : s.mem.read64 (p.r + off8 (q + k + 1)) = r1)
    (hr2 : s.mem.read64 (p.r + off8 (2 * q + k + 1)) = r2) (hr3 : s.mem.read64 (p.r + off8 (3 * q + k + 1)) = r3) :
    let b0 := fpDiv64 one64 dn0; let b1 := fpDiv64 one64 dn1; let b2 := fpDiv64 one64 dn2; let b3 := fpDiv64 one64 dn3
    let rhs0 : Word := (fp3Op fpFormat64 false false (fpMul64 l0 negA) pr0 r0).1
    let rhs1 : Word := (fp3Op fpFormat64 false false (fpMul64 l1 negA) pr1 r1).1
    let rhs2 : Word := (fp3Op fpFormat64 false false (fpMul64 l2 negA) pr2 r2).1
    let rhs3 : Word := (fp3Op fpFormat64 false false (fpMul64 l3 negA) pr3 r3).1
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.pc = 0x1f00d24#64 ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.regs = s.regs ∧
      (∀ v : BitVec 5, v ≠ 16#5 → v ≠ 17#5 → v ≠ 18#5 → v ≠ 19#5 → v ≠ 24#5 → v ≠ 25#5 → v ≠ 26#5 → v ≠ 27#5 → v ≠ 28#5 → v ≠ 29#5 → v ≠ 30#5 → v ≠ 31#5 → s'.readVReg64 v = s.readVReg64 v) ∧
      s'.readVReg64 16#5 = b0 ∧ s'.readVReg64 17#5 = b1 ∧ s'.readVReg64 18#5 = b2 ∧ s'.readVReg64 19#5 = b3 ∧
      s'.readVReg64 28#5 = rhs0 ∧ s'.readVReg64 29#5 = rhs1 ∧ s'.readVReg64 30#5 = rhs2 ∧ s'.readVReg64 31#5 = rhs3 := by
  have i0 : (solveDirectOptCode.fetch 0x1f00ce4#64).bind Arm64.decode = some (.fpDataProc2 1#2 16#5 1#4 0#5 16#5) := rfl
  have i1 : (solveDirectOptCode.fetch 0x1f00ce8#64).bind Arm64.decode = some (.fpDataProc2 1#2 17#5 1#4 0#5 17#5) := rfl
  have i2 : (solveDirectOptCode.fetch 0x1f00cec#64).bind Arm64.decode = some (.fpDataProc2 1#2 18#5 1#4 0#5 18#5) := rfl
  have i3 : (solveDirectOptCode.fetch 0x1f00cf0#64).bind Arm64.decode = some (.fpDataProc2 1#2 19#5 1#4 0#5 19#5) := rfl
  have i4 : (solveDirectOptCode.fetch 0x1f00cf4#64).bind Arm64.decode = some (.ldrSimd .D64 24#5 (.RegOffset (.gpr 9#5) (.gpr 0#5) .UXTX 0)) := rfl
  have i5 : (solveDirectOptCode.fetch 0x1f00cf8#64).bind Arm64.decode = some (.ldrSimd .D64 25#5 (.RegOffset (.gpr 9#5) (.gpr 1#5) .UXTX 0)) := rfl
  have i6 : (solveDirectOptCode.fetch 0x1f00cfc#64).bind Arm64.decode = some (.ldrSimd .D64 26#5 (.RegOffset (.gpr 9#5) (.gpr 2#5) .UXTX 0)) := rfl
  have i7 : (solveDirectOptCode.fetch 0x1f00d00#64).bind Arm64.decode = some (.ldrSimd .D64 27#5 (.RegOffset (.gpr 9#5) (.gpr 3#5) .UXTX 0)) := rfl
  have i8 : (solveDirectOptCode.fetch 0x1f00d04#64).bind Arm64.decode = some (.fpDataProc2 1#2 2#5 0#4 28#5 28#5) := rfl
  have i9 : (solveDirectOptCode.fetch 0x1f00d08#64).bind Arm64.decode = some (.fpDataProc2 1#2 2#5 0#4 29#5 29#5) := rfl
  have i10 : (solveDirectOptCode.fetch 0x1f00d0c#64).bind Arm64.decode = some (.fpDataProc2 1#2 2#5 0#4 30#5 30#5) := rfl
  have i11 : (solveDirectOptCode.fetch 0x1f00d10#64).bind Arm64.decode = some (.fpDataProc2 1#2 2#5 0#4 31#5 31#5) := rfl
  have i12 : (solveDirectOptCode.fetch 0x1f00d14#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 20#5 false 24#5 28#5 28#5) := rfl
  have i13 : (solveDirectOptCode.fetch 0x1f00d18#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 21#5 false 25#5 29#5 29#5) := rfl
  have i14 : (solveDirectOptCode.fetch 0x1f00d1c#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 22#5 false 26#5 30#5 30#5) := rfl
  have i15 : (solveDirectOptCode.fetch 0x1f00d20#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 23#5 false 27#5 31#5 31#5) := rfl
  let b0 := fpDiv64 one64 dn0; let b1 := fpDiv64 one64 dn1; let b2 := fpDiv64 one64 dn2; let b3 := fpDiv64 one64 dn3
  let nl0 := fpMul64 l0 negA; let nl1 := fpMul64 l1 negA; let nl2 := fpMul64 l2 negA; let nl3 := fpMul64 l3 negA
  let rhs0 : Word := (fp3Op fpFormat64 false false nl0 pr0 r0).1
  let rhs1 : Word := (fp3Op fpFormat64 false false nl1 pr1 r1).1
  let rhs2 : Word := (fp3Op fpFormat64 false false nl2 pr2 r2).1
  let rhs3 : Word := (fp3Op fpFormat64 false false nl3 pr3 r3).1
  obtain ⟨f0, t0⟩ := step_fdiv64 (s := s) (pc := 0x1f00ce4#64) (next := 0x1f00ce8#64) (d := 16#5) (n := 0#5) (m := 16#5) hpc (by decide) hrun (memDR_opt' 0x1f00ce4#64) hload i0 hd0 h16 (rfl : fpDiv64 one64 dn0 = b0)
  let v0 := s.vregs.write 16#5 (b0.zeroExtend 128); let s1 : State := { s with pc := 0x1f00ce8#64, vregs := v0, fpsr := f0 }
  obtain ⟨f1, t1⟩ := step_fdiv64 (s := s1) (pc := 0x1f00ce8#64) (next := 0x1f00cec#64) (d := 17#5) (n := 0#5) (m := 17#5) rfl (by decide) hrun (memDR_opt' 0x1f00ce8#64) hload i1
    (by simp only [State.readVReg64, State.readVReg128, s1, v0, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 16#5)]; exact hd0)
    (by simp only [State.readVReg64, State.readVReg128, s1, v0, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 16#5)]; exact h17) (rfl : fpDiv64 one64 dn1 = b1)
  let v1 := v0.write 17#5 (b1.zeroExtend 128); let s2 : State := { s with pc := 0x1f00cec#64, vregs := v1, fpsr := f1 }
  obtain ⟨f2, t2⟩ := step_fdiv64 (s := s2) (pc := 0x1f00cec#64) (next := 0x1f00cf0#64) (d := 18#5) (n := 0#5) (m := 18#5) rfl (by decide) hrun (memDR_opt' 0x1f00cec#64) hload i2
    (by simp only [State.readVReg64, State.readVReg128, s2, v1, v0, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 16#5)]; exact hd0)
    (by simp only [State.readVReg64, State.readVReg128, s2, v1, v0, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 16#5)]; exact h18) (rfl : fpDiv64 one64 dn2 = b2)
  let v2 := v1.write 18#5 (b2.zeroExtend 128); let s3 : State := { s with pc := 0x1f00cf0#64, vregs := v2, fpsr := f2 }
  obtain ⟨f3, t3⟩ := step_fdiv64 (s := s3) (pc := 0x1f00cf0#64) (next := 0x1f00cf4#64) (d := 19#5) (n := 0#5) (m := 19#5) rfl (by decide) hrun (memDR_opt' 0x1f00cf0#64) hload i3
    (by simp only [State.readVReg64, State.readVReg128, s3, v2, v1, v0, vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 16#5)]; exact hd0)
    (by simp only [State.readVReg64, State.readVReg128, s3, v2, v1, v0, vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 17#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 16#5)]; exact h19) (rfl : fpDiv64 one64 dn3 = b3)
  let v3 := v2.write 19#5 (b3.zeroExtend 128); let s4 : State := { s with pc := 0x1f00cf4#64, vregs := v3, fpsr := f3 }
  have t4 := step_ldrD_reg (s := s4) (pc := 0x1f00cf4#64) (next := 0x1f00cf8#64) (t := 24#5) (n := 9#5) (m := 0#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00cf4#64) hload i4 (by rw [h9, h0]) (hfm.rdR (k + 1) (by omega)) hr0
  let v4 := v3.write 24#5 (r0.zeroExtend 128); let s5 : State := { s with pc := 0x1f00cf8#64, vregs := v4, fpsr := f3 }
  have t5 := step_ldrD_reg (s := s5) (pc := 0x1f00cf8#64) (next := 0x1f00cfc#64) (t := 25#5) (n := 9#5) (m := 1#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00cf8#64) hload i5 (by rw [h9, h1]) (hfm.rdR (q + k + 1) (by omega)) hr1
  let v5 := v4.write 25#5 (r1.zeroExtend 128); let s6 : State := { s with pc := 0x1f00cfc#64, vregs := v5, fpsr := f3 }
  have t6 := step_ldrD_reg (s := s6) (pc := 0x1f00cfc#64) (next := 0x1f00d00#64) (t := 26#5) (n := 9#5) (m := 2#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00cfc#64) hload i6 (by rw [h9, h2]) (hfm.rdR (2 * q + k + 1) (by omega)) hr2
  let v6 := v5.write 26#5 (r2.zeroExtend 128); let s7 : State := { s with pc := 0x1f00d00#64, vregs := v6, fpsr := f3 }
  have t7 := step_ldrD_reg (s := s7) (pc := 0x1f00d00#64) (next := 0x1f00d04#64) (t := 27#5) (n := 9#5) (m := 3#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00d00#64) hload i7 (by rw [h9, h3]) (hfm.rdR (3 * q + k + 1) (by omega)) hr3
  let v7 := v6.write 27#5 (r3.zeroExtend 128); let s8 : State := { s with pc := 0x1f00d04#64, vregs := v7, fpsr := f3 }
  have hkeep8 : ∀ v : BitVec 5, v ≠ 16#5 → v ≠ 17#5 → v ≠ 18#5 → v ≠ 19#5 → v ≠ 24#5 → v ≠ 25#5 → v ≠ 26#5 → v ≠ 27#5 → s8.readVReg64 v = s.readVReg64 v :=
    fun v a1 a2 a3 a4 a5 a6 a7 a8 => by simp only [State.readVReg64, State.readVReg128, s8, v7, v6, v5, v4, v3, v2, v1, v0, vread64_write_ne _ a8, vread64_write_ne _ a7, vread64_write_ne _ a6, vread64_write_ne _ a5, vread64_write_ne _ a4, vread64_write_ne _ a3, vread64_write_ne _ a2, vread64_write_ne _ a1]
  have hs8_2 : s8.readVReg64 2#5 = negA := (hkeep8 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd2
  obtain ⟨f8, t8⟩ := step_fmul64 (s := s8) (pc := 0x1f00d04#64) (next := 0x1f00d08#64) (d := 28#5) (n := 28#5) (m := 2#5) rfl (by decide) hrun (memDR_opt' 0x1f00d04#64) hload i8
    ((hkeep8 28#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h28) hs8_2 (rfl : fpMul64 l0 negA = nl0)
  let v8 := v7.write 28#5 (nl0.zeroExtend 128); let s9 : State := { s with pc := 0x1f00d08#64, vregs := v8, fpsr := f8 }
  obtain ⟨f9, t9⟩ := step_fmul64 (s := s9) (pc := 0x1f00d08#64) (next := 0x1f00d0c#64) (d := 29#5) (n := 29#5) (m := 2#5) rfl (by decide) hrun (memDR_opt' 0x1f00d08#64) hload i9
    (by simp only [State.readVReg64, State.readVReg128, s9, v8, vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 28#5)]; exact (hkeep8 29#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h29)
    (by simp only [State.readVReg64, State.readVReg128, s9, v8, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 28#5)]; exact hs8_2) (rfl : fpMul64 l1 negA = nl1)
  let v9 := v8.write 29#5 (nl1.zeroExtend 128); let s10 : State := { s with pc := 0x1f00d0c#64, vregs := v9, fpsr := f9 }
  obtain ⟨f10, t10⟩ := step_fmul64 (s := s10) (pc := 0x1f00d0c#64) (next := 0x1f00d10#64) (d := 30#5) (n := 30#5) (m := 2#5) rfl (by decide) hrun (memDR_opt' 0x1f00d0c#64) hload i10
    (by simp only [State.readVReg64, State.readVReg128, s10, v9, v8, vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 28#5)]; exact (hkeep8 30#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h30)
    (by simp only [State.readVReg64, State.readVReg128, s10, v9, v8, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 28#5)]; exact hs8_2) (rfl : fpMul64 l2 negA = nl2)
  let v10 := v9.write 30#5 (nl2.zeroExtend 128); let s11 : State := { s with pc := 0x1f00d10#64, vregs := v10, fpsr := f10 }
  obtain ⟨f11, t11⟩ := step_fmul64 (s := s11) (pc := 0x1f00d10#64) (next := 0x1f00d14#64) (d := 31#5) (n := 31#5) (m := 2#5) rfl (by decide) hrun (memDR_opt' 0x1f00d10#64) hload i11
    (by simp only [State.readVReg64, State.readVReg128, s11, v10, v9, v8, vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 28#5)]; exact (hkeep8 31#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h31)
    (by simp only [State.readVReg64, State.readVReg128, s11, v10, v9, v8, vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 28#5)]; exact hs8_2) (rfl : fpMul64 l3 negA = nl3)
  let v11 := v10.write 31#5 (nl3.zeroExtend 128); let s12 : State := { s with pc := 0x1f00d14#64, vregs := v11, fpsr := f11 }
  have hkeep12 : ∀ v : BitVec 5, v.toNat < 28 → s12.readVReg64 v = s8.readVReg64 v := fun v hv => by
    have hne : ∀ r : BitVec 5, 28 ≤ r.toNat → v ≠ r := fun r hr heq => by subst heq; omega
    simp only [State.readVReg64, State.readVReg128, s12, s8, v11, v10, v9, v8,
      vread64_write_ne _ (hne 31#5 (by decide)), vread64_write_ne _ (hne 30#5 (by decide)),
      vread64_write_ne _ (hne 29#5 (by decide)), vread64_write_ne _ (hne 28#5 (by decide))]
  obtain ⟨f12, t12⟩ := step_fmadd64 (s := s12) (pc := 0x1f00d14#64) (next := 0x1f00d18#64) (d := 28#5) (n := 28#5) (m := 20#5) (a := 24#5) rfl (by decide) hrun (memDR_opt' 0x1f00d14#64) hload i12
    (by simp only [State.readVReg64, State.readVReg128, s12, v11, v10, v9, v8, vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 29#5), vread64_write_eq])
    ((hkeep12 20#5 (by decide)).trans ((hkeep8 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20))
    ((hkeep12 24#5 (by decide)).trans (by simp only [State.readVReg64, State.readVReg128, s8, v7, v6, v5, v4, vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 27#5), vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 26#5), vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 25#5), vread64_write_eq])) (rfl : (fp3Op fpFormat64 false false nl0 pr0 r0).1 = rhs0)
  let v12 := v11.write 28#5 (rhs0.zeroExtend 128); let s13 : State := { s with pc := 0x1f00d18#64, vregs := v12, fpsr := f12 }
  obtain ⟨f13, t13⟩ := step_fmadd64 (s := s13) (pc := 0x1f00d18#64) (next := 0x1f00d1c#64) (d := 29#5) (n := 29#5) (m := 21#5) (a := 25#5) rfl (by decide) hrun (memDR_opt' 0x1f00d18#64) hload i13
    (by simp only [State.readVReg64, State.readVReg128, s13, v12, v11, v10, v9, vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 28#5), vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 30#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, s13, v12, vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 28#5)]; exact (hkeep12 21#5 (by decide)).trans ((hkeep8 21#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h21))
    (by simp only [State.readVReg64, State.readVReg128, s13, v12, vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 28#5)]; exact (hkeep12 25#5 (by decide)).trans (by simp only [State.readVReg64, State.readVReg128, s8, v7, v6, v5, vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 27#5), vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 26#5), vread64_write_eq])) (rfl : (fp3Op fpFormat64 false false nl1 pr1 r1).1 = rhs1)
  let v13 := v12.write 29#5 (rhs1.zeroExtend 128); let s14 : State := { s with pc := 0x1f00d1c#64, vregs := v13, fpsr := f13 }
  obtain ⟨f14, t14⟩ := step_fmadd64 (s := s14) (pc := 0x1f00d1c#64) (next := 0x1f00d20#64) (d := 30#5) (n := 30#5) (m := 22#5) (a := 26#5) rfl (by decide) hrun (memDR_opt' 0x1f00d1c#64) hload i14
    (by simp only [State.readVReg64, State.readVReg128, s14, v13, v12, v11, v10, vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 28#5), vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 31#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, s14, v13, v12, vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 28#5)]; exact (hkeep12 22#5 (by decide)).trans ((hkeep8 22#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h22))
    (by simp only [State.readVReg64, State.readVReg128, s14, v13, v12, vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 28#5)]; exact (hkeep12 26#5 (by decide)).trans (by simp only [State.readVReg64, State.readVReg128, s8, v7, v6, vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 27#5), vread64_write_eq])) (rfl : (fp3Op fpFormat64 false false nl2 pr2 r2).1 = rhs2)
  let v14 := v13.write 30#5 (rhs2.zeroExtend 128); let s15 : State := { s with pc := 0x1f00d20#64, vregs := v14, fpsr := f14 }
  obtain ⟨f15, t15⟩ := step_fmadd64 (s := s15) (pc := 0x1f00d20#64) (next := 0x1f00d24#64) (d := 31#5) (n := 31#5) (m := 23#5) (a := 27#5) rfl (by decide) hrun (memDR_opt' 0x1f00d20#64) hload i15
    (by simp only [State.readVReg64, State.readVReg128, s15, v14, v13, v12, v11, vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 28#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, s15, v14, v13, v12, vread64_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 28#5)]; exact (hkeep12 23#5 (by decide)).trans ((hkeep8 23#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h23))
    (by simp only [State.readVReg64, State.readVReg128, s15, v14, v13, v12, vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 28#5)]; exact (hkeep12 27#5 (by decide)).trans (by simp only [State.readVReg64, State.readVReg128, s8, v7, vread64_write_eq])) (rfl : (fp3Op fpFormat64 false false nl3 pr3 r3).1 = rhs3)
  let v15 := v14.write 31#5 (rhs3.zeroExtend 128); let s16 : State := { s with pc := 0x1f00d24#64, vregs := v15, fpsr := f15 }
  have hS1 := Core.Steps.trans t0 (Core.Steps.trans t1 (Core.Steps.trans t2 (Core.Steps.trans t3 (Core.Steps.trans t4 (Core.Steps.trans t5 (Core.Steps.trans t6 t7))))))
  have hS2 := Core.Steps.trans t8 (Core.Steps.trans t9 (Core.Steps.trans t10 (Core.Steps.trans t11 (Core.Steps.trans t12 (Core.Steps.trans t13 (Core.Steps.trans t14 t15))))))
  exact ⟨s16, Core.Steps.trans hS1 hS2, rfl, hrun, rfl, rfl, rfl,
    fun v h16' h17' h18' h19' h24' h25' h26' h27' h28' h29' h30' h31' => by
      simp only [State.readVReg64, State.readVReg128, s16, v15, v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, v0,
        vread64_write_ne _ h31', vread64_write_ne _ h30', vread64_write_ne _ h29', vread64_write_ne _ h28',
        vread64_write_ne _ h27', vread64_write_ne _ h26', vread64_write_ne _ h25', vread64_write_ne _ h24',
        vread64_write_ne _ h19', vread64_write_ne _ h18', vread64_write_ne _ h17', vread64_write_ne _ h16'],
    by simp only [State.readVReg64, State.readVReg128, s16, v15, v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, v0, vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 28#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 27#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 26#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 25#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 24#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 18#5), vread64_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 17#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s16, v15, v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 28#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 27#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 26#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 25#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 24#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 19#5), vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 18#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s16, v15, v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 28#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 27#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 26#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 25#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 24#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 19#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s16, v15, v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 29#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 28#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 27#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 26#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 25#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 24#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s16, v15, v14, v13, v12, vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 30#5), vread64_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 29#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s16, v15, v14, v13, vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 31#5), vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 30#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s16, v15, v14, vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 31#5), vread64_write_eq]; rfl,
    by simp only [State.readVReg64, State.readVReg128, s16, v15, vread64_write_eq]; rfl⟩

/-- `0x1f00d24..0x1f00d4c`: `fmul d20..d23`, `str d20..d23` to `res[c*q+k+1]`, `cmp x0, x14; b.lo 0x1f00c34`. -/
private theorem opt_fwd_p3b {Z : Word → Prop} {x22 x23 : Word} {p : DirectPtrs} {q k : Nat} {s : State}
    (hk : k + 1 < q) (hq32 : 4 * q < 2 ^ 32) (hpc : s.pc = 0x1f00d24#64) (hrun : s.status = .Running)
    (hload : solveDirectOptCode.LoadedA s.mem) (hfm : DirectFastMemOk Z x22 x23 p (4 * q) s.mem)
    (h0 : s.regs.read 0#5 = off8 (k + 1)) (h1 : s.regs.read 1#5 = off8 (q + k + 1))
    (h2 : s.regs.read 2#5 = off8 (2 * q + k + 1)) (h3 : s.regs.read 3#5 = off8 (3 * q + k + 1))
    (h14 : s.regs.read 14#5 = off8 (q - 1)) (h19 : s.regs.read 19#5 = p.res)
    (b0 b1 b2 b3 rhs0 rhs1 rhs2 rhs3 : Word)
    (hb0 : s.readVReg64 16#5 = b0) (hb1 : s.readVReg64 17#5 = b1) (hb2 : s.readVReg64 18#5 = b2) (hb3 : s.readVReg64 19#5 = b3)
    (hr0 : s.readVReg64 28#5 = rhs0) (hr1 : s.readVReg64 29#5 = rhs1) (hr2 : s.readVReg64 30#5 = rhs2) (hr3 : s.readVReg64 31#5 = rhs3) :
    let y0 := fpMul64 b0 rhs0; let y1 := fpMul64 b1 rhs1; let y2 := fpMul64 b2 rhs2; let y3 := fpMul64 b3 rhs3
    let m1 := s.mem.write64 (p.res + off8 (k + 1)) y0
    let m2 := m1.write64 (p.res + off8 (q + k + 1)) y1
    let m3 := m2.write64 (p.res + off8 (2 * q + k + 1)) y2
    let m4 := m3.write64 (p.res + off8 (3 * q + k + 1)) y3
    ∃ s', Core.Steps HwS (InD DR) s s' ∧
      s'.pc = (if k + 1 < q - 1 then 0x1f00c34#64 else 0x1f00d4c#64) ∧ s'.status = .Running ∧
      s'.mem = m4 ∧ s'.sp = s.sp ∧ s'.regs = s.regs ∧
      (∀ v : BitVec 5, v ≠ 20#5 → v ≠ 21#5 → v ≠ 22#5 → v ≠ 23#5 → s'.readVReg64 v = s.readVReg64 v) ∧
      s'.readVReg64 20#5 = y0 ∧ s'.readVReg64 21#5 = y1 ∧ s'.readVReg64 22#5 = y2 ∧ s'.readVReg64 23#5 = y3 := by
  have i0 : (solveDirectOptCode.fetch 0x1f00d24#64).bind Arm64.decode = some (.fpDataProc2 1#2 28#5 0#4 16#5 20#5) := rfl
  have i1 : (solveDirectOptCode.fetch 0x1f00d28#64).bind Arm64.decode = some (.fpDataProc2 1#2 29#5 0#4 17#5 21#5) := rfl
  have i2 : (solveDirectOptCode.fetch 0x1f00d2c#64).bind Arm64.decode = some (.fpDataProc2 1#2 30#5 0#4 18#5 22#5) := rfl
  have i3 : (solveDirectOptCode.fetch 0x1f00d30#64).bind Arm64.decode = some (.fpDataProc2 1#2 31#5 0#4 19#5 23#5) := rfl
  have i4 : (solveDirectOptCode.fetch 0x1f00d34#64).bind Arm64.decode = some (.strSimd .D64 20#5 (.RegOffset (.gpr 19#5) (.gpr 0#5) .UXTX 0)) := rfl
  have i5 : (solveDirectOptCode.fetch 0x1f00d38#64).bind Arm64.decode = some (.strSimd .D64 21#5 (.RegOffset (.gpr 19#5) (.gpr 1#5) .UXTX 0)) := rfl
  have i6 : (solveDirectOptCode.fetch 0x1f00d3c#64).bind Arm64.decode = some (.strSimd .D64 22#5 (.RegOffset (.gpr 19#5) (.gpr 2#5) .UXTX 0)) := rfl
  have i7 : (solveDirectOptCode.fetch 0x1f00d40#64).bind Arm64.decode = some (.strSimd .D64 23#5 (.RegOffset (.gpr 19#5) (.gpr 3#5) .UXTX 0)) := rfl
  have i8 : (solveDirectOptCode.fetch 0x1f00d44#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 14#5) .LSL 0) := rfl
  have i9 : (solveDirectOptCode.fetch 0x1f00d48#64).bind Arm64.decode = some (.bCond .CC (0x1f00c34#64 - 0x1f00d48#64)) := rfl
  let y0 := fpMul64 b0 rhs0; let y1 := fpMul64 b1 rhs1; let y2 := fpMul64 b2 rhs2; let y3 := fpMul64 b3 rhs3
  obtain ⟨f0, t0⟩ := step_fmul64 (s := s) (pc := 0x1f00d24#64) (next := 0x1f00d28#64) (d := 20#5) (n := 16#5) (m := 28#5) hpc (by decide) hrun (memDR_opt' 0x1f00d24#64) hload i0 hb0 hr0 (rfl : fpMul64 b0 rhs0 = y0)
  let v0 := s.vregs.write 20#5 (y0.zeroExtend 128); let s1 : State := { s with pc := 0x1f00d28#64, vregs := v0, fpsr := f0 }
  obtain ⟨f1, t1⟩ := step_fmul64 (s := s1) (pc := 0x1f00d28#64) (next := 0x1f00d2c#64) (d := 21#5) (n := 17#5) (m := 29#5) rfl (by decide) hrun (memDR_opt' 0x1f00d28#64) hload i1
    (by simp only [State.readVReg64, State.readVReg128, s1, v0, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 20#5)]; exact hb1)
    (by simp only [State.readVReg64, State.readVReg128, s1, v0, vread64_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 20#5)]; exact hr1) (rfl : fpMul64 b1 rhs1 = y1)
  let v1 := v0.write 21#5 (y1.zeroExtend 128); let s2 : State := { s with pc := 0x1f00d2c#64, vregs := v1, fpsr := f1 }
  obtain ⟨f2, t2⟩ := step_fmul64 (s := s2) (pc := 0x1f00d2c#64) (next := 0x1f00d30#64) (d := 22#5) (n := 18#5) (m := 30#5) rfl (by decide) hrun (memDR_opt' 0x1f00d2c#64) hload i2
    (by simp only [State.readVReg64, State.readVReg128, s2, v1, v0, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 20#5)]; exact hb2)
    (by simp only [State.readVReg64, State.readVReg128, s2, v1, v0, vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 20#5)]; exact hr2) (rfl : fpMul64 b2 rhs2 = y2)
  let v2 := v1.write 22#5 (y2.zeroExtend 128); let s3 : State := { s with pc := 0x1f00d30#64, vregs := v2, fpsr := f2 }
  obtain ⟨f3, t3⟩ := step_fmul64 (s := s3) (pc := 0x1f00d30#64) (next := 0x1f00d34#64) (d := 23#5) (n := 19#5) (m := 31#5) rfl (by decide) hrun (memDR_opt' 0x1f00d30#64) hload i3
    (by simp only [State.readVReg64, State.readVReg128, s3, v2, v1, v0, vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 20#5)]; exact hb3)
    (by simp only [State.readVReg64, State.readVReg128, s3, v2, v1, v0, vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (31#5 : BitVec 5) ≠ 20#5)]; exact hr3) (rfl : fpMul64 b3 rhs3 = y3)
  let v3 := v2.write 23#5 (y3.zeroExtend 128); let s4 : State := { s with pc := 0x1f00d34#64, vregs := v3, fpsr := f3 }
  have hv20 : s4.readVReg64 20#5 = y0 := by simp only [State.readVReg64, State.readVReg128, s4, v3, v2, v1, v0, vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 21#5), vread64_write_eq]
  have hv21 : s4.readVReg64 21#5 = y1 := by simp only [State.readVReg64, State.readVReg128, s4, v3, v2, v1, vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 22#5), vread64_write_eq]
  have hv22 : s4.readVReg64 22#5 = y2 := by simp only [State.readVReg64, State.readVReg128, s4, v3, v2, vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 23#5), vread64_write_eq]
  have hv23 : s4.readVReg64 23#5 = y3 := by simp only [State.readVReg64, State.readVReg128, s4, v3, vread64_write_eq]
  have t4 := step_strD_reg (s := s4) (pc := 0x1f00d34#64) (next := 0x1f00d38#64) (t := 20#5) (n := 19#5) (m := 0#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00d34#64) hload i4 (by rw [h19, h0]) (hfm.wrRes (k + 1) (by omega)) hv20
  let m1 := s.mem.write64 (p.res + off8 (k + 1)) y0
  have hload1 : solveDirectOptCode.LoadedA m1 := loadedA_write64 hload (hfm.wrRes (k + 1) (by omega))
  have hfm1 := hfm.writeRes (show k + 1 < 4 * q by omega) y0
  let s5 : State := { s with pc := 0x1f00d38#64, mem := m1, vregs := v3, fpsr := f3 }
  have t5 := step_strD_reg (s := s5) (pc := 0x1f00d38#64) (next := 0x1f00d3c#64) (t := 21#5) (n := 19#5) (m := 1#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00d38#64) hload1 i5 (by rw [h19, h1]) (hfm1.wrRes (q + k + 1) (by omega)) hv21
  let m2 := m1.write64 (p.res + off8 (q + k + 1)) y1
  have hload2 : solveDirectOptCode.LoadedA m2 := loadedA_write64 hload1 (hfm1.wrRes (q + k + 1) (by omega))
  have hfm2 := hfm1.writeRes (show q + k + 1 < 4 * q by omega) y1
  let s6 : State := { s with pc := 0x1f00d3c#64, mem := m2, vregs := v3, fpsr := f3 }
  have t6 := step_strD_reg (s := s6) (pc := 0x1f00d3c#64) (next := 0x1f00d40#64) (t := 22#5) (n := 19#5) (m := 2#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00d3c#64) hload2 i6 (by rw [h19, h2]) (hfm2.wrRes (2 * q + k + 1) (by omega)) hv22
  let m3 := m2.write64 (p.res + off8 (2 * q + k + 1)) y2
  have hload3 : solveDirectOptCode.LoadedA m3 := loadedA_write64 hload2 (hfm2.wrRes (2 * q + k + 1) (by omega))
  have hfm3 := hfm2.writeRes (show 2 * q + k + 1 < 4 * q by omega) y2
  let s7 : State := { s with pc := 0x1f00d40#64, mem := m3, vregs := v3, fpsr := f3 }
  have t7 := step_strD_reg (s := s7) (pc := 0x1f00d40#64) (next := 0x1f00d44#64) (t := 23#5) (n := 19#5) (m := 3#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00d40#64) hload3 i7 (by rw [h19, h3]) (hfm3.wrRes (3 * q + k + 1) (by omega)) hv23
  let m4 := m3.write64 (p.res + off8 (3 * q + k + 1)) y3
  have hload4 : solveDirectOptCode.LoadedA m4 := loadedA_write64 hload3 (hfm3.wrRes (3 * q + k + 1) (by omega))
  let s8 : State := { s with pc := 0x1f00d44#64, mem := m4, vregs := v3, fpsr := f3 }
  let psCmp := (AddWithCarry64 (off8 (k + 1)) (~~~(off8 (q - 1))) true).2
  let s9 : State := { s with pc := 0x1f00d48#64, mem := m4, vregs := v3, pstate := psCmp, fpsr := f3 }
  have t8 : HwS s8 s9 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp i8
    have := hwStep_of_fetch (s := s8) hrun (fetchMem_of_loaded hload4 hf hd) (by intro h; cases h)
    rw [exec_cmp_reg s8 (by decide) (by decide), show s8.regs.read 0#5 = off8 (k + 1) from h0, show s8.regs.read 14#5 = off8 (q - 1) from h14] at this
    simpa only [s9, s8, psCmp, State.advancePC, State.setPState, show (0x1f00d44#64 : Word) + 4#64 = 0x1f00d48#64 by decide] using this
  have hcc : ConditionHolds .CC psCmp = decide (k + 1 < q - 1) := by
    rw [condCC_sub_eq]; simp [BitVec.lt_def, off8, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * (k + 1) < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * (q - 1) < 2 ^ 64)]
  obtain ⟨_, hf9, hd9⟩ := Option.bind_eq_some_iff.mp i9
  have hS8 := Core.Steps.trans t0 (Core.Steps.trans t1 (Core.Steps.trans t2 (Core.Steps.trans t3 (Core.Steps.trans t4 (Core.Steps.trans t5 (Core.Steps.trans t6 t7))))))
  by_cases hlt : k + 1 < q - 1
  · have hccT : ConditionHolds .CC psCmp = true := by rw [hcc]; simp [hlt]
    let s10 : State := { s with pc := 0x1f00c34#64, mem := m4, vregs := v3, pstate := psCmp, fpsr := f3 }
    have t9 : HwS s9 s10 := hwStep_bCond_to (s := s9) hrun (fetchMem_of_loaded hload4 hf9 hd9) hccT (by show (0x1f00d48#64 : Word) + (0x1f00c34#64 - 0x1f00d48#64) = 0x1f00c34#64; exact add_sub_cancel_bv _ _)
    exact ⟨s10, Core.Steps.trans hS8 (.step ⟨memDR_opt' 0x1f00d44#64, hrun⟩ t8 (.step ⟨memDR_opt' 0x1f00d48#64, hrun⟩ t9 (.refl _))),
      by simp [s10, hlt], hrun, rfl, rfl, rfl,
      fun v h20' h21' h22' h23' => by simp only [State.readVReg64, State.readVReg128, s10, v3, v2, v1, v0, vread64_write_ne _ h23', vread64_write_ne _ h22', vread64_write_ne _ h21', vread64_write_ne _ h20'],
      hv20, hv21, hv22, hv23⟩
  · have hccF : ConditionHolds .CC psCmp = false := by rw [hcc]; simp [hlt]
    let s10 : State := { s with pc := 0x1f00d4c#64, mem := m4, vregs := v3, pstate := psCmp, fpsr := f3 }
    have t9 : HwS s9 s10 := hwStep_bCond_fall (s := s9) hrun (fetchMem_of_loaded hload4 hf9 hd9) hccF (by show (0x1f00d48#64 : Word) + 4#64 = 0x1f00d4c#64; decide)
    exact ⟨s10, Core.Steps.trans hS8 (.step ⟨memDR_opt' 0x1f00d44#64, hrun⟩ t8 (.step ⟨memDR_opt' 0x1f00d48#64, hrun⟩ t9 (.refl _))),
      by simp [s10, hlt], hrun, rfl, rfl, rfl,
      fun v h20' h21' h22' h23' => by simp only [State.readVReg64, State.readVReg128, s10, v3, v2, v1, v0, vread64_write_ne _ h23', vread64_write_ne _ h22', vread64_write_ne _ h21', vread64_write_ne _ h20'],
      hv20, hv21, hv22, hv23⟩


/-- Top-level decode for the 4-way pivot checks at `0x1f00bc0` (init) and `0x1f00cc4` (fwd loop). -/
private structure DirectPivotDec (pc : Word) : Prop where
  i0 : (solveDirectOptCode.fetch pc).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 16#5 8#5)
  i1 : (solveDirectOptCode.fetch (pc + 4#64)).bind Arm64.decode = some (.bCond .EQ (0x1f00e8c#64 - (pc + 4#64)))
  i2 : (solveDirectOptCode.fetch (pc + 8#64)).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 17#5 8#5)
  i3 : (solveDirectOptCode.fetch (pc + 12#64)).bind Arm64.decode = some (.bCond .EQ (0x1f00e8c#64 - (pc + 12#64)))
  i4 : (solveDirectOptCode.fetch (pc + 16#64)).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 18#5 8#5)
  i5 : (solveDirectOptCode.fetch (pc + 20#64)).bind Arm64.decode = some (.bCond .EQ (0x1f00e8c#64 - (pc + 20#64)))
  i6 : (solveDirectOptCode.fetch (pc + 24#64)).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 19#5 8#5)
  i7 : (solveDirectOptCode.fetch (pc + 28#64)).bind Arm64.decode = some (.bCond .EQ (0x1f00e8c#64 - (pc + 28#64)))

private theorem dirPivotInit : DirectPivotDec 0x1f00bc0#64 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem dirPivotFwd  : DirectPivotDec 0x1f00cc4#64 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Helper: memory agrees with maps `(resM, tmpM)` on `res[0..n-1]` and `tmp[1..n-1]`. -/
private def OptMapsAgree (p : DirectPtrs) (n : Nat) (m : Memory) (resM tmpM : Nat → Word) : Prop :=
  (∀ i < n, m.read64 (p.res + off8 i) = resM i) ∧
  (∀ i, 1 ≤ i → i < n → m.read64 (p.tmp + off8 i) = tmpM i)

private theorem directGuards_resTmp {p : DirectPtrs} {n : Nat}
    (hg : directGuards p n = true) :
    DisjointRanges p.res (BitVec.ofNat 64 (8 * n)) p.tmp (BitVec.ofNat 64 (8 * n)) := by
  unfold directGuards at hg; simp only [Bool.and_eq_true] at hg
  exact checkDisjoint_sound _ _ _ _ hg.1.1.1.1.1.1.1.1

private theorem optMapsAgree_writeRes {p : DirectPtrs} {n i : Nat} {m : Memory} {resM tmpM : Nat → Word}
    (hn64 : 8 * n < 2 ^ 64) (hg : directGuards p n = true) (hi : i < n) (h : OptMapsAgree p n m resM tmpM) (v : Word) :
    OptMapsAgree p n (m.write64 (p.res + off8 i) v) (fun j => if j = i then v else resM j) tmpM := by
  have hd := directGuards_resTmp hg
  refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
  · by_cases hji : j = i
    · subst hji; simp [read64_write64_eq]
    · simp only [hji, ↓reduceIte]
      rw [read64_write64_disjoint m (elem8_same_disjoint hn64 hd.1 (Ne.symm hji) hi hj), h.1 j hj]
  · rw [read64_write64_disjoint m (elem8_disjoint_of_ranges hn64 hd hi hj2), h.2 j hj1 hj2]

private theorem optMapsAgree_writeTmp {p : DirectPtrs} {n i : Nat} {m : Memory} {resM tmpM : Nat → Word}
    (hn64 : 8 * n < 2 ^ 64) (hg : directGuards p n = true) (hi1 : 1 ≤ i) (hi2 : i < n) (h : OptMapsAgree p n m resM tmpM) (v : Word) :
    OptMapsAgree p n (m.write64 (p.tmp + off8 i) v) resM (fun j => if j = i then v else tmpM j) := by
  have hd := directGuards_resTmp hg
  refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
  · rw [read64_write64_disjoint m (disjoint8_symm (elem8_disjoint_of_ranges hn64 hd hj hi2)), h.1 j hj]
  · by_cases hji : j = i
    · subst hji; simp [read64_write64_eq]
    · simp only [hji, ↓reduceIte]
      rw [read64_write64_disjoint m (elem8_same_disjoint hn64 hd.2.1 (Ne.symm hji) hi2 hj2), h.2 j hj1 hj2]

/-- Induction over the 4-way forward loop (`0x1f00c34..0x1f00d4c`) for `rem' + 1` iterations (`k + rem' + 1 = q - 1`). -/
private theorem opt_fwd_loop {Z : Word → Prop} {x22 x23 : Word} {p : DirectPtrs} {q : Nat}
    (hq : 2 ≤ q) (hq32 : 4 * q < 2 ^ 32) (hg : directGuards p (4 * q) = true)
    (mBase : Memory) (a b : Word) :
    ∀ (rem' k : Nat) (s : State) (b0 b1 b2 b3 pr0 pr1 pr2 pr3 : Word) (resM0 tmpM0 : Nat → Word),
    k + rem' + 1 = q - 1 →
    s.pc = 0x1f00c34#64 → s.status = .Running → solveDirectOptCode.LoadedA s.mem → solveDirectHookCode.LoadedA s.mem →
    DirectFastMemOk Z x22 x23 p (4 * q) s.mem →
    MemModScratch Z p (4 * q) mBase s.mem →
    OptMapsAgree p (4 * q) s.mem resM0 tmpM0 →
    s.regs.read 0#5 = off8 k → s.regs.read 1#5 = off8 (q + k) →
    s.regs.read 2#5 = off8 (2 * q + k) → s.regs.read 3#5 = off8 (3 * q + k) →
    s.regs.read 8#5 = p.tmp → s.regs.read 9#5 = p.r →
    s.regs.read 11#5 = off8 q → s.regs.read 12#5 = off8 (2 * q) → s.regs.read 13#5 = off8 (3 * q) →
    s.regs.read 14#5 = off8 (q - 1) →
    s.regs.read 19#5 = p.res → s.regs.read 25#5 = p.l → s.regs.read 26#5 = p.d → s.regs.read 27#5 = p.u →
    s.readVReg64 0#5 = one64 → s.readVReg64 2#5 = fpNeg fpFormat64 a →
    s.readVReg64 8#5 = b → s.readVReg64 9#5 = a →
    s.readVReg64 16#5 = b0 → s.readVReg64 17#5 = b1 → s.readVReg64 18#5 = b2 → s.readVReg64 19#5 = b3 →
    s.readVReg64 20#5 = pr0 → s.readVReg64 21#5 = pr1 → s.readVReg64 22#5 = pr2 → s.readVReg64 23#5 = pr3 →
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.sp = s.sp ∧ solveDirectOptCode.LoadedA s'.mem ∧ solveDirectHookCode.LoadedA s'.mem ∧
      DirectFastMemOk Z x22 x23 p (4 * q) s'.mem ∧
      MemModScratch Z p (4 * q) mBase s'.mem ∧
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → s'.regs.read j = s.regs.read j) ∧
      s'.readVReg64 8#5 = b ∧ s'.readVReg64 9#5 = a ∧
      (s'.pc = 0x1f00e8c#64 ∨
       (s'.pc = 0x1f00d4c#64 ∧
        s'.regs.read 0#5 = off8 (q - 1) ∧ s'.regs.read 1#5 = off8 (2 * q - 1) ∧
        s'.regs.read 2#5 = off8 (3 * q - 1) ∧ s'.regs.read 3#5 = off8 (4 * q - 1) ∧
        s'.regs.read 8#5 = p.tmp ∧ s'.regs.read 9#5 = p.r ∧
        s'.regs.read 11#5 = off8 q ∧ s'.regs.read 12#5 = off8 (2 * q) ∧ s'.regs.read 13#5 = off8 (3 * q) ∧
        ∃ bo0 bo1 bo2 bo3 ro0 ro1 ro2 ro3 resM tmpM,
          s'.readVReg64 16#5 = bo0 ∧ s'.readVReg64 17#5 = bo1 ∧ s'.readVReg64 18#5 = bo2 ∧ s'.readVReg64 19#5 = bo3 ∧
          s'.readVReg64 20#5 = ro0 ∧ s'.readVReg64 21#5 = ro1 ∧ s'.readVReg64 22#5 = ro2 ∧ s'.readVReg64 23#5 = ro3 ∧
          OptMapsAgree p (4 * q) s'.mem resM tmpM ∧
          resM (q - 1) = ro0 ∧ resM (2 * q - 1) = ro1 ∧ resM (3 * q - 1) = ro2 ∧ resM (4 * q - 1) = ro3 ∧
          (∀ i < 4 * q, ¬ (k + 1 ≤ i ∧ i < q) → ¬ (q + k + 1 ≤ i ∧ i < 2 * q) →
                        ¬ (2 * q + k + 1 ≤ i ∧ i < 3 * q) → ¬ (3 * q + k + 1 ≤ i ∧ i < 4 * q) →
                        resM i = resM0 i ∧ tmpM i = tmpM0 i) ∧
          let arr := arrOfMem a b p s.mem
          (∀ rI tI, fwdSweep arr id (k + 1) (rem' + 1) b0 pr0 rI tI =
            some (bo0, ro0, fun i => if k + 1 ≤ i ∧ i < q then resM i else rI i,
                            fun i => if k + 1 ≤ i ∧ i < q then tmpM i else tI i)) ∧
          (∀ rI tI, fwdSweep arr id (q + k + 1) (rem' + 1) b1 pr1 rI tI =
            some (bo1, ro1, fun i => if q + k + 1 ≤ i ∧ i < 2 * q then resM i else rI i,
                            fun i => if q + k + 1 ≤ i ∧ i < 2 * q then tmpM i else tI i)) ∧
          (∀ rI tI, fwdSweep arr id (2 * q + k + 1) (rem' + 1) b2 pr2 rI tI =
            some (bo2, ro2, fun i => if 2 * q + k + 1 ≤ i ∧ i < 3 * q then resM i else rI i,
                            fun i => if 2 * q + k + 1 ≤ i ∧ i < 3 * q then tmpM i else tI i)) ∧
          (∀ rI tI, fwdSweep arr id (3 * q + k + 1) (rem' + 1) b3 pr3 rI tI =
            some (bo3, ro3, fun i => if 3 * q + k + 1 ≤ i ∧ i < 4 * q then resM i else rI i,
                            fun i => if 3 * q + k + 1 ≤ i ∧ i < 4 * q then tmpM i else tI i)))) := by
  intro rem'
  induction rem' with
  | zero =>
    intro k s b0 b1 b2 b3 pr0 pr1 pr2 pr3 resM0 tmpM0 hkr hpc hrun hload hloadH hfm hmod hagr
      hr0 hr1 hr2 hr3 hr8 hr9 hr11 hr12 hr13 hr14 hr19 hr25 hr26 hr27 hd0 hd2 hd8 hd9
      hb0 hb1 hb2 hb3 hpr0 hpr1 hpr2 hpr3
    have hk : k + 1 < q := by omega
    let arr := arrOfMem a b p s.mem
    -- p1a
    obtain ⟨s1, hS1, hpc1, hrun1, hmem1, hsp1, hreg1, h1r0, h1r1, h1r2, h1r3, hv1, h1d4, h1d5, h1d6, h1d7⟩ :=
      opt_fwd_p1a hk hpc hrun hload hfm hr0 hr1 hr2 hr3 hr27 a (arr.u k) (arr.u (q + k)) (arr.u (2 * q + k)) (arr.u (3 * q + k)) hd9 rfl rfl rfl rfl
    -- p1b
    obtain ⟨s2, hS2, hpc2, hrun2, hmem2, hsp2, hreg2, hv2, h2d16, h2d17, h2d18, h2d19⟩ :=
      opt_fwd_p1b hk hpc1 hrun1 (hmem1 ▸ hload) (hmem1 ▸ hfm) h1r0 h1r1 h1r2 h1r3
        (by rw [hreg1 8#5 (by decide) (by decide) (by decide) (by decide), hr8])
        b0 b1 b2 b3 (fpMul64 (arr.u k) a) (fpMul64 (arr.u (q + k)) a) (fpMul64 (arr.u (2 * q + k)) a) (fpMul64 (arr.u (3 * q + k)) a)
        ((hv1 16#5 (by decide) (by decide) (by decide) (by decide)).trans hb0)
        ((hv1 17#5 (by decide) (by decide) (by decide) (by decide)).trans hb1)
        ((hv1 18#5 (by decide) (by decide) (by decide) (by decide)).trans hb2)
        ((hv1 19#5 (by decide) (by decide) (by decide) (by decide)).trans hb3)
        h1d4 h1d5 h1d6 h1d7
    let tv0 := fpMul64 b0 (fpMul64 (arr.u k) a); let tv1 := fpMul64 b1 (fpMul64 (arr.u (q + k)) a)
    let tv2 := fpMul64 b2 (fpMul64 (arr.u (2 * q + k)) a); let tv3 := fpMul64 b3 (fpMul64 (arr.u (3 * q + k)) a)
    have hfm2 : DirectFastMemOk Z x22 x23 p (4 * q) s2.mem := by
      rw [hmem2, hmem1]
      exact (((hfm.writeTmp (show k + 1 < 4 * q by omega) tv0).writeTmp (show q + k + 1 < 4 * q by omega) tv1).writeTmp
        (show 2 * q + k + 1 < 4 * q by omega) tv2).writeTmp (show 3 * q + k + 1 < 4 * q by omega) tv3
    have hload2 : solveDirectOptCode.LoadedA s2.mem := by
      rw [hmem2, hmem1]
      have hl1 := loadedA_write64 (v := tv0) hload (hfm.wrTmp (k + 1) (by omega) (by omega))
      have hf1 := hfm.writeTmp (show k + 1 < 4 * q by omega) tv0
      have hl2 := loadedA_write64 (v := tv1) hl1 (hf1.wrTmp (q + k + 1) (by omega) (by omega))
      have hf2 := hf1.writeTmp (show q + k + 1 < 4 * q by omega) tv1
      have hl3 := loadedA_write64 (v := tv2) hl2 (hf2.wrTmp (2 * q + k + 1) (by omega) (by omega))
      have hf3 := hf2.writeTmp (show 2 * q + k + 1 < 4 * q by omega) tv2
      exact loadedA_write64 hl3 (hf3.wrTmp (3 * q + k + 1) (by omega) (by omega))
    have hloadH2 : solveDirectHookCode.LoadedA s2.mem := by
      rw [hmem2, hmem1]
      have hl1 := loadedA_write64 (v := tv0) hloadH (hfm.wrTmp (k + 1) (by omega) (by omega))
      have hf1 := hfm.writeTmp (show k + 1 < 4 * q by omega) tv0
      have hl2 := loadedA_write64 (v := tv1) hl1 (hf1.wrTmp (q + k + 1) (by omega) (by omega))
      have hf2 := hf1.writeTmp (show q + k + 1 < 4 * q by omega) tv1
      have hl3 := loadedA_write64 (v := tv2) hl2 (hf2.wrTmp (2 * q + k + 1) (by omega) (by omega))
      have hf3 := hf2.writeTmp (show 2 * q + k + 1 < 4 * q by omega) tv2
      exact loadedA_write64 hl3 (hf3.wrTmp (3 * q + k + 1) (by omega) (by omega))
    have hmod2 : MemModScratch Z p (4 * q) mBase s2.mem := by
      rw [hmem2, hmem1]
      exact memModScratch_writeTmp (memModScratch_writeTmp (memModScratch_writeTmp (memModScratch_writeTmp hmod (by omega) (by omega) _) (by omega) (by omega) _) (by omega) (by omega) _) (by omega) (by omega) _
    have hmod2s : MemModScratch Z p (4 * q) s.mem s2.mem := by
      rw [hmem2, hmem1]
      exact memModScratch_writeTmp (memModScratch_writeTmp (memModScratch_writeTmp (memModScratch_writeTmp (memModScratch_refl _ _ _ _) (by omega) (by omega) _) (by omega) (by omega) _) (by omega) (by omega) _) (by omega) (by omega) _
    have ⟨hr2_eq, hl2_eq, hd2_eq, _⟩ := arrOfMem_eq_of_scratch (by omega) hg hfm hmod2s
    let tmpM1 := fun i => if i = 3 * q + k + 1 then tv3 else if i = 2 * q + k + 1 then tv2 else if i = q + k + 1 then tv1 else if i = k + 1 then tv0 else tmpM0 i
    have hagr2 : OptMapsAgree p (4 * q) s2.mem resM0 tmpM1 := by
      rw [hmem2, hmem1]
      exact optMapsAgree_writeTmp (by omega) hg (by omega) (by omega) (optMapsAgree_writeTmp (by omega) hg (by omega) (by omega)
        (optMapsAgree_writeTmp (by omega) hg (by omega) (by omega) (optMapsAgree_writeTmp (by omega) hg (by omega) (by omega) hagr tv0) tv1) tv2) tv3
    -- p2
    have h2r : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → s2.regs.read j = s.regs.read j :=
      fun j a0 a1 a2 a3 => by rw [hreg2]; exact hreg1 j a0 a1 a2 a3
    obtain ⟨s3, hS3, hpc3, hrun3, hmem3, hsp3, hreg3, hv3, h3d16, h3d17, h3d18, h3d19, h3d28, h3d29, h3d30, h3d31⟩ :=
      opt_fwd_p2 hk hpc2 hrun2 hload2 hfm2 (hreg2 ▸ h1r0) (hreg2 ▸ h1r1) (hreg2 ▸ h1r2) (hreg2 ▸ h1r3)
        ((h2r 25#5 (by decide) (by decide) (by decide) (by decide)).trans hr25)
        ((h2r 26#5 (by decide) (by decide) (by decide) (by decide)).trans hr26)
        a b tv0 tv1 tv2 tv3
        (arr.d (k + 1)) (arr.d (q + k + 1)) (arr.d (2 * q + k + 1)) (arr.d (3 * q + k + 1))
        (arr.l (k + 1)) (arr.l (q + k + 1)) (arr.l (2 * q + k + 1)) (arr.l (3 * q + k + 1))
        ((hv2 9#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv1 9#5 (by decide) (by decide) (by decide) (by decide)).trans hd9))
        ((hv2 8#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv1 8#5 (by decide) (by decide) (by decide) (by decide)).trans hd8))
        h2d16 h2d17 h2d18 h2d19
        (hd2_eq _ (by omega)) (hd2_eq _ (by omega)) (hd2_eq _ (by omega)) (hd2_eq _ (by omega))
        (hl2_eq _ (by omega)) (hl2_eq _ (by omega)) (hl2_eq _ (by omega)) (hl2_eq _ (by omega))
    -- pivot checks at 0x1f00cc4
    let sub0 : Word := (fp3Op fpFormat64 false true tv0 (arr.l (k + 1)) (arr.d (k + 1))).1
    let sub1 : Word := (fp3Op fpFormat64 false true tv1 (arr.l (q + k + 1)) (arr.d (q + k + 1))).1
    let sub2 : Word := (fp3Op fpFormat64 false true tv2 (arr.l (2 * q + k + 1)) (arr.d (2 * q + k + 1))).1
    let sub3 : Word := (fp3Op fpFormat64 false true tv3 (arr.l (3 * q + k + 1)) (arr.d (3 * q + k + 1))).1
    let dn0 : Word := (fp3Op fpFormat64 false false a sub0 b).1
    let dn1 : Word := (fp3Op fpFormat64 false false a sub1 b).1
    let dn2 : Word := (fp3Op fpFormat64 false false a sub2 b).1
    let dn3 : Word := (fp3Op fpFormat64 false false a sub3 b).1
    obtain ⟨s4, hS4, hrun4, hmem4, hsp4, hreg4, hv4, hres4⟩ :=
      steps_4_pivot_checks (s := s3) (pc := 0x1f00cc4#64) (next := 0x1f00ce4#64) (v0 := dn0) (v1 := dn1) (v2 := dn2) (v3 := dn3)
        hpc3 (by decide) hrun3 (hmem3 ▸ hload2)
        (fun j hj => by apply memDR_opt <;> (rw [BitVec.toNat_add]; simp [BitVec.toNat_ofNat]; omega))
        dirPivotFwd.i0 dirPivotFwd.i1 dirPivotFwd.i2 dirPivotFwd.i3 dirPivotFwd.i4 dirPivotFwd.i5 dirPivotFwd.i6 dirPivotFwd.i7
        h3d16 h3d17 h3d18 h3d19
    have hS14 := Core.Steps.trans (Core.Steps.trans (Core.Steps.trans hS1 hS2) hS3) hS4
    have h4v8 : s4.readVReg64 8#5 = b := by rw [State.readVReg64, State.readVReg128, hv4]; exact (hv3 8#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hv2 8#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv1 8#5 (by decide) (by decide) (by decide) (by decide)).trans hd8))
    have h4v9 : s4.readVReg64 9#5 = a := by rw [State.readVReg64, State.readVReg128, hv4]; exact (hv3 9#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hv2 9#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv1 9#5 (by decide) (by decide) (by decide) (by decide)).trans hd9))
    have h4callee : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → s4.regs.read j = s.regs.read j := fun j h1 h2 => by
      rw [hreg4, hreg3]; exact h2r j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)
    rcases hres4 with hfb4 | ⟨hpc4, hz0, hz1, hz2, hz3⟩
    · exact ⟨s4, hS14, hrun4, hsp4.trans (hsp3.trans (hsp2.trans hsp1)), (hmem4.trans hmem3) ▸ hload2, (hmem4.trans hmem3) ▸ hloadH2,
        (hmem4.trans hmem3) ▸ hfm2, (hmem4.trans hmem3) ▸ hmod2, h4callee, h4v8, h4v9, .inl hfb4⟩
    · -- p3a
      have h4v : ∀ v : BitVec 5, s4.readVReg64 v = s3.readVReg64 v := fun v => by simp only [State.readVReg64, State.readVReg128, hv4]
      have h4r : ∀ j : BitVec 5, s4.regs.read j = s2.regs.read j := fun j => by rw [hreg4, hreg3]
      obtain ⟨s5, hS5, hpc5, hrun5, hmem5, hsp5, hreg5, hv5, h5d16, h5d17, h5d18, h5d19, h5d28, h5d29, h5d30, h5d31⟩ :=
        opt_fwd_p3a hk hpc4 hrun4 ((hmem4.trans hmem3) ▸ hload2) ((hmem4.trans hmem3) ▸ hfm2)
          ((h4r 0#5).trans (hreg2 ▸ h1r0)) ((h4r 1#5).trans (hreg2 ▸ h1r1))
          ((h4r 2#5).trans (hreg2 ▸ h1r2)) ((h4r 3#5).trans (hreg2 ▸ h1r3))
          ((h4r 9#5).trans ((h2r 9#5 (by decide) (by decide) (by decide) (by decide)).trans hr9))
          (fpNeg fpFormat64 a) dn0 dn1 dn2 dn3 pr0 pr1 pr2 pr3
          (arr.l (k + 1)) (arr.l (q + k + 1)) (arr.l (2 * q + k + 1)) (arr.l (3 * q + k + 1))
          (arr.r (k + 1)) (arr.r (q + k + 1)) (arr.r (2 * q + k + 1)) (arr.r (3 * q + k + 1))
          ((h4v 0#5).trans ((hv3 0#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hv2 0#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv1 0#5 (by decide) (by decide) (by decide) (by decide)).trans hd0))))
          ((h4v 2#5).trans ((hv3 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hv2 2#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv1 2#5 (by decide) (by decide) (by decide) (by decide)).trans hd2))))
          ((h4v 16#5).trans h3d16) ((h4v 17#5).trans h3d17) ((h4v 18#5).trans h3d18) ((h4v 19#5).trans h3d19)
          ((h4v 20#5).trans ((hv3 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hv2 20#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv1 20#5 (by decide) (by decide) (by decide) (by decide)).trans hpr0))))
          ((h4v 21#5).trans ((hv3 21#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hv2 21#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv1 21#5 (by decide) (by decide) (by decide) (by decide)).trans hpr1))))
          ((h4v 22#5).trans ((hv3 22#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hv2 22#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv1 22#5 (by decide) (by decide) (by decide) (by decide)).trans hpr2))))
          ((h4v 23#5).trans ((hv3 23#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hv2 23#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv1 23#5 (by decide) (by decide) (by decide) (by decide)).trans hpr3))))
          ((h4v 28#5).trans h3d28) ((h4v 29#5).trans h3d29) ((h4v 30#5).trans h3d30) ((h4v 31#5).trans h3d31)
          (by rw [hmem4, hmem3]; exact hr2_eq _ (by omega)) (by rw [hmem4, hmem3]; exact hr2_eq _ (by omega))
          (by rw [hmem4, hmem3]; exact hr2_eq _ (by omega)) (by rw [hmem4, hmem3]; exact hr2_eq _ (by omega))
      -- p3b
      let bo0 := fpDiv64 one64 dn0; let bo1 := fpDiv64 one64 dn1; let bo2 := fpDiv64 one64 dn2; let bo3 := fpDiv64 one64 dn3
      let rhs0 : Word := (fp3Op fpFormat64 false false (fpMul64 (arr.l (k + 1)) (fpNeg fpFormat64 a)) pr0 (arr.r (k + 1))).1
      let rhs1 : Word := (fp3Op fpFormat64 false false (fpMul64 (arr.l (q + k + 1)) (fpNeg fpFormat64 a)) pr1 (arr.r (q + k + 1))).1
      let rhs2 : Word := (fp3Op fpFormat64 false false (fpMul64 (arr.l (2 * q + k + 1)) (fpNeg fpFormat64 a)) pr2 (arr.r (2 * q + k + 1))).1
      let rhs3 : Word := (fp3Op fpFormat64 false false (fpMul64 (arr.l (3 * q + k + 1)) (fpNeg fpFormat64 a)) pr3 (arr.r (3 * q + k + 1))).1
      obtain ⟨s6, hS6, hpc6, hrun6, hmem6, hsp6, hreg6, hv6, h6d20, h6d21, h6d22, h6d23⟩ :=
        opt_fwd_p3b hk hq32 hpc5 hrun5 ((hmem5.trans (hmem4.trans hmem3)) ▸ hload2) ((hmem5.trans (hmem4.trans hmem3)) ▸ hfm2)
          (by rw [hreg5]; exact (h4r 0#5).trans (hreg2 ▸ h1r0)) (by rw [hreg5]; exact (h4r 1#5).trans (hreg2 ▸ h1r1))
          (by rw [hreg5]; exact (h4r 2#5).trans (hreg2 ▸ h1r2)) (by rw [hreg5]; exact (h4r 3#5).trans (hreg2 ▸ h1r3))
          (by rw [hreg5]; exact (h4r 14#5).trans ((h2r 14#5 (by decide) (by decide) (by decide) (by decide)).trans hr14))
          (by rw [hreg5]; exact (h4r 19#5).trans ((h2r 19#5 (by decide) (by decide) (by decide) (by decide)).trans hr19))
          bo0 bo1 bo2 bo3 rhs0 rhs1 rhs2 rhs3 h5d16 h5d17 h5d18 h5d19 h5d28 h5d29 h5d30 h5d31
      let ro0 := fpMul64 bo0 rhs0; let ro1 := fpMul64 bo1 rhs1; let ro2 := fpMul64 bo2 rhs2; let ro3 := fpMul64 bo3 rhs3
      have hm5 : s5.mem = s2.mem := hmem5.trans (hmem4.trans hmem3)
      have hfm6 : DirectFastMemOk Z x22 x23 p (4 * q) s6.mem := by
        rw [hmem6, hm5]
        exact (((hfm2.writeRes (show k + 1 < 4 * q by omega) ro0).writeRes (show q + k + 1 < 4 * q by omega) ro1).writeRes
          (show 2 * q + k + 1 < 4 * q by omega) ro2).writeRes (show 3 * q + k + 1 < 4 * q by omega) ro3
      have hload6 : solveDirectOptCode.LoadedA s6.mem := by
        rw [hmem6, hm5]
        have hl1 := loadedA_write64 (v := ro0) hload2 (hfm2.wrRes (k + 1) (by omega))
        have hf1 := hfm2.writeRes (show k + 1 < 4 * q by omega) ro0
        have hl2 := loadedA_write64 (v := ro1) hl1 (hf1.wrRes (q + k + 1) (by omega))
        have hf2 := hf1.writeRes (show q + k + 1 < 4 * q by omega) ro1
        have hl3 := loadedA_write64 (v := ro2) hl2 (hf2.wrRes (2 * q + k + 1) (by omega))
        have hf3 := hf2.writeRes (show 2 * q + k + 1 < 4 * q by omega) ro2
        exact loadedA_write64 hl3 (hf3.wrRes (3 * q + k + 1) (by omega))
      have hloadH6 : solveDirectHookCode.LoadedA s6.mem := by
        rw [hmem6, hm5]
        have hl1 := loadedA_write64 (v := ro0) hloadH2 (hfm2.wrRes (k + 1) (by omega))
        have hf1 := hfm2.writeRes (show k + 1 < 4 * q by omega) ro0
        have hl2 := loadedA_write64 (v := ro1) hl1 (hf1.wrRes (q + k + 1) (by omega))
        have hf2 := hf1.writeRes (show q + k + 1 < 4 * q by omega) ro1
        have hl3 := loadedA_write64 (v := ro2) hl2 (hf2.wrRes (2 * q + k + 1) (by omega))
        have hf3 := hf2.writeRes (show 2 * q + k + 1 < 4 * q by omega) ro2
        exact loadedA_write64 hl3 (hf3.wrRes (3 * q + k + 1) (by omega))
      have hmod6 : MemModScratch Z p (4 * q) mBase s6.mem := by
        rw [hmem6, hm5]
        exact memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes hmod2 (by omega) _) (by omega) _) (by omega) _) (by omega) _
      let resM1 := fun i => if i = 3 * q + k + 1 then ro3 else if i = 2 * q + k + 1 then ro2 else if i = q + k + 1 then ro1 else if i = k + 1 then ro0 else resM0 i
      have hagr6 : OptMapsAgree p (4 * q) s6.mem resM1 tmpM1 := by
        rw [hmem6, hm5]
        exact optMapsAgree_writeRes (by omega) hg (by omega) (optMapsAgree_writeRes (by omega) hg (by omega)
          (optMapsAgree_writeRes (by omega) hg (by omega) (optMapsAgree_writeRes (by omega) hg (by omega) hagr2 ro0) ro1) ro2) ro3
      have hpc6' : s6.pc = 0x1f00d4c#64 := by simpa [show ¬ (k + 1 < q - 1) by omega] using hpc6
      have hst0 : thomasFwdStep a b (arr.u k) (arr.l (k + 1)) (arr.d (k + 1)) (arr.r (k + 1)) b0 pr0 = some (tv0, bo0, ro0) := thomasFwdStep_some hz0
      have hst1 : thomasFwdStep a b (arr.u (q + k)) (arr.l (q + k + 1)) (arr.d (q + k + 1)) (arr.r (q + k + 1)) b1 pr1 = some (tv1, bo1, ro1) := thomasFwdStep_some hz1
      have hst2 : thomasFwdStep a b (arr.u (2 * q + k)) (arr.l (2 * q + k + 1)) (arr.d (2 * q + k + 1)) (arr.r (2 * q + k + 1)) b2 pr2 = some (tv2, bo2, ro2) := thomasFwdStep_some hz2
      have hst3 : thomasFwdStep a b (arr.u (3 * q + k)) (arr.l (3 * q + k + 1)) (arr.d (3 * q + k + 1)) (arr.r (3 * q + k + 1)) b3 pr3 = some (tv3, bo3, ro3) := thomasFwdStep_some hz3
      refine ⟨s6, Core.Steps.trans (Core.Steps.trans hS14 hS5) hS6, hrun6, hsp6.trans (hsp5.trans (hsp4.trans (hsp3.trans (hsp2.trans hsp1)))),
        hload6, hloadH6, hfm6, hmod6, fun j h1 h2 => by rw [hreg6, hreg5]; exact h4callee j h1 h2,
        (hv6 8#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv5 8#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4v8),
        (hv6 9#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv5 9#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4v9),
        .inr ⟨hpc6',
          by rw [hreg6, hreg5, h4r 0#5, hreg2, h1r0, show k + 1 = q - 1 by omega],
          by rw [hreg6, hreg5, h4r 1#5, hreg2, h1r1, show q + k + 1 = 2 * q - 1 by omega],
          by rw [hreg6, hreg5, h4r 2#5, hreg2, h1r2, show 2 * q + k + 1 = 3 * q - 1 by omega],
          by rw [hreg6, hreg5, h4r 3#5, hreg2, h1r3, show 3 * q + k + 1 = 4 * q - 1 by omega],
          by rw [hreg6, hreg5, h4r 8#5]; exact (h2r 8#5 (by decide) (by decide) (by decide) (by decide)).trans hr8,
          by rw [hreg6, hreg5, h4r 9#5]; exact (h2r 9#5 (by decide) (by decide) (by decide) (by decide)).trans hr9,
          by rw [hreg6, hreg5, h4r 11#5]; exact (h2r 11#5 (by decide) (by decide) (by decide) (by decide)).trans hr11,
          by rw [hreg6, hreg5, h4r 12#5]; exact (h2r 12#5 (by decide) (by decide) (by decide) (by decide)).trans hr12,
          by rw [hreg6, hreg5, h4r 13#5]; exact (h2r 13#5 (by decide) (by decide) (by decide) (by decide)).trans hr13,
          bo0, bo1, bo2, bo3, ro0, ro1, ro2, ro3, resM1, tmpM1,
          (hv6 16#5 (by decide) (by decide) (by decide) (by decide)).trans h5d16,
          (hv6 17#5 (by decide) (by decide) (by decide) (by decide)).trans h5d17,
          (hv6 18#5 (by decide) (by decide) (by decide) (by decide)).trans h5d18,
          (hv6 19#5 (by decide) (by decide) (by decide) (by decide)).trans h5d19,
          h6d20, h6d21, h6d22, h6d23, hagr6,
          by rw [show q - 1 = k + 1 by omega]; simp only [resM1, show k + 1 ≠ 3 * q + k + 1 by omega, show k + 1 ≠ 2 * q + k + 1 by omega, show k + 1 ≠ q + k + 1 by omega, ↓reduceIte],
          by rw [show 2 * q - 1 = q + k + 1 by omega]; simp only [resM1, show q + k + 1 ≠ 3 * q + k + 1 by omega, show q + k + 1 ≠ 2 * q + k + 1 by omega, ↓reduceIte],
          by rw [show 3 * q - 1 = 2 * q + k + 1 by omega]; simp only [resM1, show 2 * q + k + 1 ≠ 3 * q + k + 1 by omega, ↓reduceIte],
          by rw [show 4 * q - 1 = 3 * q + k + 1 by omega]; simp only [resM1, ↓reduceIte],
          fun i _ hn0 hn1 hn2 hn3 => by
            have hne0 : i ≠ k + 1 := fun h => hn0 (by omega)
            have hne1 : i ≠ q + k + 1 := fun h => hn1 (by omega)
            have hne2 : i ≠ 2 * q + k + 1 := fun h => hn2 (by omega)
            have hne3 : i ≠ 3 * q + k + 1 := fun h => hn3 (by omega)
            simp [resM1, tmpM1, hne0, hne1, hne2, hne3],
          fun rI tI => by
            simp only [fwdSweep, id_eq, Nat.add_sub_cancel]; rw [show arr.a = a from rfl, show arr.b = b from rfl, hst0]; dsimp only [fwdSweep]; congr 1; congr 1; congr 1; congr 1
            · funext i; by_cases h : i = k + 1
              · subst h; simp only [resM1, show k + 1 ≠ 3 * q + k + 1 by omega, show k + 1 ≠ 2 * q + k + 1 by omega, show k + 1 ≠ q + k + 1 by omega, show k + 1 ≤ k + 1 ∧ k + 1 < q by omega, and_self, ↓reduceIte]
              · simp only [h, show ¬ (k + 1 ≤ i ∧ i < q) by omega, ↓reduceIte]
            · funext i; by_cases h : i = k + 1
              · subst h; simp only [tmpM1, show k + 1 ≠ 3 * q + k + 1 by omega, show k + 1 ≠ 2 * q + k + 1 by omega, show k + 1 ≠ q + k + 1 by omega, show k + 1 ≤ k + 1 ∧ k + 1 < q by omega, and_self, ↓reduceIte]
              · simp only [h, show ¬ (k + 1 ≤ i ∧ i < q) by omega, ↓reduceIte],
          fun rI tI => by
            simp only [fwdSweep, id_eq, Nat.add_sub_cancel]; rw [show arr.a = a from rfl, show arr.b = b from rfl, hst1]; dsimp only [fwdSweep]; congr 1; congr 1; congr 1; congr 1
            · funext i; by_cases h : i = q + k + 1
              · subst h; simp only [resM1, show q + k + 1 ≠ 3 * q + k + 1 by omega, show q + k + 1 ≠ 2 * q + k + 1 by omega, show q + k + 1 ≤ q + k + 1 ∧ q + k + 1 < 2 * q by omega, and_self, ↓reduceIte]
              · simp only [h, show ¬ (q + k + 1 ≤ i ∧ i < 2 * q) by omega, ↓reduceIte]
            · funext i; by_cases h : i = q + k + 1
              · subst h; simp only [tmpM1, show q + k + 1 ≠ 3 * q + k + 1 by omega, show q + k + 1 ≠ 2 * q + k + 1 by omega, show q + k + 1 ≤ q + k + 1 ∧ q + k + 1 < 2 * q by omega, and_self, ↓reduceIte]
              · simp only [h, show ¬ (q + k + 1 ≤ i ∧ i < 2 * q) by omega, ↓reduceIte],
          fun rI tI => by
            simp only [fwdSweep, id_eq, Nat.add_sub_cancel]; rw [show arr.a = a from rfl, show arr.b = b from rfl, hst2]; dsimp only [fwdSweep]; congr 1; congr 1; congr 1; congr 1
            · funext i; by_cases h : i = 2 * q + k + 1
              · subst h; simp only [resM1, show 2 * q + k + 1 ≠ 3 * q + k + 1 by omega, show 2 * q + k + 1 ≤ 2 * q + k + 1 ∧ 2 * q + k + 1 < 3 * q by omega, and_self, ↓reduceIte]
              · simp only [h, show ¬ (2 * q + k + 1 ≤ i ∧ i < 3 * q) by omega, ↓reduceIte]
            · funext i; by_cases h : i = 2 * q + k + 1
              · subst h; simp only [tmpM1, show 2 * q + k + 1 ≠ 3 * q + k + 1 by omega, show 2 * q + k + 1 ≤ 2 * q + k + 1 ∧ 2 * q + k + 1 < 3 * q by omega, and_self, ↓reduceIte]
              · simp only [h, show ¬ (2 * q + k + 1 ≤ i ∧ i < 3 * q) by omega, ↓reduceIte],
          fun rI tI => by
            simp only [fwdSweep, id_eq, Nat.add_sub_cancel]; rw [show arr.a = a from rfl, show arr.b = b from rfl, hst3]; dsimp only [fwdSweep]; congr 1; congr 1; congr 1; congr 1
            · funext i; by_cases h : i = 3 * q + k + 1
              · subst h; simp only [resM1, show 3 * q + k + 1 ≤ 3 * q + k + 1 ∧ 3 * q + k + 1 < 4 * q by omega, and_self, ↓reduceIte]
              · simp only [h, show ¬ (3 * q + k + 1 ≤ i ∧ i < 4 * q) by omega, ↓reduceIte]
            · funext i; by_cases h : i = 3 * q + k + 1
              · subst h; simp only [tmpM1, show 3 * q + k + 1 ≤ 3 * q + k + 1 ∧ 3 * q + k + 1 < 4 * q by omega, and_self, ↓reduceIte]
              · simp only [h, show ¬ (3 * q + k + 1 ≤ i ∧ i < 4 * q) by omega, ↓reduceIte]⟩⟩
  | succ rem' ih =>
    intro k s b0 b1 b2 b3 pr0 pr1 pr2 pr3 resM0 tmpM0 hkr hpc hrun hload hloadH hfm hmod hagr
      hr0 hr1 hr2 hr3 hr8 hr9 hr11 hr12 hr13 hr14 hr19 hr25 hr26 hr27 hd0 hd2 hd8 hd9
      hb0 hb1 hb2 hb3 hpr0 hpr1 hpr2 hpr3
    have hk : k + 1 < q := by omega
    let arr := arrOfMem a b p s.mem
    obtain ⟨s1, hS1, hpc1, hrun1, hmem1, hsp1, hreg1, h1r0, h1r1, h1r2, h1r3, hv1, h1d4, h1d5, h1d6, h1d7⟩ :=
      opt_fwd_p1a hk hpc hrun hload hfm hr0 hr1 hr2 hr3 hr27 a (arr.u k) (arr.u (q + k)) (arr.u (2 * q + k)) (arr.u (3 * q + k)) hd9 rfl rfl rfl rfl
    obtain ⟨s2, hS2, hpc2, hrun2, hmem2, hsp2, hreg2, hv2, h2d16, h2d17, h2d18, h2d19⟩ :=
      opt_fwd_p1b hk hpc1 hrun1 (hmem1 ▸ hload) (hmem1 ▸ hfm) h1r0 h1r1 h1r2 h1r3
        (by rw [hreg1 8#5 (by decide) (by decide) (by decide) (by decide), hr8])
        b0 b1 b2 b3 (fpMul64 (arr.u k) a) (fpMul64 (arr.u (q + k)) a) (fpMul64 (arr.u (2 * q + k)) a) (fpMul64 (arr.u (3 * q + k)) a)
        ((hv1 16#5 (by decide) (by decide) (by decide) (by decide)).trans hb0)
        ((hv1 17#5 (by decide) (by decide) (by decide) (by decide)).trans hb1)
        ((hv1 18#5 (by decide) (by decide) (by decide) (by decide)).trans hb2)
        ((hv1 19#5 (by decide) (by decide) (by decide) (by decide)).trans hb3)
        h1d4 h1d5 h1d6 h1d7
    let tv0 := fpMul64 b0 (fpMul64 (arr.u k) a); let tv1 := fpMul64 b1 (fpMul64 (arr.u (q + k)) a)
    let tv2 := fpMul64 b2 (fpMul64 (arr.u (2 * q + k)) a); let tv3 := fpMul64 b3 (fpMul64 (arr.u (3 * q + k)) a)
    have hfm2 : DirectFastMemOk Z x22 x23 p (4 * q) s2.mem := by
      rw [hmem2, hmem1]
      exact (((hfm.writeTmp (show k + 1 < 4 * q by omega) tv0).writeTmp (show q + k + 1 < 4 * q by omega) tv1).writeTmp
        (show 2 * q + k + 1 < 4 * q by omega) tv2).writeTmp (show 3 * q + k + 1 < 4 * q by omega) tv3
    have hload2 : solveDirectOptCode.LoadedA s2.mem := by
      rw [hmem2, hmem1]
      have hl1 := loadedA_write64 (v := tv0) hload (hfm.wrTmp (k + 1) (by omega) (by omega))
      have hf1 := hfm.writeTmp (show k + 1 < 4 * q by omega) tv0
      have hl2 := loadedA_write64 (v := tv1) hl1 (hf1.wrTmp (q + k + 1) (by omega) (by omega))
      have hf2 := hf1.writeTmp (show q + k + 1 < 4 * q by omega) tv1
      have hl3 := loadedA_write64 (v := tv2) hl2 (hf2.wrTmp (2 * q + k + 1) (by omega) (by omega))
      have hf3 := hf2.writeTmp (show 2 * q + k + 1 < 4 * q by omega) tv2
      exact loadedA_write64 hl3 (hf3.wrTmp (3 * q + k + 1) (by omega) (by omega))
    have hloadH2 : solveDirectHookCode.LoadedA s2.mem := by
      rw [hmem2, hmem1]
      have hl1 := loadedA_write64 (v := tv0) hloadH (hfm.wrTmp (k + 1) (by omega) (by omega))
      have hf1 := hfm.writeTmp (show k + 1 < 4 * q by omega) tv0
      have hl2 := loadedA_write64 (v := tv1) hl1 (hf1.wrTmp (q + k + 1) (by omega) (by omega))
      have hf2 := hf1.writeTmp (show q + k + 1 < 4 * q by omega) tv1
      have hl3 := loadedA_write64 (v := tv2) hl2 (hf2.wrTmp (2 * q + k + 1) (by omega) (by omega))
      have hf3 := hf2.writeTmp (show 2 * q + k + 1 < 4 * q by omega) tv2
      exact loadedA_write64 hl3 (hf3.wrTmp (3 * q + k + 1) (by omega) (by omega))
    have hmod2 : MemModScratch Z p (4 * q) mBase s2.mem := by
      rw [hmem2, hmem1]
      exact memModScratch_writeTmp (memModScratch_writeTmp (memModScratch_writeTmp (memModScratch_writeTmp hmod (by omega) (by omega) _) (by omega) (by omega) _) (by omega) (by omega) _) (by omega) (by omega) _
    have hmod2s : MemModScratch Z p (4 * q) s.mem s2.mem := by
      rw [hmem2, hmem1]
      exact memModScratch_writeTmp (memModScratch_writeTmp (memModScratch_writeTmp (memModScratch_writeTmp (memModScratch_refl _ _ _ _) (by omega) (by omega) _) (by omega) (by omega) _) (by omega) (by omega) _) (by omega) (by omega) _
    have ⟨hr2_eq, hl2_eq, hd2_eq, _⟩ := arrOfMem_eq_of_scratch (by omega) hg hfm hmod2s
    let tmpM1 := fun i => if i = 3 * q + k + 1 then tv3 else if i = 2 * q + k + 1 then tv2 else if i = q + k + 1 then tv1 else if i = k + 1 then tv0 else tmpM0 i
    have hagr2 : OptMapsAgree p (4 * q) s2.mem resM0 tmpM1 := by
      rw [hmem2, hmem1]
      exact optMapsAgree_writeTmp (by omega) hg (by omega) (by omega) (optMapsAgree_writeTmp (by omega) hg (by omega) (by omega)
        (optMapsAgree_writeTmp (by omega) hg (by omega) (by omega) (optMapsAgree_writeTmp (by omega) hg (by omega) (by omega) hagr tv0) tv1) tv2) tv3
    have h2r : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → s2.regs.read j = s.regs.read j :=
      fun j a0 a1 a2 a3 => by rw [hreg2]; exact hreg1 j a0 a1 a2 a3
    obtain ⟨s3, hS3, hpc3, hrun3, hmem3, hsp3, hreg3, hv3, h3d16, h3d17, h3d18, h3d19, h3d28, h3d29, h3d30, h3d31⟩ :=
      opt_fwd_p2 hk hpc2 hrun2 hload2 hfm2 (hreg2 ▸ h1r0) (hreg2 ▸ h1r1) (hreg2 ▸ h1r2) (hreg2 ▸ h1r3)
        ((h2r 25#5 (by decide) (by decide) (by decide) (by decide)).trans hr25)
        ((h2r 26#5 (by decide) (by decide) (by decide) (by decide)).trans hr26)
        a b tv0 tv1 tv2 tv3
        (arr.d (k + 1)) (arr.d (q + k + 1)) (arr.d (2 * q + k + 1)) (arr.d (3 * q + k + 1))
        (arr.l (k + 1)) (arr.l (q + k + 1)) (arr.l (2 * q + k + 1)) (arr.l (3 * q + k + 1))
        ((hv2 9#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv1 9#5 (by decide) (by decide) (by decide) (by decide)).trans hd9))
        ((hv2 8#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv1 8#5 (by decide) (by decide) (by decide) (by decide)).trans hd8))
        h2d16 h2d17 h2d18 h2d19
        (hd2_eq _ (by omega)) (hd2_eq _ (by omega)) (hd2_eq _ (by omega)) (hd2_eq _ (by omega))
        (hl2_eq _ (by omega)) (hl2_eq _ (by omega)) (hl2_eq _ (by omega)) (hl2_eq _ (by omega))
    let sub0 : Word := (fp3Op fpFormat64 false true tv0 (arr.l (k + 1)) (arr.d (k + 1))).1
    let sub1 : Word := (fp3Op fpFormat64 false true tv1 (arr.l (q + k + 1)) (arr.d (q + k + 1))).1
    let sub2 : Word := (fp3Op fpFormat64 false true tv2 (arr.l (2 * q + k + 1)) (arr.d (2 * q + k + 1))).1
    let sub3 : Word := (fp3Op fpFormat64 false true tv3 (arr.l (3 * q + k + 1)) (arr.d (3 * q + k + 1))).1
    let dn0 : Word := (fp3Op fpFormat64 false false a sub0 b).1
    let dn1 : Word := (fp3Op fpFormat64 false false a sub1 b).1
    let dn2 : Word := (fp3Op fpFormat64 false false a sub2 b).1
    let dn3 : Word := (fp3Op fpFormat64 false false a sub3 b).1
    obtain ⟨s4, hS4, hrun4, hmem4, hsp4, hreg4, hv4, hres4⟩ :=
      steps_4_pivot_checks (s := s3) (pc := 0x1f00cc4#64) (next := 0x1f00ce4#64) (v0 := dn0) (v1 := dn1) (v2 := dn2) (v3 := dn3)
        hpc3 (by decide) hrun3 (hmem3 ▸ hload2)
        (fun j hj => by apply memDR_opt <;> (rw [BitVec.toNat_add]; simp [BitVec.toNat_ofNat]; omega))
        dirPivotFwd.i0 dirPivotFwd.i1 dirPivotFwd.i2 dirPivotFwd.i3 dirPivotFwd.i4 dirPivotFwd.i5 dirPivotFwd.i6 dirPivotFwd.i7
        h3d16 h3d17 h3d18 h3d19
    have hS14 := Core.Steps.trans (Core.Steps.trans (Core.Steps.trans hS1 hS2) hS3) hS4
    have h4v : ∀ v : BitVec 5, s4.readVReg64 v = s3.readVReg64 v := fun v => by simp only [State.readVReg64, State.readVReg128, hv4]
    have h4r : ∀ j : BitVec 5, s4.regs.read j = s2.regs.read j := fun j => by rw [hreg4, hreg3]
    have h4v8 : s4.readVReg64 8#5 = b := (h4v 8#5).trans ((hv3 8#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hv2 8#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv1 8#5 (by decide) (by decide) (by decide) (by decide)).trans hd8)))
    have h4v9 : s4.readVReg64 9#5 = a := (h4v 9#5).trans ((hv3 9#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hv2 9#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv1 9#5 (by decide) (by decide) (by decide) (by decide)).trans hd9)))
    have h4callee : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → s4.regs.read j = s.regs.read j := fun j h1 h2 => by
      rw [h4r]; exact h2r j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)
    rcases hres4 with hfb4 | ⟨hpc4, hz0, hz1, hz2, hz3⟩
    · exact ⟨s4, hS14, hrun4, hsp4.trans (hsp3.trans (hsp2.trans hsp1)), (hmem4.trans hmem3) ▸ hload2, (hmem4.trans hmem3) ▸ hloadH2,
        (hmem4.trans hmem3) ▸ hfm2, (hmem4.trans hmem3) ▸ hmod2, h4callee, h4v8, h4v9, .inl hfb4⟩
    · obtain ⟨s5, hS5, hpc5, hrun5, hmem5, hsp5, hreg5, hv5, h5d16, h5d17, h5d18, h5d19, h5d28, h5d29, h5d30, h5d31⟩ :=
        opt_fwd_p3a hk hpc4 hrun4 ((hmem4.trans hmem3) ▸ hload2) ((hmem4.trans hmem3) ▸ hfm2)
          ((h4r 0#5).trans (hreg2 ▸ h1r0)) ((h4r 1#5).trans (hreg2 ▸ h1r1))
          ((h4r 2#5).trans (hreg2 ▸ h1r2)) ((h4r 3#5).trans (hreg2 ▸ h1r3))
          ((h4r 9#5).trans ((h2r 9#5 (by decide) (by decide) (by decide) (by decide)).trans hr9))
          (fpNeg fpFormat64 a) dn0 dn1 dn2 dn3 pr0 pr1 pr2 pr3
          (arr.l (k + 1)) (arr.l (q + k + 1)) (arr.l (2 * q + k + 1)) (arr.l (3 * q + k + 1))
          (arr.r (k + 1)) (arr.r (q + k + 1)) (arr.r (2 * q + k + 1)) (arr.r (3 * q + k + 1))
          ((h4v 0#5).trans ((hv3 0#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hv2 0#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv1 0#5 (by decide) (by decide) (by decide) (by decide)).trans hd0))))
          ((h4v 2#5).trans ((hv3 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hv2 2#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv1 2#5 (by decide) (by decide) (by decide) (by decide)).trans hd2))))
          ((h4v 16#5).trans h3d16) ((h4v 17#5).trans h3d17) ((h4v 18#5).trans h3d18) ((h4v 19#5).trans h3d19)
          ((h4v 20#5).trans ((hv3 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hv2 20#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv1 20#5 (by decide) (by decide) (by decide) (by decide)).trans hpr0))))
          ((h4v 21#5).trans ((hv3 21#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hv2 21#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv1 21#5 (by decide) (by decide) (by decide) (by decide)).trans hpr1))))
          ((h4v 22#5).trans ((hv3 22#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hv2 22#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv1 22#5 (by decide) (by decide) (by decide) (by decide)).trans hpr2))))
          ((h4v 23#5).trans ((hv3 23#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hv2 23#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv1 23#5 (by decide) (by decide) (by decide) (by decide)).trans hpr3))))
          ((h4v 28#5).trans h3d28) ((h4v 29#5).trans h3d29) ((h4v 30#5).trans h3d30) ((h4v 31#5).trans h3d31)
          (by rw [hmem4, hmem3]; exact hr2_eq _ (by omega)) (by rw [hmem4, hmem3]; exact hr2_eq _ (by omega))
          (by rw [hmem4, hmem3]; exact hr2_eq _ (by omega)) (by rw [hmem4, hmem3]; exact hr2_eq _ (by omega))
      let bo0 := fpDiv64 one64 dn0; let bo1 := fpDiv64 one64 dn1; let bo2 := fpDiv64 one64 dn2; let bo3 := fpDiv64 one64 dn3
      let rhs0 : Word := (fp3Op fpFormat64 false false (fpMul64 (arr.l (k + 1)) (fpNeg fpFormat64 a)) pr0 (arr.r (k + 1))).1
      let rhs1 : Word := (fp3Op fpFormat64 false false (fpMul64 (arr.l (q + k + 1)) (fpNeg fpFormat64 a)) pr1 (arr.r (q + k + 1))).1
      let rhs2 : Word := (fp3Op fpFormat64 false false (fpMul64 (arr.l (2 * q + k + 1)) (fpNeg fpFormat64 a)) pr2 (arr.r (2 * q + k + 1))).1
      let rhs3 : Word := (fp3Op fpFormat64 false false (fpMul64 (arr.l (3 * q + k + 1)) (fpNeg fpFormat64 a)) pr3 (arr.r (3 * q + k + 1))).1
      obtain ⟨s6, hS6, hpc6, hrun6, hmem6, hsp6, hreg6, hv6, h6d20, h6d21, h6d22, h6d23⟩ :=
        opt_fwd_p3b hk hq32 hpc5 hrun5 ((hmem5.trans (hmem4.trans hmem3)) ▸ hload2) ((hmem5.trans (hmem4.trans hmem3)) ▸ hfm2)
          (by rw [hreg5]; exact (h4r 0#5).trans (hreg2 ▸ h1r0)) (by rw [hreg5]; exact (h4r 1#5).trans (hreg2 ▸ h1r1))
          (by rw [hreg5]; exact (h4r 2#5).trans (hreg2 ▸ h1r2)) (by rw [hreg5]; exact (h4r 3#5).trans (hreg2 ▸ h1r3))
          (by rw [hreg5]; exact (h4r 14#5).trans ((h2r 14#5 (by decide) (by decide) (by decide) (by decide)).trans hr14))
          (by rw [hreg5]; exact (h4r 19#5).trans ((h2r 19#5 (by decide) (by decide) (by decide) (by decide)).trans hr19))
          bo0 bo1 bo2 bo3 rhs0 rhs1 rhs2 rhs3 h5d16 h5d17 h5d18 h5d19 h5d28 h5d29 h5d30 h5d31
      let ro0 := fpMul64 bo0 rhs0; let ro1 := fpMul64 bo1 rhs1; let ro2 := fpMul64 bo2 rhs2; let ro3 := fpMul64 bo3 rhs3
      have hm5 : s5.mem = s2.mem := hmem5.trans (hmem4.trans hmem3)
      have hfm6 : DirectFastMemOk Z x22 x23 p (4 * q) s6.mem := by
        rw [hmem6, hm5]
        exact (((hfm2.writeRes (show k + 1 < 4 * q by omega) ro0).writeRes (show q + k + 1 < 4 * q by omega) ro1).writeRes
          (show 2 * q + k + 1 < 4 * q by omega) ro2).writeRes (show 3 * q + k + 1 < 4 * q by omega) ro3
      have hload6 : solveDirectOptCode.LoadedA s6.mem := by
        rw [hmem6, hm5]
        have hl1 := loadedA_write64 (v := ro0) hload2 (hfm2.wrRes (k + 1) (by omega))
        have hf1 := hfm2.writeRes (show k + 1 < 4 * q by omega) ro0
        have hl2 := loadedA_write64 (v := ro1) hl1 (hf1.wrRes (q + k + 1) (by omega))
        have hf2 := hf1.writeRes (show q + k + 1 < 4 * q by omega) ro1
        have hl3 := loadedA_write64 (v := ro2) hl2 (hf2.wrRes (2 * q + k + 1) (by omega))
        have hf3 := hf2.writeRes (show 2 * q + k + 1 < 4 * q by omega) ro2
        exact loadedA_write64 hl3 (hf3.wrRes (3 * q + k + 1) (by omega))
      have hloadH6 : solveDirectHookCode.LoadedA s6.mem := by
        rw [hmem6, hm5]
        have hl1 := loadedA_write64 (v := ro0) hloadH2 (hfm2.wrRes (k + 1) (by omega))
        have hf1 := hfm2.writeRes (show k + 1 < 4 * q by omega) ro0
        have hl2 := loadedA_write64 (v := ro1) hl1 (hf1.wrRes (q + k + 1) (by omega))
        have hf2 := hf1.writeRes (show q + k + 1 < 4 * q by omega) ro1
        have hl3 := loadedA_write64 (v := ro2) hl2 (hf2.wrRes (2 * q + k + 1) (by omega))
        have hf3 := hf2.writeRes (show 2 * q + k + 1 < 4 * q by omega) ro2
        exact loadedA_write64 hl3 (hf3.wrRes (3 * q + k + 1) (by omega))
      have hmod6 : MemModScratch Z p (4 * q) mBase s6.mem := by
        rw [hmem6, hm5]
        exact memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes hmod2 (by omega) _) (by omega) _) (by omega) _) (by omega) _
      have hmod6s : MemModScratch Z p (4 * q) s.mem s6.mem := by
        rw [hmem6, hm5]
        exact memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes hmod2s (by omega) _) (by omega) _) (by omega) _) (by omega) _
      have ⟨hr6_eq, hl6_eq, hd6_eq, hu6_eq⟩ := arrOfMem_eq_of_scratch (by omega) hg hfm hmod6s
      let resM1 := fun i => if i = 3 * q + k + 1 then ro3 else if i = 2 * q + k + 1 then ro2 else if i = q + k + 1 then ro1 else if i = k + 1 then ro0 else resM0 i
      have hagr6 : OptMapsAgree p (4 * q) s6.mem resM1 tmpM1 := by
        rw [hmem6, hm5]
        exact optMapsAgree_writeRes (by omega) hg (by omega) (optMapsAgree_writeRes (by omega) hg (by omega)
          (optMapsAgree_writeRes (by omega) hg (by omega) (optMapsAgree_writeRes (by omega) hg (by omega) hagr2 ro0) ro1) ro2) ro3
      have hpc6' : s6.pc = 0x1f00c34#64 := by simpa [show k + 1 < q - 1 by omega] using hpc6
      have h6r : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → s6.regs.read j = s.regs.read j :=
        fun j a0 a1 a2 a3 => by rw [hreg6, hreg5, h4r]; exact h2r j a0 a1 a2 a3
      have h6d0 : s6.readVReg64 0#5 = one64 := (hv6 0#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv5 0#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((h4v 0#5).trans ((hv3 0#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hv2 0#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv1 0#5 (by decide) (by decide) (by decide) (by decide)).trans hd0)))))
      have h6d2 : s6.readVReg64 2#5 = fpNeg fpFormat64 a := (hv6 2#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv5 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((h4v 2#5).trans ((hv3 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hv2 2#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv1 2#5 (by decide) (by decide) (by decide) (by decide)).trans hd2)))))
      have h6d8 : s6.readVReg64 8#5 = b := (hv6 8#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv5 8#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4v8)
      have h6d9 : s6.readVReg64 9#5 = a := (hv6 9#5 (by decide) (by decide) (by decide) (by decide)).trans ((hv5 9#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4v9)
      obtain ⟨sf, hSf, hrunF, hspF, hloadF, hloadHF, hfmF, hmodF, hcalleeF, hv8F, hv9F, hresF⟩ :=
        ih (k + 1) s6 bo0 bo1 bo2 bo3 ro0 ro1 ro2 ro3 resM1 tmpM1 (by omega) hpc6' hrun6 hload6 hloadH6 hfm6 hmod6 hagr6
          (by rw [hreg6, hreg5, h4r 0#5, hreg2, h1r0])
          (by rw [hreg6, hreg5, h4r 1#5, hreg2, h1r1, show q + k + 1 = q + (k + 1) by omega])
          (by rw [hreg6, hreg5, h4r 2#5, hreg2, h1r2, show 2 * q + k + 1 = 2 * q + (k + 1) by omega])
          (by rw [hreg6, hreg5, h4r 3#5, hreg2, h1r3, show 3 * q + k + 1 = 3 * q + (k + 1) by omega])
          ((h6r 8#5 (by decide) (by decide) (by decide) (by decide)).trans hr8)
          ((h6r 9#5 (by decide) (by decide) (by decide) (by decide)).trans hr9)
          ((h6r 11#5 (by decide) (by decide) (by decide) (by decide)).trans hr11)
          ((h6r 12#5 (by decide) (by decide) (by decide) (by decide)).trans hr12)
          ((h6r 13#5 (by decide) (by decide) (by decide) (by decide)).trans hr13)
          ((h6r 14#5 (by decide) (by decide) (by decide) (by decide)).trans hr14)
          ((h6r 19#5 (by decide) (by decide) (by decide) (by decide)).trans hr19)
          ((h6r 25#5 (by decide) (by decide) (by decide) (by decide)).trans hr25)
          ((h6r 26#5 (by decide) (by decide) (by decide) (by decide)).trans hr26)
          ((h6r 27#5 (by decide) (by decide) (by decide) (by decide)).trans hr27)
          h6d0 h6d2 h6d8 h6d9
          ((hv6 16#5 (by decide) (by decide) (by decide) (by decide)).trans h5d16)
          ((hv6 17#5 (by decide) (by decide) (by decide) (by decide)).trans h5d17)
          ((hv6 18#5 (by decide) (by decide) (by decide) (by decide)).trans h5d18)
          ((hv6 19#5 (by decide) (by decide) (by decide) (by decide)).trans h5d19)
          h6d20 h6d21 h6d22 h6d23
      have hSall := Core.Steps.trans (Core.Steps.trans (Core.Steps.trans hS14 hS5) hS6) hSf
      have hspAll : sf.sp = s.sp := hspF.trans (hsp6.trans (hsp5.trans (hsp4.trans (hsp3.trans (hsp2.trans hsp1)))))
      have hcalAll : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → sf.regs.read j = s.regs.read j :=
        fun j h1 h2 => (hcalleeF j h1 h2).trans (by rw [hreg6, hreg5]; exact h4callee j h1 h2)
      rcases hresF with hfbF | ⟨hpcF, hf0, hf1, hf2, hf3, hf8, hf9, hf11, hf12, hf13,
          boF0, boF1, boF2, boF3, roF0, roF1, roF2, roF3, resMF, tmpMF,
          hfd16, hfd17, hfd18, hfd19, hfd20, hfd21, hfd22, hfd23, hagrF,
          hrm0, hrm1, hrm2, hrm3, hpresF, hsw0, hsw1, hsw2, hsw3⟩
      · exact ⟨sf, hSall, hrunF, hspAll, hloadF, hloadHF, hfmF, hmodF, hcalAll, hv8F, hv9F, .inl hfbF⟩
      · have hcongr : ∀ st len, 1 ≤ st → st + len ≤ 4 * q → ∀ bv pv rI tI,
            fwdSweep (arrOfMem a b p s6.mem) id st len bv pv rI tI = fwdSweep arr id st len bv pv rI tI :=
          fun st len _ h2 bv pv rI tI => fwdSweep_arr_congr (arrOfMem a b p s6.mem) arr st len bv pv rI tI rfl rfl
            (fun i hi => hr6_eq i (by omega)) (fun i hi => hl6_eq i (by omega))
            (fun i hi => hd6_eq i (by omega)) (fun i hi => hu6_eq i (by omega))
        have hsw0' : ∀ rI tI, fwdSweep arr id (k + 1 + 1) (rem' + 1) bo0 ro0 rI tI = _ := fun rI tI => (hcongr _ _ (by omega) (by omega) _ _ _ _).symm.trans (hsw0 rI tI)
        have hsw1' : ∀ rI tI, fwdSweep arr id (q + (k + 1) + 1) (rem' + 1) bo1 ro1 rI tI = _ := fun rI tI => (hcongr _ _ (by omega) (by omega) _ _ _ _).symm.trans (hsw1 rI tI)
        have hsw2' : ∀ rI tI, fwdSweep arr id (2 * q + (k + 1) + 1) (rem' + 1) bo2 ro2 rI tI = _ := fun rI tI => (hcongr _ _ (by omega) (by omega) _ _ _ _).symm.trans (hsw2 rI tI)
        have hsw3' : ∀ rI tI, fwdSweep arr id (3 * q + (k + 1) + 1) (rem' + 1) bo3 ro3 rI tI = _ := fun rI tI => (hcongr _ _ (by omega) (by omega) _ _ _ _).symm.trans (hsw3 rI tI)
        have hst0 : thomasFwdStep a b (arr.u k) (arr.l (k + 1)) (arr.d (k + 1)) (arr.r (k + 1)) b0 pr0 = some (tv0, bo0, ro0) := thomasFwdStep_some hz0
        have hst1 : thomasFwdStep a b (arr.u (q + k)) (arr.l (q + k + 1)) (arr.d (q + k + 1)) (arr.r (q + k + 1)) b1 pr1 = some (tv1, bo1, ro1) := thomasFwdStep_some hz1
        have hst2 : thomasFwdStep a b (arr.u (2 * q + k)) (arr.l (2 * q + k + 1)) (arr.d (2 * q + k + 1)) (arr.r (2 * q + k + 1)) b2 pr2 = some (tv2, bo2, ro2) := thomasFwdStep_some hz2
        have hst3 : thomasFwdStep a b (arr.u (3 * q + k)) (arr.l (3 * q + k + 1)) (arr.d (3 * q + k + 1)) (arr.r (3 * q + k + 1)) b3 pr3 = some (tv3, bo3, ro3) := thomasFwdStep_some hz3
        have hkeep_k0 := hpresF (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
        have hkeep_k1 := hpresF (q + k + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
        have hkeep_k2 := hpresF (2 * q + k + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
        have hkeep_k3 := hpresF (3 * q + k + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
        have hrmk0 : resMF (k + 1) = ro0 ∧ tmpMF (k + 1) = tv0 := by simpa only [resM1, tmpM1, show k + 1 ≠ 3 * q + k + 1 by omega, show k + 1 ≠ 2 * q + k + 1 by omega, show k + 1 ≠ q + k + 1 by omega, and_self, ↓reduceIte] using hkeep_k0
        have hrmk1 : resMF (q + k + 1) = ro1 ∧ tmpMF (q + k + 1) = tv1 := by simpa only [resM1, tmpM1, show q + k + 1 ≠ 3 * q + k + 1 by omega, show q + k + 1 ≠ 2 * q + k + 1 by omega, and_self, ↓reduceIte] using hkeep_k1
        have hrmk2 : resMF (2 * q + k + 1) = ro2 ∧ tmpMF (2 * q + k + 1) = tv2 := by simpa only [resM1, tmpM1, show 2 * q + k + 1 ≠ 3 * q + k + 1 by omega, and_self, ↓reduceIte] using hkeep_k2
        have hrmk3 : resMF (3 * q + k + 1) = ro3 ∧ tmpMF (3 * q + k + 1) = tv3 := by simpa only [resM1, tmpM1, and_self, ↓reduceIte] using hkeep_k3
        refine ⟨sf, hSall, hrunF, hspAll, hloadF, hloadHF, hfmF, hmodF, hcalAll, hv8F, hv9F,
          .inr ⟨hpcF, hf0, hf1, hf2, hf3, hf8, hf9, hf11, hf12, hf13,
            boF0, boF1, boF2, boF3, roF0, roF1, roF2, roF3, resMF, tmpMF,
            hfd16, hfd17, hfd18, hfd19, hfd20, hfd21, hfd22, hfd23, hagrF, hrm0, hrm1, hrm2, hrm3,
            fun i hi hn0 hn1 hn2 hn3 => by
              have hp := hpresF i hi (by omega) (by omega) (by omega) (by omega)
              have hne0 : i ≠ k + 1 := fun h => hn0 (by omega)
              have hne1 : i ≠ q + k + 1 := fun h => hn1 (by omega)
              have hne2 : i ≠ 2 * q + k + 1 := fun h => hn2 (by omega)
              have hne3 : i ≠ 3 * q + k + 1 := fun h => hn3 (by omega)
              simpa [resM1, tmpM1, hne0, hne1, hne2, hne3] using hp,
            fun rI tI => by
              rw [fwdSweep]; simp only [id_eq, Nat.add_sub_cancel]
              rw [show arr.a = a from rfl, show arr.b = b from rfl, hst0]; dsimp only; rw [hsw0']; congr 1; congr 1; congr 1; congr 1
              · funext i; by_cases h1 : k + 1 + 1 ≤ i ∧ i < q
                · simp only [h1, show k + 1 ≤ i ∧ i < q by omega, and_self, ↓reduceIte]
                · by_cases h2 : i = k + 1
                  · subst h2; simp only [hrmk0.1, show k + 1 ≤ k + 1 ∧ k + 1 < q by omega, and_self, ↓reduceIte, ite_self]
                  · simp only [h1, h2, show ¬ (k + 1 ≤ i ∧ i < q) by omega, ↓reduceIte]
              · funext i; by_cases h1 : k + 1 + 1 ≤ i ∧ i < q
                · simp only [h1, show k + 1 ≤ i ∧ i < q by omega, and_self, ↓reduceIte]
                · by_cases h2 : i = k + 1
                  · subst h2; simp only [hrmk0.2, show k + 1 ≤ k + 1 ∧ k + 1 < q by omega, and_self, ↓reduceIte, ite_self]
                  · simp only [h1, h2, show ¬ (k + 1 ≤ i ∧ i < q) by omega, ↓reduceIte],
            fun rI tI => by
              rw [fwdSweep]; simp only [id_eq, Nat.add_sub_cancel]
              rw [show arr.a = a from rfl, show arr.b = b from rfl, hst1]; dsimp only
              have hidx : q + k + 1 + 1 = q + (k + 1) + 1 := by omega
              rw [hidx, hsw1']; congr 1; congr 1; congr 1; congr 1
              · funext i; by_cases h1 : q + (k + 1) + 1 ≤ i ∧ i < 2 * q
                · simp only [h1, show q + k + 1 ≤ i ∧ i < 2 * q by omega, and_self, ↓reduceIte]
                · by_cases h2 : i = q + k + 1
                  · subst h2; simp only [hrmk1.1, show q + k + 1 ≤ q + k + 1 ∧ q + k + 1 < 2 * q by omega, and_self, ↓reduceIte, ite_self]
                  · simp only [h1, h2, show ¬ (q + k + 1 ≤ i ∧ i < 2 * q) by omega, ↓reduceIte]
              · funext i; by_cases h1 : q + (k + 1) + 1 ≤ i ∧ i < 2 * q
                · simp only [h1, show q + k + 1 ≤ i ∧ i < 2 * q by omega, and_self, ↓reduceIte]
                · by_cases h2 : i = q + k + 1
                  · subst h2; simp only [hrmk1.2, show q + k + 1 ≤ q + k + 1 ∧ q + k + 1 < 2 * q by omega, and_self, ↓reduceIte, ite_self]
                  · simp only [h1, h2, show ¬ (q + k + 1 ≤ i ∧ i < 2 * q) by omega, ↓reduceIte],
            fun rI tI => by
              rw [fwdSweep]; simp only [id_eq, Nat.add_sub_cancel]
              rw [show arr.a = a from rfl, show arr.b = b from rfl, hst2]; dsimp only
              have hidx : 2 * q + k + 1 + 1 = 2 * q + (k + 1) + 1 := by omega
              rw [hidx, hsw2']; congr 1; congr 1; congr 1; congr 1
              · funext i; by_cases h1 : 2 * q + (k + 1) + 1 ≤ i ∧ i < 3 * q
                · simp only [h1, show 2 * q + k + 1 ≤ i ∧ i < 3 * q by omega, and_self, ↓reduceIte]
                · by_cases h2 : i = 2 * q + k + 1
                  · subst h2; simp only [hrmk2.1, show 2 * q + k + 1 ≤ 2 * q + k + 1 ∧ 2 * q + k + 1 < 3 * q by omega, and_self, ↓reduceIte, ite_self]
                  · simp only [h1, h2, show ¬ (2 * q + k + 1 ≤ i ∧ i < 3 * q) by omega, ↓reduceIte]
              · funext i; by_cases h1 : 2 * q + (k + 1) + 1 ≤ i ∧ i < 3 * q
                · simp only [h1, show 2 * q + k + 1 ≤ i ∧ i < 3 * q by omega, and_self, ↓reduceIte]
                · by_cases h2 : i = 2 * q + k + 1
                  · subst h2; simp only [hrmk2.2, show 2 * q + k + 1 ≤ 2 * q + k + 1 ∧ 2 * q + k + 1 < 3 * q by omega, and_self, ↓reduceIte, ite_self]
                  · simp only [h1, h2, show ¬ (2 * q + k + 1 ≤ i ∧ i < 3 * q) by omega, ↓reduceIte],
            fun rI tI => by
              rw [fwdSweep]; simp only [id_eq, Nat.add_sub_cancel]
              rw [show arr.a = a from rfl, show arr.b = b from rfl, hst3]; dsimp only
              have hidx : 3 * q + k + 1 + 1 = 3 * q + (k + 1) + 1 := by omega
              rw [hidx, hsw3']; congr 1; congr 1; congr 1; congr 1
              · funext i; by_cases h1 : 3 * q + (k + 1) + 1 ≤ i ∧ i < 4 * q
                · simp only [h1, show 3 * q + k + 1 ≤ i ∧ i < 4 * q by omega, and_self, ↓reduceIte]
                · by_cases h2 : i = 3 * q + k + 1
                  · subst h2; simp only [hrmk3.1, show 3 * q + k + 1 ≤ 3 * q + k + 1 ∧ 3 * q + k + 1 < 4 * q by omega, and_self, ↓reduceIte, ite_self]
                  · simp only [h1, h2, show ¬ (3 * q + k + 1 ≤ i ∧ i < 4 * q) by omega, ↓reduceIte]
              · funext i; by_cases h1 : 3 * q + (k + 1) + 1 ≤ i ∧ i < 4 * q
                · simp only [h1, show 3 * q + k + 1 ≤ i ∧ i < 4 * q by omega, and_self, ↓reduceIte]
                · by_cases h2 : i = 3 * q + k + 1
                  · subst h2; simp only [hrmk3.2, show 3 * q + k + 1 ≤ 3 * q + k + 1 ∧ 3 * q + k + 1 < 4 * q by omega, and_self, ↓reduceIte, ite_self]
                  · simp only [h1, h2, show ¬ (3 * q + k + 1 ≤ i ∧ i < 4 * q) by omega, ↓reduceIte]⟩⟩


/-- Decoded single `CHECK_FINITE` (4 words, scratch `x4`, fail `0x1f00e8c`) and `CHECK_NOT_NEGZERO` (3 words, scratch `x4`, fail `0x1f00e8c`). -/
private structure DirectFinDec (pc : Word) (dreg : BitVec 5) : Prop where
  i0 : (solveDirectOptCode.fetch pc).bind Arm64.decode = some (.fmovGprVec true 1#2 0#2 6#3 dreg 4#5)
  i1 : (solveDirectOptCode.fetch (pc + 4#64)).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 4#5) (.gpr 4#5) 52 62)
  i2 : (solveDirectOptCode.fetch (pc + 8#64)).bind Arm64.decode = some (.addSubImm .W64 .SUBS .xzr (.gpr 4#5) 0x7ff#12 false)
  i3 : (solveDirectOptCode.fetch (pc + 12#64)).bind Arm64.decode = some (.bCond .EQ (0x1f00e8c#64 - (pc + 12#64)))

private structure DirectNzDec (pc : Word) (dreg : BitVec 5) : Prop where
  i0 : (solveDirectOptCode.fetch pc).bind Arm64.decode = some (.fmovGprVec true 1#2 0#2 6#3 dreg 4#5)
  i1 : (solveDirectOptCode.fetch (pc + 4#64)).bind Arm64.decode = some (.logicalImm .W64 .EOR (.gpr 4#5) (.gpr 4#5) 0x8000000000000000#64)
  i2 : (solveDirectOptCode.fetch (pc + 8#64)).bind Arm64.decode = some (.cbz .W64 false (.gpr 4#5) (0x1f00e8c#64 - (pc + 8#64)))

private theorem dirFin1 : DirectFinDec 0x1f00d4c#64 16#5 := ⟨rfl, rfl, rfl, rfl⟩
private theorem dirFin2 : DirectFinDec 0x1f00d5c#64 17#5 := ⟨rfl, rfl, rfl, rfl⟩
private theorem dirFin3 : DirectFinDec 0x1f00d6c#64 18#5 := ⟨rfl, rfl, rfl, rfl⟩
private theorem dirFin4 : DirectFinDec 0x1f00d7c#64 20#5 := ⟨rfl, rfl, rfl, rfl⟩
private theorem dirFin5 : DirectFinDec 0x1f00d8c#64 21#5 := ⟨rfl, rfl, rfl, rfl⟩
private theorem dirFin6 : DirectFinDec 0x1f00d9c#64 22#5 := ⟨rfl, rfl, rfl, rfl⟩
private theorem dirNz1  : DirectNzDec  0x1f00dac#64 20#5 := ⟨rfl, rfl, rfl⟩
private theorem dirNz2  : DirectNzDec  0x1f00db8#64 21#5 := ⟨rfl, rfl, rfl⟩
private theorem dirNz3  : DirectNzDec  0x1f00dc4#64 22#5 := ⟨rfl, rfl, rfl⟩
private theorem dirFinB1 : DirectFinDec 0x1f00e54#64 21#5 := ⟨rfl, rfl, rfl, rfl⟩
private theorem dirFinB2 : DirectFinDec 0x1f00e64#64 22#5 := ⟨rfl, rfl, rfl, rfl⟩
private theorem dirFinB3 : DirectFinDec 0x1f00e74#64 23#5 := ⟨rfl, rfl, rfl, rfl⟩

private theorem run_1_fin {s : State} {pc next : Word} {dreg : BitVec 5} {v : Word}
    (fd : DirectFinDec pc dreg) (hpc : s.pc = pc) (hnext : pc + 16#64 = next)
    (hrun : s.status = .Running) (hload : solveDirectOptCode.LoadedA s.mem)
    (hD : ∀ k < 4, DR.mem (pc + BitVec.ofNat 64 (4 * k))) (hv : s.readVReg64 dreg = v) :
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.vregs = s.vregs ∧
      (∀ j : BitVec 5, j ≠ 4#5 → s'.regs.read j = s.regs.read j) ∧
      (s'.pc = 0x1f00e8c#64 ∨ (s'.pc = next ∧ isFinite64 v = true)) := by
  have hF := steps_check_finite (D := DR) (c := solveDirectOptCode) (s := s) (pc := pc) (failPc := 0x1f00e8c#64)
    (dreg := dreg) (tmp := 4#5) (by decide) hpc hrun hload hD fd.i0 fd.i1 fd.i2 fd.i3
  dsimp only at hF; rw [hv] at hF
  obtain ⟨vt, ps, hF⟩ := hF
  cases hf : isFinite64 v
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hF
    exact ⟨_, hF, hrun, rfl, rfl, rfl, fun j hj => by simp [read_write_ne _ hj], .inl rfl⟩
  · simp only [hf, ↓reduceIte] at hF
    exact ⟨_, hF, hrun, rfl, rfl, rfl, fun j hj => by simp [read_write_ne _ hj], .inr ⟨hnext, rfl⟩⟩

private theorem run_1_nz {s : State} {pc next : Word} {dreg : BitVec 5} {v : Word}
    (nd : DirectNzDec pc dreg) (hpc : s.pc = pc) (hnext : pc + 12#64 = next)
    (hrun : s.status = .Running) (hload : solveDirectOptCode.LoadedA s.mem)
    (hD : ∀ k < 3, DR.mem (pc + BitVec.ofNat 64 (4 * k))) (hv : s.readVReg64 dreg = v) :
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.vregs = s.vregs ∧
      (∀ j : BitVec 5, j ≠ 4#5 → s'.regs.read j = s.regs.read j) ∧
      (s'.pc = 0x1f00e8c#64 ∨ (s'.pc = next ∧ notNegZero64 v = true)) := by
  have hN := steps_check_not_negzero (D := DR) (c := solveDirectOptCode) (s := s) (pc := pc) (failPc := 0x1f00e8c#64)
    (dreg := dreg) (tmp := 4#5) (by decide) hpc hrun hload hD nd.i0 nd.i1 nd.i2
  dsimp only at hN; rw [hv] at hN
  obtain ⟨vt, hN⟩ := hN
  cases hn : notNegZero64 v
  · simp only [hn, Bool.false_eq_true, ↓reduceIte] at hN
    exact ⟨_, hN, hrun, rfl, rfl, rfl, fun j hj => by simp [read_write_ne _ hj], .inl rfl⟩
  · simp only [hn, ↓reduceIte] at hN
    exact ⟨_, hN, hrun, rfl, rfl, rfl, fun j hj => by simp [read_write_ne _ hj], .inr ⟨hnext, rfl⟩⟩

/-- `0x1f00d4c..0x1f00dd0`: all 6 post-forward finiteness checks + 3 non-negative-zero checks. -/
private theorem opt_post_fwd_checks {s : State} {b0 b1 b2 p0 p1 p2 : Word}
    (hpc : s.pc = 0x1f00d4c#64) (hrun : s.status = .Running) (hload : solveDirectOptCode.LoadedA s.mem)
    (hb0 : s.readVReg64 16#5 = b0) (hb1 : s.readVReg64 17#5 = b1) (hb2 : s.readVReg64 18#5 = b2)
    (hp0 : s.readVReg64 20#5 = p0) (hp1 : s.readVReg64 21#5 = p1) (hp2 : s.readVReg64 22#5 = p2) :
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.vregs = s.vregs ∧
      (∀ j : BitVec 5, j ≠ 4#5 → s'.regs.read j = s.regs.read j) ∧
      (s'.pc = 0x1f00e8c#64 ∨
       (s'.pc = 0x1f00dd0#64 ∧
        isFinite64 b0 = true ∧ isFinite64 b1 = true ∧ isFinite64 b2 = true ∧
        isFinite64 p0 = true ∧ isFinite64 p1 = true ∧ isFinite64 p2 = true ∧
        notNegZero64 p0 = true ∧ notNegZero64 p1 = true ∧ notNegZero64 p2 = true)) := by
  have hd4 : ∀ pc : Word, 0x1f00d4c ≤ pc.toNat → pc.toNat ≤ 0x1f00dc4 → ∀ k < 4, DR.mem (pc + BitVec.ofNat 64 (4 * k)) := by
    intro pc h1 h2 k hk; apply memDR_opt <;> (rw [BitVec.toNat_add]; simp [BitVec.toNat_ofNat]; omega)
  obtain ⟨s1, h1, hr1, hm1, hsp1, hv1, hk1, res1⟩ := run_1_fin (next := 0x1f00d5c#64) (v := b0) dirFin1 hpc (by decide) hrun hload (hd4 0x1f00d4c#64 (by decide) (by decide)) hb0
  rcases res1 with fb | ⟨pc1, fb0⟩
  · exact ⟨s1, h1, hr1, hm1, hsp1, hv1, hk1, .inl fb⟩
  obtain ⟨s2, h2, hr2, hm2, hsp2, hv2, hk2, res2⟩ := run_1_fin (next := 0x1f00d6c#64) (v := b1) dirFin2 pc1 (by decide) hr1 (hm1 ▸ hload) (hd4 0x1f00d5c#64 (by decide) (by decide)) (by simp only [State.readVReg64, State.readVReg128, hv1]; exact hb1)
  rcases res2 with fb | ⟨pc2, fb1⟩
  · exact ⟨s2, h1.trans h2, hr2, hm2.trans hm1, hsp2.trans hsp1, hv2.trans hv1, fun j hj => (hk2 j hj).trans (hk1 j hj), .inl fb⟩
  obtain ⟨s3, h3, hr3, hm3, hsp3, hv3, hk3, res3⟩ := run_1_fin (next := 0x1f00d7c#64) (v := b2) dirFin3 pc2 (by decide) hr2 ((hm2.trans hm1) ▸ hload) (hd4 0x1f00d6c#64 (by decide) (by decide)) (by simp only [State.readVReg64, State.readVReg128, hv2, hv1]; exact hb2)
  rcases res3 with fb | ⟨pc3, fb2⟩
  · exact ⟨s3, (h1.trans h2).trans h3, hr3, hm3.trans (hm2.trans hm1), hsp3.trans (hsp2.trans hsp1), hv3.trans (hv2.trans hv1), fun j hj => (hk3 j hj).trans ((hk2 j hj).trans (hk1 j hj)), .inl fb⟩
  obtain ⟨s4, h4, hr4, hm4, hsp4, hv4, hk4, res4⟩ := run_1_fin (next := 0x1f00d8c#64) (v := p0) dirFin4 pc3 (by decide) hr3 ((hm3.trans (hm2.trans hm1)) ▸ hload) (hd4 0x1f00d7c#64 (by decide) (by decide)) (by simp only [State.readVReg64, State.readVReg128, hv3, hv2, hv1]; exact hp0)
  have h14 := ((h1.trans h2).trans h3).trans h4
  have hm14 := hm4.trans (hm3.trans (hm2.trans hm1))
  have hsp14 := hsp4.trans (hsp3.trans (hsp2.trans hsp1))
  have hv14 := hv4.trans (hv3.trans (hv2.trans hv1))
  have hk14 : ∀ j : BitVec 5, j ≠ 4#5 → s4.regs.read j = s.regs.read j := fun j hj => (hk4 j hj).trans ((hk3 j hj).trans ((hk2 j hj).trans (hk1 j hj)))
  rcases res4 with fb | ⟨pc4, fp0⟩
  · exact ⟨s4, h14, hr4, hm14, hsp14, hv14, hk14, .inl fb⟩
  obtain ⟨s5, h5, hr5, hm5, hsp5, hv5, hk5, res5⟩ := run_1_fin (next := 0x1f00d9c#64) (v := p1) dirFin5 pc4 (by decide) hr4 (hm14 ▸ hload) (hd4 0x1f00d8c#64 (by decide) (by decide)) (by simp only [State.readVReg64, State.readVReg128, hv14]; exact hp1)
  rcases res5 with fb | ⟨pc5, fp1⟩
  · exact ⟨s5, h14.trans h5, hr5, hm5.trans hm14, hsp5.trans hsp14, hv5.trans hv14, fun j hj => (hk5 j hj).trans (hk14 j hj), .inl fb⟩
  obtain ⟨s6, h6, hr6, hm6, hsp6, hv6, hk6, res6⟩ := run_1_fin (next := 0x1f00dac#64) (v := p2) dirFin6 pc5 (by decide) hr5 ((hm5.trans hm14) ▸ hload) (hd4 0x1f00d9c#64 (by decide) (by decide)) (by simp only [State.readVReg64, State.readVReg128, hv5, hv14]; exact hp2)
  have h16 := (h14.trans h5).trans h6; have hm16 := hm6.trans (hm5.trans hm14)
  have hsp16 := hsp6.trans (hsp5.trans hsp14); have hv16 := hv6.trans (hv5.trans hv14)
  have hk16 : ∀ j : BitVec 5, j ≠ 4#5 → s6.regs.read j = s.regs.read j := fun j hj => (hk6 j hj).trans ((hk5 j hj).trans (hk14 j hj))
  rcases res6 with fb | ⟨pc6, fp2⟩
  · exact ⟨s6, h16, hr6, hm16, hsp16, hv16, hk16, .inl fb⟩
  obtain ⟨s7, h7, hr7, hm7, hsp7, hv7, hk7, res7⟩ := run_1_nz (next := 0x1f00db8#64) (v := p0) dirNz1 pc6 (by decide) hr6 (hm16 ▸ hload) (fun k hk => hd4 0x1f00dac#64 (by decide) (by decide) k (by omega)) (by simp only [State.readVReg64, State.readVReg128, hv16]; exact hp0)
  rcases res7 with fb | ⟨pc7, np0⟩
  · exact ⟨s7, h16.trans h7, hr7, hm7.trans hm16, hsp7.trans hsp16, hv7.trans hv16, fun j hj => (hk7 j hj).trans (hk16 j hj), .inl fb⟩
  obtain ⟨s8, h8, hr8, hm8, hsp8, hv8, hk8, res8⟩ := run_1_nz (next := 0x1f00dc4#64) (v := p1) dirNz2 pc7 (by decide) hr7 ((hm7.trans hm16) ▸ hload) (fun k hk => hd4 0x1f00db8#64 (by decide) (by decide) k (by omega)) (by simp only [State.readVReg64, State.readVReg128, hv7, hv16]; exact hp1)
  rcases res8 with fb | ⟨pc8, np1⟩
  · exact ⟨s8, (h16.trans h7).trans h8, hr8, hm8.trans (hm7.trans hm16), hsp8.trans (hsp7.trans hsp16), hv8.trans (hv7.trans hv16), fun j hj => (hk8 j hj).trans ((hk7 j hj).trans (hk16 j hj)), .inl fb⟩
  obtain ⟨s9, h9, hr9, hm9, hsp9, hv9, hk9, res9⟩ := run_1_nz (next := 0x1f00dd0#64) (v := p2) dirNz3 pc8 (by decide) hr8 ((hm8.trans (hm7.trans hm16)) ▸ hload) (fun k hk => hd4 0x1f00dc4#64 (by decide) (by decide) k (by omega)) (by simp only [State.readVReg64, State.readVReg128, hv8, hv7, hv16]; exact hp2)
  have h19 := ((h16.trans h7).trans h8).trans h9
  have hm19 := hm9.trans (hm8.trans (hm7.trans hm16))
  have hsp19 := hsp9.trans (hsp8.trans (hsp7.trans hsp16))
  have hv19 := hv9.trans (hv8.trans (hv7.trans hv16))
  have hk19 : ∀ j : BitVec 5, j ≠ 4#5 → s9.regs.read j = s.regs.read j := fun j hj => (hk9 j hj).trans ((hk8 j hj).trans ((hk7 j hj).trans (hk16 j hj)))
  rcases res9 with fb | ⟨pc9, np2⟩
  · exact ⟨s9, h19, hr9, hm19, hsp19, hv19, hk19, .inl fb⟩
  · exact ⟨s9, h19, hr9, hm19, hsp19, hv19, hk19, .inr ⟨pc9, fb0, fb1, fb2, fp0, fp1, fp2, np0, np1, np2⟩⟩

/-- `0x1f00dd0..0x1f00e00`: write boundary `tmp[q], tmp[2q], tmp[3q]`. -/
private theorem opt_write_bnd_tmps {Z : Word → Prop} {x22 x23 : Word} {p : DirectPtrs} {q : Nat} {s : State}
    (hq : 2 ≤ q) (hpc : s.pc = 0x1f00dd0#64) (hrun : s.status = .Running) (hload : solveDirectOptCode.LoadedA s.mem)
    (hfm : DirectFastMemOk Z x22 x23 p (4 * q) s.mem)
    (h0 : s.regs.read 0#5 = off8 (q - 1)) (h1 : s.regs.read 1#5 = off8 (2 * q - 1)) (h2 : s.regs.read 2#5 = off8 (3 * q - 1))
    (h8 : s.regs.read 8#5 = p.tmp) (h11 : s.regs.read 11#5 = off8 q) (h12 : s.regs.read 12#5 = off8 (2 * q))
    (h13 : s.regs.read 13#5 = off8 (3 * q)) (h27 : s.regs.read 27#5 = p.u)
    (a b0 b1 b2 u0 u1 u2 : Word)
    (ha : s.readVReg64 9#5 = a) (hb0 : s.readVReg64 16#5 = b0) (hb1 : s.readVReg64 17#5 = b1) (hb2 : s.readVReg64 18#5 = b2)
    (hu0 : s.mem.read64 (p.u + off8 (q - 1)) = u0) (hu1 : s.mem.read64 (p.u + off8 (2 * q - 1)) = u1)
    (hu2 : s.mem.read64 (p.u + off8 (3 * q - 1)) = u2) :
    let tb0 := fpMul64 b0 (fpMul64 u0 a); let tb1 := fpMul64 b1 (fpMul64 u1 a); let tb2 := fpMul64 b2 (fpMul64 u2 a)
    let m1 := s.mem.write64 (p.tmp + off8 q) tb0
    let m2 := m1.write64 (p.tmp + off8 (2 * q)) tb1
    let m3 := m2.write64 (p.tmp + off8 (3 * q)) tb2
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.pc = 0x1f00e00#64 ∧ s'.status = .Running ∧
      s'.mem = m3 ∧ s'.sp = s.sp ∧ s'.regs = s.regs ∧
      (∀ v : BitVec 5, v ≠ 4#5 → v ≠ 5#5 → v ≠ 6#5 → s'.readVReg64 v = s.readVReg64 v) := by
  have i0 : (solveDirectOptCode.fetch 0x1f00dd0#64).bind Arm64.decode = some (.ldrSimd .D64 4#5 (.RegOffset (.gpr 27#5) (.gpr 0#5) .UXTX 0)) := rfl
  have i1 : (solveDirectOptCode.fetch 0x1f00dd4#64).bind Arm64.decode = some (.ldrSimd .D64 5#5 (.RegOffset (.gpr 27#5) (.gpr 1#5) .UXTX 0)) := rfl
  have i2 : (solveDirectOptCode.fetch 0x1f00dd8#64).bind Arm64.decode = some (.ldrSimd .D64 6#5 (.RegOffset (.gpr 27#5) (.gpr 2#5) .UXTX 0)) := rfl
  have i3 : (solveDirectOptCode.fetch 0x1f00ddc#64).bind Arm64.decode = some (.fpDataProc2 1#2 9#5 0#4 4#5 4#5) := rfl
  have i4 : (solveDirectOptCode.fetch 0x1f00de0#64).bind Arm64.decode = some (.fpDataProc2 1#2 9#5 0#4 5#5 5#5) := rfl
  have i5 : (solveDirectOptCode.fetch 0x1f00de4#64).bind Arm64.decode = some (.fpDataProc2 1#2 9#5 0#4 6#5 6#5) := rfl
  have i6 : (solveDirectOptCode.fetch 0x1f00de8#64).bind Arm64.decode = some (.fpDataProc2 1#2 4#5 0#4 16#5 4#5) := rfl
  have i7 : (solveDirectOptCode.fetch 0x1f00dec#64).bind Arm64.decode = some (.fpDataProc2 1#2 5#5 0#4 17#5 5#5) := rfl
  have i8 : (solveDirectOptCode.fetch 0x1f00df0#64).bind Arm64.decode = some (.fpDataProc2 1#2 6#5 0#4 18#5 6#5) := rfl
  have i9 : (solveDirectOptCode.fetch 0x1f00df4#64).bind Arm64.decode = some (.strSimd .D64 4#5 (.RegOffset (.gpr 8#5) (.gpr 11#5) .UXTX 0)) := rfl
  have i10 : (solveDirectOptCode.fetch 0x1f00df8#64).bind Arm64.decode = some (.strSimd .D64 5#5 (.RegOffset (.gpr 8#5) (.gpr 12#5) .UXTX 0)) := rfl
  have i11 : (solveDirectOptCode.fetch 0x1f00dfc#64).bind Arm64.decode = some (.strSimd .D64 6#5 (.RegOffset (.gpr 8#5) (.gpr 13#5) .UXTX 0)) := rfl
  let ua0 := fpMul64 u0 a; let ua1 := fpMul64 u1 a; let ua2 := fpMul64 u2 a
  let tb0 := fpMul64 b0 ua0; let tb1 := fpMul64 b1 ua1; let tb2 := fpMul64 b2 ua2
  have t0 := step_ldrD_reg (s := s) (pc := 0x1f00dd0#64) (next := 0x1f00dd4#64) (t := 4#5) (n := 27#5) (m := 0#5) (by decide) (by decide) hpc (by decide) hrun (memDR_opt' 0x1f00dd0#64) hload i0 (by rw [h27, h0]) (hfm.rdU (q - 1) (by omega)) hu0
  let v0 := s.vregs.write 4#5 (u0.zeroExtend 128); let s1 : State := { s with pc := 0x1f00dd4#64, vregs := v0 }
  have t1 := step_ldrD_reg (s := s1) (pc := 0x1f00dd4#64) (next := 0x1f00dd8#64) (t := 5#5) (n := 27#5) (m := 1#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00dd4#64) hload i1 (by rw [h27, h1]) (hfm.rdU (2 * q - 1) (by omega)) hu1
  let v1 := v0.write 5#5 (u1.zeroExtend 128); let s2 : State := { s with pc := 0x1f00dd8#64, vregs := v1 }
  have t2 := step_ldrD_reg (s := s2) (pc := 0x1f00dd8#64) (next := 0x1f00ddc#64) (t := 6#5) (n := 27#5) (m := 2#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00dd8#64) hload i2 (by rw [h27, h2]) (hfm.rdU (3 * q - 1) (by omega)) hu2
  let v2 := v1.write 6#5 (u2.zeroExtend 128); let s3 : State := { s with pc := 0x1f00ddc#64, vregs := v2 }
  have hs3_9 : s3.readVReg64 9#5 = a := by simp only [State.readVReg64, State.readVReg128, s3, v2, v1, v0, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 4#5)]; exact ha
  obtain ⟨f3, t3⟩ := step_fmul64 (s := s3) (pc := 0x1f00ddc#64) (next := 0x1f00de0#64) (d := 4#5) (n := 4#5) (m := 9#5) rfl (by decide) hrun (memDR_opt' 0x1f00ddc#64) hload i3
    (by simp only [State.readVReg64, State.readVReg128, s3, v2, v1, v0, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 5#5), vread64_write_eq]) hs3_9 (rfl : fpMul64 u0 a = ua0)
  let v3 := v2.write 4#5 (ua0.zeroExtend 128); let s4 : State := { s with pc := 0x1f00de0#64, vregs := v3, fpsr := f3 }
  obtain ⟨f4, t4⟩ := step_fmul64 (s := s4) (pc := 0x1f00de0#64) (next := 0x1f00de4#64) (d := 5#5) (n := 5#5) (m := 9#5) rfl (by decide) hrun (memDR_opt' 0x1f00de0#64) hload i4
    (by simp only [State.readVReg64, State.readVReg128, s4, v3, v2, v1, vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 4#5), vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 6#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, s4, v3, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 4#5)]; exact hs3_9) (rfl : fpMul64 u1 a = ua1)
  let v4 := v3.write 5#5 (ua1.zeroExtend 128); let s5 : State := { s with pc := 0x1f00de4#64, vregs := v4, fpsr := f4 }
  obtain ⟨f5, t5⟩ := step_fmul64 (s := s5) (pc := 0x1f00de4#64) (next := 0x1f00de8#64) (d := 6#5) (n := 6#5) (m := 9#5) rfl (by decide) hrun (memDR_opt' 0x1f00de4#64) hload i5
    (by simp only [State.readVReg64, State.readVReg128, s5, v4, v3, v2, vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 4#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, s5, v4, v3, vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 4#5)]; exact hs3_9) (rfl : fpMul64 u2 a = ua2)
  let v5 := v4.write 6#5 (ua2.zeroExtend 128); let s6 : State := { s with pc := 0x1f00de8#64, vregs := v5, fpsr := f5 }
  have hk6 : ∀ v : BitVec 5, v ≠ 4#5 → v ≠ 5#5 → v ≠ 6#5 → s6.readVReg64 v = s.readVReg64 v := fun v a4 a5 a6 => by
    simp only [State.readVReg64, State.readVReg128, s6, v5, v4, v3, v2, v1, v0, vread64_write_ne _ a6, vread64_write_ne _ a5, vread64_write_ne _ a4]
  obtain ⟨f6, t6⟩ := step_fmul64 (s := s6) (pc := 0x1f00de8#64) (next := 0x1f00dec#64) (d := 4#5) (n := 16#5) (m := 4#5) rfl (by decide) hrun (memDR_opt' 0x1f00de8#64) hload i6
    ((hk6 16#5 (by decide) (by decide) (by decide)).trans hb0)
    (by simp only [State.readVReg64, State.readVReg128, s6, v5, v4, v3, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 5#5), vread64_write_eq]) (rfl : fpMul64 b0 ua0 = tb0)
  let v6 := v5.write 4#5 (tb0.zeroExtend 128); let s7 : State := { s with pc := 0x1f00dec#64, vregs := v6, fpsr := f6 }
  obtain ⟨f7, t7⟩ := step_fmul64 (s := s7) (pc := 0x1f00dec#64) (next := 0x1f00df0#64) (d := 5#5) (n := 17#5) (m := 5#5) rfl (by decide) hrun (memDR_opt' 0x1f00dec#64) hload i7
    (by simp only [State.readVReg64, State.readVReg128, s7, v6, vread64_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 4#5)]; exact (hk6 17#5 (by decide) (by decide) (by decide)).trans hb1)
    (by simp only [State.readVReg64, State.readVReg128, s7, v6, v5, v4, vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 4#5), vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 6#5), vread64_write_eq]) (rfl : fpMul64 b1 ua1 = tb1)
  let v7 := v6.write 5#5 (tb1.zeroExtend 128); let s8 : State := { s with pc := 0x1f00df0#64, vregs := v7, fpsr := f7 }
  obtain ⟨f8, t8⟩ := step_fmul64 (s := s8) (pc := 0x1f00df0#64) (next := 0x1f00df4#64) (d := 6#5) (n := 18#5) (m := 6#5) rfl (by decide) hrun (memDR_opt' 0x1f00df0#64) hload i8
    (by simp only [State.readVReg64, State.readVReg128, s8, v7, v6, vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 4#5)]; exact (hk6 18#5 (by decide) (by decide) (by decide)).trans hb2)
    (by simp only [State.readVReg64, State.readVReg128, s8, v7, v6, v5, vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 5#5), vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 4#5), vread64_write_eq]) (rfl : fpMul64 b2 ua2 = tb2)
  let v8 := v7.write 6#5 (tb2.zeroExtend 128); let s9 : State := { s with pc := 0x1f00df4#64, vregs := v8, fpsr := f8 }
  have t9 := step_strD_reg (s := s9) (pc := 0x1f00df4#64) (next := 0x1f00df8#64) (t := 4#5) (n := 8#5) (m := 11#5) (val := tb0) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00df4#64) hload i9 (by rw [h8, h11]) (hfm.wrTmp q (by omega) (by omega))
    (by simp only [State.readVReg64, State.readVReg128, s9, v8, v7, v6, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 5#5), vread64_write_eq])
  let m1 := s.mem.write64 (p.tmp + off8 q) tb0
  have hload1 : solveDirectOptCode.LoadedA m1 := loadedA_write64 (v := tb0) hload (hfm.wrTmp q (by omega) (by omega))
  have hfm1 := hfm.writeTmp (show q < 4 * q by omega) tb0
  let s10 : State := { s with pc := 0x1f00df8#64, mem := m1, vregs := v8, fpsr := f8 }
  have t10 := step_strD_reg (s := s10) (pc := 0x1f00df8#64) (next := 0x1f00dfc#64) (t := 5#5) (n := 8#5) (m := 12#5) (val := tb1) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00df8#64) hload1 i10 (by rw [h8, h12]) (hfm1.wrTmp (2 * q) (by omega) (by omega))
    (by simp only [State.readVReg64, State.readVReg128, s10, v8, v7, vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 6#5), vread64_write_eq])
  let m2 := m1.write64 (p.tmp + off8 (2 * q)) tb1
  have hload2 : solveDirectOptCode.LoadedA m2 := loadedA_write64 (v := tb1) hload1 (hfm1.wrTmp (2 * q) (by omega) (by omega))
  have hfm2 := hfm1.writeTmp (show 2 * q < 4 * q by omega) tb1
  let s11 : State := { s with pc := 0x1f00dfc#64, mem := m2, vregs := v8, fpsr := f8 }
  have t11 := step_strD_reg (s := s11) (pc := 0x1f00dfc#64) (next := 0x1f00e00#64) (t := 6#5) (n := 8#5) (m := 13#5) (val := tb2) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00dfc#64) hload2 i11 (by rw [h8, h13]) (hfm2.wrTmp (3 * q) (by omega) (by omega))
    (by simp only [State.readVReg64, State.readVReg128, s11, v8, vread64_write_eq])
  let m3 := m2.write64 (p.tmp + off8 (3 * q)) tb2
  let s12 : State := { s with pc := 0x1f00e00#64, mem := m3, vregs := v8, fpsr := f8 }
  exact ⟨s12, Core.Steps.trans t0 (Core.Steps.trans t1 (Core.Steps.trans t2 (Core.Steps.trans t3 (Core.Steps.trans t4 (Core.Steps.trans t5 (Core.Steps.trans t6 (Core.Steps.trans t7 (Core.Steps.trans t8 (Core.Steps.trans t9 (Core.Steps.trans t10 t11)))))))))),
    rfl, hrun, rfl, rfl, rfl,
    fun v a4 a5 a6 => by simp only [State.readVReg64, State.readVReg128, s12, v8, v7, v6, v5, v4, v3, v2, v1, v0, vread64_write_ne _ a6, vread64_write_ne _ a5, vread64_write_ne _ a4]⟩

/-- `0x1f00e00..0x1f00e30`: load `tmp[c*q+k]`, decrement `x0..x3` by `-8`, load `res[c*q+k-1]`. -/
private theorem opt_bwd_p1 {Z : Word → Prop} {x22 x23 : Word} {p : DirectPtrs} {q k : Nat} {s : State}
    (hk1 : 1 ≤ k) (hk2 : k < q) (hpc : s.pc = 0x1f00e00#64) (hrun : s.status = .Running)
    (hload : solveDirectOptCode.LoadedA s.mem) (hfm : DirectFastMemOk Z x22 x23 p (4 * q) s.mem)
    (h0 : s.regs.read 0#5 = off8 k) (h1 : s.regs.read 1#5 = off8 (q + k))
    (h2 : s.regs.read 2#5 = off8 (2 * q + k)) (h3 : s.regs.read 3#5 = off8 (3 * q + k))
    (h8 : s.regs.read 8#5 = p.tmp) (h19 : s.regs.read 19#5 = p.res)
    (tv0 tv1 tv2 tv3 rv0 rv1 rv2 rv3 : Word)
    (ht0 : s.mem.read64 (p.tmp + off8 k) = tv0) (ht1 : s.mem.read64 (p.tmp + off8 (q + k)) = tv1)
    (ht2 : s.mem.read64 (p.tmp + off8 (2 * q + k)) = tv2) (ht3 : s.mem.read64 (p.tmp + off8 (3 * q + k)) = tv3)
    (hr0 : s.mem.read64 (p.res + off8 (k - 1)) = rv0) (hr1 : s.mem.read64 (p.res + off8 (q + k - 1)) = rv1)
    (hr2 : s.mem.read64 (p.res + off8 (2 * q + k - 1)) = rv2) (hr3 : s.mem.read64 (p.res + off8 (3 * q + k - 1)) = rv3) :
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.pc = 0x1f00e30#64 ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → s'.regs.read j = s.regs.read j) ∧
      s'.regs.read 0#5 = off8 (k - 1) ∧ s'.regs.read 1#5 = off8 (q + k - 1) ∧
      s'.regs.read 2#5 = off8 (2 * q + k - 1) ∧ s'.regs.read 3#5 = off8 (3 * q + k - 1) ∧
      (∀ v : BitVec 5, v ≠ 4#5 → v ≠ 5#5 → v ≠ 6#5 → v ≠ 7#5 → v ≠ 24#5 → v ≠ 25#5 → v ≠ 26#5 → v ≠ 27#5 → s'.readVReg64 v = s.readVReg64 v) ∧
      s'.readVReg64 4#5 = tv0 ∧ s'.readVReg64 5#5 = tv1 ∧ s'.readVReg64 6#5 = tv2 ∧ s'.readVReg64 7#5 = tv3 ∧
      s'.readVReg64 24#5 = rv0 ∧ s'.readVReg64 25#5 = rv1 ∧ s'.readVReg64 26#5 = rv2 ∧ s'.readVReg64 27#5 = rv3 := by
  have i0 : (solveDirectOptCode.fetch 0x1f00e00#64).bind Arm64.decode = some (.ldrSimd .D64 4#5 (.RegOffset (.gpr 8#5) (.gpr 0#5) .UXTX 0)) := rfl
  have i1 : (solveDirectOptCode.fetch 0x1f00e04#64).bind Arm64.decode = some (.ldrSimd .D64 5#5 (.RegOffset (.gpr 8#5) (.gpr 1#5) .UXTX 0)) := rfl
  have i2 : (solveDirectOptCode.fetch 0x1f00e08#64).bind Arm64.decode = some (.ldrSimd .D64 6#5 (.RegOffset (.gpr 8#5) (.gpr 2#5) .UXTX 0)) := rfl
  have i3 : (solveDirectOptCode.fetch 0x1f00e0c#64).bind Arm64.decode = some (.ldrSimd .D64 7#5 (.RegOffset (.gpr 8#5) (.gpr 3#5) .UXTX 0)) := rfl
  have i4 : (solveDirectOptCode.fetch 0x1f00e10#64).bind Arm64.decode = some (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 0#5) 8#12 false) := rfl
  have i5 : (solveDirectOptCode.fetch 0x1f00e14#64).bind Arm64.decode = some (.addSubImm .W64 .SUB (.gpr 1#5) (.gpr 1#5) 8#12 false) := rfl
  have i6 : (solveDirectOptCode.fetch 0x1f00e18#64).bind Arm64.decode = some (.addSubImm .W64 .SUB (.gpr 2#5) (.gpr 2#5) 8#12 false) := rfl
  have i7 : (solveDirectOptCode.fetch 0x1f00e1c#64).bind Arm64.decode = some (.addSubImm .W64 .SUB (.gpr 3#5) (.gpr 3#5) 8#12 false) := rfl
  have i8 : (solveDirectOptCode.fetch 0x1f00e20#64).bind Arm64.decode = some (.ldrSimd .D64 24#5 (.RegOffset (.gpr 19#5) (.gpr 0#5) .UXTX 0)) := rfl
  have i9 : (solveDirectOptCode.fetch 0x1f00e24#64).bind Arm64.decode = some (.ldrSimd .D64 25#5 (.RegOffset (.gpr 19#5) (.gpr 1#5) .UXTX 0)) := rfl
  have i10 : (solveDirectOptCode.fetch 0x1f00e28#64).bind Arm64.decode = some (.ldrSimd .D64 26#5 (.RegOffset (.gpr 19#5) (.gpr 2#5) .UXTX 0)) := rfl
  have i11 : (solveDirectOptCode.fetch 0x1f00e2c#64).bind Arm64.decode = some (.ldrSimd .D64 27#5 (.RegOffset (.gpr 19#5) (.gpr 3#5) .UXTX 0)) := rfl
  have t0 := step_ldrD_reg (s := s) (pc := 0x1f00e00#64) (next := 0x1f00e04#64) (t := 4#5) (n := 8#5) (m := 0#5) (by decide) (by decide) hpc (by decide) hrun (memDR_opt' 0x1f00e00#64) hload i0 (by rw [h8, h0]) (hfm.rdTmp k hk1 (by omega)) ht0
  let v0 := s.vregs.write 4#5 (tv0.zeroExtend 128); let s1 : State := { s with pc := 0x1f00e04#64, vregs := v0 }
  have t1 := step_ldrD_reg (s := s1) (pc := 0x1f00e04#64) (next := 0x1f00e08#64) (t := 5#5) (n := 8#5) (m := 1#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00e04#64) hload i1 (by rw [h8, h1]) (hfm.rdTmp (q + k) (by omega) (by omega)) ht1
  let v1 := v0.write 5#5 (tv1.zeroExtend 128); let s2 : State := { s with pc := 0x1f00e08#64, vregs := v1 }
  have t2 := step_ldrD_reg (s := s2) (pc := 0x1f00e08#64) (next := 0x1f00e0c#64) (t := 6#5) (n := 8#5) (m := 2#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00e08#64) hload i2 (by rw [h8, h2]) (hfm.rdTmp (2 * q + k) (by omega) (by omega)) ht2
  let v2 := v1.write 6#5 (tv2.zeroExtend 128); let s3 : State := { s with pc := 0x1f00e0c#64, vregs := v2 }
  have t3 := step_ldrD_reg (s := s3) (pc := 0x1f00e0c#64) (next := 0x1f00e10#64) (t := 7#5) (n := 8#5) (m := 3#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00e0c#64) hload i3 (by rw [h8, h3]) (hfm.rdTmp (3 * q + k) (by omega) (by omega)) ht3
  let v3 := v2.write 7#5 (tv3.zeroExtend 128); let s4 : State := { s with pc := 0x1f00e10#64, vregs := v3 }
  have t4 := step_sub_imm8 (s := s4) (pc := 0x1f00e10#64) (next := 0x1f00e14#64) (d := 0#5) (v := off8 k) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00e10#64) hload i4 h0
  rw [off8_sub8 hk1] at t4
  let r0 := s.regs.write 0#5 (off8 (k - 1)); let s5 : State := { s with pc := 0x1f00e14#64, regs := r0, vregs := v3 }
  have t5 := step_sub_imm8 (s := s5) (pc := 0x1f00e14#64) (next := 0x1f00e18#64) (d := 1#5) (v := off8 (q + k)) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00e14#64) hload i5 (by simp [s5, r0, read_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 0#5), h1])
  rw [off8_sub8 (show 1 ≤ q + k by omega)] at t5
  let r1 := r0.write 1#5 (off8 (q + k - 1)); let s6 : State := { s with pc := 0x1f00e18#64, regs := r1, vregs := v3 }
  have t6 := step_sub_imm8 (s := s6) (pc := 0x1f00e18#64) (next := 0x1f00e1c#64) (d := 2#5) (v := off8 (2 * q + k)) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00e18#64) hload i6 (by simp [s6, r1, r0, read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5), read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 0#5), h2])
  rw [off8_sub8 (show 1 ≤ 2 * q + k by omega)] at t6
  let r2 := r1.write 2#5 (off8 (2 * q + k - 1)); let s7 : State := { s with pc := 0x1f00e1c#64, regs := r2, vregs := v3 }
  have t7 := step_sub_imm8 (s := s7) (pc := 0x1f00e1c#64) (next := 0x1f00e20#64) (d := 3#5) (v := off8 (3 * q + k)) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00e1c#64) hload i7 (by simp [s7, r2, r1, r0, read_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 2#5), read_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 1#5), read_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 0#5), h3])
  rw [off8_sub8 (show 1 ≤ 3 * q + k by omega)] at t7
  let r3 := r2.write 3#5 (off8 (3 * q + k - 1)); let s8 : State := { s with pc := 0x1f00e20#64, regs := r3, vregs := v3 }
  have hr3_19 : r3.read 19#5 = p.res := by simp [r3, r2, r1, r0, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 3#5), read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 2#5), read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 1#5), read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 0#5), h19]
  have hr3_0 : r3.read 0#5 = off8 (k - 1) := by simp [r3, r2, r1, r0, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5), read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5), read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5)]
  have hr3_1 : r3.read 1#5 = off8 (q + k - 1) := by simp [r3, r2, r1, read_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5), read_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5)]
  have hr3_2 : r3.read 2#5 = off8 (2 * q + k - 1) := by simp [r3, r2, read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]
  have hr3_3 : r3.read 3#5 = off8 (3 * q + k - 1) := by simp [r3]
  have t8 := step_ldrD_reg (s := s8) (pc := 0x1f00e20#64) (next := 0x1f00e24#64) (t := 24#5) (n := 19#5) (m := 0#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00e20#64) hload i8 (by simp [s8, hr3_19, hr3_0]) (hfm.rdRes (k - 1) (by omega)) hr0
  let v4 := v3.write 24#5 (rv0.zeroExtend 128); let s9 : State := { s with pc := 0x1f00e24#64, regs := r3, vregs := v4 }
  have t9 := step_ldrD_reg (s := s9) (pc := 0x1f00e24#64) (next := 0x1f00e28#64) (t := 25#5) (n := 19#5) (m := 1#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00e24#64) hload i9 (by simp [s9, hr3_19, hr3_1]) (hfm.rdRes (q + k - 1) (by omega)) hr1
  let v5 := v4.write 25#5 (rv1.zeroExtend 128); let s10 : State := { s with pc := 0x1f00e28#64, regs := r3, vregs := v5 }
  have t10 := step_ldrD_reg (s := s10) (pc := 0x1f00e28#64) (next := 0x1f00e2c#64) (t := 26#5) (n := 19#5) (m := 2#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00e28#64) hload i10 (by simp [s10, hr3_19, hr3_2]) (hfm.rdRes (2 * q + k - 1) (by omega)) hr2
  let v6 := v5.write 26#5 (rv2.zeroExtend 128); let s11 : State := { s with pc := 0x1f00e2c#64, regs := r3, vregs := v6 }
  have t11 := step_ldrD_reg (s := s11) (pc := 0x1f00e2c#64) (next := 0x1f00e30#64) (t := 27#5) (n := 19#5) (m := 3#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00e2c#64) hload i11 (by simp [s11, hr3_19, hr3_3]) (hfm.rdRes (3 * q + k - 1) (by omega)) hr3
  let v7 := v6.write 27#5 (rv3.zeroExtend 128); let s12 : State := { s with pc := 0x1f00e30#64, regs := r3, vregs := v7 }
  exact ⟨s12, Core.Steps.trans t0 (Core.Steps.trans t1 (Core.Steps.trans t2 (Core.Steps.trans t3 (Core.Steps.trans t4 (Core.Steps.trans t5 (Core.Steps.trans t6 (Core.Steps.trans t7 (Core.Steps.trans t8 (Core.Steps.trans t9 (Core.Steps.trans t10 t11)))))))))),
    rfl, hrun, rfl, rfl,
    fun j h0' h1' h2' h3' => by simp [s12, r3, r2, r1, r0, read_write_ne _ h3', read_write_ne _ h2', read_write_ne _ h1', read_write_ne _ h0'],
    hr3_0, hr3_1, hr3_2, hr3_3,
    fun v a4 a5 a6 a7 a24 a25 a26 a27 => by simp only [State.readVReg64, State.readVReg128, s12, v7, v6, v5, v4, v3, v2, v1, v0, vread64_write_ne _ a27, vread64_write_ne _ a26, vread64_write_ne _ a25, vread64_write_ne _ a24, vread64_write_ne _ a7, vread64_write_ne _ a6, vread64_write_ne _ a5, vread64_write_ne _ a4],
    by simp only [State.readVReg64, State.readVReg128, s12, v7, v6, v5, v4, v3, v2, v1, v0, vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 27#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 26#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 25#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 24#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 7#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 6#5), vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 5#5), vread64_write_eq],
    by simp only [State.readVReg64, State.readVReg128, s12, v7, v6, v5, v4, v3, v2, v1, vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 27#5), vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 26#5), vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 25#5), vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 24#5), vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 7#5), vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 6#5), vread64_write_eq],
    by simp only [State.readVReg64, State.readVReg128, s12, v7, v6, v5, v4, v3, v2, vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 27#5), vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 26#5), vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 25#5), vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 24#5), vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 7#5), vread64_write_eq],
    by simp only [State.readVReg64, State.readVReg128, s12, v7, v6, v5, v4, v3, vread64_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 27#5), vread64_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 26#5), vread64_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 25#5), vread64_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 24#5), vread64_write_eq],
    by simp only [State.readVReg64, State.readVReg128, s12, v7, v6, v5, v4, vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 27#5), vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 26#5), vread64_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 25#5), vread64_write_eq],
    by simp only [State.readVReg64, State.readVReg128, s12, v7, v6, v5, vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 27#5), vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 26#5), vread64_write_eq],
    by simp only [State.readVReg64, State.readVReg128, s12, v7, v6, vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 27#5), vread64_write_eq],
    by simp only [State.readVReg64, State.readVReg128, s12, v7, vread64_write_eq]⟩

/-- `0x1f00e30..0x1f00e54`: 4× `fmsub d20..d23`, 4× `str d20..d23`, `cbnz x0, 0x1f00e00`. -/
private theorem opt_bwd_p2 {Z : Word → Prop} {x22 x23 : Word} {p : DirectPtrs} {q k : Nat} {s : State}
    (hk1 : 1 ≤ k) (hk2 : k < q) (hq32 : 4 * q < 2 ^ 32)
    (hpc : s.pc = 0x1f00e30#64) (hrun : s.status = .Running)
    (hload : solveDirectOptCode.LoadedA s.mem) (hfm : DirectFastMemOk Z x22 x23 p (4 * q) s.mem)
    (h0 : s.regs.read 0#5 = off8 (k - 1)) (h1 : s.regs.read 1#5 = off8 (q + k - 1))
    (h2 : s.regs.read 2#5 = off8 (2 * q + k - 1)) (h3 : s.regs.read 3#5 = off8 (3 * q + k - 1))
    (h19 : s.regs.read 19#5 = p.res)
    (tv0 tv1 tv2 tv3 nx0 nx1 nx2 nx3 cur0 cur1 cur2 cur3 : Word)
    (ht0 : s.readVReg64 4#5 = tv0) (ht1 : s.readVReg64 5#5 = tv1) (ht2 : s.readVReg64 6#5 = tv2) (ht3 : s.readVReg64 7#5 = tv3)
    (hn0 : s.readVReg64 20#5 = nx0) (hn1 : s.readVReg64 21#5 = nx1) (hn2 : s.readVReg64 22#5 = nx2) (hn3 : s.readVReg64 23#5 = nx3)
    (hc0 : s.readVReg64 24#5 = cur0) (hc1 : s.readVReg64 25#5 = cur1) (hc2 : s.readVReg64 26#5 = cur2) (hc3 : s.readVReg64 27#5 = cur3) :
    let y0 := thomasBwdStep tv0 nx0 cur0; let y1 := thomasBwdStep tv1 nx1 cur1
    let y2 := thomasBwdStep tv2 nx2 cur2; let y3 := thomasBwdStep tv3 nx3 cur3
    let m1 := s.mem.write64 (p.res + off8 (k - 1)) y0
    let m2 := m1.write64 (p.res + off8 (q + k - 1)) y1
    let m3 := m2.write64 (p.res + off8 (2 * q + k - 1)) y2
    let m4 := m3.write64 (p.res + off8 (3 * q + k - 1)) y3
    ∃ s', Core.Steps HwS (InD DR) s s' ∧
      s'.pc = (if k - 1 ≠ 0 then 0x1f00e00#64 else 0x1f00e54#64) ∧ s'.status = .Running ∧
      s'.mem = m4 ∧ s'.sp = s.sp ∧ s'.regs = s.regs ∧
      (∀ v : BitVec 5, v ≠ 20#5 → v ≠ 21#5 → v ≠ 22#5 → v ≠ 23#5 → s'.readVReg64 v = s.readVReg64 v) ∧
      s'.readVReg64 20#5 = y0 ∧ s'.readVReg64 21#5 = y1 ∧ s'.readVReg64 22#5 = y2 ∧ s'.readVReg64 23#5 = y3 := by
  have i0 : (solveDirectOptCode.fetch 0x1f00e30#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 20#5 true 24#5 4#5 20#5) := rfl
  have i1 : (solveDirectOptCode.fetch 0x1f00e34#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 21#5 true 25#5 5#5 21#5) := rfl
  have i2 : (solveDirectOptCode.fetch 0x1f00e38#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 22#5 true 26#5 6#5 22#5) := rfl
  have i3 : (solveDirectOptCode.fetch 0x1f00e3c#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 23#5 true 27#5 7#5 23#5) := rfl
  have i4 : (solveDirectOptCode.fetch 0x1f00e40#64).bind Arm64.decode = some (.strSimd .D64 20#5 (.RegOffset (.gpr 19#5) (.gpr 0#5) .UXTX 0)) := rfl
  have i5 : (solveDirectOptCode.fetch 0x1f00e44#64).bind Arm64.decode = some (.strSimd .D64 21#5 (.RegOffset (.gpr 19#5) (.gpr 1#5) .UXTX 0)) := rfl
  have i6 : (solveDirectOptCode.fetch 0x1f00e48#64).bind Arm64.decode = some (.strSimd .D64 22#5 (.RegOffset (.gpr 19#5) (.gpr 2#5) .UXTX 0)) := rfl
  have i7 : (solveDirectOptCode.fetch 0x1f00e4c#64).bind Arm64.decode = some (.strSimd .D64 23#5 (.RegOffset (.gpr 19#5) (.gpr 3#5) .UXTX 0)) := rfl
  have i8 : (solveDirectOptCode.fetch 0x1f00e50#64).bind Arm64.decode = some (.cbz .W64 true (.gpr 0#5) (0x1f00e00#64 - 0x1f00e50#64)) := rfl
  let y0 : Word := thomasBwdStep tv0 nx0 cur0; let y1 : Word := thomasBwdStep tv1 nx1 cur1
  let y2 : Word := thomasBwdStep tv2 nx2 cur2; let y3 : Word := thomasBwdStep tv3 nx3 cur3
  obtain ⟨f0, t0⟩ := step_fmsub64 (s := s) (pc := 0x1f00e30#64) (next := 0x1f00e34#64) (d := 20#5) (n := 4#5) (m := 20#5) (a := 24#5) hpc (by decide) hrun (memDR_opt' 0x1f00e30#64) hload i0 ht0 hn0 hc0 rfl
  let v0 := s.vregs.write 20#5 (y0.zeroExtend 128); let s1 : State := { s with pc := 0x1f00e34#64, vregs := v0, fpsr := f0 }
  obtain ⟨f1, t1⟩ := step_fmsub64 (s := s1) (pc := 0x1f00e34#64) (next := 0x1f00e38#64) (d := 21#5) (n := 5#5) (m := 21#5) (a := 25#5) rfl (by decide) hrun (memDR_opt' 0x1f00e34#64) hload i1
    (by simp only [State.readVReg64, State.readVReg128, s1, v0, vread64_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 20#5)]; exact ht1)
    (by simp only [State.readVReg64, State.readVReg128, s1, v0, vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 20#5)]; exact hn1)
    (by simp only [State.readVReg64, State.readVReg128, s1, v0, vread64_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 20#5)]; exact hc1) rfl
  let v1 := v0.write 21#5 (y1.zeroExtend 128); let s2 : State := { s with pc := 0x1f00e38#64, vregs := v1, fpsr := f1 }
  obtain ⟨f2, t2⟩ := step_fmsub64 (s := s2) (pc := 0x1f00e38#64) (next := 0x1f00e3c#64) (d := 22#5) (n := 6#5) (m := 22#5) (a := 26#5) rfl (by decide) hrun (memDR_opt' 0x1f00e38#64) hload i2
    (by simp only [State.readVReg64, State.readVReg128, s2, v1, v0, vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 20#5)]; exact ht2)
    (by simp only [State.readVReg64, State.readVReg128, s2, v1, v0, vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 20#5)]; exact hn2)
    (by simp only [State.readVReg64, State.readVReg128, s2, v1, v0, vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 20#5)]; exact hc2) rfl
  let v2 := v1.write 22#5 (y2.zeroExtend 128); let s3 : State := { s with pc := 0x1f00e3c#64, vregs := v2, fpsr := f2 }
  obtain ⟨f3, t3⟩ := step_fmsub64 (s := s3) (pc := 0x1f00e3c#64) (next := 0x1f00e40#64) (d := 23#5) (n := 7#5) (m := 23#5) (a := 27#5) rfl (by decide) hrun (memDR_opt' 0x1f00e3c#64) hload i3
    (by simp only [State.readVReg64, State.readVReg128, s3, v2, v1, v0, vread64_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 20#5)]; exact ht3)
    (by simp only [State.readVReg64, State.readVReg128, s3, v2, v1, v0, vread64_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 20#5)]; exact hn3)
    (by simp only [State.readVReg64, State.readVReg128, s3, v2, v1, v0, vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 21#5), vread64_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 20#5)]; exact hc3) rfl
  let v3 := v2.write 23#5 (y3.zeroExtend 128); let s4 : State := { s with pc := 0x1f00e40#64, vregs := v3, fpsr := f3 }
  have hv20 : s4.readVReg64 20#5 = y0 := by simp only [State.readVReg64, State.readVReg128, s4, v3, v2, v1, v0, vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 22#5), vread64_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 21#5), vread64_write_eq]
  have hv21 : s4.readVReg64 21#5 = y1 := by simp only [State.readVReg64, State.readVReg128, s4, v3, v2, v1, vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 23#5), vread64_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 22#5), vread64_write_eq]
  have hv22 : s4.readVReg64 22#5 = y2 := by simp only [State.readVReg64, State.readVReg128, s4, v3, v2, vread64_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 23#5), vread64_write_eq]
  have hv23 : s4.readVReg64 23#5 = y3 := by simp only [State.readVReg64, State.readVReg128, s4, v3, vread64_write_eq]
  have t4 := step_strD_reg (s := s4) (pc := 0x1f00e40#64) (next := 0x1f00e44#64) (t := 20#5) (n := 19#5) (m := 0#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00e40#64) hload i4 (by rw [h19, h0]) (hfm.wrRes (k - 1) (by omega)) hv20
  let m1 := s.mem.write64 (p.res + off8 (k - 1)) y0
  have hload1 : solveDirectOptCode.LoadedA m1 := loadedA_write64 hload (hfm.wrRes (k - 1) (by omega))
  have hfm1 := hfm.writeRes (show k - 1 < 4 * q by omega) y0
  let s5 : State := { s with pc := 0x1f00e44#64, mem := m1, vregs := v3, fpsr := f3 }
  have t5 := step_strD_reg (s := s5) (pc := 0x1f00e44#64) (next := 0x1f00e48#64) (t := 21#5) (n := 19#5) (m := 1#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00e44#64) hload1 i5 (by rw [h19, h1]) (hfm1.wrRes (q + k - 1) (by omega)) hv21
  let m2 := m1.write64 (p.res + off8 (q + k - 1)) y1
  have hload2 : solveDirectOptCode.LoadedA m2 := loadedA_write64 hload1 (hfm1.wrRes (q + k - 1) (by omega))
  have hfm2 := hfm1.writeRes (show q + k - 1 < 4 * q by omega) y1
  let s6 : State := { s with pc := 0x1f00e48#64, mem := m2, vregs := v3, fpsr := f3 }
  have t6 := step_strD_reg (s := s6) (pc := 0x1f00e48#64) (next := 0x1f00e4c#64) (t := 22#5) (n := 19#5) (m := 2#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00e48#64) hload2 i6 (by rw [h19, h2]) (hfm2.wrRes (2 * q + k - 1) (by omega)) hv22
  let m3 := m2.write64 (p.res + off8 (2 * q + k - 1)) y2
  have hload3 : solveDirectOptCode.LoadedA m3 := loadedA_write64 hload2 (hfm2.wrRes (2 * q + k - 1) (by omega))
  have hfm3 := hfm2.writeRes (show 2 * q + k - 1 < 4 * q by omega) y2
  let s7 : State := { s with pc := 0x1f00e4c#64, mem := m3, vregs := v3, fpsr := f3 }
  have t7 := step_strD_reg (s := s7) (pc := 0x1f00e4c#64) (next := 0x1f00e50#64) (t := 23#5) (n := 19#5) (m := 3#5) (by decide) (by decide) rfl (by decide) hrun (memDR_opt' 0x1f00e4c#64) hload3 i7 (by rw [h19, h3]) (hfm3.wrRes (3 * q + k - 1) (by omega)) hv23
  let m4 := m3.write64 (p.res + off8 (3 * q + k - 1)) y3
  have hload4 : solveDirectOptCode.LoadedA m4 := loadedA_write64 hload3 (hfm3.wrRes (3 * q + k - 1) (by omega))
  let s8 : State := { s with pc := 0x1f00e50#64, mem := m4, vregs := v3, fpsr := f3 }
  have hS8 := Core.Steps.trans t0 (Core.Steps.trans t1 (Core.Steps.trans t2 (Core.Steps.trans t3 (Core.Steps.trans t4 (Core.Steps.trans t5 (Core.Steps.trans t6 t7))))))
  obtain ⟨_, hf8, hd8'⟩ := Option.bind_eq_some_iff.mp i8
  by_cases hnz : k - 1 ≠ 0
  · have hne0 : (off8 (k - 1) != 0#64) = true := by
      simp only [bne_iff_ne, ne_eq]; intro heq
      have ht := congrArg BitVec.toNat heq; simp [off8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * (k - 1) < 2 ^ 64)] at ht; omega
    let s9 : State := { s with pc := 0x1f00e00#64, mem := m4, vregs := v3, fpsr := f3 }
    have t8 : HwS s8 s9 := by
      have := hwStep_of_fetch (s := s8) hrun (fetchMem_of_loaded hload4 hf8 hd8') (by intro h; cases h)
      rw [exec_cbz64 s8 true (by decide), show s8.regs.read 0#5 = off8 (k - 1) from h0] at this
      simpa only [s9, s8, ↓reduceIte, hne0, State.setPC, show (0x1f00e50#64 : Word) + (0x1f00e00#64 - 0x1f00e50#64) = 0x1f00e00#64 by exact add_sub_cancel_bv _ _] using this
    exact ⟨s9, Core.Steps.trans hS8 (.step ⟨memDR_opt' 0x1f00e50#64, hrun⟩ t8 (.refl _)),
      by simp [s9, hnz], hrun, rfl, rfl, rfl,
      fun v h20' h21' h22' h23' => by simp only [State.readVReg64, State.readVReg128, s9, v3, v2, v1, v0, vread64_write_ne _ h23', vread64_write_ne _ h22', vread64_write_ne _ h21', vread64_write_ne _ h20'],
      hv20, hv21, hv22, hv23⟩
  · have heq0 : (off8 (k - 1) != 0#64) = false := by
      have hk1' : k - 1 = 0 := by omega
      simp [hk1', off8]
    let s9 : State := { s with pc := 0x1f00e54#64, mem := m4, vregs := v3, fpsr := f3 }
    have t8 : HwS s8 s9 := by
      have := hwStep_of_fetch (s := s8) hrun (fetchMem_of_loaded hload4 hf8 hd8') (by intro h; cases h)
      rw [exec_cbz64 s8 true (by decide), show s8.regs.read 0#5 = off8 (k - 1) from h0] at this
      simpa only [s9, s8, ↓reduceIte, heq0, Bool.false_eq_true, State.advancePC, show (0x1f00e50#64 : Word) + 4#64 = 0x1f00e54#64 by decide] using this
    exact ⟨s9, Core.Steps.trans hS8 (.step ⟨memDR_opt' 0x1f00e50#64, hrun⟩ t8 (.refl _)),
      by simp [s9, hnz], hrun, rfl, rfl, rfl,
      fun v h20' h21' h22' h23' => by simp only [State.readVReg64, State.readVReg128, s9, v3, v2, v1, v0, vread64_write_ne _ h23', vread64_write_ne _ h22', vread64_write_ne _ h21', vread64_write_ne _ h20'],
      hv20, hv21, hv22, hv23⟩

/-- Induction over the 4-way backward loop (`0x1f00e00..0x1f00e54`) for `k = rem' + 1` steps down to `0`. -/
private theorem opt_bwd_loop {Z : Word → Prop} {x22 x23 : Word} {p : DirectPtrs} {q : Nat}
    (hq : 2 ≤ q) (hq32 : 4 * q < 2 ^ 32) (hg : directGuards p (4 * q) = true)
    (mBase : Memory) (tmpM : Nat → Word) :
    ∀ (rem' : Nat) (s : State) (resM0 : Nat → Word),
    rem' + 1 < q →
    s.pc = 0x1f00e00#64 → s.status = .Running → solveDirectOptCode.LoadedA s.mem → solveDirectHookCode.LoadedA s.mem →
    DirectFastMemOk Z x22 x23 p (4 * q) s.mem →
    MemModScratch Z p (4 * q) mBase s.mem →
    OptMapsAgree p (4 * q) s.mem resM0 tmpM →
    s.regs.read 0#5 = off8 (rem' + 1) → s.regs.read 1#5 = off8 (q + rem' + 1) →
    s.regs.read 2#5 = off8 (2 * q + rem' + 1) → s.regs.read 3#5 = off8 (3 * q + rem' + 1) →
    s.regs.read 8#5 = p.tmp → s.regs.read 19#5 = p.res →
    s.readVReg64 20#5 = resM0 (rem' + 1) → s.readVReg64 21#5 = resM0 (q + rem' + 1) →
    s.readVReg64 22#5 = resM0 (2 * q + rem' + 1) → s.readVReg64 23#5 = resM0 (3 * q + rem' + 1) →
    let resF := bwdSweep id tmpM (rem' + 1) (rem' + 1)
      (bwdSweep id tmpM (q + rem' + 1) (rem' + 1)
        (bwdSweep id tmpM (2 * q + rem' + 1) (rem' + 1)
          (bwdSweep id tmpM (3 * q + rem' + 1) (rem' + 1) resM0)))
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.pc = 0x1f00e54#64 ∧ s'.status = .Running ∧
      s'.sp = s.sp ∧ solveDirectOptCode.LoadedA s'.mem ∧ solveDirectHookCode.LoadedA s'.mem ∧
      DirectFastMemOk Z x22 x23 p (4 * q) s'.mem ∧
      MemModScratch Z p (4 * q) mBase s'.mem ∧
      OptMapsAgree p (4 * q) s'.mem resF tmpM ∧
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → s'.regs.read j = s.regs.read j) ∧
      s'.readVReg64 8#5 = s.readVReg64 8#5 ∧ s'.readVReg64 9#5 = s.readVReg64 9#5 ∧
      s'.readVReg64 21#5 = resF q ∧ s'.readVReg64 22#5 = resF (2 * q) ∧ s'.readVReg64 23#5 = resF (3 * q) := by
  intro rem'
  induction rem' with
  | zero =>
    intro s resM0 hlt hpc hrun hload hloadH hfm hmod hagr hr0 hr1 hr2 hr3 hr8 hr19 hd20 hd21 hd22 hd23
    obtain ⟨s1, hS1, hpc1, hrun1, hmem1, hsp1, hreg1, h1r0, h1r1, h1r2, h1r3, hv1,
        h1t0, h1t1, h1t2, h1t3, h1c0, h1c1, h1c2, h1c3⟩ :=
      opt_bwd_p1 (k := 1) (by omega) hlt hpc hrun hload hfm hr0 hr1 hr2 hr3 hr8 hr19
        (tmpM 1) (tmpM (q + 1)) (tmpM (2 * q + 1)) (tmpM (3 * q + 1))
        (resM0 0) (resM0 q) (resM0 (2 * q)) (resM0 (3 * q))
        (hagr.2 1 (by omega) (by omega)) (hagr.2 (q + 1) (by omega) (by omega))
        (hagr.2 (2 * q + 1) (by omega) (by omega)) (hagr.2 (3 * q + 1) (by omega) (by omega))
        (hagr.1 0 (by omega)) (by simpa [Nat.add_sub_cancel] using hagr.1 q (by omega))
        (by simpa [Nat.add_sub_cancel] using hagr.1 (2 * q) (by omega))
        (by simpa [Nat.add_sub_cancel] using hagr.1 (3 * q) (by omega))
    obtain ⟨s2, hS2, hpc2, hrun2, hmem2, hsp2, hreg2, hv2, h2d20, h2d21, h2d22, h2d23⟩ :=
      opt_bwd_p2 (k := 1) (by omega) hlt hq32 hpc1 hrun1 (hmem1 ▸ hload) (hmem1 ▸ hfm)
        h1r0 h1r1 h1r2 h1r3 (by rw [hreg1 19#5 (by decide) (by decide) (by decide) (by decide), hr19])
        (tmpM 1) (tmpM (q + 1)) (tmpM (2 * q + 1)) (tmpM (3 * q + 1))
        (resM0 1) (resM0 (q + 1)) (resM0 (2 * q + 1)) (resM0 (3 * q + 1))
        (resM0 0) (resM0 q) (resM0 (2 * q)) (resM0 (3 * q))
        h1t0 h1t1 h1t2 h1t3
        ((hv1 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd20)
        ((hv1 21#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd21)
        ((hv1 22#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd22)
        ((hv1 23#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd23)
        h1c0 h1c1 h1c2 h1c3
    let y0 := thomasBwdStep (tmpM 1) (resM0 1) (resM0 0)
    let y1 := thomasBwdStep (tmpM (q + 1)) (resM0 (q + 1)) (resM0 q)
    let y2 := thomasBwdStep (tmpM (2 * q + 1)) (resM0 (2 * q + 1)) (resM0 (2 * q))
    let y3 := thomasBwdStep (tmpM (3 * q + 1)) (resM0 (3 * q + 1)) (resM0 (3 * q))
    have hresEq : bwdSweep id tmpM 1 1 (bwdSweep id tmpM (q + 1) 1 (bwdSweep id tmpM (2 * q + 1) 1 (bwdSweep id tmpM (3 * q + 1) 1 resM0))) =
        (fun i => if i = 3 * q then y3 else if i = 2 * q then y2 else if i = q then y1 else if i = 0 then y0 else resM0 i) := by
      funext i
      simp only [bwdSweep, id_eq, Nat.add_sub_cancel, show (1 : Nat) - 1 = 0 by omega]
      have hne01 : (0 : Nat) ≠ q := by omega
      have hne02 : (0 : Nat) ≠ 2 * q := by omega
      have hne03 : (0 : Nat) ≠ 3 * q := by omega
      have hne12 : q ≠ 2 * q := by omega
      have hne13 : q ≠ 3 * q := by omega
      have hne23 : 2 * q ≠ 3 * q := by omega
      have hne1 : (1 : Nat) ≠ q := by omega
      have hne1_2 : (1 : Nat) ≠ 2 * q := by omega
      have hne1_3 : (1 : Nat) ≠ 3 * q := by omega
      have hneq1_2 : q + 1 ≠ 2 * q := by omega
      have hneq1_3 : q + 1 ≠ 3 * q := by omega
      have hne2q1_3 : 2 * q + 1 ≠ 3 * q := by omega
      have hne10 : (1 : Nat) ≠ 0 := by omega
      have hneq1_0 : q + 1 ≠ 0 := by omega
      have hneq1_1 : q + 1 ≠ q := by omega
      have hne2q1_0 : 2 * q + 1 ≠ 0 := by omega
      have hne2q1_1 : 2 * q + 1 ≠ q := by omega
      have hne2q1_2 : 2 * q + 1 ≠ 2 * q := by omega
      have hne3q1_0 : 3 * q + 1 ≠ 0 := by omega
      have hne3q1_1 : 3 * q + 1 ≠ q := by omega
      have hne3q1_2 : 3 * q + 1 ≠ 2 * q := by omega
      have hne3q1_3 : 3 * q + 1 ≠ 3 * q := by omega
      simp only [hne01, hne02, hne03, hne12, hne13, hne23, hne1, hne1_2, hne1_3, hneq1_2, hneq1_3, hne2q1_3,
        ↓reduceIte]
      by_cases hi3 : i = 3 * q
      · subst hi3; simp only [hne23.symm, hne13.symm, hne03.symm, y3, ↓reduceIte]
      · by_cases hi2 : i = 2 * q
        · subst hi2; simp only [hi3, hne12.symm, hne02.symm, y2, ↓reduceIte]
        · by_cases hi1 : i = q
          · subst hi1; simp only [hi3, hi2, hne01.symm, y1, ↓reduceIte]
          · by_cases hi0 : i = 0
            · subst hi0; simp only [hi3, hi2, hi1, y0, ↓reduceIte]
            · simp only [hi3, hi2, hi1, hi0, ↓reduceIte]
    have hfm2 : DirectFastMemOk Z x22 x23 p (4 * q) s2.mem := by
      rw [hmem2, hmem1]
      exact (((hfm.writeRes (show 0 < 4 * q by omega) y0).writeRes (show q < 4 * q by omega) y1).writeRes
        (show 2 * q < 4 * q by omega) y2).writeRes (show 3 * q < 4 * q by omega) y3
    have hload2 : solveDirectOptCode.LoadedA s2.mem := by
      rw [hmem2, hmem1]
      have hl1 := loadedA_write64 (v := y0) hload (hfm.wrRes 0 (by omega))
      have hf1 := hfm.writeRes (show 0 < 4 * q by omega) y0
      have hl2 := loadedA_write64 (v := y1) hl1 (hf1.wrRes q (by omega))
      have hf2 := hf1.writeRes (show q < 4 * q by omega) y1
      have hl3 := loadedA_write64 (v := y2) hl2 (hf2.wrRes (2 * q) (by omega))
      have hf3 := hf2.writeRes (show 2 * q < 4 * q by omega) y2
      exact loadedA_write64 hl3 (hf3.wrRes (3 * q) (by omega))
    have hloadH2 : solveDirectHookCode.LoadedA s2.mem := by
      rw [hmem2, hmem1]
      have hl1 := loadedA_write64 (v := y0) hloadH (hfm.wrRes 0 (by omega))
      have hf1 := hfm.writeRes (show 0 < 4 * q by omega) y0
      have hl2 := loadedA_write64 (v := y1) hl1 (hf1.wrRes q (by omega))
      have hf2 := hf1.writeRes (show q < 4 * q by omega) y1
      have hl3 := loadedA_write64 (v := y2) hl2 (hf2.wrRes (2 * q) (by omega))
      have hf3 := hf2.writeRes (show 2 * q < 4 * q by omega) y2
      exact loadedA_write64 hl3 (hf3.wrRes (3 * q) (by omega))
    have hmod2 : MemModScratch Z p (4 * q) mBase s2.mem := by
      rw [hmem2, hmem1]
      exact memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes hmod (by omega) _) (by omega) _) (by omega) _) (by omega) _
    have hagr2 : OptMapsAgree p (4 * q) s2.mem
        (fun i => if i = 3 * q then y3 else if i = 2 * q then y2 else if i = q then y1 else if i = 0 then y0 else resM0 i) tmpM := by
      rw [hmem2, hmem1]
      exact optMapsAgree_writeRes (by omega) hg (show 3 * q < 4 * q by omega)
        (optMapsAgree_writeRes (by omega) hg (show 2 * q < 4 * q by omega)
          (optMapsAgree_writeRes (by omega) hg (show q < 4 * q by omega)
            (optMapsAgree_writeRes (by omega) hg (show 0 < 4 * q by omega) hagr y0) y1) y2) y3
    refine ⟨s2, Core.Steps.trans hS1 hS2, by simpa using hpc2, hrun2, hsp2.trans hsp1, hload2, hloadH2, hfm2, hmod2,
      by rw [Nat.zero_add, hresEq]; exact hagr2,
      fun j h1 h2 => by rw [hreg2]; exact hreg1 j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1),
      (hv2 8#5 (by decide) (by decide) (by decide) (by decide)).trans (hv1 8#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
      (hv2 9#5 (by decide) (by decide) (by decide) (by decide)).trans (hv1 9#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
      by rw [Nat.zero_add, hresEq]; simp only [h2d21, y1, show q ≠ 3 * q by omega, show q ≠ 2 * q by omega, ↓reduceIte],
      by rw [Nat.zero_add, hresEq]; simp only [h2d22, y2, show 2 * q ≠ 3 * q by omega, ↓reduceIte],
      by rw [Nat.zero_add, hresEq]; simp only [h2d23, y3, ↓reduceIte]⟩
  | succ rem' ih =>
    intro s resM0 hlt hpc hrun hload hloadH hfm hmod hagr hr0 hr1 hr2 hr3 hr8 hr19 hd20 hd21 hd22 hd23
    let k := rem' + 2
    obtain ⟨s1, hS1, hpc1, hrun1, hmem1, hsp1, hreg1, h1r0, h1r1, h1r2, h1r3, hv1,
        h1t0, h1t1, h1t2, h1t3, h1c0, h1c1, h1c2, h1c3⟩ :=
      opt_bwd_p1 (k := k) (by omega) hlt hpc hrun hload hfm hr0 hr1 hr2 hr3 hr8 hr19
        (tmpM k) (tmpM (q + k)) (tmpM (2 * q + k)) (tmpM (3 * q + k))
        (resM0 (k - 1)) (resM0 (q + k - 1)) (resM0 (2 * q + k - 1)) (resM0 (3 * q + k - 1))
        (hagr.2 k (by omega) (by omega)) (hagr.2 (q + k) (by omega) (by omega))
        (hagr.2 (2 * q + k) (by omega) (by omega)) (hagr.2 (3 * q + k) (by omega) (by omega))
        (hagr.1 (k - 1) (by omega)) (hagr.1 (q + k - 1) (by omega))
        (hagr.1 (2 * q + k - 1) (by omega)) (hagr.1 (3 * q + k - 1) (by omega))
    obtain ⟨s2, hS2, hpc2, hrun2, hmem2, hsp2, hreg2, hv2, h2d20, h2d21, h2d22, h2d23⟩ :=
      opt_bwd_p2 (k := k) (by omega) hlt hq32 hpc1 hrun1 (hmem1 ▸ hload) (hmem1 ▸ hfm)
        h1r0 h1r1 h1r2 h1r3 (by rw [hreg1 19#5 (by decide) (by decide) (by decide) (by decide), hr19])
        (tmpM k) (tmpM (q + k)) (tmpM (2 * q + k)) (tmpM (3 * q + k))
        (resM0 k) (resM0 (q + k)) (resM0 (2 * q + k)) (resM0 (3 * q + k))
        (resM0 (k - 1)) (resM0 (q + k - 1)) (resM0 (2 * q + k - 1)) (resM0 (3 * q + k - 1))
        h1t0 h1t1 h1t2 h1t3
        ((hv1 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd20)
        ((hv1 21#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd21)
        ((hv1 22#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd22)
        ((hv1 23#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd23)
        h1c0 h1c1 h1c2 h1c3
    let y0 := thomasBwdStep (tmpM k) (resM0 k) (resM0 (k - 1))
    let y1 := thomasBwdStep (tmpM (q + k)) (resM0 (q + k)) (resM0 (q + k - 1))
    let y2 := thomasBwdStep (tmpM (2 * q + k)) (resM0 (2 * q + k)) (resM0 (2 * q + k - 1))
    let y3 := thomasBwdStep (tmpM (3 * q + k)) (resM0 (3 * q + k)) (resM0 (3 * q + k - 1))
    let resM1 := fun i => if i = 3 * q + k - 1 then y3 else if i = 2 * q + k - 1 then y2 else if i = q + k - 1 then y1 else if i = k - 1 then y0 else resM0 i
    have hfm2 : DirectFastMemOk Z x22 x23 p (4 * q) s2.mem := by
      rw [hmem2, hmem1]
      exact (((hfm.writeRes (show k - 1 < 4 * q by omega) y0).writeRes (show q + k - 1 < 4 * q by omega) y1).writeRes
        (show 2 * q + k - 1 < 4 * q by omega) y2).writeRes (show 3 * q + k - 1 < 4 * q by omega) y3
    have hload2 : solveDirectOptCode.LoadedA s2.mem := by
      rw [hmem2, hmem1]
      have hl1 := loadedA_write64 (v := y0) hload (hfm.wrRes (k - 1) (by omega))
      have hf1 := hfm.writeRes (show k - 1 < 4 * q by omega) y0
      have hl2 := loadedA_write64 (v := y1) hl1 (hf1.wrRes (q + k - 1) (by omega))
      have hf2 := hf1.writeRes (show q + k - 1 < 4 * q by omega) y1
      have hl3 := loadedA_write64 (v := y2) hl2 (hf2.wrRes (2 * q + k - 1) (by omega))
      have hf3 := hf2.writeRes (show 2 * q + k - 1 < 4 * q by omega) y2
      exact loadedA_write64 hl3 (hf3.wrRes (3 * q + k - 1) (by omega))
    have hloadH2 : solveDirectHookCode.LoadedA s2.mem := by
      rw [hmem2, hmem1]
      have hl1 := loadedA_write64 (v := y0) hloadH (hfm.wrRes (k - 1) (by omega))
      have hf1 := hfm.writeRes (show k - 1 < 4 * q by omega) y0
      have hl2 := loadedA_write64 (v := y1) hl1 (hf1.wrRes (q + k - 1) (by omega))
      have hf2 := hf1.writeRes (show q + k - 1 < 4 * q by omega) y1
      have hl3 := loadedA_write64 (v := y2) hl2 (hf2.wrRes (2 * q + k - 1) (by omega))
      have hf3 := hf2.writeRes (show 2 * q + k - 1 < 4 * q by omega) y2
      exact loadedA_write64 hl3 (hf3.wrRes (3 * q + k - 1) (by omega))
    have hmod2 : MemModScratch Z p (4 * q) mBase s2.mem := by
      rw [hmem2, hmem1]
      exact memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes hmod (by omega) _) (by omega) _) (by omega) _) (by omega) _
    have hagr2 : OptMapsAgree p (4 * q) s2.mem resM1 tmpM := by
      rw [hmem2, hmem1]
      exact optMapsAgree_writeRes (by omega) hg (show 3 * q + k - 1 < 4 * q by omega)
        (optMapsAgree_writeRes (by omega) hg (show 2 * q + k - 1 < 4 * q by omega)
          (optMapsAgree_writeRes (by omega) hg (show q + k - 1 < 4 * q by omega)
            (optMapsAgree_writeRes (by omega) hg (show k - 1 < 4 * q by omega) hagr y0) y1) y2) y3
    have hpc2' : s2.pc = 0x1f00e00#64 := by simpa [show k - 1 ≠ 0 by omega] using hpc2
    obtain ⟨sf, hSf, hpcF, hrunF, hspF, hloadF, hloadHF, hfmF, hmodF, hagrF, hcalF, hv8F, hv9F, h21F, h22F, h23F⟩ :=
      ih s2 resM1 (by omega) hpc2' hrun2 hload2 hloadH2 hfm2 hmod2 hagr2
        (by rw [hreg2, h1r0, show k - 1 = rem' + 1 by omega])
        (by rw [hreg2, h1r1, show q + k - 1 = q + rem' + 1 by omega])
        (by rw [hreg2, h1r2, show 2 * q + k - 1 = 2 * q + rem' + 1 by omega])
        (by rw [hreg2, h1r3, show 3 * q + k - 1 = 3 * q + rem' + 1 by omega])
        (by rw [hreg2, hreg1 8#5 (by decide) (by decide) (by decide) (by decide), hr8])
        (by rw [hreg2, hreg1 19#5 (by decide) (by decide) (by decide) (by decide), hr19])
        (by rw [h2d20, show rem' + 1 = k - 1 by omega]; simp only [resM1, show k - 1 ≠ 3 * q + k - 1 by omega, show k - 1 ≠ 2 * q + k - 1 by omega, show k - 1 ≠ q + k - 1 by omega, ↓reduceIte]; rfl)
        (by rw [h2d21, show q + rem' + 1 = q + k - 1 by omega]; simp only [resM1, show q + k - 1 ≠ 3 * q + k - 1 by omega, show q + k - 1 ≠ 2 * q + k - 1 by omega, ↓reduceIte]; rfl)
        (by rw [h2d22, show 2 * q + rem' + 1 = 2 * q + k - 1 by omega]; simp only [resM1, show 2 * q + k - 1 ≠ 3 * q + k - 1 by omega, ↓reduceIte]; rfl)
        (by rw [h2d23, show 3 * q + rem' + 1 = 3 * q + k - 1 by omega]; simp only [resM1, ↓reduceIte]; rfl)
    -- Key algebraic commuting lemma: 1 interleaved 4-way step + remaining 4 sweeps = full 4 sweeps!
    have hcomm : bwdSweep id tmpM (rem' + 1) (rem' + 1)
        (bwdSweep id tmpM (q + rem' + 1) (rem' + 1)
          (bwdSweep id tmpM (2 * q + rem' + 1) (rem' + 1)
            (bwdSweep id tmpM (3 * q + rem' + 1) (rem' + 1) resM1))) =
      bwdSweep id tmpM (rem' + 1 + 1) (rem' + 1 + 1)
        (bwdSweep id tmpM (q + (rem' + 1) + 1) (rem' + 1 + 1)
          (bwdSweep id tmpM (2 * q + (rem' + 1) + 1) (rem' + 1 + 1)
            (bwdSweep id tmpM (3 * q + (rem' + 1) + 1) (rem' + 1 + 1) resM0))) := by
      -- Peel 1 step off each of the 4 sweeps on RHS and show they commute across disjoint quarters!
      have hB : ∀ (hi len : Nat) (r1 r2 : Nat → Word), len ≤ hi →
          (∀ i, hi - len ≤ i → i ≤ hi → r1 i = r2 i) →
          ∀ i, hi - len ≤ i → i ≤ hi → bwdSweep id tmpM hi len r1 i = bwdSweep id tmpM hi len r2 i :=
        fun hi len r1 r2 hle hEq i hi1 hi2 => bwdSweep_congr tmpM tmpM hi len hle r1 r2 (fun _ _ _ => rfl) hEq i hi1 hi2
      have hF := fun (hi len : Nat) (hle : len ≤ hi) (r : Nat → Word) (i : Nat) (h : ∀ t, hi - len ≤ t → t < hi → i ≠ t) =>
        bwdSweep_frame id tmpM hi len hle r i h
      funext i
      -- Split into the 4 quarter regions [0, q), [q, 2q), [2q, 3q), [3q, 4q) and outside!
      have hpeel : ∀ (c : Nat) (r : Nat → Word), c < 4 →
          bwdSweep id tmpM (c * q + (rem' + 1) + 1) (rem' + 1 + 1) r =
          bwdSweep id tmpM (c * q + rem' + 1) (rem' + 1)
            (fun j => if j = c * q + k - 1 then thomasBwdStep (tmpM (c * q + k)) (r (c * q + k)) (r (c * q + k - 1)) else r j) := by
        intro c r hc; simp only [bwdSweep, id_eq]
        have h1 : c * q + (rem' + 1) + 1 - 1 = c * q + rem' + 1 := by omega
        have h2 : c * q + (rem' + 1) + 1 = c * q + k := by omega
        rw [h1, h2]; congr 1; funext j; by_cases hj : j = c * q + k - 1 <;> simp [hj, show c * q + rem' + 1 = c * q + k - 1 by omega]
      -- Each quarter sweep only modifies [c*q, c*q + rem' + 1) and only reads [c*q, c*q + rem' + 1]!
      -- Evaluate both sides at i by checking which quarter i falls in:
      let L3 := bwdSweep id tmpM (3 * q + rem' + 1) (rem' + 1) resM1
      let L2 := bwdSweep id tmpM (2 * q + rem' + 1) (rem' + 1) L3
      let L1 := bwdSweep id tmpM (q + rem' + 1) (rem' + 1) L2
      let R3 := bwdSweep id tmpM (3 * q + (rem' + 1) + 1) (rem' + 1 + 1) resM0
      let R2 := bwdSweep id tmpM (2 * q + (rem' + 1) + 1) (rem' + 1 + 1) R3
      let R1 := bwdSweep id tmpM (q + (rem' + 1) + 1) (rem' + 1 + 1) R2
      by_cases hi0 : i < rem' + 2
      · -- Quarter 0: sweeps 1, 2, 3 don't touch [0, rem'+2]
        have hL := hB (rem' + 1) (rem' + 1) L1 resM1 (by omega) (fun j hj1 hj2 => by
          dsimp only [L1, L2, L3]
          rw [hF (q + rem' + 1) (rem' + 1) (by omega) _ j (fun t ht1 _ => by omega),
              hF (2 * q + rem' + 1) (rem' + 1) (by omega) _ j (fun t ht1 _ => by omega),
              hF (3 * q + rem' + 1) (rem' + 1) (by omega) _ j (fun t ht1 _ => by omega)]) i (by omega) (by omega)
        have hR := hB (rem' + 1 + 1) (rem' + 1 + 1) R1 resM0 (by omega) (fun j hj1 hj2 => by
          dsimp only [R1, R2, R3]
          rw [hF (q + (rem' + 1) + 1) (rem' + 1 + 1) (by omega) _ j (fun t ht1 _ => by omega),
              hF (2 * q + (rem' + 1) + 1) (rem' + 1 + 1) (by omega) _ j (fun t ht1 _ => by omega),
              hF (3 * q + (rem' + 1) + 1) (rem' + 1 + 1) (by omega) _ j (fun t ht1 _ => by omega)]) i (by omega) (by omega)
        dsimp only [L1, L2, L3, R1, R2, R3] at hL hR
        rw [hL, hR]; have hp0 := hpeel 0 resM0 (by omega); simp only [Nat.zero_mul, Nat.zero_add] at hp0; rw [hp0]
        exact hB (rem' + 1) (rem' + 1) resM1 _ (by omega) (fun j hj1 hj2 => by
          by_cases hj : j = k - 1
          · subst hj; simp only [resM1, y0, show k - 1 ≠ 3 * q + k - 1 by omega, show k - 1 ≠ 2 * q + k - 1 by omega, show k - 1 ≠ q + k - 1 by omega, ↓reduceIte]
          · simp only [resM1, hj, show j ≠ 3 * q + k - 1 by omega, show j ≠ 2 * q + k - 1 by omega, show j ≠ q + k - 1 by omega, ↓reduceIte]) i (by omega) (by omega)
      · by_cases hi1 : q ≤ i ∧ i < q + rem' + 2
        · -- Quarter 1: sweep 0 doesn't touch i; sweeps 2, 3 don't touch [q, q+rem'+2]
          rw [hF (rem' + 1) (rem' + 1) (by omega) _ i (fun t _ ht2 => by omega),
              hF (rem' + 1 + 1) (rem' + 1 + 1) (by omega) _ i (fun t _ ht2 => by omega)]
          have hL := hB (q + rem' + 1) (rem' + 1) L2 resM1 (by omega) (fun j hj1 hj2 => by
            dsimp only [L2, L3]
            rw [hF (2 * q + rem' + 1) (rem' + 1) (by omega) _ j (fun t ht1 _ => by omega),
                hF (3 * q + rem' + 1) (rem' + 1) (by omega) _ j (fun t ht1 _ => by omega)]) i (by omega) (by omega)
          have hR := hB (q + (rem' + 1) + 1) (rem' + 1 + 1) R2 resM0 (by omega) (fun j hj1 hj2 => by
            dsimp only [R2, R3]
            rw [hF (2 * q + (rem' + 1) + 1) (rem' + 1 + 1) (by omega) _ j (fun t ht1 _ => by omega),
                hF (3 * q + (rem' + 1) + 1) (rem' + 1 + 1) (by omega) _ j (fun t ht1 _ => by omega)]) i (by omega) (by omega)
          dsimp only [L2, L3, R2, R3] at hL hR
          rw [hL, hR]; have hp1 := hpeel 1 resM0 (by omega); simp only [Nat.one_mul] at hp1; rw [hp1]
          exact hB (q + rem' + 1) (rem' + 1) resM1 _ (by omega) (fun j hj1 hj2 => by
            by_cases hj : j = q + k - 1
            · subst hj; simp only [resM1, y1, show q + k - 1 ≠ 3 * q + k - 1 by omega, show q + k - 1 ≠ 2 * q + k - 1 by omega, ↓reduceIte]
            · simp only [resM1, hj, show j ≠ 3 * q + k - 1 by omega, show j ≠ 2 * q + k - 1 by omega, show j ≠ k - 1 by omega, ↓reduceIte]) i (by omega) (by omega)
        · by_cases hi2 : 2 * q ≤ i ∧ i < 2 * q + rem' + 2
          · -- Quarter 2
            rw [hF (rem' + 1) (rem' + 1) (by omega) _ i (fun t _ ht2 => by omega),
                hF (q + rem' + 1) (rem' + 1) (by omega) _ i (fun t _ ht2 => by omega),
                hF (rem' + 1 + 1) (rem' + 1 + 1) (by omega) _ i (fun t _ ht2 => by omega),
                hF (q + (rem' + 1) + 1) (rem' + 1 + 1) (by omega) _ i (fun t _ ht2 => by omega)]
            have hL := hB (2 * q + rem' + 1) (rem' + 1) L3 resM1 (by omega) (fun j hj1 hj2 =>
              hF (3 * q + rem' + 1) (rem' + 1) (by omega) _ j (fun t ht1 _ => by omega)) i (by omega) (by omega)
            have hR := hB (2 * q + (rem' + 1) + 1) (rem' + 1 + 1) R3 resM0 (by omega) (fun j hj1 hj2 =>
              hF (3 * q + (rem' + 1) + 1) (rem' + 1 + 1) (by omega) _ j (fun t ht1 _ => by omega)) i (by omega) (by omega)
            dsimp only [L3, R3] at hL hR
            rw [hL, hR, hpeel 2 resM0 (by omega)]
            exact hB (2 * q + rem' + 1) (rem' + 1) resM1 _ (by omega) (fun j hj1 hj2 => by
              by_cases hj : j = 2 * q + k - 1
              · subst hj; simp [resM1, y2, show 2 * q + k - 1 ≠ 3 * q + k - 1 by omega]
              · simp [resM1, hj, show j ≠ 3 * q + k - 1 by omega, show j ≠ q + k - 1 by omega, show j ≠ k - 1 by omega]) i (by omega) (by omega)
          · by_cases hi3 : 3 * q ≤ i ∧ i < 3 * q + rem' + 2
            · -- Quarter 3
              rw [hF (rem' + 1) (rem' + 1) (by omega) _ i (fun t _ ht2 => by omega),
                  hF (q + rem' + 1) (rem' + 1) (by omega) _ i (fun t _ ht2 => by omega),
                  hF (2 * q + rem' + 1) (rem' + 1) (by omega) _ i (fun t _ ht2 => by omega),
                  hF (rem' + 1 + 1) (rem' + 1 + 1) (by omega) _ i (fun t _ ht2 => by omega),
                  hF (q + (rem' + 1) + 1) (rem' + 1 + 1) (by omega) _ i (fun t _ ht2 => by omega),
                  hF (2 * q + (rem' + 1) + 1) (rem' + 1 + 1) (by omega) _ i (fun t _ ht2 => by omega)]
              rw [hpeel 3 resM0 (by omega)]
              exact hB (3 * q + rem' + 1) (rem' + 1) resM1 _ (by omega) (fun j hj1 hj2 => by
                by_cases hj : j = 3 * q + k - 1
                · subst hj; simp [resM1, y3]
                · simp [resM1, hj, show j ≠ 2 * q + k - 1 by omega, show j ≠ q + k - 1 by omega, show j ≠ k - 1 by omega]) i (by omega) (by omega)
            · -- Outside all 4 active ranges
              rw [hF (rem' + 1) (rem' + 1) (by omega) _ i (fun t ht1 ht2 => by omega),
                  hF (q + rem' + 1) (rem' + 1) (by omega) _ i (fun t ht1 ht2 => by omega),
                  hF (2 * q + rem' + 1) (rem' + 1) (by omega) _ i (fun t ht1 ht2 => by omega),
                  hF (3 * q + rem' + 1) (rem' + 1) (by omega) _ i (fun t ht1 ht2 => by omega),
                  hF (rem' + 1 + 1) (rem' + 1 + 1) (by omega) _ i (fun t ht1 ht2 => by omega),
                  hF (q + (rem' + 1) + 1) (rem' + 1 + 1) (by omega) _ i (fun t ht1 ht2 => by omega),
                  hF (2 * q + (rem' + 1) + 1) (rem' + 1 + 1) (by omega) _ i (fun t ht1 ht2 => by omega),
                  hF (3 * q + (rem' + 1) + 1) (rem' + 1 + 1) (by omega) _ i (fun t ht1 ht2 => by omega)]
              simp [resM1, show i ≠ 3 * q + k - 1 by omega, show i ≠ 2 * q + k - 1 by omega, show i ≠ q + k - 1 by omega, show i ≠ k - 1 by omega]
    dsimp only at hagrF h21F h22F h23F ⊢
    rw [hcomm] at hagrF h21F h22F h23F
    exact ⟨sf, Core.Steps.trans (Core.Steps.trans hS1 hS2) hSf, hpcF, hrunF,
      hspF.trans (hsp2.trans hsp1), hloadF, hloadHF, hfmF, hmodF, hagrF,
      fun j h1 h2 => (hcalF j h1 h2).trans (by rw [hreg2]; exact hreg1 j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)),
      hv8F.trans ((hv2 8#5 (by decide) (by decide) (by decide) (by decide)).trans (hv1 8#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))),
      hv9F.trans ((hv2 9#5 (by decide) (by decide) (by decide) (by decide)).trans (hv1 9#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))),
      h21F, h22F, h23F⟩

/-- `0x1f00e54..0x1f00e8c`: 3× post-backward finiteness checks on `d21, d22, d23` + `mov x20, x19; b 0xa3bd74`. -/
private theorem opt_post_bwd_and_exit {s : State} {v1 v2 v3 : Word}
    (hpc : s.pc = 0x1f00e54#64) (hrun : s.status = .Running) (hload : solveDirectOptCode.LoadedA s.mem)
    (hv1 : s.readVReg64 21#5 = v1) (hv2 : s.readVReg64 22#5 = v2) (hv3 : s.readVReg64 23#5 = v3) :
    ∃ s', Core.Steps HwS (InD DR) s s' ∧ s'.status = .Running ∧
      s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.vregs = s.vregs ∧
      (∀ j : BitVec 5, j ≠ 4#5 → j ≠ 20#5 → s'.regs.read j = s.regs.read j) ∧
      ((s'.pc = 0x1f00e8c#64 ∧ s'.regs.read 20#5 = s.regs.read 20#5) ∨
       (s'.pc = 0xa3bd74#64 ∧ s'.regs.read 20#5 = s.regs.read 19#5 ∧
        isFinite64 v1 = true ∧ isFinite64 v2 = true ∧ isFinite64 v3 = true)) := by
  have hd4 : ∀ pc : Word, 0x1f00e54 ≤ pc.toNat → pc.toNat ≤ 0x1f00e74 → ∀ k < 4, DR.mem (pc + BitVec.ofNat 64 (4 * k)) := by
    intro pc h1 h2 k hk; apply memDR_opt <;> (rw [BitVec.toNat_add]; simp [BitVec.toNat_ofNat]; omega)
  obtain ⟨s1, h1, hr1, hm1, hsp1, hv1', hk1, res1⟩ := run_1_fin (next := 0x1f00e64#64) (v := v1) dirFinB1 hpc (by decide) hrun hload (hd4 0x1f00e54#64 (by decide) (by decide)) hv1
  rcases res1 with fb | ⟨pc1, f1⟩
  · exact ⟨s1, h1, hr1, hm1, hsp1, hv1', fun j h4 _ => hk1 j h4, .inl ⟨fb, hk1 20#5 (by decide)⟩⟩
  obtain ⟨s2, h2, hr2, hm2, hsp2, hv2', hk2, res2⟩ := run_1_fin (next := 0x1f00e74#64) (v := v2) dirFinB2 pc1 (by decide) hr1 (hm1 ▸ hload) (hd4 0x1f00e64#64 (by decide) (by decide)) (by simp only [State.readVReg64, State.readVReg128, hv1']; exact hv2)
  rcases res2 with fb | ⟨pc2, f2⟩
  · exact ⟨s2, h1.trans h2, hr2, hm2.trans hm1, hsp2.trans hsp1, hv2'.trans hv1', fun j h4 _ => (hk2 j h4).trans (hk1 j h4), .inl ⟨fb, (hk2 20#5 (by decide)).trans (hk1 20#5 (by decide))⟩⟩
  obtain ⟨s3, h3, hr3, hm3, hsp3, hv3', hk3, res3⟩ := run_1_fin (next := 0x1f00e84#64) (v := v3) dirFinB3 pc2 (by decide) hr2 ((hm2.trans hm1) ▸ hload) (hd4 0x1f00e74#64 (by decide) (by decide)) (by simp only [State.readVReg64, State.readVReg128, hv2', hv1']; exact hv3)
  have h13 := (h1.trans h2).trans h3; have hm13 := hm3.trans (hm2.trans hm1)
  have hsp13 := hsp3.trans (hsp2.trans hsp1); have hv13 := hv3'.trans (hv2'.trans hv1')
  have hk13 : ∀ j : BitVec 5, j ≠ 4#5 → s3.regs.read j = s.regs.read j := fun j h4 => (hk3 j h4).trans ((hk2 j h4).trans (hk1 j h4))
  rcases res3 with fb | ⟨pc3, f3⟩
  · exact ⟨s3, h13, hr3, hm13, hsp13, hv13, fun j h4 _ => hk13 j h4, .inl ⟨fb, hk13 20#5 (by decide)⟩⟩
  -- 0x1f00e84: mov x20, x19; 0x1f00e88: b 0xa3bd74
  have ie84 : (solveDirectOptCode.fetch 0x1f00e84#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 19#5) .LSL 0) := rfl
  have ie88 : (solveDirectOptCode.fetch 0x1f00e88#64).bind Arm64.decode = some (.b (0xa3bd74#64 - 0x1f00e88#64)) := rfl
  let s4 : State := { s3 with pc := 0x1f00e88#64, regs := s3.regs.write 20#5 (s.regs.read 19#5) }
  let s5 : State := { s4 with pc := 0xa3bd74#64 }
  have t4 : HwS s3 s4 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp ie84
    have := hwStep_of_fetch (s := s3) hr3 (fetchMem_of_loaded (hm13 ▸ hload) (pc3 ▸ hf) hd) (by intro h; cases h)
    rw [exec_mov64 s3 (by decide) (by decide), hk13 19#5 (by decide)] at this
    simpa only [s4, pc3, State.advancePC, setR, show (0x1f00e84#64 : Word) + 4#64 = 0x1f00e88#64 by decide] using this
  have t5 : HwS s4 s5 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp ie88
    exact hwStep_b_to (s := s4) hr3 (fetchMem_of_loaded (hm13 ▸ hload) hf hd)
  exact ⟨s5, Core.Steps.trans h13 (.step ⟨memDR_of 0x1f00e84#64 pc3 (by decide), hr3⟩ t4 (.step ⟨memDR_of 0x1f00e88#64 rfl (by decide), hr3⟩ t5 (.refl _))),
    hr3, hm13, hsp13, hv13,
    fun j h4 h20 => by simp [s5, s4, read_write_ne _ h20, hk13 j h4],
    .inr ⟨rfl, by simp [s5, s4], f1, f2, f3⟩⟩

/-! ## 7. Complete Machine-Code Refinement Theorems for `TripleBandLinearOp::solve_splitting` Direct -/

/-- Entry relation at `0xa3bc84` for Direct `TripleBandLinearOp::solve_splitting`. -/
structure EntryRel (Z : Word → Prop) (l r : State) : Prop where
  pcL : l.pc = 0xa3bc84#64
  pcR : r.pc = 0xa3bc84#64
  liveL : l.status = .Running
  liveR : r.status = .Running
  spEq : l.sp = r.sp
  memZ : MemZ Z l.mem r.mem
  permEq : PermEqZ Z l.mem r.mem
  loadL : solveDirectOrigCode.LoadedA l.mem
  loadRH : solveDirectHookCode.LoadedA r.mem
  loadRO : solveDirectOptCode.LoadedA r.mem
  calleeEq : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → l.regs.read j = r.regs.read j
  d8Eq : l.readVReg64 8#5 = r.readVReg64 8#5
  d9Eq : l.readVReg64 9#5 = r.readVReg64 9#5
  avoidsZ : ∀ s', Core.Steps HwS (InD DL) l s' →
    ∀ a k, origDirectMemAccess s' = some (a, k) → ∀ j < k, ¬ Z (a + BitVec.ofNat 64 j)
  rdPtrs : let n := (l.regs.read 24#5).toNat
    8 ≤ n → n % 4 = 0 → n < 2 ^ 32 →
    l.mem.canRead (l.regs.read 23#5) 8 = true ∧
    l.mem.canRead (l.regs.read 22#5 + 64#64) 8 = true ∧
    (∀ k < 8, ¬ Z (l.regs.read 23#5 + BitVec.ofNat 64 k) ∧ ¬ Z (l.regs.read 22#5 + 64#64 + BitVec.ofNat 64 k))
  fastMem : let n := (l.regs.read 24#5).toNat
    let p : DirectPtrs := ⟨l.regs.read 19#5, l.mem.read64 (l.regs.read 22#5 + 64#64),
      l.mem.read64 (l.regs.read 23#5), l.regs.read 25#5, l.regs.read 26#5, l.regs.read 27#5⟩
    8 ≤ n → n % 4 = 0 → n < 2 ^ 32 → directGuards p n = true →
    DirectFastMemOk Z (l.regs.read 22#5) (l.regs.read 23#5) p n l.mem

/-- Transfer `DirectFastMemOk` across `MemZ Z` + `PermEqZ Z`. -/
private theorem directFastMemOk_transfer {Z : Word → Prop} {x22 x23 : Word} {p : DirectPtrs} {n : Nat}
    {m1 m2 : Memory} (hfm : DirectFastMemOk Z x22 x23 p n m1) (hm : MemZ Z m1 m2) (hp : PermEqZ Z m1 m2) :
    DirectFastMemOk Z x22 x23 p n m2 := {
  rdPtrR := by rw [← permEqZ_canRead hp (fun k hk => (hfm.missZPtr k hk).1)]; exact hfm.rdPtrR
  valPtrR := by rw [← hm.read64 (fun k hk => (hfm.missZPtr k hk).1)]; exact hfm.valPtrR
  rdPtrTmp := by rw [← permEqZ_canRead hp (fun k hk => (hfm.missZPtr k hk).2)]; exact hfm.rdPtrTmp
  valPtrTmp := by rw [← hm.read64 (fun k hk => (hfm.missZPtr k hk).2)]; exact hfm.valPtrTmp
  disjPtrRRes := hfm.disjPtrRRes
  disjPtrRTmp := hfm.disjPtrRTmp
  disjPtrTRes := hfm.disjPtrTRes
  disjPtrTTmp := hfm.disjPtrTTmp
  rdR := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (hfm.missZ i hi k hk).2.2.1)]; exact hfm.rdR i hi
  rdL := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (hfm.missZ i hi k hk).2.2.2.1)]; exact hfm.rdL i hi
  rdD := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (hfm.missZ i hi k hk).2.2.2.2.1)]; exact hfm.rdD i hi
  rdU := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (hfm.missZ i hi k hk).2.2.2.2.2)]; exact hfm.rdU i hi
  rdRes := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (hfm.missZ i hi k hk).1)]; exact hfm.rdRes i hi
  wrRes := fun i hi => by rw [← permEqZ_canWrite hp (fun k hk => (hfm.missZ i hi k hk).1)]; exact hfm.wrRes i hi
  rdTmp := fun i h1 h2 => by rw [← permEqZ_canRead hp (fun k hk => (hfm.missZ i h2 k hk).2.1)]; exact hfm.rdTmp i h1 h2
  wrTmp := fun i h1 h2 => by rw [← permEqZ_canWrite hp (fun k hk => (hfm.missZ i h2 k hk).2.1)]; exact hfm.wrTmp i h1 h2
  missZ := hfm.missZ
  missZPtr := hfm.missZPtr }

/-- Helper: when the fast path falls back AFTER writing scratch (`MemModScratch`), `orig_direct_overwrites_scratch`
    re-executes from `0x1f00e8c` (`ldr d0, [x26]; b 0xa3bc88`) and overwrites EVERY scratch location bit-for-bit! -/
private theorem postwrite_fallback {Z : Word → Prop} {x22 x23 : Word} {p : DirectPtrs} {n : Nat}
    {l0 l1 rFb f : State}
    (hn : 8 ≤ n) (hn32 : n < 2 ^ 32) (hg : directGuards p n = true)
    (hpcL1 : l1.pc = 0xa3bc88#64) (hpcR : rFb.pc = 0x1f00e8c#64)
    (hrunL1 : l1.status = .Running) (hrunR : rFb.status = .Running)
    (hspL1 : l1.sp = l0.sp) (hspR : rFb.sp = l0.sp)
    (hmemL1 : l1.mem = l0.mem) (hmod : MemModScratch Z p n l0.mem rFb.mem)
    (hloadL : solveDirectOrigCode.LoadedA l0.mem)
    (hloadRH : solveDirectHookCode.LoadedA rFb.mem) (hloadRO : solveDirectOptCode.LoadedA rFb.mem)
    (hfmL : DirectFastMemOk Z x22 x23 p n l0.mem) (hfmR : DirectFastMemOk Z x22 x23 p n rFb.mem)
    (hL0_19 : l0.regs.read 19#5 = p.res) (hL0_22 : l0.regs.read 22#5 = x22) (hL0_23 : l0.regs.read 23#5 = x23)
    (hL0_24 : l0.regs.read 24#5 = BitVec.ofNat 64 n) (hL0_25 : l0.regs.read 25#5 = p.l)
    (hL0_26 : l0.regs.read 26#5 = p.d) (hL0_27 : l0.regs.read 27#5 = p.u)
    (hl1Reg : l1.regs = l0.regs) (hl1D0 : l1.readVReg64 0#5 = l0.mem.read64 p.d)
    (hl1D8 : l1.readVReg64 8#5 = l0.readVReg64 8#5) (hl1D9 : l1.readVReg64 9#5 = l0.readVReg64 9#5)
    (hcalR : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → rFb.regs.read j = l0.regs.read j)
    (hd8R : rFb.readVReg64 8#5 = l0.readVReg64 8#5) (hd9R : rFb.readVReg64 9#5 = l0.readVReg64 9#5)
    (runL1 : Core.Run HwS (InD DL) l1 f) (hfExit : f.pc = 0xa3bd74#64) :
    ∃ g, Core.Run HwS (InD DR) rFb g ∧ ExitObs Z f g :=
  orig_direct_overwrites_scratch hn hn32 hg l1 rFb f hpcL1 hpcR hrunL1 hrunR
    (hspL1.trans hspR.symm) (hmemL1 ▸ hloadL) hloadRH hloadRO (hmemL1 ▸ hfmL) hfmR (hmemL1 ▸ hmod)
    (hl1Reg ▸ hL0_19) (hl1Reg ▸ hL0_22) (hl1Reg ▸ hL0_23) (hl1Reg ▸ hL0_24)
    (hl1Reg ▸ hL0_25) (hl1Reg ▸ hL0_26) (hl1Reg ▸ hL0_27) (hmemL1 ▸ hl1D0)
    (fun j h1 h2 _ => by rw [hl1Reg, hcalR j h1 h2]) (hl1D8.trans hd8R.symm) (hl1D9.trans hd9R.symm)
    runL1 hfExit

/-- **Master Run-Matching Theorem** for `TripleBandLinearOp::solve_splitting` Direct (`0xa3bc84 -> 0xa3bd74`).
    Handles EVERY execution path:
    1. Entry-check fallback (`n < 8 ∨ n % 4 ≠ 0 ∨ n ≥ 2^32 ∨ ¬isFinite64 a`) -> `prewrite_fallback`
    2. Disjointness-guard fallback (`directGuards p n = false`, incl. `rhs == temp_`) -> `prewrite_fallback`
    3. Boundary-decoupling-check fallback -> `prewrite_fallback`
    4. Init zero-pivot fallback -> `prewrite_fallback`
    5. Mid-sweep zero-pivot / post-fwd / post-bwd fallback -> `postwrite_fallback` (`orig_direct_overwrites_scratch`)
    6. Fast-path 4-way block-split completion -> `Thomas.direct_fwd_4way_exact` + `Thomas.direct_bwd_4way_exact` + `memMatchesMaps_memZ`! -/
theorem thomasDirect_match_run {Z : Word → Prop} (l r f : State) (he : EntryRel Z l r)
    (runL : Core.Run HwS (InD DL) l f) (hfExit : f.pc = 0xa3bd74#64) (hfRun : f.status = .Running) :
    ∃ g, Core.Run HwS (InD DR) r g ∧ ExitObs Z f g := by
  -- Step 1: advance `l` by 1 step (`0xa3bc84: ldr d0, [x26]` -> `0xa3bc88`) and `r` by 1 step (`0xa3bc84: b 0x1f00920`)
  have hfe5cL : (solveDirectOrigCode.fetch 0xa3bc84#64).bind Arm64.decode = some (.ldrSimd .D64 0#5 (.Offset (.gpr 26#5) 0#64)) := rfl
  have hfe5cR : (solveDirectHookCode.fetch 0xa3bc84#64).bind Arm64.decode = some (.b (0x1f00920#64 - 0xa3bc84#64)) := rfl
  have hinL0 : InD DL l := ⟨memDL_of 0xa3bc84#64 he.pcL (by decide), he.liveL⟩
  obtain ⟨l1, stL0, runL1⟩ := run_step_of_inD runL hinL0
  have hliveL1 : l1.status = .Running := run_next_running runL1 hfRun
  obtain ⟨_, hfL0, hdL0⟩ := Option.bind_eq_some_iff.mp hfe5cL
  have hl1Eq := hwStep_inv_fetch (fetchMem_of_loaded he.loadL (he.pcL ▸ hfL0) hdL0) (by intro h; cases h) stL0
  have hcrD0 : l.mem.canRead (l.regs.read 26#5 + 0#64) 8 = true := canRead_of_ldrD_off_running (by decide) (hl1Eq ▸ hliveL1)
  rw [exec_ldr_d_off l 0#5 (by decide) 0#64 hcrD0, BitVec.add_zero] at hl1Eq
  have hpcL1 : l1.pc = 0xa3bc88#64 := by rw [hl1Eq]; simp only [State.advancePC, he.pcL]; decide
  have hspL1 : l1.sp = l.sp := by rw [hl1Eq]; rfl
  have hmemL1 : l1.mem = l.mem := by rw [hl1Eq]; rfl
  have hregL1 : l1.regs = l.regs := by rw [hl1Eq]; rfl
  have hd0L1 : l1.readVReg64 0#5 = l.mem.read64 (l.regs.read 26#5) := by rw [hl1Eq, readVReg64_adv, readVReg64_setD_eq]
  have hd8L1 : l1.readVReg64 8#5 = l.readVReg64 8#5 := by rw [hl1Eq, readVReg64_adv, readVReg64_setD_ne _ (by decide)]
  have hd9L1 : l1.readVReg64 9#5 = l.readVReg64 9#5 := by rw [hl1Eq, readVReg64_adv, readVReg64_setD_ne _ (by decide)]
  have hzD0 : ∀ j < 8, ¬ Z (l.regs.read 26#5 + BitVec.ofNat 64 j) :=
    he.avoidsZ l (.refl _) (l.regs.read 26#5) 8 (by simp [origDirectMemAccess, he.pcL])
  have havL1 : ∀ s', Core.Steps HwS (InD DL) l1 s' → ∀ a k, origDirectMemAccess s' = some (a, k) → ∀ j < k, ¬ Z (a + BitVec.ofNat 64 j) :=
    avoidsZ_step hinL0 stL0 he.avoidsZ
  -- Helper closure for pre-write fallback from any `rFb` at `0x1f00e8c` with untouched memory & callee-saved regs
  have finishPre : ∀ (rFb : State), Core.Steps HwS (InD DR) r rFb → rFb.pc = 0x1f00e8c#64 →
      rFb.status = .Running → rFb.mem = r.mem → rFb.sp = r.sp →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → rFb.regs.read j = r.regs.read j) →
      rFb.readVReg64 8#5 = r.readVReg64 8#5 → rFb.readVReg64 9#5 = r.readVReg64 9#5 →
      ∃ g, Core.Run HwS (InD DR) r g ∧ ExitObs Z f g := by
    intro rFb hSr hpcF hrunF hmemF hspF hcalF hd8F hd9F
    obtain ⟨g, runG, hobs⟩ := prewrite_fallback hpcL1 hpcF hliveL1 hrunF
      (hspL1.trans (he.spEq.trans hspF.symm)) (hmemL1 ▸ hmemF ▸ he.memZ) (hmemL1 ▸ hmemF ▸ he.permEq)
      (hmemL1 ▸ he.loadL) (hmemF ▸ he.loadRH) (hmemF ▸ he.loadRO)
      (by rw [hmemL1, hregL1]; simpa [BitVec.add_zero] using hcrD0) (by rw [hregL1]; exact hzD0)
      (by rw [hmemL1, hregL1]; exact hd0L1)
      (fun j h1 h2 => by rw [hregL1, hcalF j h1 h2]; exact he.calleeEq j h1 h2)
      (by rw [hd8L1, hd8F]; exact he.d8Eq) (by rw [hd9L1, hd9F]; exact he.d9Eq) havL1 runL1 hfExit hfRun
    exact ⟨g, steps_trans_run hSr runG, hobs⟩
  -- Step `r` from `0xa3bc84` to `0x1f00920`
  let r1 : State := { r with pc := 0x1f00920#64 }
  have stR0 : HwS r r1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hfe5cR
    have hst := hwStep_b_to (s := r) (target := 0x1f00920#64) he.liveR (fetchMem_of_loaded he.loadRH (he.pcR ▸ hf) (he.pcR ▸ hd))
    exact hst
  have hSr1 : Core.Steps HwS (InD DR) r r1 := .step ⟨memDR_of 0xa3bc84#64 he.pcR (by decide), he.liveR⟩ stR0 (.refl _)
  -- Step 2: Entry checks (`0x1f00920..0x1f00948`)
  obtain ⟨r2, hSr2, hrun2, hmem2, hsp2, hv2, hreg2, hpc2⟩ := nc_direct_entry_checks (s := r1) rfl he.liveR he.loadRO
  let n := (l.regs.read 24#5).toNat
  let a := l.readVReg64 9#5
  let b := l.readVReg64 8#5
  have hr1_24 : (r1.regs.read 24#5).toNat = n := by rw [show r1.regs.read 24#5 = r.regs.read 24#5 from rfl, ← he.calleeEq 24#5 (by decide) (by decide)]
  have hr1_9 : r1.readVReg64 9#5 = a := by rw [show r1.readVReg64 9#5 = r.readVReg64 9#5 from rfl, ← he.d9Eq]
  rw [hr1_24, hr1_9] at hpc2
  rcases (Classical.em (8 ≤ n ∧ n % 4 = 0 ∧ n < 2 ^ 32 ∧ isFinite64 a = true)).symm with hEnt | hEnt
  · simp only [hEnt, ↓reduceIte] at hpc2
    exact finishPre r2 (hSr1.trans hSr2) hpc2 hrun2 hmem2 hsp2
      (fun j h1 _ => hreg2 j (by intro h; subst h; simp at h1))
      (by simp only [State.readVReg64, State.readVReg128, hv2]; rfl)
      (by simp only [State.readVReg64, State.readVReg128, hv2]; rfl)
  · simp only [hEnt] at hpc2
    rcases hEnt with ⟨hn8, hnMod, hn32, hFinA⟩
    obtain ⟨hcrRL, hcrTL, hzPtrs⟩ := he.rdPtrs hn8 hnMod hn32
    have h22Eq := he.calleeEq 22#5 (by decide) (by decide)
    have h23Eq := he.calleeEq 23#5 (by decide) (by decide)
    have hr2Cal : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → r2.regs.read j = r.regs.read j :=
      fun j h1 _ => hreg2 j (by intro h; subst h; simp at h1)
    have hcrRR : r2.mem.canRead (r2.regs.read 23#5) 8 = true := by
      rw [hmem2, hr2Cal 23#5 (by decide) (by decide), ← h23Eq, ← permEqZ_canRead he.permEq (fun k hk => (hzPtrs k hk).1)]; exact hcrRL
    have hcrTR : r2.mem.canRead (r2.regs.read 22#5 + 64#64) 8 = true := by
      rw [hmem2, hr2Cal 22#5 (by decide) (by decide), ← h22Eq, ← permEqZ_canRead he.permEq (fun k hk => (hzPtrs k hk).2)]; exact hcrTL
    -- Step 3: Load ptrs & run 9 CHECK_DISJOINT guards (`0x1f00948..0x1f00a74`)
    obtain ⟨r3, hSr3, hrun3, hmem3, hsp3, hv3, hcal3, hres3⟩ :=
      nc_direct_ptrs_and_guards (s := r2) (n := n) hpc2 hrun2 (hmem2 ▸ he.loadRO)
        (by rw [hr2Cal 24#5 (by decide) (by decide), ← he.calleeEq 24#5 (by decide) (by decide)]; exact BitVec.eq_of_toNat_eq (by simp [n]))
        hn32 hcrRR hcrTR
    dsimp only at hres3
    let p : DirectPtrs := ⟨l.regs.read 19#5, l.mem.read64 (l.regs.read 22#5 + 64#64),
      l.mem.read64 (l.regs.read 23#5), l.regs.read 25#5, l.regs.read 26#5, l.regs.read 27#5⟩
    have hpEq : (⟨r2.regs.read 19#5, r2.mem.read64 (r2.regs.read 22#5 + 64#64),
        r2.mem.read64 (r2.regs.read 23#5), r2.regs.read 25#5, r2.regs.read 26#5, r2.regs.read 27#5⟩ : DirectPtrs) = p := by
      unfold p; congr 1
      · rw [hr2Cal 19#5 (by decide) (by decide), ← he.calleeEq 19#5 (by decide) (by decide)]
      · rw [hmem2, hr2Cal 22#5 (by decide) (by decide), ← h22Eq]; exact (he.memZ.read64 (fun k hk => (hzPtrs k hk).2)).symm
      · rw [hmem2, hr2Cal 23#5 (by decide) (by decide), ← h23Eq]; exact (he.memZ.read64 (fun k hk => (hzPtrs k hk).1)).symm
      · rw [hr2Cal 25#5 (by decide) (by decide), ← he.calleeEq 25#5 (by decide) (by decide)]
      · rw [hr2Cal 26#5 (by decide) (by decide), ← he.calleeEq 26#5 (by decide) (by decide)]
      · rw [hr2Cal 27#5 (by decide) (by decide), ← he.calleeEq 27#5 (by decide) (by decide)]
    rw [hpEq] at hres3
    have hSr13 := (hSr1.trans hSr2).trans hSr3
    have hm13 : r3.mem = r.mem := hmem3.trans hmem2
    have hsp13 : r3.sp = r.sp := hsp3.trans hsp2
    have hv13 : r3.vregs = r.vregs := hv3.trans hv2
    have hcal13 : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → r3.regs.read j = r.regs.read j :=
      fun j h1 h2 => (hcal3 j h1 h2).trans (hr2Cal j h1 h2)
    rcases (Classical.em (directGuards p n = true)).symm with hg | hg
    · have hgf : directGuards p n = false := Bool.eq_false_iff.mpr hg
      simp only [hgf, Bool.false_eq_true, ↓reduceIte] at hres3
      exact finishPre r3 hSr13 hres3 hrun3 hm13 hsp13 hcal13
        (by simp only [State.readVReg64, State.readVReg128, hv13])
        (by simp only [State.readVReg64, State.readVReg128, hv13])
    · simp only [hg, ↓reduceIte] at hres3
      rcases hres3 with ⟨hpc3, hr3_8, hr3_9, _⟩
      let q := n / 4
      have hq4 : 4 * q = n := by omega
      have hq2 : 2 ≤ q := by omega
      have hfmL : DirectFastMemOk Z (l.regs.read 22#5) (l.regs.read 23#5) p (4 * q) l.mem := by
        rw [hq4]; exact he.fastMem hn8 hnMod hn32 hg
      have hfmR : DirectFastMemOk Z (l.regs.read 22#5) (l.regs.read 23#5) p (4 * q) r.mem :=
        directFastMemOk_transfer hfmL he.memZ he.permEq
      -- Helper closure for post-write fallback from any `rFb` at `0x1f00e8c` with `MemModScratch Z p (4*q) l.mem rFb.mem`
      have finishPost : ∀ (rFb : State), Core.Steps HwS (InD DR) r rFb → rFb.pc = 0x1f00e8c#64 →
          rFb.status = .Running → rFb.sp = r.sp →
          solveDirectOptCode.LoadedA rFb.mem → solveDirectHookCode.LoadedA rFb.mem →
          DirectFastMemOk Z (l.regs.read 22#5) (l.regs.read 23#5) p (4 * q) rFb.mem →
          MemModScratch Z p (4 * q) l.mem rFb.mem →
          (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → rFb.regs.read j = r.regs.read j) →
          rFb.readVReg64 8#5 = b → rFb.readVReg64 9#5 = a →
          ∃ g, Core.Run HwS (InD DR) r g ∧ ExitObs Z f g := by
        intro rFb hSr hpcF hrunF hspF hldO hldH hfmF hmodF hcalF hd8F hd9F
        obtain ⟨g, runG, hobs⟩ := postwrite_fallback (n := 4 * q) (by omega) (by omega) (hq4.symm ▸ hg)
          hpcL1 hpcF hliveL1 hrunF hspL1 (hspF.trans he.spEq.symm) hmemL1 hmodF
          he.loadL hldH hldO hfmL hfmF rfl rfl rfl (by rw [hq4]; exact BitVec.eq_of_toNat_eq (by simp [n]))
          rfl rfl rfl hregL1 hd0L1 hd8L1 hd9L1
          (fun j h1 h2 => (hcalF j h1 h2).trans (he.calleeEq j h1 h2).symm) hd8F hd9F runL1 hfExit
        exact ⟨g, steps_trans_run hSr runG, hobs⟩
      -- Step 4: Quarter offsets & 3 boundary decoupling checks (`0x1f00a74..0x1f00b98`)
      have hr3_8' : r3.regs.read 8#5 = p.tmp := by
        rw [hr3_8, hmem2, hr2Cal 22#5 (by decide) (by decide), ← h22Eq]; exact (he.memZ.read64 (fun k hk => (hzPtrs k hk).2)).symm
      have hr3_9' : r3.regs.read 9#5 = p.r := by
        rw [hr3_9, hmem2, hr2Cal 23#5 (by decide) (by decide), ← h23Eq]; exact (he.memZ.read64 (fun k hk => (hzPtrs k hk).1)).symm
      obtain ⟨r4, hSr4, hrun4, hmem4, hsp4, hcal4, hv4, hres4⟩ :=
        nc_direct_offs_and_bnds (Z := Z) (x22 := l.regs.read 22#5) (x23 := l.regs.read 23#5) (p := p) (q := q)
          hq2 (by omega) hpc3 hrun3 (hm13 ▸ he.loadRO) (hm13 ▸ hfmR) hr3_8' hr3_9'
          ((hcal13 19#5 (by decide) (by decide)).trans (he.calleeEq 19#5 (by decide) (by decide)).symm)
          (by rw [hcal13 24#5 (by decide) (by decide), ← he.calleeEq 24#5 (by decide) (by decide), hq4]; exact BitVec.eq_of_toNat_eq (by simp [n]))
          ((hcal13 25#5 (by decide) (by decide)).trans (he.calleeEq 25#5 (by decide) (by decide)).symm)
          ((hcal13 26#5 (by decide) (by decide)).trans (he.calleeEq 26#5 (by decide) (by decide)).symm)
          ((hcal13 27#5 (by decide) (by decide)).trans (he.calleeEq 27#5 (by decide) (by decide)).symm)
      have hSr14 := hSr13.trans hSr4; have hm14 : r4.mem = r.mem := hmem4.trans hm13
      have hsp14 : r4.sp = r.sp := hsp4.trans hsp13
      have hcal14 : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → r4.regs.read j = r.regs.read j :=
        fun j h1 h2 => (hcal4 j h1 h2).trans (hcal13 j h1 h2)
      have hr4_d8 : r4.readVReg64 8#5 = b := (hv4 8#5 (by decide)).trans (by simp only [State.readVReg64, State.readVReg128, hv13]; exact he.d8Eq.symm)
      have hr4_d9 : r4.readVReg64 9#5 = a := (hv4 9#5 (by decide)).trans (by simp only [State.readVReg64, State.readVReg128, hv13]; exact he.d9Eq.symm)
      rcases hres4 with hfb4 | ⟨hpc4, hr4_8, hr4_9, hr4_11, hr4_12, hr4_13, hBnd1, hBnd2, hBnd3⟩
      · exact finishPre r4 hSr14 hfb4 hrun4 hm14 hsp14 hcal14 (hr4_d8.trans he.d8Eq) (hr4_d9.trans he.d9Eq)
      -- Normalize `hBnd1..3` to `arr := arrOfMem a b p r.mem`
      let arr := arrOfMem a b p r.mem
      have hR3d8 : r3.readVReg64 8#5 = b := by simp only [State.readVReg64, State.readVReg128, hv13]; exact he.d8Eq.symm
      have hR3d9 : r3.readVReg64 9#5 = a := by simp only [State.readVReg64, State.readVReg128, hv13]; exact he.d9Eq.symm
      rw [hm13, hR3d8, hR3d9] at hBnd1 hBnd2 hBnd3
      -- Step 5: 4-way init (`0x1f00b98..0x1f00c34`)
      obtain ⟨r5, hSr5, hpc5, hrun5, hmem5, hsp5, hreg5, h5d0, h5d2, h5d8, h5d9, h5d16, h5d17, h5d18, h5d19⟩ :=
        opt_init_p1 hq2 hpc4 hrun4 (hm14 ▸ he.loadRO) (hm14 ▸ hfmR) hr4_11 hr4_12 hr4_13
          ((hcal14 26#5 (by decide) (by decide)).trans (he.calleeEq 26#5 (by decide) (by decide)).symm)
          a b (arr.d 0) (arr.d q) (arr.d (2 * q)) (arr.d (3 * q)) hr4_d9 hr4_d8
          (by rw [hm14]; simp [arr, arrOfMem, off8]) (by rw [hm14]; rfl) (by rw [hm14]; rfl) (by rw [hm14]; rfl)
      obtain ⟨r6, hSr6, hrun6, hmem6, hsp6, hreg6, hv6, hres6⟩ :=
        steps_4_pivot_checks (s := r5) (pc := 0x1f00bc0#64) (next := 0x1f00be0#64)
          hpc5 (by decide) hrun5 ((hmem5.trans hm14) ▸ he.loadRO)
          (fun k hk => by apply memDR_opt <;> (rw [BitVec.toNat_add]; simp [BitVec.toNat_ofNat]; omega))
          dirPivotInit.i0 dirPivotInit.i1 dirPivotInit.i2 dirPivotInit.i3 dirPivotInit.i4 dirPivotInit.i5 dirPivotInit.i6 dirPivotInit.i7
          h5d16 h5d17 h5d18 h5d19
      have hSr16 := (hSr14.trans hSr5).trans hSr6
      have hm16 : r6.mem = r.mem := hmem6.trans (hmem5.trans hm14)
      have hsp16 : r6.sp = r.sp := hsp6.trans (hsp5.trans hsp14)
      have hreg16 : r6.regs = r4.regs := hreg6.trans hreg5
      have hcal16 : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → r6.regs.read j = r.regs.read j :=
        fun j h1 h2 => by rw [hreg16]; exact hcal14 j h1 h2
      have hr6_v : ∀ v : BitVec 5, r6.readVReg64 v = r5.readVReg64 v := fun v => by simp only [State.readVReg64, State.readVReg128, hv6]
      rcases hres6 with hfb6 | ⟨hpc6, hzI0, hzI1, hzI2, hzI3⟩
      · exact finishPre r6 hSr16 hfb6 hrun6 hm16 hsp16 hcal16 (((hr6_v 8#5).trans h5d8).trans he.d8Eq) (((hr6_v 9#5).trans h5d9).trans he.d9Eq)
      obtain ⟨r7, hSr7, hpc7, hrun7, hmem7, hsp7, hreg7, hv7, h7d16, h7d17, h7d18, h7d19, h7d20, h7d21, h7d22, h7d23⟩ :=
        opt_init_p3a hq2 hpc6 hrun6 (hm16 ▸ he.loadRO) (hm16 ▸ hfmR)
          (hreg16 ▸ hr4_9) (hreg16 ▸ hr4_11) (hreg16 ▸ hr4_12) (hreg16 ▸ hr4_13)
          (fp3Op fpFormat64 false false a (arr.d 0) b).1 (fp3Op fpFormat64 false false a (arr.d q) b).1
          (fp3Op fpFormat64 false false a (arr.d (2 * q)) b).1 (fp3Op fpFormat64 false false a (arr.d (3 * q)) b).1
          (arr.r 0) (arr.r q) (arr.r (2 * q)) (arr.r (3 * q))
          ((hr6_v 0#5).trans h5d0) ((hr6_v 16#5).trans h5d16) ((hr6_v 17#5).trans h5d17)
          ((hr6_v 18#5).trans h5d18) ((hr6_v 19#5).trans h5d19)
          (by rw [hm16]; simp [arr, arrOfMem, off8]) (by rw [hm16]; rfl) (by rw [hm16]; rfl) (by rw [hm16]; rfl)
      let b0 := fpDiv64 one64 (fp3Op fpFormat64 false false a (arr.d 0) b).1
      let b1 := fpDiv64 one64 (fp3Op fpFormat64 false false a (arr.d q) b).1
      let b2 := fpDiv64 one64 (fp3Op fpFormat64 false false a (arr.d (2 * q)) b).1
      let b3 := fpDiv64 one64 (fp3Op fpFormat64 false false a (arr.d (3 * q)) b).1
      let y0 := fpMul64 b0 (arr.r 0); let y1 := fpMul64 b1 (arr.r q)
      let y2 := fpMul64 b2 (arr.r (2 * q)); let y3 := fpMul64 b3 (arr.r (3 * q))
      have hm17 : r7.mem = r.mem := hmem7.trans hm16
      have hreg17 : r7.regs = r4.regs := hreg7.trans hreg16
      obtain ⟨r8, hSr8, hpc8, hrun8, hmem8, hsp8, hv8, hreg8, h8r0, h8r1, h8r2, h8r3, h8r14⟩ :=
        opt_init_p3b hq2 hpc7 hrun7 (hm17 ▸ he.loadRO) (hm17 ▸ hfmR)
          (hreg17 ▸ hr4_11) (hreg17 ▸ hr4_12) (hreg17 ▸ hr4_13)
          (by rw [hreg17]; exact (hcal14 19#5 (by decide) (by decide)).trans (he.calleeEq 19#5 (by decide) (by decide)).symm)
          y0 y1 y2 y3 h7d20 h7d21 h7d22 h7d23
      have hSr18 := (hSr16.trans hSr7).trans hSr8
      have hsp18 : r8.sp = r.sp := hsp8.trans (hsp7.trans hsp16)
      have hcal18 : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → r8.regs.read j = r.regs.read j :=
        fun j h1 h2 => by
          rw [hreg8 j (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1), hreg17]
          exact hcal14 j h1 h2
      have hfm8 : DirectFastMemOk Z (l.regs.read 22#5) (l.regs.read 23#5) p (4 * q) r8.mem := by
        rw [hmem8, hm17]
        exact (((hfmR.writeRes (show 0 < 4 * q by omega) y0).writeRes (show q < 4 * q by omega) y1).writeRes
          (show 2 * q < 4 * q by omega) y2).writeRes (show 3 * q < 4 * q by omega) y3
      have hloadO8 : solveDirectOptCode.LoadedA r8.mem := by
        rw [hmem8, hm17]
        have hl1 := loadedA_write64 (v := y0) he.loadRO (hfmR.wrRes 0 (by omega))
        have hf1 := hfmR.writeRes (show 0 < 4 * q by omega) y0
        have hl2 := loadedA_write64 (v := y1) hl1 (hf1.wrRes q (by omega))
        have hf2 := hf1.writeRes (show q < 4 * q by omega) y1
        have hl3 := loadedA_write64 (v := y2) hl2 (hf2.wrRes (2 * q) (by omega))
        have hf3 := hf2.writeRes (show 2 * q < 4 * q by omega) y2
        exact loadedA_write64 hl3 (hf3.wrRes (3 * q) (by omega))
      have hloadH8 : solveDirectHookCode.LoadedA r8.mem := by
        rw [hmem8, hm17]
        have hl1 := loadedA_write64 (v := y0) he.loadRH (hfmR.wrRes 0 (by omega))
        have hf1 := hfmR.writeRes (show 0 < 4 * q by omega) y0
        have hl2 := loadedA_write64 (v := y1) hl1 (hf1.wrRes q (by omega))
        have hf2 := hf1.writeRes (show q < 4 * q by omega) y1
        have hl3 := loadedA_write64 (v := y2) hl2 (hf2.wrRes (2 * q) (by omega))
        have hf3 := hf2.writeRes (show 2 * q < 4 * q by omega) y2
        exact loadedA_write64 hl3 (hf3.wrRes (3 * q) (by omega))
      have hmod8 : MemModScratch Z p (4 * q) l.mem r8.mem := by
        rw [hmem8, hm17]
        exact memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes
          (memModScratch_of_memZ he.memZ) (by omega) _) (by omega) _) (by omega) _) (by omega) _
      have hmod8r : MemModScratch Z p (4 * q) r.mem r8.mem := by
        rw [hmem8, hm17]
        exact memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes (memModScratch_writeRes
          (memModScratch_refl _ _ _ _) (by omega) _) (by omega) _) (by omega) _) (by omega) _
      let resInit0 : Nat → Word := fun i => r.mem.read64 (p.res + off8 i)
      let tmpInit0 : Nat → Word := fun i => r.mem.read64 (p.tmp + off8 i)
      let resInit1 : Nat → Word := fun i => if i = 3 * q then y3 else if i = 2 * q then y2 else if i = q then y1 else if i = 0 then y0 else resInit0 i
      have hagr8 : OptMapsAgree p (4 * q) r8.mem resInit1 tmpInit0 := by
        rw [hmem8, hm17]
        exact optMapsAgree_writeRes (by omega) (hq4.symm ▸ hg) (show 3 * q < 4 * q by omega)
          (optMapsAgree_writeRes (by omega) (hq4.symm ▸ hg) (show 2 * q < 4 * q by omega)
            (optMapsAgree_writeRes (by omega) (hq4.symm ▸ hg) (show q < 4 * q by omega)
              (optMapsAgree_writeRes (by omega) (hq4.symm ▸ hg) (show 0 < 4 * q by omega) ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩ y0) y1) y2) y3
      have hr8_v : ∀ v : BitVec 5, r8.readVReg64 v = r7.readVReg64 v := fun v => by simp only [State.readVReg64, State.readVReg128, hv8]
      -- Step 6: 4-way forward loop (`0x1f00c34..0x1f00d4c`)
      obtain ⟨r9, hSr9, hrun9, hsp9, hloadO9, hloadH9, hfm9, hmod9, hcal9, h9d8, h9d9, hres9⟩ :=
        opt_fwd_loop (Z := Z) (x22 := l.regs.read 22#5) (x23 := l.regs.read 23#5) (p := p) (q := q)
          hq2 (by omega) (hq4.symm ▸ hg) l.mem a b (q - 2) 0 r8 b0 b1 b2 b3 y0 y1 y2 y3 resInit1 tmpInit0
          (by omega) hpc8 hrun8 hloadO8 hloadH8 hfm8 hmod8 hagr8 h8r0 (by simpa using h8r1) (by simpa using h8r2) (by simpa using h8r3)
          (by rw [hreg8 8#5 (by decide) (by decide) (by decide) (by decide) (by decide), hreg17, hr4_8])
          (by rw [hreg8 9#5 (by decide) (by decide) (by decide) (by decide) (by decide), hreg17, hr4_9])
          (by rw [hreg8 11#5 (by decide) (by decide) (by decide) (by decide) (by decide), hreg17, hr4_11])
          (by rw [hreg8 12#5 (by decide) (by decide) (by decide) (by decide) (by decide), hreg17, hr4_12])
          (by rw [hreg8 13#5 (by decide) (by decide) (by decide) (by decide) (by decide), hreg17, hr4_13]) h8r14
          ((hcal18 19#5 (by decide) (by decide)).trans (he.calleeEq 19#5 (by decide) (by decide)).symm)
          ((hcal18 25#5 (by decide) (by decide)).trans (he.calleeEq 25#5 (by decide) (by decide)).symm)
          ((hcal18 26#5 (by decide) (by decide)).trans (he.calleeEq 26#5 (by decide) (by decide)).symm)
          ((hcal18 27#5 (by decide) (by decide)).trans (he.calleeEq 27#5 (by decide) (by decide)).symm)
          ((hr8_v 0#5).trans ((hv7 0#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hr6_v 0#5).trans h5d0)))
          ((hr8_v 2#5).trans ((hv7 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hr6_v 2#5).trans h5d2)))
          ((hr8_v 8#5).trans ((hv7 8#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hr6_v 8#5).trans h5d8)))
          ((hr8_v 9#5).trans ((hv7 9#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hr6_v 9#5).trans h5d9)))
          ((hr8_v 16#5).trans h7d16) ((hr8_v 17#5).trans h7d17) ((hr8_v 18#5).trans h7d18) ((hr8_v 19#5).trans h7d19)
          ((hr8_v 20#5).trans h7d20) ((hr8_v 21#5).trans h7d21) ((hr8_v 22#5).trans h7d22) ((hr8_v 23#5).trans h7d23)
      have hSr19 := hSr18.trans hSr9; have hsp19 := hsp9.trans hsp18
      have hcal19 : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → r9.regs.read j = r.regs.read j :=
        fun j h1 h2 => (hcal9 j h1 h2).trans (hcal18 j h1 h2)
      rcases hres9 with hfb9 | ⟨hpc9, h9r0, h9r1, h9r2, h9r3, h9r8, h9r9, h9r11, h9r12, h9r13,
          bo0, bo1, bo2, bo3, ro0, ro1, ro2, ro3, resM9, tmpM9,
          h9d16, h9d17, h9d18, h9d19, h9d20, h9d21, h9d22, h9d23, hagr9,
          hrm0, hrm1, hrm2, hrm3, hpres9, hsw0, hsw1, hsw2, hsw3⟩
      · exact finishPost r9 hSr19 hfb9 hrun9 hsp19 hloadO9 hloadH9 hfm9 hmod9 hcal19 h9d8 h9d9
      -- Step 7: Post-forward checks (`0x1f00d4c..0x1f00dd0`)
      obtain ⟨r10, hSr10, hrun10, hmem10, hsp10, hv10, hreg10, hres10⟩ :=
        opt_post_fwd_checks hpc9 hrun9 hloadO9 h9d16 h9d17 h9d18 h9d20 h9d21 h9d22
      have hSr110 := hSr19.trans hSr10; have hsp110 := hsp10.trans hsp19
      have hcal110 : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → r10.regs.read j = r.regs.read j :=
        fun j h1 h2 => (hreg10 j (by intro h; subst h; simp at h1)).trans (hcal19 j h1 h2)
      have hr10_v : ∀ v : BitVec 5, r10.readVReg64 v = r9.readVReg64 v := fun v => by simp only [State.readVReg64, State.readVReg128, hv10]
      rcases hres10 with hfb10 | ⟨hpc10, hfb0, hfb1, hfb2, hfp0, hfp1, hfp2, hnp0, hnp1, hnp2⟩
      · exact finishPost r10 hSr110 hfb10 hrun10 hsp110 (hmem10 ▸ hloadO9) (hmem10 ▸ hloadH9) (hmem10 ▸ hfm9) (hmem10 ▸ hmod9) hcal110 ((hr10_v 8#5).trans h9d8) ((hr10_v 9#5).trans h9d9)
      -- Write 3 boundary `tmp` entries (`0x1f00dd0..0x1f00e00`)
      have ⟨hr8_eq, hl8_eq, hd8_eq, hu8_eq⟩ := arrOfMem_eq_of_scratch (by omega) (hq4.symm ▸ hg) hfmR hmod8r
      have hmod9r : MemModScratch Z p (4 * q) r.mem r9.mem := by
        -- `r9.mem` has `MemModScratch Z p (4*q) l.mem r9.mem`, and `l.mem` has `MemZ Z` with `r.mem`, so `MemModScratch Z p (4*q) r.mem r9.mem`!
        exact memModScratch_trans (memModScratch_of_memZ (fun a ha => (he.memZ a ha).symm)) hmod9
      have ⟨_, _, _, hu9_eq⟩ := arrOfMem_eq_of_scratch (by omega) (hq4.symm ▸ hg) hfmR hmod9r
      obtain ⟨r11, hSr11, hpc11, hrun11, hmem11, hsp11, hreg11, hv11⟩ :=
        opt_write_bnd_tmps hq2 hpc10 hrun10 (hmem10 ▸ hloadO9) (hmem10 ▸ hfm9)
          ((hreg10 0#5 (by decide)).trans h9r0) ((hreg10 1#5 (by decide)).trans h9r1) ((hreg10 2#5 (by decide)).trans h9r2)
          ((hreg10 8#5 (by decide)).trans h9r8) ((hreg10 11#5 (by decide)).trans h9r11) ((hreg10 12#5 (by decide)).trans h9r12)
          ((hreg10 13#5 (by decide)).trans h9r13) ((hcal110 27#5 (by decide) (by decide)).trans (he.calleeEq 27#5 (by decide) (by decide)).symm)
          a bo0 bo1 bo2 (arr.u (q - 1)) (arr.u (2 * q - 1)) (arr.u (3 * q - 1))
          ((hr10_v 9#5).trans h9d9) ((hr10_v 16#5).trans h9d16) ((hr10_v 17#5).trans h9d17) ((hr10_v 18#5).trans h9d18)
          (by rw [hmem10]; exact hu9_eq (q - 1) (by omega))
          (by rw [hmem10]; exact hu9_eq (2 * q - 1) (by omega))
          (by rw [hmem10]; exact hu9_eq (3 * q - 1) (by omega))
      let tb0 := fpMul64 bo0 (fpMul64 (arr.u (q - 1)) a)
      let tb1 := fpMul64 bo1 (fpMul64 (arr.u (2 * q - 1)) a)
      let tb2 := fpMul64 bo2 (fpMul64 (arr.u (3 * q - 1)) a)
      let tmpM11 : Nat → Word := fun i => if i = 3 * q then tb2 else if i = 2 * q then tb1 else if i = q then tb0 else tmpM9 i
      have hfm11 : DirectFastMemOk Z (l.regs.read 22#5) (l.regs.read 23#5) p (4 * q) r11.mem := by
        rw [hmem11, hmem10]
        exact ((hfm9.writeTmp (show q < 4 * q by omega) tb0).writeTmp (show 2 * q < 4 * q by omega) tb1).writeTmp (show 3 * q < 4 * q by omega) tb2
      have hloadO11 : solveDirectOptCode.LoadedA r11.mem := by
        rw [hmem11, hmem10]
        have hl1 := loadedA_write64 (v := tb0) hloadO9 (hfm9.wrTmp q (by omega) (by omega))
        have hf1 := hfm9.writeTmp (show q < 4 * q by omega) tb0
        have hl2 := loadedA_write64 (v := tb1) hl1 (hf1.wrTmp (2 * q) (by omega) (by omega))
        have hf2 := hf1.writeTmp (show 2 * q < 4 * q by omega) tb1
        exact loadedA_write64 hl2 (hf2.wrTmp (3 * q) (by omega) (by omega))
      have hloadH11 : solveDirectHookCode.LoadedA r11.mem := by
        rw [hmem11, hmem10]
        have hl1 := loadedA_write64 (v := tb0) hloadH9 (hfm9.wrTmp q (by omega) (by omega))
        have hf1 := hfm9.writeTmp (show q < 4 * q by omega) tb0
        have hl2 := loadedA_write64 (v := tb1) hl1 (hf1.wrTmp (2 * q) (by omega) (by omega))
        have hf2 := hf1.writeTmp (show 2 * q < 4 * q by omega) tb1
        exact loadedA_write64 hl2 (hf2.wrTmp (3 * q) (by omega) (by omega))
      have hmod11 : MemModScratch Z p (4 * q) l.mem r11.mem := by
        rw [hmem11, hmem10]
        exact memModScratch_writeTmp (memModScratch_writeTmp (memModScratch_writeTmp hmod9 (by omega) (by omega) _) (by omega) (by omega) _) (by omega) (by omega) _
      have hagr11 : OptMapsAgree p (4 * q) r11.mem resM9 tmpM11 := by
        rw [hmem11, hmem10]
        exact optMapsAgree_writeTmp (by omega) (hq4.symm ▸ hg) (by omega) (show 3 * q < 4 * q by omega)
          (optMapsAgree_writeTmp (by omega) (hq4.symm ▸ hg) (by omega) (show 2 * q < 4 * q by omega)
            (optMapsAgree_writeTmp (by omega) (hq4.symm ▸ hg) (by omega) (show q < 4 * q by omega) hagr9 tb0) tb1) tb2
      -- Connect 4-way forward result to `Thomas.direct_fwd_4way_exact`!
      have hcongr8 : ∀ st len, 1 ≤ st → st + len ≤ 4 * q → ∀ bv pv rI tI,
          fwdSweep (arrOfMem a b p r8.mem) id st len bv pv rI tI = fwdSweep arr id st len bv pv rI tI :=
        fun st len _ h2 bv pv rI tI => fwdSweep_arr_congr (arrOfMem a b p r8.mem) arr st len bv pv rI tI rfl rfl
          (fun i hi => hr8_eq i (by omega)) (fun i hi => hl8_eq i (by omega))
          (fun i hi => hd8_eq i (by omega)) (fun i hi => hu8_eq i (by omega))
      have hI0 : thomasInit a b (arr.d 0) (arr.r 0) = some (b0, y0) := thomasInit_some hzI0
      have hI1 : thomasInit a b (arr.d q) (arr.r q) = some (b1, y1) := thomasInit_some hzI1
      have hI2 : thomasInit a b (arr.d (2 * q)) (arr.r (2 * q)) = some (b2, y2) := thomasInit_some hzI2
      have hI3 : thomasInit a b (arr.d (3 * q)) (arr.r (3 * q)) = some (b3, y3) := thomasInit_some hzI3
      -- Quarter 0..3 outputs for `direct_fwd_4way_exact`
      have hkeep0 : resM9 0 = y0 := (hpres9 0 (by omega) (by omega) (by omega) (by omega) (by omega)).1.trans (by simp [resInit1, show (0 : Nat) ≠ 3 * q by omega, show (0 : Nat) ≠ 2 * q by omega, show (0 : Nat) ≠ q by omega])
      have hkeepQ : resM9 q = y1 := (hpres9 q (by omega) (by omega) (by omega) (by omega) (by omega)).1.trans (by simp [resInit1, show q ≠ 3 * q by omega, show q ≠ 2 * q by omega])
      have hkeep2Q : resM9 (2 * q) = y2 := (hpres9 (2 * q) (by omega) (by omega) (by omega) (by omega) (by omega)).1.trans (by simp [resInit1, show 2 * q ≠ 3 * q by omega])
      have hkeep3Q : resM9 (3 * q) = y3 := (hpres9 (3 * q) (by omega) (by omega) (by omega) (by omega) (by omega)).1.trans (by simp [resInit1])
      let resQ1 : Nat → Word := fun i => if i < q then resM9 i else resInit0 i
      let tmpQ1 : Nat → Word := fun i => if 1 ≤ i ∧ i < q then tmpM9 i else tmpInit0 i
      let resQ2 : Nat → Word := fun i => if i < 2 * q then resM9 i else resInit0 i
      let tmpQ2 : Nat → Word := fun i => if 1 ≤ i ∧ i < 2 * q then tmpM11 i else tmpInit0 i
      let resQ3 : Nat → Word := fun i => if i < 3 * q then resM9 i else resInit0 i
      let tmpQ3 : Nat → Word := fun i => if 1 ≤ i ∧ i < 3 * q then tmpM11 i else tmpInit0 i
      let resQ4 : Nat → Word := fun i => if i < 4 * q then resM9 i else resInit0 i
      let tmpQ4 : Nat → Word := fun i => if 1 ≤ i ∧ i < 4 * q then tmpM11 i else tmpInit0 i
      have hqSucc : q = (q - 2 + 1) + 1 := by omega
      have hQ0 : blockFwd arr id 0 q resInit0 tmpInit0 = some (bo0, ro0, resQ1, tmpQ1) := by
        rw [show blockFwd arr id 0 q resInit0 tmpInit0 = blockFwd arr id 0 ((q - 2 + 1) + 1) resInit0 tmpInit0 by rw [← hqSucc]]
        simp only [blockFwd, id_eq]; rw [show arr.a = a from rfl, show arr.b = b from rfl, hI0]; dsimp only
        rw [← hcongr8 1 (q - 2 + 1) (by omega) (by omega), show (1 : Nat) = 0 + 1 by omega, hsw0]; congr 1; congr 1; congr 1; congr 1
        · funext i; by_cases h1 : 1 ≤ i ∧ i < q
          · simp only [Nat.zero_add, h1, resQ1, and_self, ↓reduceIte]
          · by_cases h0 : i = 0
            · subst h0; simp only [Nat.zero_add, resQ1, hkeep0, show 0 < q by omega, and_true, ↓reduceIte, ite_self]
            · simp only [Nat.zero_add, h0, resQ1, show ¬ (i < q) by omega, and_false, ↓reduceIte]
      have hQ1 : blockFwd arr id q q resQ1 (fun i => if i = q then tb0 else tmpQ1 i) = some (bo1, ro1, resQ2, tmpQ2) := by
        rw [show blockFwd arr id q q resQ1 (fun i => if i = q then tb0 else tmpQ1 i) = blockFwd arr id q ((q - 2 + 1) + 1) resQ1 (fun i => if i = q then tb0 else tmpQ1 i) by rw [← hqSucc]]
        simp only [blockFwd, id_eq]; rw [show arr.a = a from rfl, show arr.b = b from rfl, hI1]; dsimp only
        rw [← hcongr8 (q + 1) (q - 2 + 1) (by omega) (by omega), show q + 1 = q + 0 + 1 by omega, hsw1]; congr 1; congr 1; congr 1; congr 1
        · funext i; by_cases h1 : q + 0 + 1 ≤ i ∧ i < 2 * q
          · simp only [h1, resQ2, and_self, ↓reduceIte]
          · by_cases h0 : i = q
            · subst h0; simp only [resQ2, hkeepQ, show q < 2 * q by omega, and_true, ↓reduceIte, ite_self]
            · simp only [h1, h0, resQ1, resQ2, ↓reduceIte]; by_cases hlt : i < q <;> simp only [hlt, show i < 2 * q ↔ i < q by omega, ↓reduceIte]
        · funext i; by_cases h1 : q + 0 + 1 ≤ i ∧ i < 2 * q
          · simp only [h1, tmpQ2, tmpM11, show 1 ≤ i ∧ i < 2 * q by omega, show i ≠ 3 * q by omega, show i ≠ 2 * q by omega, show i ≠ q by omega, and_self, ↓reduceIte]
          · by_cases h0 : i = q
            · subst h0; simp only [tmpQ2, tmpM11, show ¬ (q + 0 + 1 ≤ q) by omega, show 1 ≤ q ∧ q < 2 * q by omega, show q ≠ 3 * q by omega, show q ≠ 2 * q by omega, and_self, and_true, ↓reduceIte]
            · simp only [h1, h0, tmpQ1, tmpQ2, tmpM11, ↓reduceIte]; by_cases hlt : 1 ≤ i ∧ i < q
              · simp only [hlt, show 1 ≤ i ∧ i < 2 * q by omega, show i ≠ 3 * q by omega, show i ≠ 2 * q by omega, and_self, ↓reduceIte]
              · simp only [hlt, show ¬ (1 ≤ i ∧ i < 2 * q) by omega, ↓reduceIte]
      have hQ2 : blockFwd arr id (2 * q) q resQ2 (fun i => if i = 2 * q then tb1 else tmpQ2 i) = some (bo2, ro2, resQ3, tmpQ3) := by
        rw [show blockFwd arr id (2 * q) q resQ2 (fun i => if i = 2 * q then tb1 else tmpQ2 i) = blockFwd arr id (2 * q) ((q - 2 + 1) + 1) resQ2 (fun i => if i = 2 * q then tb1 else tmpQ2 i) by rw [← hqSucc]]
        simp only [blockFwd, id_eq]; rw [show arr.a = a from rfl, show arr.b = b from rfl, hI2]; dsimp only
        rw [← hcongr8 (2 * q + 1) (q - 2 + 1) (by omega) (by omega), show 2 * q + 1 = 2 * q + 0 + 1 by omega, hsw2]; congr 1; congr 1; congr 1; congr 1
        · funext i; by_cases h1 : 2 * q + 0 + 1 ≤ i ∧ i < 3 * q
          · simp only [h1, resQ3, and_self, ↓reduceIte]
          · by_cases h0 : i = 2 * q
            · subst h0; simp only [resQ3, hkeep2Q, show 2 * q < 3 * q by omega, and_true, ↓reduceIte, ite_self]
            · simp only [h1, h0, resQ2, resQ3, ↓reduceIte]; by_cases hlt : i < 2 * q <;> simp only [hlt, show i < 3 * q ↔ i < 2 * q by omega, ↓reduceIte]
        · funext i; by_cases h1 : 2 * q + 0 + 1 ≤ i ∧ i < 3 * q
          · simp only [h1, tmpQ3, tmpM11, show 1 ≤ i ∧ i < 3 * q by omega, show i ≠ 3 * q by omega, show i ≠ 2 * q by omega, show i ≠ q by omega, and_self, ↓reduceIte]
          · by_cases h0 : i = 2 * q
            · subst h0; simp only [tmpQ3, tmpM11, show ¬ (2 * q + 0 + 1 ≤ 2 * q) by omega, show 1 ≤ 2 * q ∧ 2 * q < 3 * q by omega, show 2 * q ≠ 3 * q by omega, and_self, and_true, ↓reduceIte]
            · simp only [h1, h0, tmpQ2, tmpQ3, ↓reduceIte]; by_cases hlt : 1 ≤ i ∧ i < 2 * q
              · simp only [hlt, show 1 ≤ i ∧ i < 3 * q by omega, and_self, ↓reduceIte]
              · simp only [hlt, show ¬ (1 ≤ i ∧ i < 3 * q) by omega, ↓reduceIte]
      have hQ3 : blockFwd arr id (3 * q) q resQ3 (fun i => if i = 3 * q then tb2 else tmpQ3 i) = some (bo3, ro3, resQ4, tmpQ4) := by
        rw [show blockFwd arr id (3 * q) q resQ3 (fun i => if i = 3 * q then tb2 else tmpQ3 i) = blockFwd arr id (3 * q) ((q - 2 + 1) + 1) resQ3 (fun i => if i = 3 * q then tb2 else tmpQ3 i) by rw [← hqSucc]]
        simp only [blockFwd, id_eq]; rw [show arr.a = a from rfl, show arr.b = b from rfl, hI3]; dsimp only
        rw [← hcongr8 (3 * q + 1) (q - 2 + 1) (by omega) (by omega), show 3 * q + 1 = 3 * q + 0 + 1 by omega, hsw3]; congr 1; congr 1; congr 1; congr 1
        · funext i; by_cases h1 : 3 * q + 0 + 1 ≤ i ∧ i < 4 * q
          · simp only [h1, resQ4, and_self, ↓reduceIte]
          · by_cases h0 : i = 3 * q
            · subst h0; simp only [resQ4, hkeep3Q, show 3 * q < 4 * q by omega, and_true, ↓reduceIte, ite_self]
            · simp only [h1, h0, resQ3, resQ4, ↓reduceIte]; by_cases hlt : i < 3 * q <;> simp only [hlt, show i < 4 * q ↔ i < 3 * q by omega, ↓reduceIte]
        · funext i; by_cases h1 : 3 * q + 0 + 1 ≤ i ∧ i < 4 * q
          · simp only [h1, tmpQ4, tmpM11, show 1 ≤ i ∧ i < 4 * q by omega, show i ≠ 3 * q by omega, show i ≠ 2 * q by omega, show i ≠ q by omega, and_self, ↓reduceIte]
          · by_cases h0 : i = 3 * q
            · subst h0; simp only [tmpQ4, tmpM11, show ¬ (3 * q + 0 + 1 ≤ 3 * q) by omega, show 1 ≤ 3 * q ∧ 3 * q < 4 * q by omega, and_self, and_true, ↓reduceIte]
            · simp only [h1, h0, tmpQ3, tmpQ4, ↓reduceIte]; by_cases hlt : 1 ≤ i ∧ i < 3 * q
              · simp only [hlt, show 1 ≤ i ∧ i < 4 * q by omega, and_self, ↓reduceIte]
              · simp only [hlt, show ¬ (1 ≤ i ∧ i < 4 * q) by omega, ↓reduceIte]
      obtain ⟨hSeqR, hzTmpQ, hzTmp2Q, hzTmp3Q⟩ :=
        direct_fwd_4way_exact arr q hq2 resInit0 tmpInit0 hFinA hBnd1 hBnd2 hBnd3
          bo0 ro0 bo1 ro1 bo2 ro2 bo3 ro3 resQ1 tmpQ1 resQ2 tmpQ2 resQ3 tmpQ3 resQ4 tmpQ4
          hQ0 hQ1 hQ2 hQ3 hfb0 hfp0 hfb1 hfp1 hfb2 hfp2
      -- Step 8: 4-way backward loop (`0x1f00e00..0x1f00e54`)
      have hagr11Q : OptMapsAgree p (4 * q) r11.mem resQ4 tmpQ4 :=
        ⟨fun i hi => (hagr11.1 i hi).trans (by simp [resQ4, hi]),
         fun i h1 h2 => (hagr11.2 i h1 h2).trans (by simp [tmpQ4, h1, h2])⟩
      have hr11_v : ∀ v : BitVec 5, v ≠ 4#5 → v ≠ 5#5 → v ≠ 6#5 → r11.readVReg64 v = r9.readVReg64 v :=
        fun v a4 a5 a6 => (hv11 v a4 a5 a6).trans (hr10_v v)
      obtain ⟨r12, hSr12, hpc12, hrun12, hsp12, hloadO12, hloadH12, hfm12, hmod12, hagr12, hcal12, h12d8, h12d9, h12d21, h12d22, h12d23⟩ :=
        opt_bwd_loop (Z := Z) (x22 := l.regs.read 22#5) (x23 := l.regs.read 23#5) (p := p) (q := q)
          hq2 (by omega) (hq4.symm ▸ hg) l.mem tmpQ4 (q - 2) r11 resQ4 (by omega) hpc11 hrun11 hloadO11 hloadH11 hfm11 hmod11 hagr11Q
          (by rw [hreg11, hreg10 0#5 (by decide), h9r0]; congr 1; omega)
          (by rw [hreg11, hreg10 1#5 (by decide), h9r1]; congr 1; omega)
          (by rw [hreg11, hreg10 2#5 (by decide), h9r2]; congr 1; omega)
          (by rw [hreg11, hreg10 3#5 (by decide), h9r3]; congr 1; omega)
          (by rw [hreg11, hreg10 8#5 (by decide), h9r8])
          (by rw [hreg11]; exact (hcal110 19#5 (by decide) (by decide)).trans (he.calleeEq 19#5 (by decide) (by decide)).symm)
          (by rw [hr11_v 20#5 (by decide) (by decide) (by decide), h9d20]; simp [resQ4, show q - 2 + 1 = q - 1 by omega, show q - 1 < 4 * q by omega, hrm0])
          (by rw [hr11_v 21#5 (by decide) (by decide) (by decide), h9d21]; simp [resQ4, show q + (q - 2) + 1 = 2 * q - 1 by omega, show 2 * q - 1 < 4 * q by omega, hrm1])
          (by rw [hr11_v 22#5 (by decide) (by decide) (by decide), h9d22]; simp [resQ4, show 2 * q + (q - 2) + 1 = 3 * q - 1 by omega, show 3 * q - 1 < 4 * q by omega, hrm2])
          (by rw [hr11_v 23#5 (by decide) (by decide) (by decide), h9d23]; simp [resQ4, show 3 * q + (q - 2) + 1 = 4 * q - 1 by omega, show 4 * q - 1 < 4 * q by omega, hrm3])
      have hSr112 := (hSr110.trans hSr11).trans hSr12
      have hsp112 : r12.sp = r.sp := hsp12.trans (hsp11.trans hsp110)
      have hcal112 : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → r12.regs.read j = r.regs.read j :=
        fun j h1 h2 => (hcal12 j h1 h2).trans (by rw [hreg11]; exact hcal110 j h1 h2)
      have h12_d8 : r12.readVReg64 8#5 = b := h12d8.trans ((hr11_v 8#5 (by decide) (by decide) (by decide)).trans h9d8)
      have h12_d9 : r12.readVReg64 9#5 = a := h12d9.trans ((hr11_v 9#5 (by decide) (by decide) (by decide)).trans h9d9)
      -- Step 9: Post-backward checks & exit (`0x1f00e54..0x1f00e8c`)
      let resBwd4 := bwdSweep id tmpQ4 (q - 2 + 1) (q - 2 + 1)
        (bwdSweep id tmpQ4 (q + (q - 2) + 1) (q - 2 + 1)
          (bwdSweep id tmpQ4 (2 * q + (q - 2) + 1) (q - 2 + 1)
            (bwdSweep id tmpQ4 (3 * q + (q - 2) + 1) (q - 2 + 1) resQ4)))
      obtain ⟨g, hSg, hrunG, hmemG, hspG, hvG, hregG, hresG⟩ :=
        opt_post_bwd_and_exit hpc12 hrun12 hloadO12 h12d21 h12d22 h12d23
      rcases hresG with ⟨hfbG, h20Fb⟩ | ⟨hpcG, h20G, hPost1, hPost2, hPost3⟩
      · exact finishPost g (hSr112.trans hSg) hfbG hrunG (hspG.trans hsp112) (hmemG ▸ hloadO12) (hmemG ▸ hloadH12)
          (hmemG ▸ hfm12) (hmemG ▸ hmod12)
          (fun j h1 h2 => if h20 : j = 20#5 then h20 ▸ h20Fb.trans (hcal112 20#5 (by decide) (by decide)) else (hregG j (by intro h; subst h; simp at h1) h20).trans (hcal112 j h1 h2))
          (by simp only [State.readVReg64, State.readVReg128, hvG]; exact h12_d8)
          (by simp only [State.readVReg64, State.readVReg128, hvG]; exact h12_d9)
      · -- ALL GUARDS PASSED! Connect `Thomas.direct_bwd_4way_exact` to `orig_direct_run` on `l1`!
        have hPost3' : isFinite64 (bwdSweep id tmpQ4 (4 * q - 1) (q - 1) resQ4 (3 * q)) = true := by
          have heq : resBwd4 (3 * q) = bwdSweep id tmpQ4 (4 * q - 1) (q - 1) resQ4 (3 * q) := by
            unfold resBwd4
            rw [bwdSweep_frame id tmpQ4 (q - 2 + 1) (q - 2 + 1) (by omega) _ (3 * q) (fun t _ ht2 => by simp; omega),
                bwdSweep_frame id tmpQ4 (q + (q - 2) + 1) (q - 2 + 1) (by omega) _ (3 * q) (fun t _ ht2 => by simp; omega),
                bwdSweep_frame id tmpQ4 (2 * q + (q - 2) + 1) (q - 2 + 1) (by omega) _ (3 * q) (fun t _ ht2 => by simp; omega)]
            congr 2 <;> omega
          rwa [← heq]
        have hPost2' : isFinite64 (bwdSweep id tmpQ4 (3 * q - 1) (q - 1) (bwdSweep id tmpQ4 (4 * q - 1) (q - 1) resQ4) (2 * q)) = true := by
          have heq : resBwd4 (2 * q) = bwdSweep id tmpQ4 (3 * q - 1) (q - 1) (bwdSweep id tmpQ4 (4 * q - 1) (q - 1) resQ4) (2 * q) := by
            unfold resBwd4
            rw [bwdSweep_frame id tmpQ4 (q - 2 + 1) (q - 2 + 1) (by omega) _ (2 * q) (fun t _ ht2 => by simp; omega),
                bwdSweep_frame id tmpQ4 (q + (q - 2) + 1) (q - 2 + 1) (by omega) _ (2 * q) (fun t _ ht2 => by simp; omega)]
            have h1 : 2 * q + (q - 2) + 1 = 3 * q - 1 := by omega
            have h2 : 3 * q + (q - 2) + 1 = 4 * q - 1 := by omega
            have h3 : q - 2 + 1 = q - 1 := by omega
            rw [h1, h2, h3]
          rwa [← heq]
        have hPost1' : isFinite64 (bwdSweep id tmpQ4 (2 * q - 1) (q - 1) (bwdSweep id tmpQ4 (3 * q - 1) (q - 1) (bwdSweep id tmpQ4 (4 * q - 1) (q - 1) resQ4)) q) = true := by
          have heq : resBwd4 q = bwdSweep id tmpQ4 (2 * q - 1) (q - 1) (bwdSweep id tmpQ4 (3 * q - 1) (q - 1) (bwdSweep id tmpQ4 (4 * q - 1) (q - 1) resQ4)) q := by
            unfold resBwd4
            rw [bwdSweep_frame id tmpQ4 (q - 2 + 1) (q - 2 + 1) (by omega) _ q (fun t _ ht2 => by simp; omega)]
            have h0 : q + (q - 2) + 1 = 2 * q - 1 := by omega
            have h1 : 2 * q + (q - 2) + 1 = 3 * q - 1 := by omega
            have h2 : 3 * q + (q - 2) + 1 = 4 * q - 1 := by omega
            have h3 : q - 2 + 1 = q - 1 := by omega
            rw [h0, h1, h2, h3]
          rwa [← heq]
        have hBwdExact := direct_bwd_4way_exact q hq2 tmpQ4 resQ4 hzTmpQ hzTmp2Q hzTmp3Q
          (by simp [resQ4, show q - 1 < 4 * q by omega, hrm0, hfp0]) (by simp [resQ4, show q - 1 < 4 * q by omega, hrm0, hnp0])
          (by simp [resQ4, show 2 * q - 1 < 4 * q by omega, hrm1, hfp1]) (by simp [resQ4, show 2 * q - 1 < 4 * q by omega, hrm1, hnp1])
          (by simp [resQ4, show 3 * q - 1 < 4 * q by omega, hrm2, hfp2]) (by simp [resQ4, show 3 * q - 1 < 4 * q by omega, hrm2, hnp2])
          hPost3' hPost2' hPost1'
        have hBwdEq : resBwd4 = bwdSweep id tmpQ4 (4 * q - 1) (4 * q - 1) resQ4 := by
          rw [hBwdExact]; unfold resBwd4
          have h0 : q - 2 + 1 = q - 1 := by omega
          have h1 : q + (q - 2) + 1 = 2 * q - 1 := by omega
          have h2 : 2 * q + (q - 2) + 1 = 3 * q - 1 := by omega
          have h3 : 3 * q + (q - 2) + 1 = 4 * q - 1 := by omega
          rw [h0, h1, h2, h3]
        -- Also run `orig_direct_run` on `l1` and transfer `arrOfMem a b p r.mem` <-> `arrOfMem a b p l.mem`!
        have hArrC := seqFwd_arr_congr (arrOfMem a b p l.mem) arr (4 * q) (fun _ => 0#64) (fun _ => 0#64) rfl rfl
          (fun i hi => he.memZ.read64 (fun k hk => (hfmL.missZ i hi k hk).2.2.1))
          (fun i hi => he.memZ.read64 (fun k hk => (hfmL.missZ i hi k hk).2.2.2.1))
          (fun i hi => he.memZ.read64 (fun k hk => (hfmL.missZ i hi k hk).2.2.2.2.1))
          (fun i hi => he.memZ.read64 (fun k hk => (hfmL.missZ i hi k hk).2.2.2.2.2))
        have hInd := seqFwd_indep arr (4 * q) (by omega) resInit0 tmpInit0 (fun _ => 0#64) (fun _ => 0#64)
        rw [hSeqR] at hInd
        cases hSeqZ : seqFwd arr id (4 * q) (fun _ => 0#64) (fun _ => 0#64) with
        | none => rw [hSeqZ] at hInd; exact False.elim hInd
        | some brL =>
          rcases brL with ⟨bF, rF, resF, tmpF⟩
          rw [hSeqZ] at hInd; rcases hInd with ⟨_, _, hResFEq, hTmpFEq⟩
          have hOrigL := orig_direct_run (D := DL) (c := solveDirectOrigCode) (Z := Z) (x22 := l.regs.read 22#5) (x23 := l.regs.read 23#5)
            origDirect_dec (fun a h1 h2 => memDL_range h1 h2) (p := p) (n := 4 * q) (by omega) (by omega) (hq4.symm ▸ hg)
            hpcL1 hliveL1 (hmemL1 ▸ he.loadL) (hmemL1 ▸ hfmL)
            (hregL1 ▸ rfl) (hregL1 ▸ rfl) (hregL1 ▸ rfl) (hregL1 ▸ (by rw [hq4]; exact BitVec.eq_of_toNat_eq (by simp [n])))
            (hregL1 ▸ rfl) (hregL1 ▸ rfl) (hregL1 ▸ rfl) (hmemL1 ▸ hd0L1)
          dsimp only at hOrigL; rw [hmemL1, hd8L1, hd9L1] at hOrigL; rw [show arrOfMem (l.readVReg64 9#5) (l.readVReg64 8#5) p l.mem = arrOfMem a b p l.mem from rfl, hArrC, hSeqZ] at hOrigL
          obtain ⟨fOk, hStOk, hpcOk, hrunOk, hspOk, hmatchOk, h20Ok, hcalOk, hd8Ok, hd9Ok⟩ := hOrigL
          have hRest := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) hStOk runL1
          have hfEq : f = fOk := run_end_of_not_mem hRest (by rw [hpcOk]; show ¬ DL.mem 0xa3bd74#64; decide)
          subst hfEq
          have hBwdCongr : ∀ i < 4 * q, bwdSweep id tmpF (4 * q - 1) (4 * q - 1) resF i = resBwd4 i := fun i hi => by
            rw [hBwdEq]
            exact bwdSweep_congr tmpF tmpQ4 (4 * q - 1) (4 * q - 1) (by omega) resF resQ4
              (fun j hj1 hj2 => (hTmpFEq j (by omega) (by omega)).symm)
              (fun j _ hj2 => (hResFEq j (by omega)).symm) i (by omega) (by omega)
          have hmatchG : MemMatchesMaps Z p (4 * q) r.mem g.mem (bwdSweep id tmpF (4 * q - 1) (4 * q - 1) resF) tmpF := {
            resEq := fun i hi => by rw [hmemG, hagr12.1 i hi, hBwdCongr i hi]
            tmpEq := fun i h1 h2 => by rw [hmemG, hagr12.2 i h1 h2, ← hTmpFEq i h1 h2]
            frame := fun addr ha hnr hnt => by
              have hmodGr : MemModScratch Z p (4 * q) r.mem g.mem := by
                rw [hmemG]; exact memModScratch_trans (memModScratch_of_memZ (fun a ha => (he.memZ a ha).symm)) hmod12
              exact hmodGr addr ha hnr hnt }
          have hrunG' : Core.Run HwS (InD DR) r g :=
            steps_trans_run (hSr112.trans hSg) (.done (fun h => absurd (hpcG ▸ h.1) (by show ¬ DR.mem 0xa3bd74#64; decide)))
          refine ⟨g, hrunG', hpcOk, hpcG, hrunOk, hrunG,
            (hspOk.trans hspL1).trans (he.spEq.trans (hspG.trans hsp112).symm),
            memMatchesMaps_memZ (hmemL1 ▸ hmatchOk) hmatchG (memModScratch_of_memZ he.memZ),
            fun j ⟨h1, h2⟩ => ?_,
            hd8Ok.trans (by simp only [State.readVReg64, State.readVReg128, hvG]; exact h12_d8.symm),
            hd9Ok.trans (by simp only [State.readVReg64, State.readVReg128, hvG]; exact h12_d9.symm)⟩
          by_cases h20 : j = 20#5
          · subst h20; rw [h20Ok, h20G, hcal112 19#5 (by decide) (by decide), ← he.calleeEq 19#5 (by decide) (by decide)]
          · rw [hcalOk j h1 h2 h20, hregL1, hregG j (by intro h; subst h; simp at h1) h20, hcal112 j h1 h2]
            exact he.calleeEq j h1 h2

/-- Strengthened entry relation requiring normal (non-exception, non-faulting) return at `0xa3bd74`.
    Explicitly excludes zero-pivot exception exits (`0xa3bdb0`, `0xa3bee4`). -/
def SafeEntryRel (Z : Word → Prop) (l r : State) : Prop :=
  EntryRel Z l r ∧ ∀ f, Core.Run HwS (InD DL) l f → f.pc = 0xa3bd74#64 ∧ f.status = .Running

/-- **Standard NoCompiler Region Contract** for `TripleBandLinearOp::solve_splitting` Direct. -/
def thomasDirectContract (Z : Word → Prop) : Core.RegionContract State where
  Rin l r := SafeEntryRel Z l r
  Rout _ _ l r := ExitObs Z l r

/-- **Standard NoCompiler `Core.RelSim`** for `TripleBandLinearOp::solve_splitting` Direct. -/
theorem thomasDirect_relSim (Z : Word → Prop) (l0 r0 : State) :
    Core.RelSim HwS HwS (InD DL) (InD DR)
      (relSimInv (InD DL) (InD DR) (SafeEntryRel Z) (fun _ _ => ExitObs Z) l0 r0)
      (ExitObs Z) :=
  relSim_of_run_match
    (fun _ _ h => ⟨⟨memDL_of 0xa3bc84#64 h.1.pcL (by decide), h.1.liveL⟩,
                   ⟨memDR_of 0xa3bc84#64 h.1.pcR (by decide), h.1.liveR⟩⟩)
    (fun l r f h runL => thomasDirect_match_run l r f h.1 runL (h.2 f runL).1 (h.2 f runL).2)
    l0 r0

/-- **Standard NoCompiler `Core.RegionRefines`** for `TripleBandLinearOp::solve_splitting` Direct. -/
theorem thomasDirect_regionRefines (Z : Word → Prop) :
    Core.RegionRefines HwS HwS (InD DL) (InD DR) (thomasDirectContract Z) :=
  regionRefines_of_run_match (hwStep_det Arm64.noSyscalls (InD DR))
    (fun _ _ h => ⟨⟨memDL_of 0xa3bc84#64 h.1.pcL (by decide), h.1.liveL⟩,
                   ⟨memDR_of 0xa3bc84#64 h.1.pcR (by decide), h.1.liveR⟩⟩)
    (fun l r f h runL => thomasDirect_match_run l r f h.1 runL (h.2 f runL).1 (h.2 f runL).2)

/-- **Standard NoCompiler `Core.PartialEquiv`** for `TripleBandLinearOp::solve_splitting` Direct. -/
theorem thomasDirect_partialEquiv (Z : Word → Prop) (l0 r0 : State) (h0 : SafeEntryRel Z l0 r0) :
    Core.PartialEquiv HwS (InD DL) HwS (InD DR)
      (fun _ => l0) (fun _ => r0) (fun _ => True) (fun _ => ExitObs Z) :=
  (thomasDirect_regionRefines Z l0 r0 h0).1

/-- **Standard NoCompiler `Core.CondTotalRefine`** for `TripleBandLinearOp::solve_splitting` Direct. -/
theorem thomasDirect_condTotalRefine (Z : Word → Prop) (l0 r0 : State) (h0 : SafeEntryRel Z l0 r0) :
    Core.CondTotalRefine HwS HwS (InD DL) (InD DR) (ExitObs Z) l0 r0 :=
  (thomasDirect_relSim Z l0 r0).condTotalRefine (hwStep_det Arm64.noSyscalls (InD DR)) (.inl ⟨rfl, rfl, h0⟩)

#print axioms thomasDirect_regionRefines
#print axioms thomasDirect_partialEquiv
#print axioms thomasDirect_condTotalRefine
#print axioms orig_direct_overwrites_scratch

end QuantLib.ThomasDirectEquiv
