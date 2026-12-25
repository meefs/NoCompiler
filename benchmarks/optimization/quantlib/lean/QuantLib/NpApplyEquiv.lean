import NoCompiler.ISA.AArch64.Model.Adequacy
import NoCompiler.ISA.AArch64.Rel.Spec
import NoCompiler.Core.RelComposition
import QuantLib.Code
import QuantLib.Steps
import QuantLib.InstrLemmas
import QuantLib.ExtraLemmas
import QuantLib.Stencils
import Std.Tactic.BVDecide

/-!
# Standard NoCompiler Machine-Code Equivalence Proof: `NinePointLinearOp::apply`

Connects the actual ELF machine code (`npApplyOrigCode` at `0x19eb1c8..0x19eb26c` vs
`npApplyHookCode` + `npApplyOptCode` at `0x1f00540..0x1f00920`) directly on **NoCompiler's
standard `NoCompiler.ISA.AArch64.HwStep`** (`HwS`) to `QuantLib.Stencils.npApply_full_equiv`,
discharging all four standard NoCompiler theorems:
- `npApply_relSim` (`NoCompiler.Core.RelSim`)
- `npApply_regionRefines` (`NoCompiler.Core.RegionRefines`)
- `npApply_partialEquiv` (`NoCompiler.Core.PartialEquiv`)
- `npApply_condTotalRefine` (`NoCompiler.Core.CondTotalRefine`)

Covers EVERY path including:
- `n < 2` fallback (`0x1f00544 -> 0x1f0090c -> 0x19eb1cc`)
- `n ≥ 2^32` fallback (`0x1f0054c -> 0x1f0090c -> 0x19eb1cc`)
- Any of the 18 `CHECK_DISJOINT` guard failures (`0x1f00558..0x1f00794 -> 0x1f0090c`)
- Full 2-way NEON `.2d` vector fast path (`.Lnp_vec` at `0x1f007a4..0x1f008fc`)
- Mid-loop bounds-check fallback on ANY of the 8 indirect index arrays (`0x1f00900 -> 0x19eb1cc`)
- Odd-`n` scalar tail (`0x1f00900 -> 0x19eb1cc`)
- Even-`n` direct exit (`0x1f00900 -> 0x1f00910 -> 0x19eb26c`)

Observable postcondition at `0x19eb26c` (function epilogue `add sp, sp, #496; ldp x20, x19, ...; ret`):
- `pc = 0x19eb26c`, `status = .Running`, `sp` identical
- Every byte of memory outside the patched code zone `Z` bit-for-bit identical
- Return pointer `x0`, untouched callee-saved registers (`x19, x22, x24..x27, x29, x30`) identical
  (note `x20, x21, x23, x28` are immediately restored from `[sp, #16..#63]` at `0x19eb270..0x19eb278`)
- Excluded (per `Rel.Obs.Eq`): caller-saved scratch registers, dead epilogue-restored registers
  `x20/x21/x23/x28`, volatile SIMD `v0..v5`, NZCV flags, and sticky `FPSR`.
-/
namespace QuantLib.NpApplyEquiv

open NoCompiler NoCompiler.Core NoCompiler.ISA.AArch64 Arm64
open QuantLib.Code QuantLib.Steps QuantLib.IEEE QuantLib.Guards QuantLib.Stencils

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

abbrev W := Word

/-- Original `NinePointLinearOp::apply` pre-loop load + scalar loop (`0x19eb1c8..0x19eb26c`). -/
def DL : Dom := [(0x19eb1c8#64, 0xa4)]
/-- Patched domain: hook + untouched scalar fallback + placed `nc_np_apply`. -/
def DR : Dom := [(0x19eb1c8#64, 0xa4), (0x1f00540#64, 0x3e0)]

private theorem memDL_of {s : State} (a : Word) (h : s.pc = a) (ha : DL.mem a) : DL.mem s.pc := h ▸ ha
private theorem memDR_of {s : State} (a : Word) (h : s.pc = a) (ha : DR.mem a) : DR.mem s.pc := h ▸ ha

/-! ## 1. Low-Level Bitvector, VReg, Permission, and Memory Helpers -/

private theorem fmul_2d_dst_irrel (d vn vm : BitVec 128) :
    (simdFpThreeSame true true 1#2 0b11011#5 d vn vm).1 = neonFmul2d vn vm := by
  rfl

private theorem vread_write_eq (vf : VRegFile) (r : BitVec 5) (v : BitVec 128) :
    (vf.write r v).read r = v := by
  simp [VRegFile.read, VRegFile.write]

private theorem vread_write_ne (vf : VRegFile) {r1 r2 : BitVec 5} (h : r2 ≠ r1) (v : BitVec 128) :
    (vf.write r1 v).read r2 = vf.read r2 := by
  simp [VRegFile.read, VRegFile.write, h]

private theorem vread64_write_eq (vf : VRegFile) (r : BitVec 5) (v : Word) :
    ((vf.write r (v.zeroExtend 128)).read r).truncate 64 = v := by
  simp only [VRegFile.read, VRegFile.write, ↓reduceIte]; bv_decide

private theorem vread64_write_ne (vf : VRegFile) {r1 r2 : BitVec 5} (h : r2 ≠ r1) (v : BitVec 128) :
    ((vf.write r1 v).read r2).truncate 64 = (vf.read r2).truncate 64 := by
  simp [VRegFile.read, VRegFile.write, h]

private theorem and_neg2_eq (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.ofNat 64 n) &&& 0xfffffffffffffffe#64 = BitVec.ofNat 64 (2 * (n / 2)) := by
  have hb : ∀ x : BitVec 64, (x &&& 0xfffffffffffffffe#64).toNat = 2 * (x.toNat / 2) := by
    intro x
    have : x &&& 0xfffffffffffffffe#64 = (x >>> 1) <<< 1 := by bv_decide
    rw [this, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have := x.isLt; omega
  apply BitVec.eq_of_toNat_eq
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * (n / 2) < 2 ^ 64)] using hb (BitVec.ofNat 64 n)

private theorem ofNat_shl3 (k : Nat) (hk : 8 * k < 2 ^ 64) :
    BitVec.ofNat 64 k <<< 3 = off8 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [off8, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  have : k * 2 ^ 3 = 8 * k := by omega
  rw [this]

private theorem off8_lsr3 (k : Nat) (hk : 8 * k < 2 ^ 64) :
    off8 k >>> 3 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [off8, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  omega

private theorem off8_add16 (i : Nat) : off8 i + 16#64 = off8 (i + 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [off8, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem off8_add_addr (base : Word) (i : Nat) :
    base + off8 i + 8#64 = base + off8 (i + 1) := by
  rw [addr_off8_succ]

private theorem canRead16_of_pair {m : Memory} {a : Word}
    (h0 : m.canRead a 8 = true) (h1 : m.canRead (a + 8#64) 8 = true) :
    m.canRead a 16 = true := by
  unfold Memory.canRead at h0 h1 ⊢
  simp only [Bool.and_eq_true] at h0 h1 ⊢
  have joinPerm : ∀ {p : Option Arm64.Perm → Bool} {b : Word} {k n : Nat},
      m.allPerm p b k = true → m.allPerm p (b + BitVec.ofNat 64 k) n = true →
      m.allPerm p b (k + n) = true := by
    intro p b k n hk hn
    induction k generalizing b with
    | zero => simpa using hn
    | succ k ih =>
      rw [show k + 1 + n = (k + n) + 1 by omega]
      unfold Memory.allPerm at hk ⊢
      simp only [Bool.and_eq_true] at hk ⊢
      refine ⟨hk.1, ih hk.2 ?_⟩
      have ha : (b + 1#64) + BitVec.ofNat 64 k = b + BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rwa [ha]
  have joinNlf : ∀ {b : Word} {k n : Nat},
      m.allNoLazyFree b k = true → m.allNoLazyFree (b + BitVec.ofNat 64 k) n = true →
      m.allNoLazyFree b (k + n) = true := by
    intro b k n hk hn
    induction k generalizing b with
    | zero => simpa using hn
    | succ k ih =>
      rw [show k + 1 + n = (k + n) + 1 by omega]
      unfold Memory.allNoLazyFree at hk ⊢
      simp only [Bool.and_eq_true] at hk ⊢
      refine ⟨hk.1, ih hk.2 ?_⟩
      have ha : (b + 1#64) + BitVec.ofNat 64 k = b + BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rwa [ha]
  exact ⟨joinPerm h0.1 h1.1, joinNlf h0.2 h1.2⟩

private theorem canWrite16_of_pair {m : Memory} {a : Word}
    (h0 : m.canWrite a 8 = true) (h1 : m.canWrite (a + 8#64) 8 = true) :
    m.canWrite a 16 = true := by
  unfold Memory.canWrite at h0 h1 ⊢
  simp only [Bool.and_eq_true] at h0 h1 ⊢
  have joinPerm : ∀ {p : Option Arm64.Perm → Bool} {b : Word} {k n : Nat},
      m.allPerm p b k = true → m.allPerm p (b + BitVec.ofNat 64 k) n = true →
      m.allPerm p b (k + n) = true := by
    intro p b k n hk hn
    induction k generalizing b with
    | zero => simpa using hn
    | succ k ih =>
      rw [show k + 1 + n = (k + n) + 1 by omega]
      unfold Memory.allPerm at hk ⊢
      simp only [Bool.and_eq_true] at hk ⊢
      refine ⟨hk.1, ih hk.2 ?_⟩
      have ha : (b + 1#64) + BitVec.ofNat 64 k = b + BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rwa [ha]
  have joinNlf : ∀ {b : Word} {k n : Nat},
      m.allNoLazyFree b k = true → m.allNoLazyFree (b + BitVec.ofNat 64 k) n = true →
      m.allNoLazyFree b (k + n) = true := by
    intro b k n hk hn
    induction k generalizing b with
    | zero => simpa using hn
    | succ k ih =>
      rw [show k + 1 + n = (k + n) + 1 by omega]
      unfold Memory.allNoLazyFree at hk ⊢
      simp only [Bool.and_eq_true] at hk ⊢
      refine ⟨hk.1, ih hk.2 ?_⟩
      have ha : (b + 1#64) + BitVec.ofNat 64 k = b + BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rwa [ha]
  exact ⟨joinPerm h0.1 h1.1, joinNlf h0.2 h1.2⟩

private theorem canRead_write8 (m : Memory) (a b : Word) (v : BitVec 8) (k : Nat) :
    (m.write8 a v).canRead b k = m.canRead b k := by
  have hp : ∀ {p : Option Arm64.Perm → Bool} {x : Word} {n : Nat},
      (m.write8 a v).allPerm p x n = m.allPerm p x n := by
    intro p x n; induction n generalizing x with
    | zero => rfl
    | succ n ih => unfold Memory.allPerm; simp [Memory.write8, ih]
  have hlf : ∀ {x : Word} {n : Nat}, (m.write8 a v).allNoLazyFree x n = m.allNoLazyFree x n := by
    intro x n; induction n generalizing x with
    | zero => rfl
    | succ n ih => unfold Memory.allNoLazyFree; simp [Memory.write8, ih]
  simp [Memory.canRead, hp, hlf]

private theorem canWrite_write8 (m : Memory) (a b : Word) (v : BitVec 8) (k : Nat) :
    (m.write8 a v).canWrite b k = m.canWrite b k := by
  have hp : ∀ {p : Option Arm64.Perm → Bool} {x : Word} {n : Nat},
      (m.write8 a v).allPerm p x n = m.allPerm p x n := by
    intro p x n; induction n generalizing x with
    | zero => rfl
    | succ n ih => unfold Memory.allPerm; simp [Memory.write8, ih]
  have hlf : ∀ {x : Word} {n : Nat}, (m.write8 a v).allNoLazyFree x n = m.allNoLazyFree x n := by
    intro x n; induction n generalizing x with
    | zero => rfl
    | succ n ih => unfold Memory.allNoLazyFree; simp [Memory.write8, ih]
  simp [Memory.canWrite, hp, hlf]

private theorem canRead_write64 (m : Memory) (a b v : Word) (k : Nat) :
    (m.write64 a v).canRead b k = m.canRead b k := by
  simp [Memory.write64, canRead_write8]

private theorem canWrite_write64 (m : Memory) (a b v : Word) (k : Nat) :
    (m.write64 a v).canWrite b k = m.canWrite b k := by
  simp [Memory.write64, canWrite_write8]

private theorem canRead_write128 (m : Memory) (a b : Word) (v : BitVec 128) (k : Nat) :
    (m.write128 a v).canRead b k = m.canRead b k := by
  simp [write128_eq, canRead_write64]

private theorem canWrite_write128 (m : Memory) (a b : Word) (v : BitVec 128) (k : Nat) :
    (m.write128 a v).canWrite b k = m.canWrite b k := by
  simp [write128_eq, canWrite_write64]

/-- Permission agreement outside `Z` (needed to mirror memory reads/writes in lockstep). -/
def PermEqZ (Z : Word → Prop) (m1 m2 : Memory) : Prop :=
  ∀ a, ¬ Z a → m1.perm a = m2.perm a ∧ m1.lazyFree a = m2.lazyFree a

private theorem permEqZ_canRead {Z : Word → Prop} {m1 m2 : Memory} (hp : PermEqZ Z m1 m2)
    {a : Word} {n : Nat} (hz : ∀ k < n, ¬ Z (a + BitVec.ofNat 64 k)) :
    m1.canRead a n = m2.canRead a n := by
  have ha : ∀ (p : Option Arm64.Perm → Bool) (b : Word) (k : Nat),
      (∀ j < k, ¬ Z (b + BitVec.ofNat 64 j)) → m1.allPerm p b k = m2.allPerm p b k := by
    intro p b k hzb
    induction k generalizing b with
    | zero => rfl
    | succ k ih =>
      unfold Memory.allPerm
      have h0 : ¬ Z b := by simpa using hzb 0 (by omega)
      rw [(hp b h0).1, ih (b + 1#64) (fun j hj => by
        have : (b + 1#64) + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (j + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [this]; exact hzb (j + 1) (by omega))]
  have hlf : ∀ (b : Word) (k : Nat),
      (∀ j < k, ¬ Z (b + BitVec.ofNat 64 j)) → m1.allNoLazyFree b k = m2.allNoLazyFree b k := by
    intro b k hzb
    induction k generalizing b with
    | zero => rfl
    | succ k ih =>
      unfold Memory.allNoLazyFree
      have h0 : ¬ Z b := by simpa using hzb 0 (by omega)
      rw [(hp b h0).2, ih (b + 1#64) (fun j hj => by
        have : (b + 1#64) + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (j + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [this]; exact hzb (j + 1) (by omega))]
  simp [Memory.canRead, ha _ a n hz, hlf a n hz]

private theorem permEqZ_canWrite {Z : Word → Prop} {m1 m2 : Memory} (hp : PermEqZ Z m1 m2)
    {a : Word} {n : Nat} (hz : ∀ k < n, ¬ Z (a + BitVec.ofNat 64 k)) :
    m1.canWrite a n = m2.canWrite a n := by
  have ha : ∀ (p : Option Arm64.Perm → Bool) (b : Word) (k : Nat),
      (∀ j < k, ¬ Z (b + BitVec.ofNat 64 j)) → m1.allPerm p b k = m2.allPerm p b k := by
    intro p b k hzb
    induction k generalizing b with
    | zero => rfl
    | succ k ih =>
      unfold Memory.allPerm
      have h0 : ¬ Z b := by simpa using hzb 0 (by omega)
      rw [(hp b h0).1, ih (b + 1#64) (fun j hj => by
        have : (b + 1#64) + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (j + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [this]; exact hzb (j + 1) (by omega))]
  have hlf : ∀ (b : Word) (k : Nat),
      (∀ j < k, ¬ Z (b + BitVec.ofNat 64 j)) → m1.allNoLazyFree b k = m2.allNoLazyFree b k := by
    intro b k hzb
    induction k generalizing b with
    | zero => rfl
    | succ k ih =>
      unfold Memory.allNoLazyFree
      have h0 : ¬ Z b := by simpa using hzb 0 (by omega)
      rw [(hp b h0).2, ih (b + 1#64) (fun j hj => by
        have : (b + 1#64) + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (j + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [this]; exact hzb (j + 1) (by omega))]
  simp [Memory.canWrite, ha _ a n hz, hlf a n hz]

private theorem permEqZ_write8 {Z : Word → Prop} {m1 m2 : Memory} (hp : PermEqZ Z m1 m2)
    (a : Word) (v1 v2 : BitVec 8) :
    PermEqZ Z (m1.write8 a v1) (m2.write8 a v2) := fun x hx => hp x hx

private theorem permEqZ_write64 {Z : Word → Prop} {m1 m2 : Memory} (hp : PermEqZ Z m1 m2)
    (a v1 v2 : Word) :
    PermEqZ Z (m1.write64 a v1) (m2.write64 a v2) := by
  unfold Memory.write64
  exact (((((((permEqZ_write8 hp _ _ _ |> fun h => permEqZ_write8 h _ _ _)
    |> fun h => permEqZ_write8 h _ _ _) |> fun h => permEqZ_write8 h _ _ _)
    |> fun h => permEqZ_write8 h _ _ _) |> fun h => permEqZ_write8 h _ _ _)
    |> fun h => permEqZ_write8 h _ _ _) |> fun h => permEqZ_write8 h _ _ _)

private theorem permEqZ_write128_r {Z : Word → Prop} {m1 m2 : Memory} (hp : PermEqZ Z m1 m2)
    (a : Word) (v : BitVec 128) : PermEqZ Z m1 (m2.write128 a v) := by
  intro x hx; simp [write128_eq, Memory.write64, Memory.write8]; exact hp x hx

private theorem permEqZ_write64_l {Z : Word → Prop} {m1 m2 : Memory} (hp : PermEqZ Z m1 m2)
    (a v : Word) : PermEqZ Z (m1.write64 a v) m2 := by
  intro x hx; simp [Memory.write64, Memory.write8]; exact hp x hx

/-- Any write disjoint from `c`'s address range preserves `c.LoadedA`. -/
def InCode (c : Code) (a : Word) : Prop :=
  ∃ pc w, c.fetch pc = some w ∧ ∃ j < 4, a = pc + BitVec.ofNat 64 j

private theorem loadedA_write8_disjoint {c : Code} {m : Memory} (hl : c.LoadedA m)
    {a : Word} (hd : ¬ InCode c a) (v : BitVec 8) : c.LoadedA (m.write8 a v) := by
  refine ⟨hl.1, fun pc w hf => ?_⟩
  obtain ⟨hrd, h32⟩ := hl.2 pc w hf
  have hne : ∀ j < 4, pc + BitVec.ofNat 64 j ≠ a :=
    fun j hj heq => hd ⟨pc, w, hf, j, hj, heq.symm⟩
  refine ⟨by rw [canRead_write8]; exact hrd, ?_⟩
  unfold Memory.read32 at h32 ⊢
  rw [read8_write8_ne m (hne 0 (by omega)) v, read8_write8_ne m (hne 1 (by omega)) v,
      read8_write8_ne m (hne 2 (by omega)) v, read8_write8_ne m (hne 3 (by omega)) v]
  exact h32

private theorem loadedA_write64_disjoint {c : Code} {m : Memory} (hl : c.LoadedA m)
    {a : Word} (hd : ∀ k < 8, ¬ InCode c (a + BitVec.ofNat 64 k)) (v : Word) :
    c.LoadedA (m.write64 a v) := by
  unfold Memory.write64
  exact (((((((loadedA_write8_disjoint hl (by simpa using hd 0 (by omega)) _
    |> fun h => loadedA_write8_disjoint h (hd 1 (by omega)) _)
    |> fun h => loadedA_write8_disjoint h (hd 2 (by omega)) _)
    |> fun h => loadedA_write8_disjoint h (hd 3 (by omega)) _)
    |> fun h => loadedA_write8_disjoint h (hd 4 (by omega)) _)
    |> fun h => loadedA_write8_disjoint h (hd 5 (by omega)) _)
    |> fun h => loadedA_write8_disjoint h (hd 6 (by omega)) _)
    |> fun h => loadedA_write8_disjoint h (hd 7 (by omega)) _)

private theorem loadedA_write128_disjoint {c : Code} {m : Memory} (hl : c.LoadedA m)
    {a : Word} (hd0 : ∀ k < 8, ¬ InCode c (a + BitVec.ofNat 64 k))
    (hd1 : ∀ k < 8, ¬ InCode c (a + 8#64 + BitVec.ofNat 64 k)) (v : BitVec 128) :
    c.LoadedA (m.write128 a v) := by
  rw [write128_eq]
  exact loadedA_write64_disjoint (loadedA_write64_disjoint hl hd0 _) hd1 _

private theorem run_next_running {D : Dom} {s f : State}
    (hrun : Core.Run HwS (InD D) s f) (hF : f.status = .Running) : s.status = .Running := by
  cases hrun with
  | done _ => exact hF
  | step hin _ _ => exact hin.2

private theorem canRead_of_ldr64_off_running {s : State} {rd rn : BitVec 5} {imm : Word}
    (hrn : rn ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.ldr .W64 .X64 false (.gpr rd) (.Offset (.gpr rn) imm)) s).status = .Running) :
    s.mem.canRead (s.regs.read rn + imm) 8 = true := by
  cases hcr : s.mem.canRead (s.regs.read rn + imm) 8
  · simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      State.readReg64, Memory.readSized, MemWidth.bytes, hrn, hcr, State.setStatus] at h
  · rfl

private theorem canRead_of_ldr64_reg_running {s : State} {rd rn rm : BitVec 5}
    (hrn : rn ≠ 31#5) (hrm : rm ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.ldr .W64 .X64 false (.gpr rd) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s).status = .Running) :
    s.mem.canRead (s.regs.read rn + s.regs.read rm) 8 = true := by
  cases hcr : s.mem.canRead (s.regs.read rn + s.regs.read rm) 8
  · simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
      State.readReg64, Memory.readSized, MemWidth.bytes, hrn, hrm, hcr, State.setStatus] at h
  · rfl

private theorem canRead_of_ldrD_reg_running {s : State} {rd rn rm : BitVec 5}
    (hrn : rn ≠ 31#5) (hrm : rm ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.ldrSimd .D64 rd (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s).status = .Running) :
    s.mem.canRead (s.regs.read rn + s.regs.read rm) 8 = true := by
  cases hcr : s.mem.canRead (s.regs.read rn + s.regs.read rm) 8
  · simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
      State.readReg64, Memory.readSimdSized, SimdMemSize.bytes, hrn, hrm, hcr, State.setStatus] at h
  · rfl

private theorem canRead_of_ldrD_shl3_running {s : State} {rd rn rm : BitVec 5}
    (hrn : rn ≠ 31#5) (hrm : rm ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.ldrSimd .D64 rd (.RegOffset (.gpr rn) (.gpr rm) .UXTX 3)) s).status = .Running) :
    s.mem.canRead (s.regs.read rn + (s.regs.read rm <<< 3)) 8 = true := by
  cases hcr : s.mem.canRead (s.regs.read rn + (s.regs.read rm <<< 3)) 8
  · simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
      State.readReg64, Memory.readSimdSized, SimdMemSize.bytes, hrn, hrm, hcr, State.setStatus] at h
  · rfl

private theorem canWrite_of_strD_reg_running {s : State} {rd rn rm : BitVec 5}
    (hrn : rn ≠ 31#5) (hrm : rm ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.strSimd .D64 rd (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s).status = .Running) :
    s.mem.canWrite (s.regs.read rn + s.regs.read rm) 8 = true := by
  cases hcw : s.mem.canWrite (s.regs.read rn + s.regs.read rm) 8
  · simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
      State.readReg64, Memory.writeSimdSized, SimdMemSize.bytes, hrn, hrm, hcw, State.setStatus] at h
  · rfl

private theorem npApplyScalarStep_memZ {Z : Word → Prop} {p : NpApplyPtrs} {i : Nat} {m1 m2 : Memory}
    (hm : MemZ Z m1 m2)
    (hidx0 : ∀ k < 8, ¬ Z (p.idx0 + off8 i + BitVec.ofNat 64 k))
    (hidx1 : ∀ k < 8, ¬ Z (p.idx1 + off8 i + BitVec.ofNat 64 k))
    (hidx2 : ∀ k < 8, ¬ Z (p.idx2 + off8 i + BitVec.ofNat 64 k))
    (hidx3 : ∀ k < 8, ¬ Z (p.idx3 + off8 i + BitVec.ofNat 64 k))
    (hidx5 : ∀ k < 8, ¬ Z (p.idx5 + off8 i + BitVec.ofNat 64 k))
    (hidx6 : ∀ k < 8, ¬ Z (p.idx6 + off8 i + BitVec.ofNat 64 k))
    (hidx7 : ∀ k < 8, ¬ Z (p.idx7 + off8 i + BitVec.ofNat 64 k))
    (hidx8 : ∀ k < 8, ¬ Z (p.idx8 + off8 i + BitVec.ofNat 64 k))
    (hc0 : ∀ k < 8, ¬ Z (p.c0 + off8 i + BitVec.ofNat 64 k))
    (hc1 : ∀ k < 8, ¬ Z (p.c1 + off8 i + BitVec.ofNat 64 k))
    (hc2 : ∀ k < 8, ¬ Z (p.c2 + off8 i + BitVec.ofNat 64 k))
    (hc3 : ∀ k < 8, ¬ Z (p.c3 + off8 i + BitVec.ofNat 64 k))
    (hc4 : ∀ k < 8, ¬ Z (p.c4 + off8 i + BitVec.ofNat 64 k))
    (hc5 : ∀ k < 8, ¬ Z (p.c5 + off8 i + BitVec.ofNat 64 k))
    (hc6 : ∀ k < 8, ¬ Z (p.c6 + off8 i + BitVec.ofNat 64 k))
    (hc7 : ∀ k < 8, ¬ Z (p.c7 + off8 i + BitVec.ofNat 64 k))
    (hc8 : ∀ k < 8, ¬ Z (p.c8 + off8 i + BitVec.ofNat 64 k))
    (hu4 : ∀ k < 8, ¬ Z (p.u + off8 i + BitVec.ofNat 64 k))
    (hu0 : ∀ k < 8, ¬ Z (p.u + (m1.read64 (p.idx0 + off8 i) <<< 3) + BitVec.ofNat 64 k))
    (hu1 : ∀ k < 8, ¬ Z (p.u + (m1.read64 (p.idx1 + off8 i) <<< 3) + BitVec.ofNat 64 k))
    (hu2 : ∀ k < 8, ¬ Z (p.u + (m1.read64 (p.idx2 + off8 i) <<< 3) + BitVec.ofNat 64 k))
    (hu3 : ∀ k < 8, ¬ Z (p.u + (m1.read64 (p.idx3 + off8 i) <<< 3) + BitVec.ofNat 64 k))
    (hu5 : ∀ k < 8, ¬ Z (p.u + (m1.read64 (p.idx5 + off8 i) <<< 3) + BitVec.ofNat 64 k))
    (hu6 : ∀ k < 8, ¬ Z (p.u + (m1.read64 (p.idx6 + off8 i) <<< 3) + BitVec.ofNat 64 k))
    (hu7 : ∀ k < 8, ¬ Z (p.u + (m1.read64 (p.idx7 + off8 i) <<< 3) + BitVec.ofNat 64 k))
    (hu8 : ∀ k < 8, ¬ Z (p.u + (m1.read64 (p.idx8 + off8 i) <<< 3) + BitVec.ofNat 64 k)) :
    MemZ Z (npApplyScalarStep p m1 i) (npApplyScalarStep p m2 i) := by
  have ei0 := hm.read64 hidx0; have ei1 := hm.read64 hidx1
  have ei2 := hm.read64 hidx2; have ei3 := hm.read64 hidx3
  have ei5 := hm.read64 hidx5; have ei6 := hm.read64 hidx6
  have ei7 := hm.read64 hidx7; have ei8 := hm.read64 hidx8
  have ec0 := hm.read64 hc0; have ec1 := hm.read64 hc1; have ec2 := hm.read64 hc2
  have ec3 := hm.read64 hc3; have ec4 := hm.read64 hc4; have ec5 := hm.read64 hc5
  have ec6 := hm.read64 hc6; have ec7 := hm.read64 hc7; have ec8 := hm.read64 hc8
  have eu4 := hm.read64 hu4
  have eu0 := hm.read64 hu0; have eu1 := hm.read64 hu1
  have eu2 := hm.read64 hu2; have eu3 := hm.read64 hu3
  have eu5 := hm.read64 hu5; have eu6 := hm.read64 hu6
  have eu7 := hm.read64 hu7; have eu8 := hm.read64 hu8
  unfold npApplyScalarStep; dsimp only
  rw [eu0, eu1, eu2, eu3, eu5, eu6, eu7, eu8,
      ei0, ei1, ei2, ei3, ei5, ei6, ei7, ei8,
      ec0, ec1, ec2, ec3, ec4, ec5, ec6, ec7, ec8, eu4]
  exact hm.write64 _ _

/-! ## 2. Observation, Memory Preconditions, and Entry Relation -/

/-- Exact data address accessed by each load/store instruction in `0x19eb1c8..0x19eb268`. -/
def tailDataAddr (s : State) : Option Word :=
  if s.pc = 0x19eb1c8#64 then some (s.regs.read 20#5)
  else if s.pc = 0x19eb1d8#64 then some (s.regs.read 2#5 + s.regs.read 20#5)
  else if s.pc = 0x19eb1dc#64 then some (s.regs.read 18#5 + s.regs.read 20#5)
  else if s.pc = 0x19eb1e0#64 then some (s.regs.read 13#5 + s.regs.read 20#5)
  else if s.pc = 0x19eb1e4#64 then some (s.regs.read 9#5 + s.regs.read 20#5)
  else if s.pc = 0x19eb1e8#64 then some (s.regs.read 19#5 + (s.regs.read 21#5 <<< 3))
  else if s.pc = 0x19eb1ec#64 then some (s.regs.read 4#5 + s.regs.read 20#5)
  else if s.pc = 0x19eb1f0#64 then some (s.regs.read 19#5 + (s.regs.read 23#5 <<< 3))
  else if s.pc = 0x19eb1f4#64 then some (s.regs.read 3#5 + s.regs.read 20#5)
  else if s.pc = 0x19eb1fc#64 then some (s.regs.read 11#5 + s.regs.read 20#5)
  else if s.pc = 0x19eb200#64 then some (s.regs.read 19#5 + (s.regs.read 21#5 <<< 3))
  else if s.pc = 0x19eb204#64 then some (s.regs.read 1#5 + s.regs.read 20#5)
  else if s.pc = 0x19eb20c#64 then some (s.regs.read 10#5 + s.regs.read 20#5)
  else if s.pc = 0x19eb210#64 then some (s.regs.read 15#5 + s.regs.read 20#5)
  else if s.pc = 0x19eb218#64 then some (s.regs.read 19#5 + (s.regs.read 21#5 <<< 3))
  else if s.pc = 0x19eb21c#64 then some (s.regs.read 6#5 + s.regs.read 20#5)
  else if s.pc = 0x19eb224#64 then some (s.regs.read 19#5 + s.regs.read 20#5)
  else if s.pc = 0x19eb228#64 then some (s.regs.read 19#5 + (s.regs.read 21#5 <<< 3))
  else if s.pc = 0x19eb22c#64 then some (s.regs.read 5#5 + s.regs.read 20#5)
  else if s.pc = 0x19eb234#64 then some (s.regs.read 12#5 + s.regs.read 20#5)
  else if s.pc = 0x19eb238#64 then some (s.regs.read 19#5 + (s.regs.read 23#5 <<< 3))
  else if s.pc = 0x19eb23c#64 then some (s.regs.read 19#5 + (s.regs.read 21#5 <<< 3))
  else if s.pc = 0x19eb240#64 then some (s.regs.read 7#5 + s.regs.read 20#5)
  else if s.pc = 0x19eb248#64 then some (s.regs.read 14#5 + s.regs.read 20#5)
  else if s.pc = 0x19eb24c#64 then some (s.regs.read 16#5 + s.regs.read 20#5)
  else if s.pc = 0x19eb254#64 then some (s.regs.read 17#5 + s.regs.read 20#5)
  else if s.pc = 0x19eb25c#64 then some (s.regs.read 19#5 + (s.regs.read 21#5 <<< 3))
  else if s.pc = 0x19eb264#64 then some (s.regs.read 0#5 + s.regs.read 20#5)
  else none

/-- Live pointers packed into `Stencils.NpApplyPtrs`. -/
def makePtrs (rf : RegFile) (u : Word) : NpApplyPtrs :=
  { ret := rf.read 0#5, u := u
    idx0 := rf.read 2#5, idx1 := rf.read 18#5, idx2 := rf.read 4#5, idx3 := rf.read 1#5
    idx5 := rf.read 6#5, idx6 := rf.read 3#5, idx7 := rf.read 5#5, idx8 := rf.read 7#5
    c0 := rf.read 13#5, c1 := rf.read 9#5, c2 := rf.read 11#5, c3 := rf.read 10#5
    c4 := rf.read 15#5, c5 := rf.read 12#5, c6 := rf.read 14#5, c7 := rf.read 16#5
    c8 := rf.read 17#5 }

/-- Observable exit relation at `0x19eb26c` (`add sp, sp, #496; ldp x20, x19, ...; ret`). -/
def ExitObs (Z : Word → Prop) (l r : State) : Prop :=
  l.pc = 0x19eb26c#64 ∧ r.pc = 0x19eb26c#64 ∧
  l.status = .Running ∧ r.status = .Running ∧
  l.sp = r.sp ∧
  MemZ Z l.mem r.mem ∧
  l.regs.read 0#5 = r.regs.read 0#5 ∧
  l.regs.read 19#5 = r.regs.read 19#5 ∧
  l.regs.read 22#5 = r.regs.read 22#5 ∧
  (∀ j : BitVec 5, (j.toNat ≥ 24 ∧ j.toNat ≤ 27) ∨ j = 29#5 ∨ j = 30#5 →
    l.regs.read j = r.regs.read j)

/-- In-bounds memory permission and zone/code separation for the fast NEON path (`[0, n)`). -/
structure FastMemOk (Z : Word → Prop) (p : NpApplyPtrs) (n : Nat) (m : Memory) : Prop where
  rdU    : ∀ i < n, m.canRead (p.u + off8 i) 8 = true
  rdIdx0 : ∀ i < n, m.canRead (p.idx0 + off8 i) 8 = true
  rdIdx1 : ∀ i < n, m.canRead (p.idx1 + off8 i) 8 = true
  rdIdx2 : ∀ i < n, m.canRead (p.idx2 + off8 i) 8 = true
  rdIdx3 : ∀ i < n, m.canRead (p.idx3 + off8 i) 8 = true
  rdIdx5 : ∀ i < n, m.canRead (p.idx5 + off8 i) 8 = true
  rdIdx6 : ∀ i < n, m.canRead (p.idx6 + off8 i) 8 = true
  rdIdx7 : ∀ i < n, m.canRead (p.idx7 + off8 i) 8 = true
  rdIdx8 : ∀ i < n, m.canRead (p.idx8 + off8 i) 8 = true
  rdC0   : ∀ i < n, m.canRead (p.c0 + off8 i) 8 = true
  rdC1   : ∀ i < n, m.canRead (p.c1 + off8 i) 8 = true
  rdC2   : ∀ i < n, m.canRead (p.c2 + off8 i) 8 = true
  rdC3   : ∀ i < n, m.canRead (p.c3 + off8 i) 8 = true
  rdC4   : ∀ i < n, m.canRead (p.c4 + off8 i) 8 = true
  rdC5   : ∀ i < n, m.canRead (p.c5 + off8 i) 8 = true
  rdC6   : ∀ i < n, m.canRead (p.c6 + off8 i) 8 = true
  rdC7   : ∀ i < n, m.canRead (p.c7 + off8 i) 8 = true
  rdC8   : ∀ i < n, m.canRead (p.c8 + off8 i) 8 = true
  wrRet  : ∀ i < n, m.canWrite (p.ret + off8 i) 8 = true
  missZ  : ∀ i < n, ∀ k < 8,
    ¬ Z (p.u + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.idx0 + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.idx1 + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.idx2 + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.idx3 + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.idx5 + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.idx6 + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.idx7 + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.idx8 + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.c0 + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.c1 + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.c2 + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.c3 + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.c4 + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.c5 + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.c6 + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.c7 + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.c8 + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.ret + off8 i + BitVec.ofNat 64 k)
  retNoOrig : ∀ i < n, ∀ k < 8, ¬ InCode npApplyOrigCode (p.ret + off8 i + BitVec.ofNat 64 k)
  retNoHook : ∀ i < n, ∀ k < 8, ¬ InCode npApplyHookCode (p.ret + off8 i + BitVec.ofNat 64 k)
  retNoOpt  : ∀ i < n, ∀ k < 8, ¬ InCode npApplyOptCode  (p.ret + off8 i + BitVec.ofNat 64 k)

private theorem FastMemOk.write64 {Z : Word → Prop} {p : NpApplyPtrs} {n : Nat} {m : Memory}
    (h : FastMemOk Z p n m) (a v : Word) : FastMemOk Z p n (m.write64 a v) :=
  { rdU := fun i hi => by rw [canRead_write64]; exact h.rdU i hi
    rdIdx0 := fun i hi => by rw [canRead_write64]; exact h.rdIdx0 i hi
    rdIdx1 := fun i hi => by rw [canRead_write64]; exact h.rdIdx1 i hi
    rdIdx2 := fun i hi => by rw [canRead_write64]; exact h.rdIdx2 i hi
    rdIdx3 := fun i hi => by rw [canRead_write64]; exact h.rdIdx3 i hi
    rdIdx5 := fun i hi => by rw [canRead_write64]; exact h.rdIdx5 i hi
    rdIdx6 := fun i hi => by rw [canRead_write64]; exact h.rdIdx6 i hi
    rdIdx7 := fun i hi => by rw [canRead_write64]; exact h.rdIdx7 i hi
    rdIdx8 := fun i hi => by rw [canRead_write64]; exact h.rdIdx8 i hi
    rdC0 := fun i hi => by rw [canRead_write64]; exact h.rdC0 i hi
    rdC1 := fun i hi => by rw [canRead_write64]; exact h.rdC1 i hi
    rdC2 := fun i hi => by rw [canRead_write64]; exact h.rdC2 i hi
    rdC3 := fun i hi => by rw [canRead_write64]; exact h.rdC3 i hi
    rdC4 := fun i hi => by rw [canRead_write64]; exact h.rdC4 i hi
    rdC5 := fun i hi => by rw [canRead_write64]; exact h.rdC5 i hi
    rdC6 := fun i hi => by rw [canRead_write64]; exact h.rdC6 i hi
    rdC7 := fun i hi => by rw [canRead_write64]; exact h.rdC7 i hi
    rdC8 := fun i hi => by rw [canRead_write64]; exact h.rdC8 i hi
    wrRet := fun i hi => by rw [canWrite_write64]; exact h.wrRet i hi
    missZ := h.missZ, retNoOrig := h.retNoOrig, retNoHook := h.retNoHook, retNoOpt := h.retNoOpt }

private theorem FastMemOk.write128 {Z : Word → Prop} {p : NpApplyPtrs} {n : Nat} {m : Memory}
    (h : FastMemOk Z p n m) (a : Word) (v : BitVec 128) : FastMemOk Z p n (m.write128 a v) := by
  rw [write128_eq]; exact (h.write64 _ _).write64 _ _

private theorem FastMemOk.transfer {Z : Word → Prop} {p : NpApplyPtrs} {n : Nat} {m1 m2 : Memory}
    (h : FastMemOk Z p n m1) (hp : PermEqZ Z m1 m2) : FastMemOk Z p n m2 :=
  { rdU := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (h.missZ i hi k hk).1)]; exact h.rdU i hi
    rdIdx0 := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (h.missZ i hi k hk).2.1)]; exact h.rdIdx0 i hi
    rdIdx1 := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (h.missZ i hi k hk).2.2.1)]; exact h.rdIdx1 i hi
    rdIdx2 := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (h.missZ i hi k hk).2.2.2.1)]; exact h.rdIdx2 i hi
    rdIdx3 := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (h.missZ i hi k hk).2.2.2.2.1)]; exact h.rdIdx3 i hi
    rdIdx5 := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (h.missZ i hi k hk).2.2.2.2.2.1)]; exact h.rdIdx5 i hi
    rdIdx6 := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (h.missZ i hi k hk).2.2.2.2.2.2.1)]; exact h.rdIdx6 i hi
    rdIdx7 := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (h.missZ i hi k hk).2.2.2.2.2.2.2.1)]; exact h.rdIdx7 i hi
    rdIdx8 := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (h.missZ i hi k hk).2.2.2.2.2.2.2.2.1)]; exact h.rdIdx8 i hi
    rdC0 := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (h.missZ i hi k hk).2.2.2.2.2.2.2.2.2.1)]; exact h.rdC0 i hi
    rdC1 := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (h.missZ i hi k hk).2.2.2.2.2.2.2.2.2.2.1)]; exact h.rdC1 i hi
    rdC2 := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (h.missZ i hi k hk).2.2.2.2.2.2.2.2.2.2.2.1)]; exact h.rdC2 i hi
    rdC3 := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (h.missZ i hi k hk).2.2.2.2.2.2.2.2.2.2.2.2.1)]; exact h.rdC3 i hi
    rdC4 := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (h.missZ i hi k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.1)]; exact h.rdC4 i hi
    rdC5 := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (h.missZ i hi k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)]; exact h.rdC5 i hi
    rdC6 := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (h.missZ i hi k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)]; exact h.rdC6 i hi
    rdC7 := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (h.missZ i hi k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)]; exact h.rdC7 i hi
    rdC8 := fun i hi => by rw [← permEqZ_canRead hp (fun k hk => (h.missZ i hi k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)]; exact h.rdC8 i hi
    wrRet := fun i hi => by rw [← permEqZ_canWrite hp (fun k hk => (h.missZ i hi k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)]; exact h.wrRet i hi
    missZ := h.missZ, retNoOrig := h.retNoOrig, retNoHook := h.retNoHook, retNoOpt := h.retNoOpt }

/-- Entry relation at `0x19eb1c8` (`NinePointLinearOp::apply`, reached only after `cbz x22` with `x8 = 0`). -/
structure EntryRel (Z : Word → Prop) (l r : State) : Prop where
  pcL : l.pc = 0x19eb1c8#64
  pcR : r.pc = 0x19eb1c8#64
  liveL : l.status = .Running
  liveR : r.status = .Running
  spEq : l.sp = r.sp
  regsEq : l.regs = r.regs
  memZ : MemZ Z l.mem r.mem
  permEq : PermEqZ Z l.mem r.mem
  loadL : npApplyOrigCode.LoadedA l.mem
  loadRH : npApplyHookCode.LoadedA r.mem
  loadRO : npApplyOptCode.LoadedA r.mem
  r8Zero : l.regs.read 8#5 = 0#64
  nPos : (l.regs.read 22#5).toNat ≥ 1
  avoidsZ : ∀ s', Core.Steps HwS (InD DL) l s' →
    ∀ a, tailDataAddr s' = some a → ∀ k < 8, ¬ Z (a + BitVec.ofNat 64 k)
  noSelfMod : ∀ s', Core.Steps HwS (InD DL) l s' →
    s'.pc = 0x19eb264#64 → ∀ k < 8,
      ¬ InCode npApplyOrigCode (s'.regs.read 0#5 + s'.regs.read 20#5 + BitVec.ofNat 64 k) ∧
      ¬ InCode npApplyHookCode (s'.regs.read 0#5 + s'.regs.read 20#5 + BitVec.ofNat 64 k)
  fastMem :
    let n := (l.regs.read 22#5).toNat
    let p := makePtrs l.regs (l.mem.read64 (l.regs.read 20#5))
    n ≥ 2 → n < 2 ^ 32 → npApplyGuards p n = true → FastMemOk Z p n l.mem

/-! ## 3. Universal 1-Iteration Scalar Lockstep (`0x19eb1cc..0x19eb26c`) -/

/-- Decoded original/hook scalar loop instructions (identical in `npApplyOrigCode` and `npApplyHookCode`). -/
private structure ScalarLoopDec (c : Code) : Prop where
  i1cc : (c.fetch 0x19eb1cc#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 20#5) (.gpr 8#5) 61 60)
  i1d0 : (c.fetch 0x19eb1d0#64).bind Arm64.decode = some (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false)
  i1d4 : (c.fetch 0x19eb1d4#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 22#5) (.gpr 8#5) .LSL 0)
  i1d8 : (c.fetch 0x19eb1d8#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 21#5) (.RegOffset (.gpr 2#5) (.gpr 20#5) .UXTX 0))
  i1dc : (c.fetch 0x19eb1dc#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 23#5) (.RegOffset (.gpr 18#5) (.gpr 20#5) .UXTX 0))
  i1e0 : (c.fetch 0x19eb1e0#64).bind Arm64.decode = some (.ldrSimd .D64 0#5 (.RegOffset (.gpr 13#5) (.gpr 20#5) .UXTX 0))
  i1e4 : (c.fetch 0x19eb1e4#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.RegOffset (.gpr 9#5) (.gpr 20#5) .UXTX 0))
  i1e8 : (c.fetch 0x19eb1e8#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.RegOffset (.gpr 19#5) (.gpr 21#5) .UXTX 3))
  i1ec : (c.fetch 0x19eb1ec#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 21#5) (.RegOffset (.gpr 4#5) (.gpr 20#5) .UXTX 0))
  i1f0 : (c.fetch 0x19eb1f0#64).bind Arm64.decode = some (.ldrSimd .D64 3#5 (.RegOffset (.gpr 19#5) (.gpr 23#5) .UXTX 3))
  i1f4 : (c.fetch 0x19eb1f4#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 23#5) (.RegOffset (.gpr 3#5) (.gpr 20#5) .UXTX 0))
  i1f8 : (c.fetch 0x19eb1f8#64).bind Arm64.decode = some (.fpDataProc2 1#2 1#5 0#4 0#5 0#5)
  i1fc : (c.fetch 0x19eb1fc#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.RegOffset (.gpr 11#5) (.gpr 20#5) .UXTX 0))
  i200 : (c.fetch 0x19eb200#64).bind Arm64.decode = some (.ldrSimd .D64 4#5 (.RegOffset (.gpr 19#5) (.gpr 21#5) .UXTX 3))
  i204 : (c.fetch 0x19eb204#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 21#5) (.RegOffset (.gpr 1#5) (.gpr 20#5) .UXTX 0))
  i208 : (c.fetch 0x19eb208#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 3#5 false 0#5 2#5 0#5)
  i20c : (c.fetch 0x19eb20c#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.RegOffset (.gpr 10#5) (.gpr 20#5) .UXTX 0))
  i210 : (c.fetch 0x19eb210#64).bind Arm64.decode = some (.ldrSimd .D64 3#5 (.RegOffset (.gpr 15#5) (.gpr 20#5) .UXTX 0))
  i214 : (c.fetch 0x19eb214#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 4#5 false 0#5 1#5 0#5)
  i218 : (c.fetch 0x19eb218#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.RegOffset (.gpr 19#5) (.gpr 21#5) .UXTX 3))
  i21c : (c.fetch 0x19eb21c#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 21#5) (.RegOffset (.gpr 6#5) (.gpr 20#5) .UXTX 0))
  i220 : (c.fetch 0x19eb220#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 1#5 false 0#5 2#5 0#5)
  i224 : (c.fetch 0x19eb224#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.RegOffset (.gpr 19#5) (.gpr 20#5) .UXTX 0))
  i228 : (c.fetch 0x19eb228#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.RegOffset (.gpr 19#5) (.gpr 21#5) .UXTX 3))
  i22c : (c.fetch 0x19eb22c#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 21#5) (.RegOffset (.gpr 5#5) (.gpr 20#5) .UXTX 0))
  i230 : (c.fetch 0x19eb230#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 1#5 false 0#5 3#5 0#5)
  i234 : (c.fetch 0x19eb234#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.RegOffset (.gpr 12#5) (.gpr 20#5) .UXTX 0))
  i238 : (c.fetch 0x19eb238#64).bind Arm64.decode = some (.ldrSimd .D64 3#5 (.RegOffset (.gpr 19#5) (.gpr 23#5) .UXTX 3))
  i23c : (c.fetch 0x19eb23c#64).bind Arm64.decode = some (.ldrSimd .D64 4#5 (.RegOffset (.gpr 19#5) (.gpr 21#5) .UXTX 3))
  i240 : (c.fetch 0x19eb240#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 21#5) (.RegOffset (.gpr 7#5) (.gpr 20#5) .UXTX 0))
  i244 : (c.fetch 0x19eb244#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 2#5 false 0#5 1#5 0#5)
  i248 : (c.fetch 0x19eb248#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.RegOffset (.gpr 14#5) (.gpr 20#5) .UXTX 0))
  i24c : (c.fetch 0x19eb24c#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.RegOffset (.gpr 16#5) (.gpr 20#5) .UXTX 0))
  i250 : (c.fetch 0x19eb250#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 3#5 false 0#5 1#5 0#5)
  i254 : (c.fetch 0x19eb254#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.RegOffset (.gpr 17#5) (.gpr 20#5) .UXTX 0))
  i258 : (c.fetch 0x19eb258#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 4#5 false 0#5 2#5 0#5)
  i25c : (c.fetch 0x19eb25c#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.RegOffset (.gpr 19#5) (.gpr 21#5) .UXTX 3))
  i260 : (c.fetch 0x19eb260#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 2#5 false 0#5 1#5 0#5)
  i264 : (c.fetch 0x19eb264#64).bind Arm64.decode = some (.strSimd .D64 0#5 (.RegOffset (.gpr 0#5) (.gpr 20#5) .UXTX 0))
  i268 : (c.fetch 0x19eb268#64).bind Arm64.decode = some (.bCond .NE (0x19eb1cc#64 - 0x19eb268#64))

private theorem origLoop_dec : ScalarLoopDec npApplyOrigCode :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem hookLoop_dec : ScalarLoopDec npApplyHookCode :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Lockstep invariant at the head of the scalar loop (`pc = 0x19eb1cc`). -/
private structure LoopHeadRel (Z : Word → Prop) (l r : State) : Prop where
  pcL : l.pc = 0x19eb1cc#64
  pcR : r.pc = 0x19eb1cc#64
  liveL : l.status = .Running
  liveR : r.status = .Running
  spEq : l.sp = r.sp
  memZ : MemZ Z l.mem r.mem
  permEq : PermEqZ Z l.mem r.mem
  loadL : npApplyOrigCode.LoadedA l.mem
  loadRH : npApplyHookCode.LoadedA r.mem
  regsAgree : ∀ j : BitVec 5, j ≠ 20#5 → j ≠ 21#5 → j ≠ 23#5 → j ≠ 28#5 → l.regs.read j = r.regs.read j
  avoidsZ : ∀ s', Core.Steps HwS (InD DL) l s' →
    ∀ a, tailDataAddr s' = some a → ∀ k < 8, ¬ Z (a + BitVec.ofNat 64 k)
  noSelfMod : ∀ s', Core.Steps HwS (InD DL) l s' →
    s'.pc = 0x19eb264#64 → ∀ k < 8,
      ¬ InCode npApplyOrigCode (s'.regs.read 0#5 + s'.regs.read 20#5 + BitVec.ofNat 64 k) ∧
      ¬ InCode npApplyHookCode (s'.regs.read 0#5 + s'.regs.read 20#5 + BitVec.ofNat 64 k)

/-- Generic 1-step lockstep for `ldr x_t, [x_n, x_m]`. -/
private theorem ls_ldrX {Z : Word → Prop} {l r f : State} {pc next : Word} {rt rn rm : BitVec 5}
    (ht : rt ≠ 31#5) (hn : rn ≠ 31#5) (hm : rm ≠ 31#5)
    (hpcL : l.pc = pc) (hpcR : r.pc = pc) (hnext : pc + 4#64 = next)
    (hDL : DL.mem pc) (hDR : DR.mem pc) (hrunL : l.status = .Running) (hrunR : r.status = .Running)
    (hloadL : npApplyOrigCode.LoadedA l.mem) (hloadR : npApplyHookCode.LoadedA r.mem)
    (hdecL : (npApplyOrigCode.fetch pc).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)))
    (hdecR : (npApplyHookCode.fetch pc).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)))
    (hmemZ : MemZ Z l.mem r.mem) (hperm : PermEqZ Z l.mem r.mem)
    (haddr : l.regs.read rn + l.regs.read rm = r.regs.read rn + r.regs.read rm)
    (hz : ∀ k < 8, ¬ Z (l.regs.read rn + l.regs.read rm + BitVec.ofNat 64 k))
    (runL : Core.Run HwS (InD DL) l f) (hrunF : f.status = .Running) :
    let v := l.mem.read64 (l.regs.read rn + l.regs.read rm)
    let l' : State := { l with pc := next, regs := l.regs.write rt v }
    let r' : State := { r with pc := next, regs := r.regs.write rt v }
    HwS l l' ∧ HwS r r' ∧ Core.Run HwS (InD DL) l' f := by
  obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp hdecL
  obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp hdecR
  have hcrL : l.mem.canRead (l.regs.read rn + l.regs.read rm) 8 = true := by
    cases runL with
    | done hnot => exact absurd ⟨hpcL ▸ hDL, hrunL⟩ hnot
    | step _ hst rest =>
      have hlive := run_next_running rest hrunF
      have hinv := hwStep_inv_fetch (s := l) (fetchMem_of_loaded hloadL (hpcL ▸ hfL) hdL) (by intro h; cases h) hst
      exact canRead_of_ldr64_reg_running hn hm (hinv ▸ hlive)
  have hcrR : r.mem.canRead (r.regs.read rn + r.regs.read rm) 8 = true := by
    rw [← haddr, ← permEqZ_canRead hperm hz]; exact hcrL
  have hvEq : l.mem.read64 (l.regs.read rn + l.regs.read rm) = r.mem.read64 (r.regs.read rn + r.regs.read rm) := by
    rw [← haddr]; exact hmemZ.read64 hz
  have stL : HwS l { l with pc := next, regs := l.regs.write rt (l.mem.read64 (l.regs.read rn + l.regs.read rm)) } := by
    have := hwStep_of_fetch (s := l) hrunL (fetchMem_of_loaded hloadL (hpcL ▸ hfL) hdL) (by intro h; cases h)
    rw [exec_ldr64_reg l ht hn hm hcrL] at this
    simpa [State.advancePC, setR, hpcL, hnext] using this
  have stR : HwS r { r with pc := next, regs := r.regs.write rt (l.mem.read64 (l.regs.read rn + l.regs.read rm)) } := by
    have := hwStep_of_fetch (s := r) hrunR (fetchMem_of_loaded hloadR (hpcR ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_ldr64_reg r ht hn hm hcrR] at this
    simpa [State.advancePC, setR, hpcR, hnext, hvEq] using this
  exact ⟨stL, stR, run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) (.step ⟨hpcL ▸ hDL, hrunL⟩ stL (.refl _)) runL⟩

/-- Generic 1-step lockstep for `ldr d_t, [x_n, x_m]`. -/
private theorem ls_ldrD {Z : Word → Prop} {l r f : State} {pc next : Word} {rt rn rm : BitVec 5}
    (hn : rn ≠ 31#5) (hm : rm ≠ 31#5)
    (hpcL : l.pc = pc) (hpcR : r.pc = pc) (hnext : pc + 4#64 = next)
    (hDL : DL.mem pc) (hDR : DR.mem pc) (hrunL : l.status = .Running) (hrunR : r.status = .Running)
    (hloadL : npApplyOrigCode.LoadedA l.mem) (hloadR : npApplyHookCode.LoadedA r.mem)
    (hdecL : (npApplyOrigCode.fetch pc).bind Arm64.decode = some (.ldrSimd .D64 rt (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)))
    (hdecR : (npApplyHookCode.fetch pc).bind Arm64.decode = some (.ldrSimd .D64 rt (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)))
    (hmemZ : MemZ Z l.mem r.mem) (hperm : PermEqZ Z l.mem r.mem)
    (haddr : l.regs.read rn + l.regs.read rm = r.regs.read rn + r.regs.read rm)
    (hz : ∀ k < 8, ¬ Z (l.regs.read rn + l.regs.read rm + BitVec.ofNat 64 k))
    (runL : Core.Run HwS (InD DL) l f) (hrunF : f.status = .Running) :
    let v := l.mem.read64 (l.regs.read rn + l.regs.read rm)
    let l' : State := { l with pc := next, vregs := l.vregs.write rt (v.zeroExtend 128) }
    let r' : State := { r with pc := next, vregs := r.vregs.write rt (v.zeroExtend 128) }
    HwS l l' ∧ HwS r r' ∧ Core.Run HwS (InD DL) l' f := by
  obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp hdecL
  obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp hdecR
  have hcrL : l.mem.canRead (l.regs.read rn + l.regs.read rm) 8 = true := by
    cases runL with
    | done hnot => exact absurd ⟨hpcL ▸ hDL, hrunL⟩ hnot
    | step _ hst rest =>
      have hlive := run_next_running rest hrunF
      have hinv := hwStep_inv_fetch (s := l) (fetchMem_of_loaded hloadL (hpcL ▸ hfL) hdL) (by intro h; cases h) hst
      exact canRead_of_ldrD_reg_running hn hm (hinv ▸ hlive)
  have hcrR : r.mem.canRead (r.regs.read rn + r.regs.read rm) 8 = true := by
    rw [← haddr, ← permEqZ_canRead hperm hz]; exact hcrL
  have hvEq : l.mem.read64 (l.regs.read rn + l.regs.read rm) = r.mem.read64 (r.regs.read rn + r.regs.read rm) := by
    rw [← haddr]; exact hmemZ.read64 hz
  have stL : HwS l { l with pc := next, vregs := l.vregs.write rt ((l.mem.read64 (l.regs.read rn + l.regs.read rm)).zeroExtend 128) } := by
    have := hwStep_of_fetch (s := l) hrunL (fetchMem_of_loaded hloadL (hpcL ▸ hfL) hdL) (by intro h; cases h)
    rw [exec_ldr_d_reg l rt hn hm hcrL] at this
    simpa [State.advancePC, setD, hpcL, hnext] using this
  have stR : HwS r { r with pc := next, vregs := r.vregs.write rt ((l.mem.read64 (l.regs.read rn + l.regs.read rm)).zeroExtend 128) } := by
    have := hwStep_of_fetch (s := r) hrunR (fetchMem_of_loaded hloadR (hpcR ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_ldr_d_reg r rt hn hm hcrR] at this
    simpa [State.advancePC, setD, hpcR, hnext, hvEq] using this
  exact ⟨stL, stR, run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) (.step ⟨hpcL ▸ hDL, hrunL⟩ stL (.refl _)) runL⟩

/-- Generic 1-step lockstep for `ldr d_t, [x_n, x_m, lsl #3]`. -/
private theorem ls_ldrD_shl3 {Z : Word → Prop} {l r f : State} {pc next : Word} {rt rn rm : BitVec 5}
    (hn : rn ≠ 31#5) (hm : rm ≠ 31#5)
    (hpcL : l.pc = pc) (hpcR : r.pc = pc) (hnext : pc + 4#64 = next)
    (hDL : DL.mem pc) (hDR : DR.mem pc) (hrunL : l.status = .Running) (hrunR : r.status = .Running)
    (hloadL : npApplyOrigCode.LoadedA l.mem) (hloadR : npApplyHookCode.LoadedA r.mem)
    (hdecL : (npApplyOrigCode.fetch pc).bind Arm64.decode = some (.ldrSimd .D64 rt (.RegOffset (.gpr rn) (.gpr rm) .UXTX 3)))
    (hdecR : (npApplyHookCode.fetch pc).bind Arm64.decode = some (.ldrSimd .D64 rt (.RegOffset (.gpr rn) (.gpr rm) .UXTX 3)))
    (hmemZ : MemZ Z l.mem r.mem) (hperm : PermEqZ Z l.mem r.mem)
    (haddr : l.regs.read rn + (l.regs.read rm <<< 3) = r.regs.read rn + (r.regs.read rm <<< 3))
    (hz : ∀ k < 8, ¬ Z (l.regs.read rn + (l.regs.read rm <<< 3) + BitVec.ofNat 64 k))
    (runL : Core.Run HwS (InD DL) l f) (hrunF : f.status = .Running) :
    let v := l.mem.read64 (l.regs.read rn + (l.regs.read rm <<< 3))
    let l' : State := { l with pc := next, vregs := l.vregs.write rt (v.zeroExtend 128) }
    let r' : State := { r with pc := next, vregs := r.vregs.write rt (v.zeroExtend 128) }
    HwS l l' ∧ HwS r r' ∧ Core.Run HwS (InD DL) l' f := by
  obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp hdecL
  obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp hdecR
  have hcrL : l.mem.canRead (l.regs.read rn + (l.regs.read rm <<< 3)) 8 = true := by
    cases runL with
    | done hnot => exact absurd ⟨hpcL ▸ hDL, hrunL⟩ hnot
    | step _ hst rest =>
      have hlive := run_next_running rest hrunF
      have hinv := hwStep_inv_fetch (s := l) (fetchMem_of_loaded hloadL (hpcL ▸ hfL) hdL) (by intro h; cases h) hst
      exact canRead_of_ldrD_shl3_running hn hm (hinv ▸ hlive)
  have hcrR : r.mem.canRead (r.regs.read rn + (r.regs.read rm <<< 3)) 8 = true := by
    rw [← haddr, ← permEqZ_canRead hperm hz]; exact hcrL
  have hvEq : l.mem.read64 (l.regs.read rn + (l.regs.read rm <<< 3)) =
      r.mem.read64 (r.regs.read rn + (r.regs.read rm <<< 3)) := by
    rw [← haddr]; exact hmemZ.read64 hz
  have stL : HwS l { l with pc := next, vregs := l.vregs.write rt ((l.mem.read64 (l.regs.read rn + (l.regs.read rm <<< 3))).zeroExtend 128) } := by
    have := hwStep_of_fetch (s := l) hrunL (fetchMem_of_loaded hloadL (hpcL ▸ hfL) hdL) (by intro h; cases h)
    rw [exec_ldr_d_reg_lsl3 l rt hn hm hcrL] at this
    simpa [State.advancePC, setD, hpcL, hnext] using this
  have stR : HwS r { r with pc := next, vregs := r.vregs.write rt ((l.mem.read64 (l.regs.read rn + (l.regs.read rm <<< 3))).zeroExtend 128) } := by
    have := hwStep_of_fetch (s := r) hrunR (fetchMem_of_loaded hloadR (hpcR ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_ldr_d_reg_lsl3 r rt hn hm hcrR] at this
    simpa [State.advancePC, setD, hpcR, hnext, hvEq] using this
  exact ⟨stL, stR, run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) (.step ⟨hpcL ▸ hDL, hrunL⟩ stL (.refl _)) runL⟩

/-- Generic 1-step lockstep for `fmadd d0, d_n, d_m, d0` (never unfolds `fpFma64`!). -/
private theorem ls_fmadd {l r f : State} {pc next : Word} {rn rm : BitVec 5}
    (hpcL : l.pc = pc) (hpcR : r.pc = pc) (hnext : pc + 4#64 = next)
    (hDL : DL.mem pc) (hrunL : l.status = .Running) (hrunR : r.status = .Running)
    (hloadL : npApplyOrigCode.LoadedA l.mem) (hloadR : npApplyHookCode.LoadedA r.mem)
    (hdecL : (npApplyOrigCode.fetch pc).bind Arm64.decode = some (.fpDataProc3 1#2 false rm false 0#5 rn 0#5))
    (hdecR : (npApplyHookCode.fetch pc).bind Arm64.decode = some (.fpDataProc3 1#2 false rm false 0#5 rn 0#5))
    (h0 : l.readVReg64 0#5 = r.readVReg64 0#5)
    (hn : l.readVReg64 rn = r.readVReg64 rn)
    (hm : l.readVReg64 rm = r.readVReg64 rm)
    (runL : Core.Run HwS (InD DL) l f) :
    let v := fpFma64 (l.readVReg64 0#5) (l.readVReg64 rn) (l.readVReg64 rm)
    let fl := evalFp3OpFlags64 false false (l.readVReg64 rn) (l.readVReg64 rm) (l.readVReg64 0#5)
    let l' : State := { l with pc := next, vregs := l.vregs.write 0#5 (v.zeroExtend 128), fpsr := l.fpsr ||| fl }
    let r' : State := { r with pc := next, vregs := r.vregs.write 0#5 (v.zeroExtend 128), fpsr := r.fpsr ||| fl }
    HwS l l' ∧ HwS r r' ∧ Core.Run HwS (InD DL) l' f := by
  obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp hdecL
  obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp hdecR
  have stL : HwS l { l with pc := next,
      vregs := l.vregs.write 0#5 ((fpFma64 (l.readVReg64 0#5) (l.readVReg64 rn) (l.readVReg64 rm)).zeroExtend 128),
      fpsr := l.fpsr ||| evalFp3OpFlags64 false false (l.readVReg64 rn) (l.readVReg64 rm) (l.readVReg64 0#5) } := by
    have := hwStep_of_fetch (s := l) hrunL (fetchMem_of_loaded hloadL (hpcL ▸ hfL) hdL) (by intro h; cases h)
    rw [exec_fmadd64 l 0#5 rn rm 0#5] at this
    simpa [State.advancePC, State.orFpsr, setD, hpcL, hnext] using this
  have stR : HwS r { r with pc := next,
      vregs := r.vregs.write 0#5 ((fpFma64 (l.readVReg64 0#5) (l.readVReg64 rn) (l.readVReg64 rm)).zeroExtend 128),
      fpsr := r.fpsr ||| evalFp3OpFlags64 false false (l.readVReg64 rn) (l.readVReg64 rm) (l.readVReg64 0#5) } := by
    have := hwStep_of_fetch (s := r) hrunR (fetchMem_of_loaded hloadR (hpcR ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_fmadd64 r 0#5 rn rm 0#5] at this
    simpa [State.advancePC, State.orFpsr, setD, hpcR, hnext, h0, hn, hm] using this
  exact ⟨stL, stR, run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) (.step ⟨hpcL ▸ hDL, hrunL⟩ stL (.refl _)) runL⟩

/-- Lockstep ONE full iteration (`0x19eb1cc..0x19eb268`) of the original/hook scalar loop. -/
private theorem lockstep_one_iter {Z : Word → Prop} {l r f : State}
    (hr : LoopHeadRel Z l r) (runL : Core.Run HwS (InD DL) l f) (hrunF : f.status = .Running) :
    ∃ l' r', Core.Steps HwS (InD DL) l l' ∧ Core.Steps HwS (InD DR) r r' ∧
      Core.Run HwS (InD DL) l' f ∧
      ((l'.regs.read 8#5 = l.regs.read 8#5 + 1#64 ∧ l'.regs.read 22#5 = l.regs.read 22#5 ∧
        l.regs.read 22#5 ≠ l.regs.read 8#5 + 1#64 ∧ LoopHeadRel Z l' r') ∨
       ExitObs Z l' r') := by
  have dL := origLoop_dec; have dR := hookLoop_dec
  have rEq := hr.regsAgree
  have h8Eq : l.regs.read 8#5 = r.regs.read 8#5 := rEq 8#5 (by decide) (by decide) (by decide) (by decide)
  have h22Eq : l.regs.read 22#5 = r.regs.read 22#5 := rEq 22#5 (by decide) (by decide) (by decide) (by decide)
  -- 1cc: lsl x20, x8, #3
  let off := l.regs.read 8#5 <<< 3
  let l1 : State := { l with pc := 0x19eb1d0#64, regs := l.regs.write 20#5 off }
  let r1 : State := { r with pc := 0x19eb1d0#64, regs := r.regs.write 20#5 off }
  have stL0 : HwS l l1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dL.i1cc
    have := hwStep_of_fetch (s := l) hr.liveL (fetchMem_of_loaded hr.loadL (hr.pcL ▸ hf) hd) (by intro h; cases h)
    rw [exec_lsl3_64 l (by decide) (by decide)] at this
    simpa [l1, off, hr.pcL, State.advancePC, setR] using this
  have stR0 : HwS r r1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dR.i1cc
    have := hwStep_of_fetch (s := r) hr.liveR (fetchMem_of_loaded hr.loadRH (hr.pcR ▸ hf) hd) (by intro h; cases h)
    rw [exec_lsl3_64 r (by decide) (by decide)] at this
    simpa [r1, off, hr.pcR, h8Eq, State.advancePC, setR] using this
  -- 1d0: add x8, x8, #1
  let iNext := l.regs.read 8#5 + 1#64
  let l2 : State := { l1 with pc := 0x19eb1d4#64, regs := l1.regs.write 8#5 iNext }
  let r2 : State := { r1 with pc := 0x19eb1d4#64, regs := r1.regs.write 8#5 iNext }
  have stL1 : HwS l1 l2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dL.i1d0
    have := hwStep_of_fetch (s := l1) hr.liveL (fetchMem_of_loaded hr.loadL hf hd) (by intro h; cases h)
    rw [exec_add_imm64 l1 (by decide) (by decide) 1#12] at this
    simpa [l2, l1, iNext, State.advancePC, setR, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 20#5)] using this
  have stR1 : HwS r1 r2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dR.i1d0
    have := hwStep_of_fetch (s := r1) hr.liveR (fetchMem_of_loaded hr.loadRH hf hd) (by intro h; cases h)
    rw [exec_add_imm64 r1 (by decide) (by decide) 1#12] at this
    simpa [r2, r1, iNext, h8Eq, State.advancePC, setR, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 20#5)] using this
  -- 1d4: cmp x22, x8
  let ps := (AddWithCarry64 (l.regs.read 22#5) (~~~iNext) true).2
  let l3 : State := { l2 with pc := 0x19eb1d8#64, pstate := ps }
  let r3 : State := { r2 with pc := 0x19eb1d8#64, pstate := ps }
  have stL2 : HwS l2 l3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dL.i1d4
    have := hwStep_of_fetch (s := l2) hr.liveL (fetchMem_of_loaded hr.loadL hf hd) (by intro h; cases h)
    rw [exec_cmp_reg l2 (by decide) (by decide)] at this
    simpa [l3, l2, l1, ps, State.advancePC, State.setPState,
      read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 8#5),
      read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 20#5)] using this
  have stR2 : HwS r2 r3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dR.i1d4
    have := hwStep_of_fetch (s := r2) hr.liveR (fetchMem_of_loaded hr.loadRH hf hd) (by intro h; cases h)
    rw [exec_cmp_reg r2 (by decide) (by decide)] at this
    simpa [r3, r2, r1, ps, h22Eq, State.advancePC, State.setPState,
      read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 8#5),
      read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 20#5)] using this
  have sL3 : Core.Steps HwS (InD DL) l l3 :=
    .step ⟨memDL_of 0x19eb1cc#64 hr.pcL (by decide), hr.liveL⟩ stL0
    (.step ⟨memDL_of 0x19eb1d0#64 rfl (by decide), hr.liveL⟩ stL1
    (.step ⟨memDL_of 0x19eb1d4#64 rfl (by decide), hr.liveL⟩ stL2 (.refl _)))
  have sR3 : Core.Steps HwS (InD DR) r r3 :=
    .step ⟨memDR_of 0x19eb1cc#64 hr.pcR (by decide), hr.liveR⟩ stR0
    (.step ⟨memDR_of 0x19eb1d0#64 rfl (by decide), hr.liveR⟩ stR1
    (.step ⟨memDR_of 0x19eb1d4#64 rfl (by decide), hr.liveR⟩ stR2 (.refl _)))
  have runL3 := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) sL3 runL
  have r3Eq : ∀ j : BitVec 5, j ≠ 21#5 → j ≠ 23#5 → j ≠ 28#5 → l3.regs.read j = r3.regs.read j := by
    intro j h21 h23 h28
    by_cases h8 : j = 8#5
    · subst h8; simp [l3, r3, l2, r2]
    · by_cases h20 : j = 20#5
      · subst h20; simp [l3, r3, l2, r2, l1, r1, read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 8#5)]
      · simp [l3, r3, l2, r2, l1, r1, read_write_ne _ h8, read_write_ne _ h20, rEq j h20 h21 h23 h28]
  -- Helper: step to next state along `sL` / `sR`
  have stepL := fun {s s' : State} {a : Word} (ha : s.pc = a) (hD : DL.mem a) (hL : s.status = .Running)
      (hS : Core.Steps HwS (InD DL) l s) (hst : HwS s s') =>
    Core.Steps.trans hS (.step ⟨memDL_of a ha hD, hL⟩ hst (.refl _))
  have stepR := fun {s s' : State} {a : Word} (ha : s.pc = a) (hD : DR.mem a) (hR : s.status = .Running)
      (hS : Core.Steps HwS (InD DR) r s) (hst : HwS s s') =>
    Core.Steps.trans hS (.step ⟨memDR_of a ha hD, hR⟩ hst (.refl _))
  -- 1d8: ldr x21, [x2, x20]
  have ⟨stL3, stR3, runL4⟩ := ls_ldrX (Z := Z) (l := l3) (r := r3) (f := f) (pc := 0x19eb1d8#64) (next := 0x19eb1dc#64)
    (rt := 21#5) (rn := 2#5) (rm := 20#5) (by decide) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i1d8 dR.i1d8 hr.memZ hr.permEq
    (by rw [r3Eq 2#5 (by decide) (by decide) (by decide), r3Eq 20#5 (by decide) (by decide) (by decide)])
    (hr.avoidsZ l3 sL3 _ (by simp [tailDataAddr, l3])) runL3 hrunF
  let l4 : State := { l3 with pc := 0x19eb1dc#64, regs := l3.regs.write 21#5 (l3.mem.read64 (l3.regs.read 2#5 + l3.regs.read 20#5)) }
  let r4 : State := { r3 with pc := 0x19eb1dc#64, regs := r3.regs.write 21#5 (l3.mem.read64 (l3.regs.read 2#5 + l3.regs.read 20#5)) }
  have sL4 := stepL rfl (by decide) hr.liveL sL3 stL3
  have sR4 := stepR rfl (by decide) hr.liveR sR3 stR3
  -- 1dc: ldr x23, [x18, x20]
  have ⟨stL4, stR4, runL5⟩ := ls_ldrX (Z := Z) (l := l4) (r := r4) (f := f) (pc := 0x19eb1dc#64) (next := 0x19eb1e0#64)
    (rt := 23#5) (rn := 18#5) (rm := 20#5) (by decide) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i1dc dR.i1dc hr.memZ hr.permEq
    (by simp [l4, r4, read_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 21#5), read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 21#5),
      r3Eq 18#5 (by decide) (by decide) (by decide), r3Eq 20#5 (by decide) (by decide) (by decide)])
    (hr.avoidsZ l4 sL4 _ (by simp [tailDataAddr, l4])) runL4 hrunF
  let l5 : State := { l4 with pc := 0x19eb1e0#64, regs := l4.regs.write 23#5 (l4.mem.read64 (l4.regs.read 18#5 + l4.regs.read 20#5)) }
  let r5 : State := { r4 with pc := 0x19eb1e0#64, regs := r4.regs.write 23#5 (l4.mem.read64 (l4.regs.read 18#5 + l4.regs.read 20#5)) }
  have sL5 := stepL rfl (by decide) hr.liveL sL4 stL4
  have sR5 := stepR rfl (by decide) hr.liveR sR4 stR4
  have r5Eq : ∀ j : BitVec 5, j ≠ 28#5 → l5.regs.read j = r5.regs.read j := by
    intro j h28
    by_cases h23 : j = 23#5
    · subst h23; simp [l5, r5]
    · by_cases h21 : j = 21#5
      · subst h21; simp [l5, r5, l4, r4, read_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 23#5)]
      · simp [l5, r5, l4, r4, read_write_ne _ h23, read_write_ne _ h21, r3Eq j h21 h23 h28]
  -- 1e0: ldr d0, [x13, x20]
  have ⟨stL5, stR5, runL6⟩ := ls_ldrD (Z := Z) (l := l5) (r := r5) (f := f) (pc := 0x19eb1e0#64) (next := 0x19eb1e4#64)
    (rt := 0#5) (rn := 13#5) (rm := 20#5) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i1e0 dR.i1e0 hr.memZ hr.permEq
    (by rw [r5Eq 13#5 (by decide), r5Eq 20#5 (by decide)])
    (hr.avoidsZ l5 sL5 _ (by simp [tailDataAddr, l5])) runL5 hrunF
  let l6 : State := { l5 with pc := 0x19eb1e4#64, vregs := l5.vregs.write 0#5 ((l5.mem.read64 (l5.regs.read 13#5 + l5.regs.read 20#5)).zeroExtend 128) }
  let r6 : State := { r5 with pc := 0x19eb1e4#64, vregs := r5.vregs.write 0#5 ((l5.mem.read64 (l5.regs.read 13#5 + l5.regs.read 20#5)).zeroExtend 128) }
  have sL6 := stepL rfl (by decide) hr.liveL sL5 stL5
  have sR6 := stepR rfl (by decide) hr.liveR sR5 stR5
  -- 1e4: ldr d2, [x9, x20]
  have ⟨stL6, stR6, runL7⟩ := ls_ldrD (Z := Z) (l := l6) (r := r6) (f := f) (pc := 0x19eb1e4#64) (next := 0x19eb1e8#64)
    (rt := 2#5) (rn := 9#5) (rm := 20#5) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i1e4 dR.i1e4 hr.memZ hr.permEq
    (by simp [l6, r6, r5Eq 9#5 (by decide), r5Eq 20#5 (by decide)])
    (hr.avoidsZ l6 sL6 _ (by simp [tailDataAddr, l6])) runL6 hrunF
  let l7 : State := { l6 with pc := 0x19eb1e8#64, vregs := l6.vregs.write 2#5 ((l6.mem.read64 (l6.regs.read 9#5 + l6.regs.read 20#5)).zeroExtend 128) }
  let r7 : State := { r6 with pc := 0x19eb1e8#64, vregs := r6.vregs.write 2#5 ((l6.mem.read64 (l6.regs.read 9#5 + l6.regs.read 20#5)).zeroExtend 128) }
  have sL7 := stepL rfl (by decide) hr.liveL sL6 stL6
  have sR7 := stepR rfl (by decide) hr.liveR sR6 stR6
  -- 1e8: ldr d1, [x19, x21, lsl #3]
  have ⟨stL7, stR7, runL8⟩ := ls_ldrD_shl3 (Z := Z) (l := l7) (r := r7) (f := f) (pc := 0x19eb1e8#64) (next := 0x19eb1ec#64)
    (rt := 1#5) (rn := 19#5) (rm := 21#5) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i1e8 dR.i1e8 hr.memZ hr.permEq
    (by simp [l7, r7, l6, r6, r5Eq 19#5 (by decide), r5Eq 21#5 (by decide)])
    (hr.avoidsZ l7 sL7 _ (by simp [tailDataAddr, l7])) runL7 hrunF
  let l8 : State := { l7 with pc := 0x19eb1ec#64, vregs := l7.vregs.write 1#5 ((l7.mem.read64 (l7.regs.read 19#5 + (l7.regs.read 21#5 <<< 3))).zeroExtend 128) }
  let r8 : State := { r7 with pc := 0x19eb1ec#64, vregs := r7.vregs.write 1#5 ((l7.mem.read64 (l7.regs.read 19#5 + (l7.regs.read 21#5 <<< 3))).zeroExtend 128) }
  have sL8 := stepL rfl (by decide) hr.liveL sL7 stL7
  have sR8 := stepR rfl (by decide) hr.liveR sR7 stR7
  -- 1ec: ldr x21, [x4, x20]
  have ⟨stL8, stR8, runL9⟩ := ls_ldrX (Z := Z) (l := l8) (r := r8) (f := f) (pc := 0x19eb1ec#64) (next := 0x19eb1f0#64)
    (rt := 21#5) (rn := 4#5) (rm := 20#5) (by decide) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i1ec dR.i1ec hr.memZ hr.permEq
    (by simp [l8, r8, l7, r7, l6, r6, r5Eq 4#5 (by decide), r5Eq 20#5 (by decide)])
    (hr.avoidsZ l8 sL8 _ (by simp [tailDataAddr, l8])) runL8 hrunF
  let l9 : State := { l8 with pc := 0x19eb1f0#64, regs := l8.regs.write 21#5 (l8.mem.read64 (l8.regs.read 4#5 + l8.regs.read 20#5)) }
  let r9 : State := { r8 with pc := 0x19eb1f0#64, regs := r8.regs.write 21#5 (l8.mem.read64 (l8.regs.read 4#5 + l8.regs.read 20#5)) }
  have sL9 := stepL rfl (by decide) hr.liveL sL8 stL8
  have sR9 := stepR rfl (by decide) hr.liveR sR8 stR8
  have r9Eq : ∀ j : BitVec 5, j ≠ 28#5 → l9.regs.read j = r9.regs.read j := by
    intro j h28
    by_cases h21 : j = 21#5
    · subst h21; simp [l9, r9]
    · simp [l9, r9, l8, r8, l7, r7, l6, r6, read_write_ne _ h21, r5Eq j h28]
  -- 1f0: ldr d3, [x19, x23, lsl #3]
  have ⟨stL9, stR9, runL10⟩ := ls_ldrD_shl3 (Z := Z) (l := l9) (r := r9) (f := f) (pc := 0x19eb1f0#64) (next := 0x19eb1f4#64)
    (rt := 3#5) (rn := 19#5) (rm := 23#5) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i1f0 dR.i1f0 hr.memZ hr.permEq
    (by rw [r9Eq 19#5 (by decide), r9Eq 23#5 (by decide)])
    (hr.avoidsZ l9 sL9 _ (by simp [tailDataAddr, l9])) runL9 hrunF
  let l10 : State := { l9 with pc := 0x19eb1f4#64, vregs := l9.vregs.write 3#5 ((l9.mem.read64 (l9.regs.read 19#5 + (l9.regs.read 23#5 <<< 3))).zeroExtend 128) }
  let r10 : State := { r9 with pc := 0x19eb1f4#64, vregs := r9.vregs.write 3#5 ((l9.mem.read64 (l9.regs.read 19#5 + (l9.regs.read 23#5 <<< 3))).zeroExtend 128) }
  have sL10 := stepL rfl (by decide) hr.liveL sL9 stL9
  have sR10 := stepR rfl (by decide) hr.liveR sR9 stR9
  -- 1f4: ldr x23, [x3, x20]
  have ⟨stL10, stR10, runL11⟩ := ls_ldrX (Z := Z) (l := l10) (r := r10) (f := f) (pc := 0x19eb1f4#64) (next := 0x19eb1f8#64)
    (rt := 23#5) (rn := 3#5) (rm := 20#5) (by decide) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i1f4 dR.i1f4 hr.memZ hr.permEq
    (by simp [l10, r10, r9Eq 3#5 (by decide), r9Eq 20#5 (by decide)])
    (hr.avoidsZ l10 sL10 _ (by simp [tailDataAddr, l10])) runL10 hrunF
  let l11 : State := { l10 with pc := 0x19eb1f8#64, regs := l10.regs.write 23#5 (l10.mem.read64 (l10.regs.read 3#5 + l10.regs.read 20#5)) }
  let r11 : State := { r10 with pc := 0x19eb1f8#64, regs := r10.regs.write 23#5 (l10.mem.read64 (l10.regs.read 3#5 + l10.regs.read 20#5)) }
  have sL11 := stepL rfl (by decide) hr.liveL sL10 stL10
  have sR11 := stepR rfl (by decide) hr.liveR sR10 stR10
  have r11Eq : ∀ j : BitVec 5, j ≠ 28#5 → l11.regs.read j = r11.regs.read j := by
    intro j h28
    by_cases h23 : j = 23#5
    · subst h23; simp [l11, r11]
    · simp [l11, r11, l10, r10, read_write_ne _ h23, r9Eq j h28]
  -- 1f8: fmul d0, d0, d1
  have hd0_11 : l11.readVReg64 0#5 = r11.readVReg64 0#5 := by
    simp only [State.readVReg64, State.readVReg128, l11, r11, l10, r10, l9, r9, l8, r8, l7, r7, l6, r6,
      vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5),
      vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5),
      vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5), vread64_write_eq]
  have hd1_11 : l11.readVReg64 1#5 = r11.readVReg64 1#5 := by
    simp only [State.readVReg64, State.readVReg128, l11, r11, l10, r10, l9, r9, l8, r8,
      vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5), vread64_write_eq]
  let v1f8 := fpMul64 (l11.readVReg64 0#5) (l11.readVReg64 1#5)
  let fl1f8 := evalFp2OpFlags64 0#4 (l11.readVReg64 0#5) (l11.readVReg64 1#5)
  let l12 : State := { l11 with pc := 0x19eb1fc#64, vregs := l11.vregs.write 0#5 (v1f8.zeroExtend 128), fpsr := l11.fpsr ||| fl1f8 }
  let r12 : State := { r11 with pc := 0x19eb1fc#64, vregs := r11.vregs.write 0#5 (v1f8.zeroExtend 128), fpsr := r11.fpsr ||| fl1f8 }
  have stL11 : HwS l11 l12 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dL.i1f8
    have := hwStep_of_fetch (s := l11) hr.liveL (fetchMem_of_loaded hr.loadL hf hd) (by intro h; cases h)
    rw [exec_fmul64 l11 0#5 0#5 1#5] at this
    simpa [l12, v1f8, fl1f8, State.advancePC, State.orFpsr, setD] using this
  have stR11 : HwS r11 r12 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dR.i1f8
    have := hwStep_of_fetch (s := r11) hr.liveR (fetchMem_of_loaded hr.loadRH hf hd) (by intro h; cases h)
    rw [exec_fmul64 r11 0#5 0#5 1#5] at this
    simpa [r12, v1f8, fl1f8, hd0_11, hd1_11, State.advancePC, State.orFpsr, setD] using this
  have sL12 := stepL rfl (by decide) hr.liveL sL11 stL11
  have sR12 := stepR rfl (by decide) hr.liveR sR11 stR11
  have runL12 := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) (.step ⟨memDL_of 0x19eb1f8#64 rfl (by decide), hr.liveL⟩ stL11 (.refl _)) runL11
  -- 1fc: ldr d1, [x11, x20]
  have ⟨stL12, stR12, runL13⟩ := ls_ldrD (Z := Z) (l := l12) (r := r12) (f := f) (pc := 0x19eb1fc#64) (next := 0x19eb200#64)
    (rt := 1#5) (rn := 11#5) (rm := 20#5) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i1fc dR.i1fc hr.memZ hr.permEq
    (by simp [l12, r12, r11Eq 11#5 (by decide), r11Eq 20#5 (by decide)])
    (hr.avoidsZ l12 sL12 _ (by simp [tailDataAddr, l12])) runL12 hrunF
  let l13 : State := { l12 with pc := 0x19eb200#64, vregs := l12.vregs.write 1#5 ((l12.mem.read64 (l12.regs.read 11#5 + l12.regs.read 20#5)).zeroExtend 128) }
  let r13 : State := { r12 with pc := 0x19eb200#64, vregs := r12.vregs.write 1#5 ((l12.mem.read64 (l12.regs.read 11#5 + l12.regs.read 20#5)).zeroExtend 128) }
  have sL13 := stepL rfl (by decide) hr.liveL sL12 stL12
  have sR13 := stepR rfl (by decide) hr.liveR sR12 stR12
  -- 200: ldr d4, [x19, x21, lsl #3]
  have ⟨stL13, stR13, runL14⟩ := ls_ldrD_shl3 (Z := Z) (l := l13) (r := r13) (f := f) (pc := 0x19eb200#64) (next := 0x19eb204#64)
    (rt := 4#5) (rn := 19#5) (rm := 21#5) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i200 dR.i200 hr.memZ hr.permEq
    (by simp [l13, r13, l12, r12, r11Eq 19#5 (by decide), r11Eq 21#5 (by decide)])
    (hr.avoidsZ l13 sL13 _ (by simp [tailDataAddr, l13])) runL13 hrunF
  let l14 : State := { l13 with pc := 0x19eb204#64, vregs := l13.vregs.write 4#5 ((l13.mem.read64 (l13.regs.read 19#5 + (l13.regs.read 21#5 <<< 3))).zeroExtend 128) }
  let r14 : State := { r13 with pc := 0x19eb204#64, vregs := r13.vregs.write 4#5 ((l13.mem.read64 (l13.regs.read 19#5 + (l13.regs.read 21#5 <<< 3))).zeroExtend 128) }
  have sL14 := stepL rfl (by decide) hr.liveL sL13 stL13
  have sR14 := stepR rfl (by decide) hr.liveR sR13 stR13
  -- 204: ldr x21, [x1, x20]
  have ⟨stL14, stR14, runL15⟩ := ls_ldrX (Z := Z) (l := l14) (r := r14) (f := f) (pc := 0x19eb204#64) (next := 0x19eb208#64)
    (rt := 21#5) (rn := 1#5) (rm := 20#5) (by decide) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i204 dR.i204 hr.memZ hr.permEq
    (by simp [l14, r14, l13, r13, l12, r12, r11Eq 1#5 (by decide), r11Eq 20#5 (by decide)])
    (hr.avoidsZ l14 sL14 _ (by simp [tailDataAddr, l14])) runL14 hrunF
  let l15 : State := { l14 with pc := 0x19eb208#64, regs := l14.regs.write 21#5 (l14.mem.read64 (l14.regs.read 1#5 + l14.regs.read 20#5)) }
  let r15 : State := { r14 with pc := 0x19eb208#64, regs := r14.regs.write 21#5 (l14.mem.read64 (l14.regs.read 1#5 + l14.regs.read 20#5)) }
  have sL15 := stepL rfl (by decide) hr.liveL sL14 stL14
  have sR15 := stepR rfl (by decide) hr.liveR sR14 stR14
  have r15Eq : ∀ j : BitVec 5, j ≠ 28#5 → l15.regs.read j = r15.regs.read j := by
    intro j h28
    by_cases h21 : j = 21#5
    · subst h21; simp [l15, r15]
    · simp [l15, r15, l14, r14, l13, r13, l12, r12, read_write_ne _ h21, r11Eq j h28]
  -- 208: fmadd d0, d2, d3, d0
  have ⟨stL15, stR15, runL16⟩ := ls_fmadd (l := l15) (r := r15) (f := f) (pc := 0x19eb208#64) (next := 0x19eb20c#64)
    (rn := 2#5) (rm := 3#5) rfl rfl rfl (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i208 dR.i208
    (by simp only [State.readVReg64, State.readVReg128, l15, r15, l14, r14, l13, r13, l12, r12,
      vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 4#5),
      vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, l15, r15, l14, r14, l13, r13, l12, r12, l11, r11, l10, r10, l9, r9, l8, r8, l7, r7,
      vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 4#5),
      vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5),
      vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 0#5),
      vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, l15, r15, l14, r14, l13, r13, l12, r12, l11, r11, l10, r10,
      vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 4#5),
      vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 1#5),
      vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 0#5), vread64_write_eq])
    runL15
  let l16 : State := { l15 with pc := 0x19eb20c#64, vregs := l15.vregs.write 0#5 ((fpFma64 (l15.readVReg64 0#5) (l15.readVReg64 2#5) (l15.readVReg64 3#5)).zeroExtend 128), fpsr := l15.fpsr ||| evalFp3OpFlags64 false false (l15.readVReg64 2#5) (l15.readVReg64 3#5) (l15.readVReg64 0#5) }
  let r16 : State := { r15 with pc := 0x19eb20c#64, vregs := r15.vregs.write 0#5 ((fpFma64 (l15.readVReg64 0#5) (l15.readVReg64 2#5) (l15.readVReg64 3#5)).zeroExtend 128), fpsr := r15.fpsr ||| evalFp3OpFlags64 false false (l15.readVReg64 2#5) (l15.readVReg64 3#5) (l15.readVReg64 0#5) }
  have sL16 := stepL rfl (by decide) hr.liveL sL15 stL15
  have sR16 := stepR rfl (by decide) hr.liveR sR15 stR15
  -- 20c: ldr d2, [x10, x20]
  have ⟨stL16, stR16, runL17⟩ := ls_ldrD (Z := Z) (l := l16) (r := r16) (f := f) (pc := 0x19eb20c#64) (next := 0x19eb210#64)
    (rt := 2#5) (rn := 10#5) (rm := 20#5) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i20c dR.i20c hr.memZ hr.permEq
    (by simp [l16, r16, r15Eq 10#5 (by decide), r15Eq 20#5 (by decide)])
    (hr.avoidsZ l16 sL16 _ (by simp [tailDataAddr, l16])) runL16 hrunF
  let l17 : State := { l16 with pc := 0x19eb210#64, vregs := l16.vregs.write 2#5 ((l16.mem.read64 (l16.regs.read 10#5 + l16.regs.read 20#5)).zeroExtend 128) }
  let r17 : State := { r16 with pc := 0x19eb210#64, vregs := r16.vregs.write 2#5 ((l16.mem.read64 (l16.regs.read 10#5 + l16.regs.read 20#5)).zeroExtend 128) }
  have sL17 := stepL rfl (by decide) hr.liveL sL16 stL16
  have sR17 := stepR rfl (by decide) hr.liveR sR16 stR16
  -- 210: ldr d3, [x15, x20]
  have ⟨stL17, stR17, runL18⟩ := ls_ldrD (Z := Z) (l := l17) (r := r17) (f := f) (pc := 0x19eb210#64) (next := 0x19eb214#64)
    (rt := 3#5) (rn := 15#5) (rm := 20#5) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i210 dR.i210 hr.memZ hr.permEq
    (by simp [l17, r17, l16, r16, r15Eq 15#5 (by decide), r15Eq 20#5 (by decide)])
    (hr.avoidsZ l17 sL17 _ (by simp [tailDataAddr, l17])) runL17 hrunF
  let l18 : State := { l17 with pc := 0x19eb214#64, vregs := l17.vregs.write 3#5 ((l17.mem.read64 (l17.regs.read 15#5 + l17.regs.read 20#5)).zeroExtend 128) }
  let r18 : State := { r17 with pc := 0x19eb214#64, vregs := r17.vregs.write 3#5 ((l17.mem.read64 (l17.regs.read 15#5 + l17.regs.read 20#5)).zeroExtend 128) }
  have sL18 := stepL rfl (by decide) hr.liveL sL17 stL17
  have sR18 := stepR rfl (by decide) hr.liveR sR17 stR17
  -- 214: fmadd d0, d1, d4, d0
  have ⟨stL18, stR18, runL19⟩ := ls_fmadd (l := l18) (r := r18) (f := f) (pc := 0x19eb214#64) (next := 0x19eb218#64)
    (rn := 1#5) (rm := 4#5) rfl rfl rfl (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i214 dR.i214
    (by simp only [State.readVReg64, State.readVReg128, l18, r18, l17, r17, l16, r16,
      vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5),
      vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, l18, r18, l17, r17, l16, r16, l15, r15, l14, r14, l13, r13,
      vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5),
      vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5),
      vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 0#5),
      vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 4#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, l18, r18, l17, r17, l16, r16, l15, r15, l14, r14,
      vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 3#5),
      vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 2#5),
      vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 0#5), vread64_write_eq])
    runL18
  let l19 : State := { l18 with pc := 0x19eb218#64, vregs := l18.vregs.write 0#5 ((fpFma64 (l18.readVReg64 0#5) (l18.readVReg64 1#5) (l18.readVReg64 4#5)).zeroExtend 128), fpsr := l18.fpsr ||| evalFp3OpFlags64 false false (l18.readVReg64 1#5) (l18.readVReg64 4#5) (l18.readVReg64 0#5) }
  let r19 : State := { r18 with pc := 0x19eb218#64, vregs := r18.vregs.write 0#5 ((fpFma64 (l18.readVReg64 0#5) (l18.readVReg64 1#5) (l18.readVReg64 4#5)).zeroExtend 128), fpsr := r18.fpsr ||| evalFp3OpFlags64 false false (l18.readVReg64 1#5) (l18.readVReg64 4#5) (l18.readVReg64 0#5) }
  have sL19 := stepL rfl (by decide) hr.liveL sL18 stL18
  have sR19 := stepR rfl (by decide) hr.liveR sR18 stR18
  -- 218: ldr d1, [x19, x21, lsl #3]
  have ⟨stL19, stR19, runL20⟩ := ls_ldrD_shl3 (Z := Z) (l := l19) (r := r19) (f := f) (pc := 0x19eb218#64) (next := 0x19eb21c#64)
    (rt := 1#5) (rn := 19#5) (rm := 21#5) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i218 dR.i218 hr.memZ hr.permEq
    (by simp [l19, r19, l18, r18, l17, r17, l16, r16, r15Eq 19#5 (by decide), r15Eq 21#5 (by decide)])
    (hr.avoidsZ l19 sL19 _ (by simp [tailDataAddr, l19])) runL19 hrunF
  let l20 : State := { l19 with pc := 0x19eb21c#64, vregs := l19.vregs.write 1#5 ((l19.mem.read64 (l19.regs.read 19#5 + (l19.regs.read 21#5 <<< 3))).zeroExtend 128) }
  let r20 : State := { r19 with pc := 0x19eb21c#64, vregs := r19.vregs.write 1#5 ((l19.mem.read64 (l19.regs.read 19#5 + (l19.regs.read 21#5 <<< 3))).zeroExtend 128) }
  have sL20 := stepL rfl (by decide) hr.liveL sL19 stL19
  have sR20 := stepR rfl (by decide) hr.liveR sR19 stR19
  -- 21c: ldr x21, [x6, x20]
  have ⟨stL20, stR20, runL21⟩ := ls_ldrX (Z := Z) (l := l20) (r := r20) (f := f) (pc := 0x19eb21c#64) (next := 0x19eb220#64)
    (rt := 21#5) (rn := 6#5) (rm := 20#5) (by decide) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i21c dR.i21c hr.memZ hr.permEq
    (by simp [l20, r20, l19, r19, l18, r18, l17, r17, l16, r16, r15Eq 6#5 (by decide), r15Eq 20#5 (by decide)])
    (hr.avoidsZ l20 sL20 _ (by simp [tailDataAddr, l20])) runL20 hrunF
  let l21 : State := { l20 with pc := 0x19eb220#64, regs := l20.regs.write 21#5 (l20.mem.read64 (l20.regs.read 6#5 + l20.regs.read 20#5)) }
  let r21 : State := { r20 with pc := 0x19eb220#64, regs := r20.regs.write 21#5 (l20.mem.read64 (l20.regs.read 6#5 + l20.regs.read 20#5)) }
  have sL21 := stepL rfl (by decide) hr.liveL sL20 stL20
  have sR21 := stepR rfl (by decide) hr.liveR sR20 stR20
  have r21Eq : ∀ j : BitVec 5, j ≠ 28#5 → l21.regs.read j = r21.regs.read j := by
    intro j h28
    by_cases h21 : j = 21#5
    · subst h21; simp [l21, r21]
    · simp [l21, r21, l20, r20, l19, r19, l18, r18, l17, r17, l16, r16, read_write_ne _ h21, r15Eq j h28]
  -- 220: fmadd d0, d2, d1, d0
  have ⟨stL21, stR21, runL22⟩ := ls_fmadd (l := l21) (r := r21) (f := f) (pc := 0x19eb220#64) (next := 0x19eb224#64)
    (rn := 2#5) (rm := 1#5) rfl rfl rfl (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i220 dR.i220
    (by simp only [State.readVReg64, State.readVReg128, l21, r21, l20, r20, l19, r19,
      vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, l21, r21, l20, r20, l19, r19, l18, r18, l17, r17,
      vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5),
      vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 0#5),
      vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, l21, r21, l20, r20, vread64_write_eq])
    runL21
  let l22 : State := { l21 with pc := 0x19eb224#64, vregs := l21.vregs.write 0#5 ((fpFma64 (l21.readVReg64 0#5) (l21.readVReg64 2#5) (l21.readVReg64 1#5)).zeroExtend 128), fpsr := l21.fpsr ||| evalFp3OpFlags64 false false (l21.readVReg64 2#5) (l21.readVReg64 1#5) (l21.readVReg64 0#5) }
  let r22 : State := { r21 with pc := 0x19eb224#64, vregs := r21.vregs.write 0#5 ((fpFma64 (l21.readVReg64 0#5) (l21.readVReg64 2#5) (l21.readVReg64 1#5)).zeroExtend 128), fpsr := r21.fpsr ||| evalFp3OpFlags64 false false (l21.readVReg64 2#5) (l21.readVReg64 1#5) (l21.readVReg64 0#5) }
  have sL22 := stepL rfl (by decide) hr.liveL sL21 stL21
  have sR22 := stepR rfl (by decide) hr.liveR sR21 stR21
  -- 224: ldr d1, [x19, x20]
  have ⟨stL22, stR22, runL23⟩ := ls_ldrD (Z := Z) (l := l22) (r := r22) (f := f) (pc := 0x19eb224#64) (next := 0x19eb228#64)
    (rt := 1#5) (rn := 19#5) (rm := 20#5) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i224 dR.i224 hr.memZ hr.permEq
    (by simp [l22, r22, r21Eq 19#5 (by decide), r21Eq 20#5 (by decide)])
    (hr.avoidsZ l22 sL22 _ (by simp [tailDataAddr, l22])) runL22 hrunF
  let l23 : State := { l22 with pc := 0x19eb228#64, vregs := l22.vregs.write 1#5 ((l22.mem.read64 (l22.regs.read 19#5 + l22.regs.read 20#5)).zeroExtend 128) }
  let r23 : State := { r22 with pc := 0x19eb228#64, vregs := r22.vregs.write 1#5 ((l22.mem.read64 (l22.regs.read 19#5 + l22.regs.read 20#5)).zeroExtend 128) }
  have sL23 := stepL rfl (by decide) hr.liveL sL22 stL22
  have sR23 := stepR rfl (by decide) hr.liveR sR22 stR22
  -- 228: ldr d2, [x19, x21, lsl #3]
  have ⟨stL23, stR23, runL24⟩ := ls_ldrD_shl3 (Z := Z) (l := l23) (r := r23) (f := f) (pc := 0x19eb228#64) (next := 0x19eb22c#64)
    (rt := 2#5) (rn := 19#5) (rm := 21#5) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i228 dR.i228 hr.memZ hr.permEq
    (by simp [l23, r23, l22, r22, r21Eq 19#5 (by decide), r21Eq 21#5 (by decide)])
    (hr.avoidsZ l23 sL23 _ (by simp [tailDataAddr, l23])) runL23 hrunF
  let l24 : State := { l23 with pc := 0x19eb22c#64, vregs := l23.vregs.write 2#5 ((l23.mem.read64 (l23.regs.read 19#5 + (l23.regs.read 21#5 <<< 3))).zeroExtend 128) }
  let r24 : State := { r23 with pc := 0x19eb22c#64, vregs := r23.vregs.write 2#5 ((l23.mem.read64 (l23.regs.read 19#5 + (l23.regs.read 21#5 <<< 3))).zeroExtend 128) }
  have sL24 := stepL rfl (by decide) hr.liveL sL23 stL23
  have sR24 := stepR rfl (by decide) hr.liveR sR23 stR23
  -- 22c: ldr x21, [x5, x20]
  have ⟨stL24, stR24, runL25⟩ := ls_ldrX (Z := Z) (l := l24) (r := r24) (f := f) (pc := 0x19eb22c#64) (next := 0x19eb230#64)
    (rt := 21#5) (rn := 5#5) (rm := 20#5) (by decide) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i22c dR.i22c hr.memZ hr.permEq
    (by simp [l24, r24, l23, r23, l22, r22, r21Eq 5#5 (by decide), r21Eq 20#5 (by decide)])
    (hr.avoidsZ l24 sL24 _ (by simp [tailDataAddr, l24])) runL24 hrunF
  let l25 : State := { l24 with pc := 0x19eb230#64, regs := l24.regs.write 21#5 (l24.mem.read64 (l24.regs.read 5#5 + l24.regs.read 20#5)) }
  let r25 : State := { r24 with pc := 0x19eb230#64, regs := r24.regs.write 21#5 (l24.mem.read64 (l24.regs.read 5#5 + l24.regs.read 20#5)) }
  have sL25 := stepL rfl (by decide) hr.liveL sL24 stL24
  have sR25 := stepR rfl (by decide) hr.liveR sR24 stR24
  have r25Eq : ∀ j : BitVec 5, j ≠ 28#5 → l25.regs.read j = r25.regs.read j := by
    intro j h28
    by_cases h21 : j = 21#5
    · subst h21; simp [l25, r25]
    · simp [l25, r25, l24, r24, l23, r23, l22, r22, read_write_ne _ h21, r21Eq j h28]
  -- 230: fmadd d0, d3, d1, d0
  have ⟨stL25, stR25, runL26⟩ := ls_fmadd (l := l25) (r := r25) (f := f) (pc := 0x19eb230#64) (next := 0x19eb234#64)
    (rn := 3#5) (rm := 1#5) rfl rfl rfl (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i230 dR.i230
    (by simp only [State.readVReg64, State.readVReg128, l25, r25, l24, r24, l23, r23, l22, r22,
      vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5),
      vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, l25, r25, l24, r24, l23, r23, l22, r22, l21, r21, l20, r20, l19, r19, l18, r18,
      vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 2#5),
      vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 1#5),
      vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 0#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, l25, r25, l24, r24, l23, r23,
      vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5), vread64_write_eq])
    runL25
  let l26 : State := { l25 with pc := 0x19eb234#64, vregs := l25.vregs.write 0#5 ((fpFma64 (l25.readVReg64 0#5) (l25.readVReg64 3#5) (l25.readVReg64 1#5)).zeroExtend 128), fpsr := l25.fpsr ||| evalFp3OpFlags64 false false (l25.readVReg64 3#5) (l25.readVReg64 1#5) (l25.readVReg64 0#5) }
  let r26 : State := { r25 with pc := 0x19eb234#64, vregs := r25.vregs.write 0#5 ((fpFma64 (l25.readVReg64 0#5) (l25.readVReg64 3#5) (l25.readVReg64 1#5)).zeroExtend 128), fpsr := r25.fpsr ||| evalFp3OpFlags64 false false (l25.readVReg64 3#5) (l25.readVReg64 1#5) (l25.readVReg64 0#5) }
  have sL26 := stepL rfl (by decide) hr.liveL sL25 stL25
  have sR26 := stepR rfl (by decide) hr.liveR sR25 stR25
  -- 234: ldr d1, [x12, x20]
  have ⟨stL26, stR26, runL27⟩ := ls_ldrD (Z := Z) (l := l26) (r := r26) (f := f) (pc := 0x19eb234#64) (next := 0x19eb238#64)
    (rt := 1#5) (rn := 12#5) (rm := 20#5) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i234 dR.i234 hr.memZ hr.permEq
    (by simp [l26, r26, r25Eq 12#5 (by decide), r25Eq 20#5 (by decide)])
    (hr.avoidsZ l26 sL26 _ (by simp [tailDataAddr, l26])) runL26 hrunF
  let l27 : State := { l26 with pc := 0x19eb238#64, vregs := l26.vregs.write 1#5 ((l26.mem.read64 (l26.regs.read 12#5 + l26.regs.read 20#5)).zeroExtend 128) }
  let r27 : State := { r26 with pc := 0x19eb238#64, vregs := r26.vregs.write 1#5 ((l26.mem.read64 (l26.regs.read 12#5 + l26.regs.read 20#5)).zeroExtend 128) }
  have sL27 := stepL rfl (by decide) hr.liveL sL26 stL26
  have sR27 := stepR rfl (by decide) hr.liveR sR26 stR26
  -- 238: ldr d3, [x19, x23, lsl #3]
  have ⟨stL27, stR27, runL28⟩ := ls_ldrD_shl3 (Z := Z) (l := l27) (r := r27) (f := f) (pc := 0x19eb238#64) (next := 0x19eb23c#64)
    (rt := 3#5) (rn := 19#5) (rm := 23#5) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i238 dR.i238 hr.memZ hr.permEq
    (by simp [l27, r27, l26, r26, r25Eq 19#5 (by decide), r25Eq 23#5 (by decide)])
    (hr.avoidsZ l27 sL27 _ (by simp [tailDataAddr, l27])) runL27 hrunF
  let l28 : State := { l27 with pc := 0x19eb23c#64, vregs := l27.vregs.write 3#5 ((l27.mem.read64 (l27.regs.read 19#5 + (l27.regs.read 23#5 <<< 3))).zeroExtend 128) }
  let r28 : State := { r27 with pc := 0x19eb23c#64, vregs := r27.vregs.write 3#5 ((l27.mem.read64 (l27.regs.read 19#5 + (l27.regs.read 23#5 <<< 3))).zeroExtend 128) }
  have sL28 := stepL rfl (by decide) hr.liveL sL27 stL27
  have sR28 := stepR rfl (by decide) hr.liveR sR27 stR27
  -- 23c: ldr d4, [x19, x21, lsl #3]
  have ⟨stL28, stR28, runL29⟩ := ls_ldrD_shl3 (Z := Z) (l := l28) (r := r28) (f := f) (pc := 0x19eb23c#64) (next := 0x19eb240#64)
    (rt := 4#5) (rn := 19#5) (rm := 21#5) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i23c dR.i23c hr.memZ hr.permEq
    (by simp [l28, r28, l27, r27, l26, r26, r25Eq 19#5 (by decide), r25Eq 21#5 (by decide)])
    (hr.avoidsZ l28 sL28 _ (by simp [tailDataAddr, l28])) runL28 hrunF
  let l29 : State := { l28 with pc := 0x19eb240#64, vregs := l28.vregs.write 4#5 ((l28.mem.read64 (l28.regs.read 19#5 + (l28.regs.read 21#5 <<< 3))).zeroExtend 128) }
  let r29 : State := { r28 with pc := 0x19eb240#64, vregs := r28.vregs.write 4#5 ((l28.mem.read64 (l28.regs.read 19#5 + (l28.regs.read 21#5 <<< 3))).zeroExtend 128) }
  have sL29 := stepL rfl (by decide) hr.liveL sL28 stL28
  have sR29 := stepR rfl (by decide) hr.liveR sR28 stR28
  -- 240: ldr x21, [x7, x20]
  have ⟨stL29, stR29, runL30⟩ := ls_ldrX (Z := Z) (l := l29) (r := r29) (f := f) (pc := 0x19eb240#64) (next := 0x19eb244#64)
    (rt := 21#5) (rn := 7#5) (rm := 20#5) (by decide) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i240 dR.i240 hr.memZ hr.permEq
    (by simp [l29, r29, l28, r28, l27, r27, l26, r26, r25Eq 7#5 (by decide), r25Eq 20#5 (by decide)])
    (hr.avoidsZ l29 sL29 _ (by simp [tailDataAddr, l29])) runL29 hrunF
  let l30 : State := { l29 with pc := 0x19eb244#64, regs := l29.regs.write 21#5 (l29.mem.read64 (l29.regs.read 7#5 + l29.regs.read 20#5)) }
  let r30 : State := { r29 with pc := 0x19eb244#64, regs := r29.regs.write 21#5 (l29.mem.read64 (l29.regs.read 7#5 + l29.regs.read 20#5)) }
  have sL30 := stepL rfl (by decide) hr.liveL sL29 stL29
  have sR30 := stepR rfl (by decide) hr.liveR sR29 stR29
  have r30Eq : ∀ j : BitVec 5, j ≠ 28#5 → l30.regs.read j = r30.regs.read j := by
    intro j h28
    by_cases h21 : j = 21#5
    · subst h21; simp [l30, r30]
    · simp [l30, r30, l29, r29, l28, r28, l27, r27, l26, r26, read_write_ne _ h21, r25Eq j h28]
  -- 244: fmadd d0, d1, d2, d0
  have ⟨stL30, stR30, runL31⟩ := ls_fmadd (l := l30) (r := r30) (f := f) (pc := 0x19eb244#64) (next := 0x19eb248#64)
    (rn := 1#5) (rm := 2#5) rfl rfl rfl (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i244 dR.i244
    (by simp only [State.readVReg64, State.readVReg128, l30, r30, l29, r29, l28, r28, l27, r27, l26, r26,
      vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 4#5),
      vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5),
      vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, l30, r30, l29, r29, l28, r28, l27, r27,
      vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 4#5),
      vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, l30, r30, l29, r29, l28, r28, l27, r27, l26, r26, l25, r25, l24, r24,
      vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 4#5),
      vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5),
      vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5),
      vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 0#5), vread64_write_eq])
    runL30
  let l31 : State := { l30 with pc := 0x19eb248#64, vregs := l30.vregs.write 0#5 ((fpFma64 (l30.readVReg64 0#5) (l30.readVReg64 1#5) (l30.readVReg64 2#5)).zeroExtend 128), fpsr := l30.fpsr ||| evalFp3OpFlags64 false false (l30.readVReg64 1#5) (l30.readVReg64 2#5) (l30.readVReg64 0#5) }
  let r31 : State := { r30 with pc := 0x19eb248#64, vregs := r30.vregs.write 0#5 ((fpFma64 (l30.readVReg64 0#5) (l30.readVReg64 1#5) (l30.readVReg64 2#5)).zeroExtend 128), fpsr := r30.fpsr ||| evalFp3OpFlags64 false false (l30.readVReg64 1#5) (l30.readVReg64 2#5) (l30.readVReg64 0#5) }
  have sL31 := stepL rfl (by decide) hr.liveL sL30 stL30
  have sR31 := stepR rfl (by decide) hr.liveR sR30 stR30
  -- 248: ldr d1, [x14, x20]
  have ⟨stL31, stR31, runL32⟩ := ls_ldrD (Z := Z) (l := l31) (r := r31) (f := f) (pc := 0x19eb248#64) (next := 0x19eb24c#64)
    (rt := 1#5) (rn := 14#5) (rm := 20#5) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i248 dR.i248 hr.memZ hr.permEq
    (by simp [l31, r31, r30Eq 14#5 (by decide), r30Eq 20#5 (by decide)])
    (hr.avoidsZ l31 sL31 _ (by simp [tailDataAddr, l31])) runL31 hrunF
  let l32 : State := { l31 with pc := 0x19eb24c#64, vregs := l31.vregs.write 1#5 ((l31.mem.read64 (l31.regs.read 14#5 + l31.regs.read 20#5)).zeroExtend 128) }
  let r32 : State := { r31 with pc := 0x19eb24c#64, vregs := r31.vregs.write 1#5 ((l31.mem.read64 (l31.regs.read 14#5 + l31.regs.read 20#5)).zeroExtend 128) }
  have sL32 := stepL rfl (by decide) hr.liveL sL31 stL31
  have sR32 := stepR rfl (by decide) hr.liveR sR31 stR31
  -- 24c: ldr d2, [x16, x20]
  have ⟨stL32, stR32, runL33⟩ := ls_ldrD (Z := Z) (l := l32) (r := r32) (f := f) (pc := 0x19eb24c#64) (next := 0x19eb250#64)
    (rt := 2#5) (rn := 16#5) (rm := 20#5) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i24c dR.i24c hr.memZ hr.permEq
    (by simp [l32, r32, l31, r31, r30Eq 16#5 (by decide), r30Eq 20#5 (by decide)])
    (hr.avoidsZ l32 sL32 _ (by simp [tailDataAddr, l32])) runL32 hrunF
  let l33 : State := { l32 with pc := 0x19eb250#64, vregs := l32.vregs.write 2#5 ((l32.mem.read64 (l32.regs.read 16#5 + l32.regs.read 20#5)).zeroExtend 128) }
  let r33 : State := { r32 with pc := 0x19eb250#64, vregs := r32.vregs.write 2#5 ((l32.mem.read64 (l32.regs.read 16#5 + l32.regs.read 20#5)).zeroExtend 128) }
  have sL33 := stepL rfl (by decide) hr.liveL sL32 stL32
  have sR33 := stepR rfl (by decide) hr.liveR sR32 stR32
  -- 250: fmadd d0, d1, d3, d0
  have ⟨stL33, stR33, runL34⟩ := ls_fmadd (l := l33) (r := r33) (f := f) (pc := 0x19eb250#64) (next := 0x19eb254#64)
    (rn := 1#5) (rm := 3#5) rfl rfl rfl (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i250 dR.i250
    (by simp only [State.readVReg64, State.readVReg128, l33, r33, l32, r32, l31, r31,
      vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5),
      vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, l33, r33, l32, r32,
      vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, l33, r33, l32, r32, l31, r31, l30, r30, l29, r29, l28, r28,
      vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 2#5),
      vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 1#5),
      vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 0#5),
      vread64_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 4#5), vread64_write_eq])
    runL33
  let l34 : State := { l33 with pc := 0x19eb254#64, vregs := l33.vregs.write 0#5 ((fpFma64 (l33.readVReg64 0#5) (l33.readVReg64 1#5) (l33.readVReg64 3#5)).zeroExtend 128), fpsr := l33.fpsr ||| evalFp3OpFlags64 false false (l33.readVReg64 1#5) (l33.readVReg64 3#5) (l33.readVReg64 0#5) }
  let r34 : State := { r33 with pc := 0x19eb254#64, vregs := r33.vregs.write 0#5 ((fpFma64 (l33.readVReg64 0#5) (l33.readVReg64 1#5) (l33.readVReg64 3#5)).zeroExtend 128), fpsr := r33.fpsr ||| evalFp3OpFlags64 false false (l33.readVReg64 1#5) (l33.readVReg64 3#5) (l33.readVReg64 0#5) }
  have sL34 := stepL rfl (by decide) hr.liveL sL33 stL33
  have sR34 := stepR rfl (by decide) hr.liveR sR33 stR33
  -- 254: ldr d1, [x17, x20]
  have ⟨stL34, stR34, runL35⟩ := ls_ldrD (Z := Z) (l := l34) (r := r34) (f := f) (pc := 0x19eb254#64) (next := 0x19eb258#64)
    (rt := 1#5) (rn := 17#5) (rm := 20#5) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i254 dR.i254 hr.memZ hr.permEq
    (by simp [l34, r34, l33, r33, l32, r32, l31, r31, r30Eq 17#5 (by decide), r30Eq 20#5 (by decide)])
    (hr.avoidsZ l34 sL34 _ (by simp [tailDataAddr, l34])) runL34 hrunF
  let l35 : State := { l34 with pc := 0x19eb258#64, vregs := l34.vregs.write 1#5 ((l34.mem.read64 (l34.regs.read 17#5 + l34.regs.read 20#5)).zeroExtend 128) }
  let r35 : State := { r34 with pc := 0x19eb258#64, vregs := r34.vregs.write 1#5 ((l34.mem.read64 (l34.regs.read 17#5 + l34.regs.read 20#5)).zeroExtend 128) }
  have sL35 := stepL rfl (by decide) hr.liveL sL34 stL34
  have sR35 := stepR rfl (by decide) hr.liveR sR34 stR34
  -- 258: fmadd d0, d2, d4, d0
  have ⟨stL35, stR35, runL36⟩ := ls_fmadd (l := l35) (r := r35) (f := f) (pc := 0x19eb258#64) (next := 0x19eb25c#64)
    (rn := 2#5) (rm := 4#5) rfl rfl rfl (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i258 dR.i258
    (by simp only [State.readVReg64, State.readVReg128, l35, r35, l34, r34,
      vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, l35, r35, l34, r34, l33, r33,
      vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5),
      vread64_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 0#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, l35, r35, l34, r34, l33, r33, l32, r32, l31, r31, l30, r30, l29, r29,
      vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 1#5),
      vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 0#5),
      vread64_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 2#5), vread64_write_eq])
    runL35
  let l36 : State := { l35 with pc := 0x19eb25c#64, vregs := l35.vregs.write 0#5 ((fpFma64 (l35.readVReg64 0#5) (l35.readVReg64 2#5) (l35.readVReg64 4#5)).zeroExtend 128), fpsr := l35.fpsr ||| evalFp3OpFlags64 false false (l35.readVReg64 2#5) (l35.readVReg64 4#5) (l35.readVReg64 0#5) }
  let r36 : State := { r35 with pc := 0x19eb25c#64, vregs := r35.vregs.write 0#5 ((fpFma64 (l35.readVReg64 0#5) (l35.readVReg64 2#5) (l35.readVReg64 4#5)).zeroExtend 128), fpsr := r35.fpsr ||| evalFp3OpFlags64 false false (l35.readVReg64 2#5) (l35.readVReg64 4#5) (l35.readVReg64 0#5) }
  have sL36 := stepL rfl (by decide) hr.liveL sL35 stL35
  have sR36 := stepR rfl (by decide) hr.liveR sR35 stR35
  -- 25c: ldr d2, [x19, x21, lsl #3]
  have ⟨stL36, stR36, runL37⟩ := ls_ldrD_shl3 (Z := Z) (l := l36) (r := r36) (f := f) (pc := 0x19eb25c#64) (next := 0x19eb260#64)
    (rt := 2#5) (rn := 19#5) (rm := 21#5) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i25c dR.i25c hr.memZ hr.permEq
    (by simp [l36, r36, l35, r35, l34, r34, l33, r33, l32, r32, l31, r31, r30Eq 19#5 (by decide), r30Eq 21#5 (by decide)])
    (hr.avoidsZ l36 sL36 _ (by simp [tailDataAddr, l36])) runL36 hrunF
  let l37 : State := { l36 with pc := 0x19eb260#64, vregs := l36.vregs.write 2#5 ((l36.mem.read64 (l36.regs.read 19#5 + (l36.regs.read 21#5 <<< 3))).zeroExtend 128) }
  let r37 : State := { r36 with pc := 0x19eb260#64, vregs := r36.vregs.write 2#5 ((l36.mem.read64 (l36.regs.read 19#5 + (l36.regs.read 21#5 <<< 3))).zeroExtend 128) }
  have sL37 := stepL rfl (by decide) hr.liveL sL36 stL36
  have sR37 := stepR rfl (by decide) hr.liveR sR36 stR36
  -- 260: fmadd d0, d1, d2, d0
  have ⟨stL37, stR37, runL38⟩ := ls_fmadd (l := l37) (r := r37) (f := f) (pc := 0x19eb260#64) (next := 0x19eb264#64)
    (rn := 1#5) (rm := 2#5) rfl rfl rfl (by decide) hr.liveL hr.liveR hr.loadL hr.loadRH dL.i260 dR.i260
    (by simp only [State.readVReg64, State.readVReg128, l37, r37, l36, r36,
      vread64_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, l37, r37, l36, r36, l35, r35,
      vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5),
      vread64_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 0#5), vread64_write_eq])
    (by simp only [State.readVReg64, State.readVReg128, l37, r37, vread64_write_eq])
    runL37
  let l38 : State := { l37 with pc := 0x19eb264#64, vregs := l37.vregs.write 0#5 ((fpFma64 (l37.readVReg64 0#5) (l37.readVReg64 1#5) (l37.readVReg64 2#5)).zeroExtend 128), fpsr := l37.fpsr ||| evalFp3OpFlags64 false false (l37.readVReg64 1#5) (l37.readVReg64 2#5) (l37.readVReg64 0#5) }
  let r38 : State := { r37 with pc := 0x19eb264#64, vregs := r37.vregs.write 0#5 ((fpFma64 (l37.readVReg64 0#5) (l37.readVReg64 1#5) (l37.readVReg64 2#5)).zeroExtend 128), fpsr := r37.fpsr ||| evalFp3OpFlags64 false false (l37.readVReg64 1#5) (l37.readVReg64 2#5) (l37.readVReg64 0#5) }
  have sL38 := stepL rfl (by decide) hr.liveL sL37 stL37
  have sR38 := stepR rfl (by decide) hr.liveR sR37 stR37
  -- 264: str d0, [x0, x20]
  obtain ⟨_, hfL264, hdL264⟩ := Option.bind_eq_some_iff.mp dL.i264
  obtain ⟨_, hfR264, hdR264⟩ := Option.bind_eq_some_iff.mp dR.i264
  have hstAddrEq : l38.regs.read 0#5 + l38.regs.read 20#5 = r38.regs.read 0#5 + r38.regs.read 20#5 := by
    simp [l38, r38, l37, r37, l36, r36, l35, r35, l34, r34, l33, r33, l32, r32, l31, r31,
      r30Eq 0#5 (by decide), r30Eq 20#5 (by decide)]
  have hstZ : ∀ k < 8, ¬ Z (l38.regs.read 0#5 + l38.regs.read 20#5 + BitVec.ofNat 64 k) :=
    hr.avoidsZ l38 sL38 _ (by simp [tailDataAddr, l38])
  have hcwL : l38.mem.canWrite (l38.regs.read 0#5 + l38.regs.read 20#5) 8 = true := by
    cases runL38 with
    | done hnot => exact absurd ⟨memDL_of 0x19eb264#64 rfl (by decide), hr.liveL⟩ hnot
    | step _ hst rest =>
      have hlive := run_next_running rest hrunF
      have hinv := hwStep_inv_fetch (s := l38) (fetchMem_of_loaded hr.loadL hfL264 hdL264) (by intro h; cases h) hst
      exact canWrite_of_strD_reg_running (by decide) (by decide) (hinv ▸ hlive)
  have hcwR : r38.mem.canWrite (r38.regs.read 0#5 + r38.regs.read 20#5) 8 = true := by
    rw [← hstAddrEq, ← permEqZ_canWrite hr.permEq hstZ]; exact hcwL
  have hd0_38 : l38.readVReg64 0#5 = r38.readVReg64 0#5 := by
    simp only [State.readVReg64, State.readVReg128, l38, r38, vread64_write_eq]
  let stAddr := l38.regs.read 0#5 + l38.regs.read 20#5
  let stVal := l38.readVReg64 0#5
  let l39 : State := { l38 with pc := 0x19eb268#64, mem := l38.mem.write64 stAddr stVal }
  let r39 : State := { r38 with pc := 0x19eb268#64, mem := r38.mem.write64 stAddr stVal }
  have stL38 : HwS l38 l39 := by
    have := hwStep_of_fetch (s := l38) hr.liveL (fetchMem_of_loaded hr.loadL hfL264 hdL264) (by intro h; cases h)
    rw [exec_str_d_reg l38 0#5 (by decide) (by decide) hcwL] at this
    simpa [l39, stAddr, stVal, State.advancePC, State.setMem] using this
  have stR38 : HwS r38 r39 := by
    have := hwStep_of_fetch (s := r38) hr.liveR (fetchMem_of_loaded hr.loadRH hfR264 hdR264) (by intro h; cases h)
    rw [exec_str_d_reg r38 0#5 (by decide) (by decide) hcwR] at this
    simpa [r39, stAddr, stVal, hstAddrEq, hd0_38, State.advancePC, State.setMem] using this
  have sL39 := stepL rfl (by decide) hr.liveL sL38 stL38
  have sR39 := stepR rfl (by decide) hr.liveR sR38 stR38
  have runL39 := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) (.step ⟨memDL_of 0x19eb264#64 rfl (by decide), hr.liveL⟩ stL38 (.refl _)) runL38
  have hnsm := hr.noSelfMod l38 sL38 rfl
  have hloadL39 : npApplyOrigCode.LoadedA l39.mem :=
    loadedA_write64_disjoint hr.loadL (fun k hk => (hnsm k hk).1) stVal
  have hloadR39 : npApplyHookCode.LoadedA r39.mem :=
    loadedA_write64_disjoint hr.loadRH (fun k hk => (hnsm k hk).2) stVal
  have hmemZ39 : MemZ Z l39.mem r39.mem := hr.memZ.write64 stAddr stVal
  have hperm39 : PermEqZ Z l39.mem r39.mem := permEqZ_write64 hr.permEq stAddr stVal stVal
  -- 268: b.ne 0x19eb1cc
  obtain ⟨_, hfL268, hdL268⟩ := Option.bind_eq_some_iff.mp dL.i268
  obtain ⟨_, hfR268, hdR268⟩ := Option.bind_eq_some_iff.mp dR.i268
  have hneCond : ConditionHolds .NE ps = (l.regs.read 22#5 != l.regs.read 8#5 + 1#64) := by
    unfold ConditionHolds ps AddWithCarry64
    dsimp only; bv_decide
  cases hcond : ConditionHolds .NE ps
  · -- Exit loop at `0x19eb26c`!
    let l40 : State := { l39 with pc := 0x19eb26c#64 }
    let r40 : State := { r39 with pc := 0x19eb26c#64 }
    have stL39 : HwS l39 l40 :=
      hwStep_bCond_fall (s := l39) hr.liveL (fetchMem_of_loaded hloadL39 hfL268 hdL268) hcond rfl
    have stR39 : HwS r39 r40 :=
      hwStep_bCond_fall (s := r39) hr.liveR (fetchMem_of_loaded hloadR39 hfR268 hdR268) hcond rfl
    refine ⟨l40, r40, stepL rfl (by decide) hr.liveL sL39 stL39, stepR rfl (by decide) hr.liveR sR39 stR39,
      run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) (.step ⟨memDL_of 0x19eb268#64 rfl (by decide), hr.liveL⟩ stL39 (.refl _)) runL39,
      .inr ?_⟩
    exact ⟨rfl, rfl, hr.liveL, hr.liveR, hr.spEq, hmemZ39,
      r30Eq 0#5 (by decide), r30Eq 19#5 (by decide), r30Eq 22#5 (by decide),
      fun j hj => r30Eq j (by rcases hj with ⟨h1, h2⟩ | rfl | rfl <;> intro h <;> subst h <;> simp at *)⟩
  · -- Loop back to `0x19eb1cc`!
    have hneq : l.regs.read 22#5 ≠ l.regs.read 8#5 + 1#64 := by
      rw [hcond] at hneCond; simpa using hneCond.symm
    let l40 : State := { l39 with pc := 0x19eb1cc#64 }
    let r40 : State := { r39 with pc := 0x19eb1cc#64 }
    have stL39 : HwS l39 l40 :=
      hwStep_bCond_to (s := l39) hr.liveL (fetchMem_of_loaded hloadL39 hfL268 hdL268) hcond (add_sub_cancel_bv _ _)
    have stR39 : HwS r39 r40 :=
      hwStep_bCond_to (s := r39) hr.liveR (fetchMem_of_loaded hloadR39 hfR268 hdR268) hcond (add_sub_cancel_bv _ _)
    have sL40 := stepL rfl (by decide) hr.liveL sL39 stL39
    have sR40 := stepR rfl (by decide) hr.liveR sR39 stR39
    have runL40 := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) (.step ⟨memDL_of 0x19eb268#64 rfl (by decide), hr.liveL⟩ stL39 (.refl _)) runL39
    have h8' : l40.regs.read 8#5 = l.regs.read 8#5 + 1#64 := by
      simp [l40, l39, l38, l37, l36, l35, l34, l33, l32, l31, l30, l29, l28, l27, l26, l25, l24, l23, l22, l21, l20, l19, l18, l17, l16, l15, l14, l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, iNext,
        read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 21#5),
        read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 23#5)]
    have h22' : l40.regs.read 22#5 = l.regs.read 22#5 := by
      simp [l40, l39, l38, l37, l36, l35, l34, l33, l32, l31, l30, l29, l28, l27, l26, l25, l24, l23, l22, l21, l20, l19, l18, l17, l16, l15, l14, l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, l1,
        read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 21#5),
        read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 23#5),
        read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 8#5),
        read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 20#5)]
    refine ⟨l40, r40, sL40, sR40, runL40, .inl ⟨h8', h22', hneq, ?_⟩⟩
    exact {
      pcL := rfl, pcR := rfl, liveL := hr.liveL, liveR := hr.liveR, spEq := hr.spEq
      memZ := hmemZ39, permEq := hperm39, loadL := hloadL39, loadRH := hloadR39
      regsAgree := fun j _ _ _ h28 => r30Eq j h28
      avoidsZ := fun s'' hst => hr.avoidsZ s'' (Core.Steps.trans sL40 hst)
      noSelfMod := fun s'' hst => hr.noSelfMod s'' (Core.Steps.trans sL40 hst) }

private def loopRem (n i : Word) : Nat :=
  if n == i then 2 ^ 64 else (n - i).toNat

private theorem loopRem_succ {n i : Word} (hne : n ≠ i + 1#64) :
    loopRem n (i + 1#64) < loopRem n i := by
  unfold loopRem
  have h1 : (n == i + 1#64) = false := by simp [hne]
  rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hni : n = i
  · subst hni
    simp only [beq_self_eq_true, ↓reduceIte]
    exact (n - (n + 1#64)).isLt
  · have h2 : (n == i) = false := by simp [hni]
    rw [h2]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hd : n - (i + 1#64) = (n - i) - 1#64 := by bv_decide
    rw [hd]
    have hnz : (n - i).toNat ≠ 0 := by
      intro hz; apply hni
      have h0 : n - i = 0#64 := by apply BitVec.eq_of_toNat_eq; simpa using hz
      bv_decide
    have hsub : ((n - i) - 1#64).toNat = (n - i).toNat - 1 := by
      rw [BitVec.toNat_sub]; simp; omega
    omega

/-- Universal lockstep: from ANY `LoopHeadRel` pair at `0x19eb1cc`, both exit at `0x19eb26c` with `ExitObs`. -/
private theorem match_tail_lockstep {Z : Word → Prop} :
    ∀ (k : Nat) (l r f : State) (hr : LoopHeadRel Z l r),
      loopRem (l.regs.read 22#5) (l.regs.read 8#5) ≤ k →
      Core.Run HwS (InD DL) l f → f.status = .Running →
      ∃ g, Core.Run HwS (InD DR) r g ∧ ExitObs Z f g
  | 0, l, _, _, _, hle, _, _ => by
    unfold loopRem at hle
    split at hle
    · omega
    · rename_i hne
      have hnz : (l.regs.read 22#5 - l.regs.read 8#5).toNat ≠ 0 := by
        intro hz
        have h0 : l.regs.read 22#5 - l.regs.read 8#5 = 0#64 := by
          apply BitVec.eq_of_toNat_eq; simpa using hz
        have heq : l.regs.read 22#5 = l.regs.read 8#5 := by bv_decide
        simp [heq] at hne
      omega
  | k + 1, l, r, f, hr, hle, runL, hrunF => by
    obtain ⟨l', r', _, sR, runL', hres⟩ := lockstep_one_iter hr runL hrunF
    rcases hres with ⟨h8', h22', hneq, hr'⟩ | hobs
    · have hlt := loopRem_succ hneq
      rw [← h22', ← h8'] at hlt
      obtain ⟨g, runR', hobs⟩ := match_tail_lockstep k l' r' f hr' (by omega) runL' hrunF
      exact ⟨g, steps_trans_run sR runR', hobs⟩
    · have hfEq : f = l' := run_end_of_not_mem runL' (by rw [hobs.1]; show ¬ DL.mem 0x19eb26c#64; decide)
      rw [hfEq]
      exact ⟨r', steps_trans_run sR (.done (fun h => absurd (hobs.2.1 ▸ h.1) (by show ¬ DR.mem 0x19eb26c#64; decide))), hobs⟩
