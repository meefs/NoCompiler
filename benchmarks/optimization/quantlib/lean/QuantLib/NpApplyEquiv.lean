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

Connects the actual ELF machine code (`npApplyOrigCode` at `0xa35b3c..0xa35be0` vs
`npApplyHookCode` + `npApplyOptCode` at `0x1f00540..0x1f00920`) directly on **NoCompiler's
standard `NoCompiler.ISA.AArch64.HwStep`** (`HwS`) to `QuantLib.Stencils.npApply_full_equiv`,
discharging all four standard NoCompiler theorems:
- `npApply_relSim` (`NoCompiler.Core.RelSim`)
- `npApply_regionRefines` (`NoCompiler.Core.RegionRefines`)
- `npApply_partialEquiv` (`NoCompiler.Core.PartialEquiv`)
- `npApply_condTotalRefine` (`NoCompiler.Core.CondTotalRefine`)

Covers EVERY path including:
- `n < 2` fallback (`0x1f00544 -> 0x1f0090c -> 0xa35b40`)
- `n ≥ 2^32` fallback (`0x1f0054c -> 0x1f0090c -> 0xa35b40`)
- Any of the 18 `CHECK_DISJOINT` guard failures (`0x1f00558..0x1f00794 -> 0x1f0090c`)
- Full 2-way NEON `.2d` vector fast path (`.Lnp_vec` at `0x1f007a4..0x1f008fc`)
- Mid-loop bounds-check fallback on ANY of the 8 indirect index arrays (`0x1f00900 -> 0xa35b40`)
- Odd-`n` scalar tail (`0x1f00900 -> 0xa35b40`)
- Even-`n` direct exit (`0x1f00900 -> 0x1f00910 -> 0xa35be0`)

Observable postcondition at `0xa35be0` (function epilogue `add sp, sp, #496; ldp x20, x19, ...; ret`):
- `pc = 0xa35be0`, `status = .Running`, `sp` identical
- Every byte of memory outside the patched code zone `Z` bit-for-bit identical
- Return pointer `x0`, untouched callee-saved registers (`x19, x22, x24..x27, x29, x30`) identical
  (`x20, x21, x23, x28` are immediately restored from `[sp, #16..#63]` at `0xa35be4..0xa35bec`)
- Excluded (per `Rel.Obs.Eq`): caller-saved scratch registers, dead epilogue-restored registers
  `x20/x21/x23/x28`, volatile SIMD `v0..v5`, NZCV flags, and sticky `FPSR`.
-/
namespace QuantLib.NpApplyEquiv

open NoCompiler NoCompiler.Core NoCompiler.ISA.AArch64 Arm64
open QuantLib.Code QuantLib.Steps QuantLib.IEEE QuantLib.Guards QuantLib.Stencils

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

abbrev W := Word

/-- Original `NinePointLinearOp::apply` pre-loop load + scalar loop (`0xa35b3c..0xa35be0`). -/
def DL : Dom := [(0xa35b3c#64, 0xa4)]
/-- Patched domain: hook + untouched scalar fallback + placed `nc_np_apply`. -/
def DR : Dom := [(0xa35b3c#64, 0xa4), (0x1f00540#64, 0x3e0)]

private theorem memDL_of {s : State} (a : Word) (h : s.pc = a) (ha : DL.mem a) : DL.mem s.pc := h ▸ ha
private theorem memDR_of {s : State} (a : Word) (h : s.pc = a) (ha : DR.mem a) : DR.mem s.pc := h ▸ ha

/-! ## 1. Low-Level Bitvector, VReg, Permission, and Memory Helpers -/

private theorem fmul_2d_dst_irrel (d vn vm : BitVec 128) :
    (simdFpThreeSame true true 1#2 0b11011#5 d vn vm).1 = neonFmul2d vn vm := rfl

private theorem vread_write_eq (vf : VRegFile) (r : BitVec 5) (v : BitVec 128) :
    (vf.write r v).read r = v := by simp [VRegFile.read, VRegFile.write]

private theorem vread_write_ne (vf : VRegFile) {r1 r2 : BitVec 5} (h : r2 ≠ r1) (v : BitVec 128) :
    (vf.write r1 v).read r2 = vf.read r2 := by simp [VRegFile.read, VRegFile.write, h]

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
  simp only [off8, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem addr_off8_succ (base : Word) (i : Nat) :
    base + off8 (i + 1) = base + off8 i + 8#64 := by
  simp only [off8, show 8 * (i + 1) = 8 * i + 8 by omega, BitVec.ofNat_add]
  exact (BitVec.add_assoc _ _ _).symm

private theorem condNE_sub_eq (a b : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 a (~~~b) true).2 = (a != b) := by
  unfold ConditionHolds AddWithCarry64; dsimp only; bv_decide

private theorem condCC_sub_eq (a b : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 a (~~~b) true).2 = decide (a < b) := by
  unfold ConditionHolds AddWithCarry64; dsimp only; bv_decide

private theorem condCS_sub_eq (a b : BitVec 64) :
    ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2 = decide (b ≤ a) := by
  unfold ConditionHolds AddWithCarry64; dsimp only; bv_decide

private theorem pc_add8_add4 (pc : Word) : pc + 8#64 + 4#64 = pc + 12#64 := by bv_decide
private theorem pc_add8_add8 (pc : Word) : pc + 8#64 + 8#64 = pc + 16#64 := by bv_decide

private theorem run_step_of_inD {D : Dom} {s f : State}
    (h : Core.Run HwS (InD D) s f) (hin : InD D s) :
    ∃ s', HwS s s' ∧ Core.Run HwS (InD D) s' f := by
  cases h with
  | done hnot => exact absurd hin hnot
  | step _ hst rest => exact ⟨_, hst, rest⟩

private theorem elem8_disjoint_of_ranges {a b : W} {n : Nat}
    (hn : 8 * n < 2 ^ 64)
    (hd : DisjointRanges a (BitVec.ofNat 64 (8 * n)) b (BitVec.ofNat 64 (8 * n)))
    {i j : Nat} (hi : i < n) (hj : j < n) :
    Disjoint8 (a + off8 i) (b + off8 j) := by
  intro x y hx hy
  have hlen : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  exact disjointRanges_elem8 hd (by rw [hlen]; omega) (by rw [hlen]; omega) hx hy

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
      unfold Memory.allPerm at hk ⊢; simp only [Bool.and_eq_true] at hk ⊢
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
      unfold Memory.allNoLazyFree at hk ⊢; simp only [Bool.and_eq_true] at hk ⊢
      refine ⟨hk.1, ih hk.2 ?_⟩
      have ha : (b + 1#64) + BitVec.ofNat 64 k = b + BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rwa [ha]
  exact ⟨joinPerm (k := 8) (n := 8) h0.1 h1.1, joinNlf (k := 8) (n := 8) h0.2 h1.2⟩

private theorem canWrite16_of_pair {m : Memory} {a : Word}
    (h0 : m.canWrite a 8 = true) (h1 : m.canWrite (a + 8#64) 8 = true) :
    m.canWrite a 16 = true := by
  unfold Memory.canWrite at h0 h1 ⊢
  have joinPerm : ∀ {p : Option Arm64.Perm → Bool} {b : Word} {k n : Nat},
      m.allPerm p b k = true → m.allPerm p (b + BitVec.ofNat 64 k) n = true →
      m.allPerm p b (k + n) = true := by
    intro p b k n hk hn
    induction k generalizing b with
    | zero => simpa using hn
    | succ k ih =>
      rw [show k + 1 + n = (k + n) + 1 by omega]
      unfold Memory.allPerm at hk ⊢; simp only [Bool.and_eq_true] at hk ⊢
      refine ⟨hk.1, ih hk.2 ?_⟩
      have ha : (b + 1#64) + BitVec.ofNat 64 k = b + BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rwa [ha]
  exact joinPerm (k := 8) (n := 8) h0 h1

/-- Permission and lazy-free agreement outside code zone `Z`. -/
def PermEqZ (Z : Word → Prop) (m1 m2 : Memory) : Prop :=
  ∀ a, ¬ Z a → m1.perm a = m2.perm a ∧ m1.isLazyFree a = m2.isLazyFree a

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
  simp [Memory.canWrite, ha _ a n hz]

private theorem permEqZ_write8 {Z : Word → Prop} {m1 m2 : Memory} (hp : PermEqZ Z m1 m2)
    (a : Word) (v1 v2 : BitVec 8) :
    PermEqZ Z (m1.write8 a v1) (m2.write8 a v2) := by
  intro x hx
  rw [perm_write8, perm_write8, isLazyFree_write8, isLazyFree_write8]
  exact ⟨(hp x hx).1, by by_cases h : x = a <;> simp [h, (hp x hx).2]⟩

private theorem permEqZ_write64 {Z : Word → Prop} {m1 m2 : Memory} (hp : PermEqZ Z m1 m2)
    (a v1 v2 : Word) :
    PermEqZ Z (m1.write64 a v1) (m2.write64 a v2) := by
  unfold Memory.write64
  exact (((((((permEqZ_write8 hp _ _ _ |> fun h => permEqZ_write8 h _ _ _)
    |> fun h => permEqZ_write8 h _ _ _) |> fun h => permEqZ_write8 h _ _ _)
    |> fun h => permEqZ_write8 h _ _ _) |> fun h => permEqZ_write8 h _ _ _)
    |> fun h => permEqZ_write8 h _ _ _) |> fun h => permEqZ_write8 h _ _ _)

private theorem loadedA_write128 {c : Code} {m : Memory} {a : Word} {v : BitVec 128}
    (hl : c.LoadedA m) (hw0 : m.canWrite a 8 = true) (hw1 : m.canWrite (a + 8#64) 8 = true) :
    c.LoadedA (m.write128 a v) := by
  rw [write128_eq]
  exact loadedA_write64 (loadedA_write64 hl hw0) (canWrite_write64 hw1)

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
      State.readReg64, MemWidth.bytes, hrn, hcr, State.setStatus] at h
  · rfl

private theorem canRead_of_ldr64_reg_running {s : State} {rd rn rm : BitVec 5}
    (hrn : rn ≠ 31#5) (hrm : rm ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.ldr .W64 .X64 false (.gpr rd) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s).status = .Running) :
    s.mem.canRead (s.regs.read rn + s.regs.read rm) 8 = true := by
  cases hcr : s.mem.canRead (s.regs.read rn + s.regs.read rm) 8
  · simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
      State.readReg64, MemWidth.bytes, hrn, hrm, hcr, State.setStatus] at h
  · rfl

private theorem canRead_of_ldrD_reg_running {s : State} {rd rn rm : BitVec 5}
    (hrn : rn ≠ 31#5) (hrm : rm ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.ldrSimd .D64 rd (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s).status = .Running) :
    s.mem.canRead (s.regs.read rn + s.regs.read rm) 8 = true := by
  cases hcr : s.mem.canRead (s.regs.read rn + s.regs.read rm) 8
  · simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
      State.readReg64, SimdMemSize.bytes, hrn, hrm, hcr, State.setStatus] at h
  · rfl

private theorem canRead_of_ldrD_shl3_running {s : State} {rd rn rm : BitVec 5}
    (hrn : rn ≠ 31#5) (hrm : rm ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.ldrSimd .D64 rd (.RegOffset (.gpr rn) (.gpr rm) .UXTX 3)) s).status = .Running) :
    s.mem.canRead (s.regs.read rn + (s.regs.read rm <<< 3)) 8 = true := by
  cases hcr : s.mem.canRead (s.regs.read rn + (s.regs.read rm <<< 3)) 8
  · simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
      State.readReg64, SimdMemSize.bytes, hrn, hrm, hcr, State.setStatus] at h
  · rfl

private theorem canWrite_of_strD_reg_running {s : State} {rd rn rm : BitVec 5}
    (hrn : rn ≠ 31#5) (hrm : rm ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.strSimd .D64 rd (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s).status = .Running) :
    s.mem.canWrite (s.regs.read rn + s.regs.read rm) 8 = true := by
  cases hcw : s.mem.canWrite (s.regs.read rn + s.regs.read rm) 8
  · simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
      State.readReg64, SimdMemSize.bytes, hrn, hrm, hcw, State.setStatus] at h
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

/-- Exact data address accessed by each load/store instruction in `0xa35b3c..0xa35bdc`. -/
def tailDataAddr (s : State) : Option Word :=
  if s.pc = 0xa35b3c#64 then some (s.regs.read 20#5)
  else if s.pc = 0xa35b4c#64 then some (s.regs.read 2#5 + s.regs.read 20#5)
  else if s.pc = 0xa35b50#64 then some (s.regs.read 18#5 + s.regs.read 20#5)
  else if s.pc = 0xa35b54#64 then some (s.regs.read 13#5 + s.regs.read 20#5)
  else if s.pc = 0xa35b58#64 then some (s.regs.read 9#5 + s.regs.read 20#5)
  else if s.pc = 0xa35b5c#64 then some (s.regs.read 19#5 + (s.regs.read 21#5 <<< 3))
  else if s.pc = 0xa35b60#64 then some (s.regs.read 4#5 + s.regs.read 20#5)
  else if s.pc = 0xa35b64#64 then some (s.regs.read 19#5 + (s.regs.read 23#5 <<< 3))
  else if s.pc = 0xa35b68#64 then some (s.regs.read 3#5 + s.regs.read 20#5)
  else if s.pc = 0xa35b70#64 then some (s.regs.read 11#5 + s.regs.read 20#5)
  else if s.pc = 0xa35b74#64 then some (s.regs.read 19#5 + (s.regs.read 21#5 <<< 3))
  else if s.pc = 0xa35b78#64 then some (s.regs.read 1#5 + s.regs.read 20#5)
  else if s.pc = 0xa35b80#64 then some (s.regs.read 10#5 + s.regs.read 20#5)
  else if s.pc = 0xa35b84#64 then some (s.regs.read 15#5 + s.regs.read 20#5)
  else if s.pc = 0xa35b8c#64 then some (s.regs.read 19#5 + (s.regs.read 21#5 <<< 3))
  else if s.pc = 0xa35b90#64 then some (s.regs.read 6#5 + s.regs.read 20#5)
  else if s.pc = 0xa35b98#64 then some (s.regs.read 19#5 + s.regs.read 20#5)
  else if s.pc = 0xa35b9c#64 then some (s.regs.read 19#5 + (s.regs.read 21#5 <<< 3))
  else if s.pc = 0xa35ba0#64 then some (s.regs.read 5#5 + s.regs.read 20#5)
  else if s.pc = 0xa35ba8#64 then some (s.regs.read 12#5 + s.regs.read 20#5)
  else if s.pc = 0xa35bac#64 then some (s.regs.read 19#5 + (s.regs.read 23#5 <<< 3))
  else if s.pc = 0xa35bb0#64 then some (s.regs.read 19#5 + (s.regs.read 21#5 <<< 3))
  else if s.pc = 0xa35bb4#64 then some (s.regs.read 7#5 + s.regs.read 20#5)
  else if s.pc = 0xa35bbc#64 then some (s.regs.read 14#5 + s.regs.read 20#5)
  else if s.pc = 0xa35bc0#64 then some (s.regs.read 16#5 + s.regs.read 20#5)
  else if s.pc = 0xa35bc8#64 then some (s.regs.read 17#5 + s.regs.read 20#5)
  else if s.pc = 0xa35bd0#64 then some (s.regs.read 19#5 + (s.regs.read 21#5 <<< 3))
  else if s.pc = 0xa35bd8#64 then some (s.regs.read 0#5 + s.regs.read 20#5)
  else none

/-- Live pointers packed into `Stencils.NpApplyPtrs`. -/
def makePtrs (rf : RegFile) (u : Word) : NpApplyPtrs :=
  { ret := rf.read 0#5, u := u
    idx0 := rf.read 2#5, idx1 := rf.read 18#5, idx2 := rf.read 4#5, idx3 := rf.read 1#5
    idx5 := rf.read 6#5, idx6 := rf.read 3#5, idx7 := rf.read 5#5, idx8 := rf.read 7#5
    c0 := rf.read 13#5, c1 := rf.read 9#5, c2 := rf.read 11#5, c3 := rf.read 10#5
    c4 := rf.read 15#5, c5 := rf.read 12#5, c6 := rf.read 14#5, c7 := rf.read 16#5
    c8 := rf.read 17#5 }

/-- Observable exit relation at `0xa35be0` (`add sp, sp, #496; ldp x20, x19, ...; ret`). -/
def ExitObs (Z : Word → Prop) (l r : State) : Prop :=
  l.pc = 0xa35be0#64 ∧ r.pc = 0xa35be0#64 ∧
  l.status = .Running ∧ r.status = .Running ∧
  l.sp = r.sp ∧
  MemZ Z l.mem r.mem ∧
  l.regs.read 0#5 = r.regs.read 0#5 ∧
  l.regs.read 19#5 = r.regs.read 19#5 ∧
  l.regs.read 22#5 = r.regs.read 22#5 ∧
  (∀ j : BitVec 5, (j.toNat ≥ 24 ∧ j.toNat ≤ 27) ∨ j = 29#5 ∨ j = 30#5 →
    l.regs.read j = r.regs.read j)

/-- In-bounds memory permissions and zone separation for the fast NEON path (`[0, n)`). -/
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

private theorem FastMemOk.write64 {Z : Word → Prop} {p : NpApplyPtrs} {n : Nat} {m : Memory}
    (h : FastMemOk Z p n m) (a v : Word) : FastMemOk Z p n (m.write64 a v) :=
  { rdU := fun i hi => canRead_write64 (h.rdU i hi)
    rdIdx0 := fun i hi => canRead_write64 (h.rdIdx0 i hi)
    rdIdx1 := fun i hi => canRead_write64 (h.rdIdx1 i hi)
    rdIdx2 := fun i hi => canRead_write64 (h.rdIdx2 i hi)
    rdIdx3 := fun i hi => canRead_write64 (h.rdIdx3 i hi)
    rdIdx5 := fun i hi => canRead_write64 (h.rdIdx5 i hi)
    rdIdx6 := fun i hi => canRead_write64 (h.rdIdx6 i hi)
    rdIdx7 := fun i hi => canRead_write64 (h.rdIdx7 i hi)
    rdIdx8 := fun i hi => canRead_write64 (h.rdIdx8 i hi)
    rdC0 := fun i hi => canRead_write64 (h.rdC0 i hi)
    rdC1 := fun i hi => canRead_write64 (h.rdC1 i hi)
    rdC2 := fun i hi => canRead_write64 (h.rdC2 i hi)
    rdC3 := fun i hi => canRead_write64 (h.rdC3 i hi)
    rdC4 := fun i hi => canRead_write64 (h.rdC4 i hi)
    rdC5 := fun i hi => canRead_write64 (h.rdC5 i hi)
    rdC6 := fun i hi => canRead_write64 (h.rdC6 i hi)
    rdC7 := fun i hi => canRead_write64 (h.rdC7 i hi)
    rdC8 := fun i hi => canRead_write64 (h.rdC8 i hi)
    wrRet := fun i hi => canWrite_write64 (h.wrRet i hi)
    missZ := h.missZ }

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
    missZ := h.missZ }

/-- Entry relation at `0xa35b3c` (`NinePointLinearOp::apply`, entered only after `cbz x22` with `x8 = 0`). -/
structure EntryRel (Z : Word → Prop) (l r : State) : Prop where
  pcL : l.pc = 0xa35b3c#64
  pcR : r.pc = 0xa35b3c#64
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
  fastMem :
    let n := (l.regs.read 22#5).toNat
    let p := makePtrs l.regs (l.mem.read64 (l.regs.read 20#5))
    n ≥ 2 → n < 2 ^ 32 → npApplyGuards p n = true → FastMemOk Z p n l.mem

/-! ## 3. Universal 1-Iteration Scalar Lockstep (`0xa35b40..0xa35be0`) -/

private structure ScalarLoopDec (c : Code) : Prop where
  i1cc : (c.fetch 0xa35b40#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 20#5) (.gpr 8#5) 61 60)
  i1d0 : (c.fetch 0xa35b44#64).bind Arm64.decode = some (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false)
  i1d4 : (c.fetch 0xa35b48#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 22#5) (.gpr 8#5) .LSL 0)
  i1d8 : (c.fetch 0xa35b4c#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 21#5) (.RegOffset (.gpr 2#5) (.gpr 20#5) .UXTX 0))
  i1dc : (c.fetch 0xa35b50#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 23#5) (.RegOffset (.gpr 18#5) (.gpr 20#5) .UXTX 0))
  i1e0 : (c.fetch 0xa35b54#64).bind Arm64.decode = some (.ldrSimd .D64 0#5 (.RegOffset (.gpr 13#5) (.gpr 20#5) .UXTX 0))
  i1e4 : (c.fetch 0xa35b58#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.RegOffset (.gpr 9#5) (.gpr 20#5) .UXTX 0))
  i1e8 : (c.fetch 0xa35b5c#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.RegOffset (.gpr 19#5) (.gpr 21#5) .UXTX 3))
  i1ec : (c.fetch 0xa35b60#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 21#5) (.RegOffset (.gpr 4#5) (.gpr 20#5) .UXTX 0))
  i1f0 : (c.fetch 0xa35b64#64).bind Arm64.decode = some (.ldrSimd .D64 3#5 (.RegOffset (.gpr 19#5) (.gpr 23#5) .UXTX 3))
  i1f4 : (c.fetch 0xa35b68#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 23#5) (.RegOffset (.gpr 3#5) (.gpr 20#5) .UXTX 0))
  i1f8 : (c.fetch 0xa35b6c#64).bind Arm64.decode = some (.fpDataProc2 1#2 1#5 0#4 0#5 0#5)
  i1fc : (c.fetch 0xa35b70#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.RegOffset (.gpr 11#5) (.gpr 20#5) .UXTX 0))
  i200 : (c.fetch 0xa35b74#64).bind Arm64.decode = some (.ldrSimd .D64 4#5 (.RegOffset (.gpr 19#5) (.gpr 21#5) .UXTX 3))
  i204 : (c.fetch 0xa35b78#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 21#5) (.RegOffset (.gpr 1#5) (.gpr 20#5) .UXTX 0))
  i208 : (c.fetch 0xa35b7c#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 3#5 false 0#5 2#5 0#5)
  i20c : (c.fetch 0xa35b80#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.RegOffset (.gpr 10#5) (.gpr 20#5) .UXTX 0))
  i210 : (c.fetch 0xa35b84#64).bind Arm64.decode = some (.ldrSimd .D64 3#5 (.RegOffset (.gpr 15#5) (.gpr 20#5) .UXTX 0))
  i214 : (c.fetch 0xa35b88#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 4#5 false 0#5 1#5 0#5)
  i218 : (c.fetch 0xa35b8c#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.RegOffset (.gpr 19#5) (.gpr 21#5) .UXTX 3))
  i21c : (c.fetch 0xa35b90#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 21#5) (.RegOffset (.gpr 6#5) (.gpr 20#5) .UXTX 0))
  i220 : (c.fetch 0xa35b94#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 1#5 false 0#5 2#5 0#5)
  i224 : (c.fetch 0xa35b98#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.RegOffset (.gpr 19#5) (.gpr 20#5) .UXTX 0))
  i228 : (c.fetch 0xa35b9c#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.RegOffset (.gpr 19#5) (.gpr 21#5) .UXTX 3))
  i22c : (c.fetch 0xa35ba0#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 21#5) (.RegOffset (.gpr 5#5) (.gpr 20#5) .UXTX 0))
  i230 : (c.fetch 0xa35ba4#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 1#5 false 0#5 3#5 0#5)
  i234 : (c.fetch 0xa35ba8#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.RegOffset (.gpr 12#5) (.gpr 20#5) .UXTX 0))
  i238 : (c.fetch 0xa35bac#64).bind Arm64.decode = some (.ldrSimd .D64 3#5 (.RegOffset (.gpr 19#5) (.gpr 23#5) .UXTX 3))
  i23c : (c.fetch 0xa35bb0#64).bind Arm64.decode = some (.ldrSimd .D64 4#5 (.RegOffset (.gpr 19#5) (.gpr 21#5) .UXTX 3))
  i240 : (c.fetch 0xa35bb4#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 21#5) (.RegOffset (.gpr 7#5) (.gpr 20#5) .UXTX 0))
  i244 : (c.fetch 0xa35bb8#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 2#5 false 0#5 1#5 0#5)
  i248 : (c.fetch 0xa35bbc#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.RegOffset (.gpr 14#5) (.gpr 20#5) .UXTX 0))
  i24c : (c.fetch 0xa35bc0#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.RegOffset (.gpr 16#5) (.gpr 20#5) .UXTX 0))
  i250 : (c.fetch 0xa35bc4#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 3#5 false 0#5 1#5 0#5)
  i254 : (c.fetch 0xa35bc8#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.RegOffset (.gpr 17#5) (.gpr 20#5) .UXTX 0))
  i258 : (c.fetch 0xa35bcc#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 4#5 false 0#5 2#5 0#5)
  i25c : (c.fetch 0xa35bd0#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.RegOffset (.gpr 19#5) (.gpr 21#5) .UXTX 3))
  i260 : (c.fetch 0xa35bd4#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 2#5 false 0#5 1#5 0#5)
  i264 : (c.fetch 0xa35bd8#64).bind Arm64.decode = some (.strSimd .D64 0#5 (.RegOffset (.gpr 0#5) (.gpr 20#5) .UXTX 0))
  i268 : (c.fetch 0xa35bdc#64).bind Arm64.decode = some (.bCond .NE (0xa35b40#64 - 0xa35bdc#64))

private theorem origLoop_dec : ScalarLoopDec npApplyOrigCode :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem hookLoop_dec : ScalarLoopDec npApplyHookCode :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Lockstep invariant at the head of the scalar loop (`pc = 0xa35b40`). -/
private structure LoopHeadRel (Z : Word → Prop) (l r : State) : Prop where
  pcL : l.pc = 0xa35b40#64
  pcR : r.pc = 0xa35b40#64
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

/-- Flat mid-iteration lockstep state (zero nested `State` terms!). -/
private structure MidLS (Z : Word → Prop) (l0 r0 f : State) (pc : Word) (ps : PState) (l r : State) : Prop where
  sL : Core.Steps HwS (InD DL) l0 l
  sR : Core.Steps HwS (InD DR) r0 r
  runL : Core.Run HwS (InD DL) l f
  pcL : l.pc = pc
  pcR : r.pc = pc
  liveL : l.status = .Running
  liveR : r.status = .Running
  spL : l.sp = l0.sp
  spR : r.sp = r0.sp
  memL : l.mem = l0.mem
  memR : r.mem = r0.mem
  psL : l.pstate = ps
  psR : r.pstate = ps
  rEq : ∀ j : BitVec 5, j ≠ 28#5 → l.regs.read j = r.regs.read j
  r8 : l.regs.read 8#5 = l0.regs.read 8#5 + 1#64
  r22 : l.regs.read 22#5 = l0.regs.read 22#5

private theorem mid_ldrX {Z : Word → Prop} {l0 r0 f l r : State} {pc next : Word} {ps : PState} {rt rn : BitVec 5}
    (ht : rt ≠ 31#5) (hn : rn ≠ 31#5) (ht8 : rt ≠ 8#5) (ht22 : rt ≠ 22#5) (ht28 : rt ≠ 28#5)
    (hnext : pc + 4#64 = next) (hDL : DL.mem pc) (hDR : DR.mem pc)
    (hloadL : npApplyOrigCode.LoadedA l0.mem) (hloadR : npApplyHookCode.LoadedA r0.mem)
    (hmemZ : MemZ Z l0.mem r0.mem) (hperm : PermEqZ Z l0.mem r0.mem)
    (hdecL : (npApplyOrigCode.fetch pc).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr 20#5) .UXTX 0)))
    (hdecR : (npApplyHookCode.fetch pc).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr 20#5) .UXTX 0)))
    (hm : MidLS Z l0 r0 f pc ps l r) (hrn28 : rn ≠ 28#5)
    (hz : ∀ k < 8, ¬ Z (l.regs.read rn + l.regs.read 20#5 + BitVec.ofNat 64 k))
    (hrunF : f.status = .Running) :
    ∃ l' r', MidLS Z l0 r0 f next ps l' r' ∧
      (∀ d : BitVec 5, l'.readVReg64 d = l.readVReg64 d ∧ r'.readVReg64 d = r.readVReg64 d) := by
  obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp hdecL
  obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp hdecR
  have haddr : l.regs.read rn + l.regs.read 20#5 = r.regs.read rn + r.regs.read 20#5 := by
    rw [hm.rEq rn hrn28, hm.rEq 20#5 (by decide)]
  have hcrL : l.mem.canRead (l.regs.read rn + l.regs.read 20#5) 8 = true := by
    cases hm.runL with
    | done hnot => exact absurd ⟨hm.pcL ▸ hDL, hm.liveL⟩ hnot
    | step _ hst rest =>
      have hlive := run_next_running rest hrunF
      have hinv := hwStep_inv_fetch (s := l) (fetchMem_of_loaded (hm.memL ▸ hloadL) (hm.pcL ▸ hfL) hdL) (by intro h; cases h) hst
      exact canRead_of_ldr64_reg_running hn (by decide) (hinv ▸ hlive)
  have hcrR : r.mem.canRead (r.regs.read rn + r.regs.read 20#5) 8 = true := by
    rw [← haddr, hm.memR, ← permEqZ_canRead hperm hz, ← hm.memL]; exact hcrL
  have hvEq : l.mem.read64 (l.regs.read rn + l.regs.read 20#5) = r.mem.read64 (r.regs.read rn + r.regs.read 20#5) := by
    rw [← haddr, hm.memL, hm.memR]; exact hmemZ.read64 hz
  let v := l.mem.read64 (l.regs.read rn + l.regs.read 20#5)
  let l' : State := { l with pc := next, regs := l.regs.write rt v }
  let r' : State := { r with pc := next, regs := r.regs.write rt v }
  have stL : HwS l l' := by
    have := hwStep_of_fetch (s := l) hm.liveL (fetchMem_of_loaded (hm.memL ▸ hloadL) (hm.pcL ▸ hfL) hdL) (by intro h; cases h)
    rw [exec_ldr64_reg l ht hn (by decide) hcrL] at this
    simpa only [l', v, State.advancePC, setR, hm.pcL, hnext] using this
  have stR : HwS r r' := by
    have := hwStep_of_fetch (s := r) hm.liveR (fetchMem_of_loaded (hm.memR ▸ hloadR) (hm.pcR ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_ldr64_reg r ht hn (by decide) hcrR] at this
    simpa only [r', v, hvEq, State.advancePC, setR, hm.pcR, hnext] using this
  refine ⟨l', r', {
    sL := Core.Steps.trans hm.sL (.step ⟨hm.pcL ▸ hDL, hm.liveL⟩ stL (.refl _))
    sR := Core.Steps.trans hm.sR (.step ⟨hm.pcR ▸ hDR, hm.liveR⟩ stR (.refl _))
    runL := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) (.step ⟨hm.pcL ▸ hDL, hm.liveL⟩ stL (.refl _)) hm.runL
    pcL := rfl, pcR := rfl, liveL := hm.liveL, liveR := hm.liveR, spL := hm.spL, spR := hm.spR
    memL := hm.memL, memR := hm.memR, psL := hm.psL, psR := hm.psR
    rEq := fun j hj => by
      by_cases hjt : j = rt
      · subst hjt; simp [l', r']
      · simp [l', r', read_write_ne _ hjt, hm.rEq j hj]
    r8 := by simp [l', read_write_ne _ ht8.symm, hm.r8]
    r22 := by simp [l', read_write_ne _ ht22.symm, hm.r22] }, fun _ => ⟨rfl, rfl⟩⟩

private theorem mid_ldrD {Z : Word → Prop} {l0 r0 f l r : State} {pc next : Word} {ps : PState} {rt rn : BitVec 5}
    (hn : rn ≠ 31#5) (hrn28 : rn ≠ 28#5)
    (hnext : pc + 4#64 = next) (hDL : DL.mem pc) (hDR : DR.mem pc)
    (hloadL : npApplyOrigCode.LoadedA l0.mem) (hloadR : npApplyHookCode.LoadedA r0.mem)
    (hmemZ : MemZ Z l0.mem r0.mem) (hperm : PermEqZ Z l0.mem r0.mem)
    (hdecL : (npApplyOrigCode.fetch pc).bind Arm64.decode = some (.ldrSimd .D64 rt (.RegOffset (.gpr rn) (.gpr 20#5) .UXTX 0)))
    (hdecR : (npApplyHookCode.fetch pc).bind Arm64.decode = some (.ldrSimd .D64 rt (.RegOffset (.gpr rn) (.gpr 20#5) .UXTX 0)))
    (hm : MidLS Z l0 r0 f pc ps l r)
    (hz : ∀ k < 8, ¬ Z (l.regs.read rn + l.regs.read 20#5 + BitVec.ofNat 64 k))
    (hrunF : f.status = .Running) :
    ∃ l' r', MidLS Z l0 r0 f next ps l' r' ∧
      l'.readVReg64 rt = r'.readVReg64 rt ∧
      (∀ d : BitVec 5, d ≠ rt → l'.readVReg64 d = l.readVReg64 d ∧ r'.readVReg64 d = r.readVReg64 d) := by
  obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp hdecL
  obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp hdecR
  have haddr : l.regs.read rn + l.regs.read 20#5 = r.regs.read rn + r.regs.read 20#5 := by
    rw [hm.rEq rn hrn28, hm.rEq 20#5 (by decide)]
  have hcrL : l.mem.canRead (l.regs.read rn + l.regs.read 20#5) 8 = true := by
    cases hm.runL with
    | done hnot => exact absurd ⟨hm.pcL ▸ hDL, hm.liveL⟩ hnot
    | step _ hst rest =>
      have hlive := run_next_running rest hrunF
      have hinv := hwStep_inv_fetch (s := l) (fetchMem_of_loaded (hm.memL ▸ hloadL) (hm.pcL ▸ hfL) hdL) (by intro h; cases h) hst
      exact canRead_of_ldrD_reg_running hn (by decide) (hinv ▸ hlive)
  have hcrR : r.mem.canRead (r.regs.read rn + r.regs.read 20#5) 8 = true := by
    rw [← haddr, hm.memR, ← permEqZ_canRead hperm hz, ← hm.memL]; exact hcrL
  have hvEq : l.mem.read64 (l.regs.read rn + l.regs.read 20#5) = r.mem.read64 (r.regs.read rn + r.regs.read 20#5) := by
    rw [← haddr, hm.memL, hm.memR]; exact hmemZ.read64 hz
  let v := l.mem.read64 (l.regs.read rn + l.regs.read 20#5)
  let l' : State := { l with pc := next, vregs := l.vregs.write rt (v.zeroExtend 128) }
  let r' : State := { r with pc := next, vregs := r.vregs.write rt (v.zeroExtend 128) }
  have stL : HwS l l' := by
    have := hwStep_of_fetch (s := l) hm.liveL (fetchMem_of_loaded (hm.memL ▸ hloadL) (hm.pcL ▸ hfL) hdL) (by intro h; cases h)
    rw [exec_ldr_d_reg l rt hn (by decide) hcrL] at this
    simpa only [l', v, State.advancePC, setD, hm.pcL, hnext] using this
  have stR : HwS r r' := by
    have := hwStep_of_fetch (s := r) hm.liveR (fetchMem_of_loaded (hm.memR ▸ hloadR) (hm.pcR ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_ldr_d_reg r rt hn (by decide) hcrR] at this
    simpa only [r', v, hvEq, State.advancePC, setD, hm.pcR, hnext] using this
  refine ⟨l', r', {
    sL := Core.Steps.trans hm.sL (.step ⟨hm.pcL ▸ hDL, hm.liveL⟩ stL (.refl _))
    sR := Core.Steps.trans hm.sR (.step ⟨hm.pcR ▸ hDR, hm.liveR⟩ stR (.refl _))
    runL := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) (.step ⟨hm.pcL ▸ hDL, hm.liveL⟩ stL (.refl _)) hm.runL
    pcL := rfl, pcR := rfl, liveL := hm.liveL, liveR := hm.liveR, spL := hm.spL, spR := hm.spR
    memL := hm.memL, memR := hm.memR, psL := hm.psL, psR := hm.psR
    rEq := hm.rEq, r8 := hm.r8, r22 := hm.r22 },
    by simp only [State.readVReg64, State.readVReg128, l', r', vread64_write_eq],
    fun d hd => ⟨by simp only [State.readVReg64, State.readVReg128, l', vread64_write_ne _ hd],
      by simp only [State.readVReg64, State.readVReg128, r', vread64_write_ne _ hd]⟩⟩

private theorem mid_ldrU {Z : Word → Prop} {l0 r0 f l r : State} {pc next : Word} {ps : PState} {rt rm : BitVec 5}
    (hm' : rm ≠ 31#5) (hrm28 : rm ≠ 28#5)
    (hnext : pc + 4#64 = next) (hDL : DL.mem pc) (hDR : DR.mem pc)
    (hloadL : npApplyOrigCode.LoadedA l0.mem) (hloadR : npApplyHookCode.LoadedA r0.mem)
    (hmemZ : MemZ Z l0.mem r0.mem) (hperm : PermEqZ Z l0.mem r0.mem)
    (hdecL : (npApplyOrigCode.fetch pc).bind Arm64.decode = some (.ldrSimd .D64 rt (.RegOffset (.gpr 19#5) (.gpr rm) .UXTX 3)))
    (hdecR : (npApplyHookCode.fetch pc).bind Arm64.decode = some (.ldrSimd .D64 rt (.RegOffset (.gpr 19#5) (.gpr rm) .UXTX 3)))
    (hm : MidLS Z l0 r0 f pc ps l r)
    (hz : ∀ k < 8, ¬ Z (l.regs.read 19#5 + (l.regs.read rm <<< 3) + BitVec.ofNat 64 k))
    (hrunF : f.status = .Running) :
    ∃ l' r', MidLS Z l0 r0 f next ps l' r' ∧
      l'.readVReg64 rt = r'.readVReg64 rt ∧
      (∀ d : BitVec 5, d ≠ rt → l'.readVReg64 d = l.readVReg64 d ∧ r'.readVReg64 d = r.readVReg64 d) := by
  obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp hdecL
  obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp hdecR
  have haddr : l.regs.read 19#5 + (l.regs.read rm <<< 3) = r.regs.read 19#5 + (r.regs.read rm <<< 3) := by
    rw [hm.rEq 19#5 (by decide), hm.rEq rm hrm28]
  have hcrL : l.mem.canRead (l.regs.read 19#5 + (l.regs.read rm <<< 3)) 8 = true := by
    cases hm.runL with
    | done hnot => exact absurd ⟨hm.pcL ▸ hDL, hm.liveL⟩ hnot
    | step _ hst rest =>
      have hlive := run_next_running rest hrunF
      have hinv := hwStep_inv_fetch (s := l) (fetchMem_of_loaded (hm.memL ▸ hloadL) (hm.pcL ▸ hfL) hdL) (by intro h; cases h) hst
      exact canRead_of_ldrD_shl3_running (by decide) hm' (hinv ▸ hlive)
  have hcrR : r.mem.canRead (r.regs.read 19#5 + (r.regs.read rm <<< 3)) 8 = true := by
    rw [← haddr, hm.memR, ← permEqZ_canRead hperm hz, ← hm.memL]; exact hcrL
  have hvEq : l.mem.read64 (l.regs.read 19#5 + (l.regs.read rm <<< 3)) =
      r.mem.read64 (r.regs.read 19#5 + (r.regs.read rm <<< 3)) := by
    rw [← haddr, hm.memL, hm.memR]; exact hmemZ.read64 hz
  let v := l.mem.read64 (l.regs.read 19#5 + (l.regs.read rm <<< 3))
  let l' : State := { l with pc := next, vregs := l.vregs.write rt (v.zeroExtend 128) }
  let r' : State := { r with pc := next, vregs := r.vregs.write rt (v.zeroExtend 128) }
  have stL : HwS l l' := by
    have := hwStep_of_fetch (s := l) hm.liveL (fetchMem_of_loaded (hm.memL ▸ hloadL) (hm.pcL ▸ hfL) hdL) (by intro h; cases h)
    rw [exec_ldr_d_reg_lsl3 l rt (by decide) hm' hcrL] at this
    simpa only [l', v, State.advancePC, setD, hm.pcL, hnext] using this
  have stR : HwS r r' := by
    have := hwStep_of_fetch (s := r) hm.liveR (fetchMem_of_loaded (hm.memR ▸ hloadR) (hm.pcR ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_ldr_d_reg_lsl3 r rt (by decide) hm' hcrR] at this
    simpa only [r', v, hvEq, State.advancePC, setD, hm.pcR, hnext] using this
  refine ⟨l', r', {
    sL := Core.Steps.trans hm.sL (.step ⟨hm.pcL ▸ hDL, hm.liveL⟩ stL (.refl _))
    sR := Core.Steps.trans hm.sR (.step ⟨hm.pcR ▸ hDR, hm.liveR⟩ stR (.refl _))
    runL := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) (.step ⟨hm.pcL ▸ hDL, hm.liveL⟩ stL (.refl _)) hm.runL
    pcL := rfl, pcR := rfl, liveL := hm.liveL, liveR := hm.liveR, spL := hm.spL, spR := hm.spR
    memL := hm.memL, memR := hm.memR, psL := hm.psL, psR := hm.psR
    rEq := hm.rEq, r8 := hm.r8, r22 := hm.r22 },
    by simp only [State.readVReg64, State.readVReg128, l', r', vread64_write_eq],
    fun d hd => ⟨by simp only [State.readVReg64, State.readVReg128, l', vread64_write_ne _ hd],
      by simp only [State.readVReg64, State.readVReg128, r', vread64_write_ne _ hd]⟩⟩

private theorem mid_fmadd {Z : Word → Prop} {l0 r0 f l r : State} {pc next : Word} {ps : PState} {rn rm : BitVec 5}
    (hnext : pc + 4#64 = next) (hDL : DL.mem pc) (hDR : DR.mem pc)
    (hloadL : npApplyOrigCode.LoadedA l0.mem) (hloadR : npApplyHookCode.LoadedA r0.mem)
    (hdecL : (npApplyOrigCode.fetch pc).bind Arm64.decode = some (.fpDataProc3 1#2 false rm false 0#5 rn 0#5))
    (hdecR : (npApplyHookCode.fetch pc).bind Arm64.decode = some (.fpDataProc3 1#2 false rm false 0#5 rn 0#5))
    (hm : MidLS Z l0 r0 f pc ps l r)
    (h0 : l.readVReg64 0#5 = r.readVReg64 0#5)
    (hn : l.readVReg64 rn = r.readVReg64 rn) (hm' : l.readVReg64 rm = r.readVReg64 rm) :
    ∃ l' r', MidLS Z l0 r0 f next ps l' r' ∧
      l'.readVReg64 0#5 = r'.readVReg64 0#5 ∧
      (∀ d : BitVec 5, d ≠ 0#5 → l'.readVReg64 d = l.readVReg64 d ∧ r'.readVReg64 d = r.readVReg64 d) := by
  obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp hdecL
  obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp hdecR
  let v := fpFma64 (l.readVReg64 0#5) (l.readVReg64 rn) (l.readVReg64 rm)
  let fl := evalFp3OpFlags64 false false (l.readVReg64 rn) (l.readVReg64 rm) (l.readVReg64 0#5)
  let l' : State := { l with pc := next, vregs := l.vregs.write 0#5 (v.zeroExtend 128), fpsr := l.fpsr ||| fl }
  let r' : State := { r with pc := next, vregs := r.vregs.write 0#5 (v.zeroExtend 128), fpsr := r.fpsr ||| fl }
  have stL : HwS l l' := by
    have := hwStep_of_fetch (s := l) hm.liveL (fetchMem_of_loaded (hm.memL ▸ hloadL) (hm.pcL ▸ hfL) hdL) (by intro h; cases h)
    rw [exec_fmadd64 l 0#5 rn rm 0#5] at this
    simpa only [l', v, fl, State.advancePC, State.orFpsr, setD, hm.pcL, hnext] using this
  have stR : HwS r r' := by
    have := hwStep_of_fetch (s := r) hm.liveR (fetchMem_of_loaded (hm.memR ▸ hloadR) (hm.pcR ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_fmadd64 r 0#5 rn rm 0#5] at this
    simpa only [r', v, fl, h0, hn, hm', State.advancePC, State.orFpsr, setD, hm.pcR, hnext] using this
  refine ⟨l', r', {
    sL := Core.Steps.trans hm.sL (.step ⟨hm.pcL ▸ hDL, hm.liveL⟩ stL (.refl _))
    sR := Core.Steps.trans hm.sR (.step ⟨hm.pcR ▸ hDR, hm.liveR⟩ stR (.refl _))
    runL := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) (.step ⟨hm.pcL ▸ hDL, hm.liveL⟩ stL (.refl _)) hm.runL
    pcL := rfl, pcR := rfl, liveL := hm.liveL, liveR := hm.liveR, spL := hm.spL, spR := hm.spR
    memL := hm.memL, memR := hm.memR, psL := hm.psL, psR := hm.psR
    rEq := hm.rEq, r8 := hm.r8, r22 := hm.r22 },
    by simp only [State.readVReg64, State.readVReg128, l', r', vread64_write_eq],
    fun d hd => ⟨by simp only [State.readVReg64, State.readVReg128, l', vread64_write_ne _ hd],
      by simp only [State.readVReg64, State.readVReg128, r', vread64_write_ne _ hd]⟩⟩

private theorem vEq_step {l r l' r' : State} {d : BitVec 5}
    (h : l.readVReg64 d = r.readVReg64 d) (hp : l'.readVReg64 d = l.readVReg64 d ∧ r'.readVReg64 d = r.readVReg64 d) :
    l'.readVReg64 d = r'.readVReg64 d := by rw [hp.1, hp.2, h]

/-- Lockstep ONE full iteration (`0xa35b40..0xa35bdc`) with opaque existential intermediate states. -/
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
  -- 1cc..1d4: lsl x20, x8, #3; add x8, x8, #1; cmp x22, x8
  let off := l.regs.read 8#5 <<< 3
  let iNext := l.regs.read 8#5 + 1#64
  let ps := (AddWithCarry64 (l.regs.read 22#5) (~~~iNext) true).2
  let l1 : State := { l with pc := 0xa35b44#64, regs := l.regs.write 20#5 off }
  let r1 : State := { r with pc := 0xa35b44#64, regs := r.regs.write 20#5 off }
  let l2 : State := { l with pc := 0xa35b48#64, regs := (l.regs.write 20#5 off).write 8#5 iNext }
  let r2 : State := { r with pc := 0xa35b48#64, regs := (r.regs.write 20#5 off).write 8#5 iNext }
  let l3 : State := { l with pc := 0xa35b4c#64, regs := (l.regs.write 20#5 off).write 8#5 iNext, pstate := ps }
  let r3 : State := { r with pc := 0xa35b4c#64, regs := (r.regs.write 20#5 off).write 8#5 iNext, pstate := ps }
  have stL0 : HwS l l1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dL.i1cc
    have := hwStep_of_fetch (s := l) hr.liveL (fetchMem_of_loaded hr.loadL (hr.pcL ▸ hf) hd) (by intro h; cases h)
    rw [exec_lsl3_64 l (by decide) (by decide)] at this; simpa [l1, off, hr.pcL, State.advancePC, setR] using this
  have stR0 : HwS r r1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dR.i1cc
    have := hwStep_of_fetch (s := r) hr.liveR (fetchMem_of_loaded hr.loadRH (hr.pcR ▸ hf) hd) (by intro h; cases h)
    rw [exec_lsl3_64 r (by decide) (by decide)] at this; simpa [r1, off, hr.pcR, h8Eq, State.advancePC, setR] using this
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
  have stL2 : HwS l2 l3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dL.i1d4
    have := hwStep_of_fetch (s := l2) hr.liveL (fetchMem_of_loaded hr.loadL hf hd) (by intro h; cases h)
    rw [exec_cmp_reg l2 (by decide) (by decide)] at this
    simpa [l3, l2, ps, State.advancePC, State.setPState, read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 20#5)] using this
  have stR2 : HwS r2 r3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dR.i1d4
    have := hwStep_of_fetch (s := r2) hr.liveR (fetchMem_of_loaded hr.loadRH hf hd) (by intro h; cases h)
    rw [exec_cmp_reg r2 (by decide) (by decide)] at this
    simpa [r3, r2, ps, h22Eq, State.advancePC, State.setPState, read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 20#5)] using this
  have sL3 : Core.Steps HwS (InD DL) l l3 :=
    .step ⟨memDL_of 0xa35b40#64 hr.pcL (by decide), hr.liveL⟩ stL0
    (.step ⟨memDL_of 0xa35b44#64 rfl (by decide), hr.liveL⟩ stL1
    (.step ⟨memDL_of 0xa35b48#64 rfl (by decide), hr.liveL⟩ stL2 (.refl _)))
  have sR3 : Core.Steps HwS (InD DR) r r3 :=
    .step ⟨memDR_of 0xa35b40#64 hr.pcR (by decide), hr.liveR⟩ stR0
    (.step ⟨memDR_of 0xa35b44#64 rfl (by decide), hr.liveR⟩ stR1
    (.step ⟨memDR_of 0xa35b48#64 rfl (by decide), hr.liveR⟩ stR2 (.refl _)))
  have runL3 := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) sL3 runL
  -- 1d8, 1dc: ldr x21, [x2, x20]; ldr x23, [x18, x20] -> builds `MidLS` at `0xa35b54`!
  have r3Eq : ∀ j : BitVec 5, j ≠ 21#5 → j ≠ 23#5 → j ≠ 28#5 → l3.regs.read j = r3.regs.read j := by
    intro j h21 h23 h28
    by_cases h8 : j = 8#5
    · subst h8; simp [l3, r3]
    · by_cases h20 : j = 20#5
      · subst h20; simp [l3, r3, read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 8#5)]
      · simp [l3, r3, read_write_ne _ h8, read_write_ne _ h20, rEq j h20 h21 h23 h28]
  -- 1d8
  obtain ⟨_, hfL1d8, hdL1d8⟩ := Option.bind_eq_some_iff.mp dL.i1d8
  obtain ⟨_, hfR1d8, hdR1d8⟩ := Option.bind_eq_some_iff.mp dR.i1d8
  have hz3 := hr.avoidsZ l3 sL3 (l3.regs.read 2#5 + l3.regs.read 20#5) (by simp [tailDataAddr, l3])
  have ha3 : l3.regs.read 2#5 + l3.regs.read 20#5 = r3.regs.read 2#5 + r3.regs.read 20#5 := by
    rw [r3Eq 2#5 (by decide) (by decide) (by decide), r3Eq 20#5 (by decide) (by decide) (by decide)]
  have hcr3L : l3.mem.canRead (l3.regs.read 2#5 + l3.regs.read 20#5) 8 = true := by
    obtain ⟨_, hst, rest⟩ := run_step_of_inD runL3 ⟨memDL_of (s := l3) 0xa35b4c#64 rfl (by decide), hr.liveL⟩
    have hinv := hwStep_inv_fetch (s := l3) (fetchMem_of_loaded hr.loadL hfL1d8 hdL1d8) (by intro h; cases h) hst
    exact canRead_of_ldr64_reg_running (by decide) (by decide) (hinv ▸ run_next_running rest hrunF)
  have hcr3R : r3.mem.canRead (r3.regs.read 2#5 + r3.regs.read 20#5) 8 = true := by
    rw [← ha3, ← permEqZ_canRead hr.permEq hz3]; exact hcr3L
  let k0 := l.mem.read64 (l3.regs.read 2#5 + l3.regs.read 20#5)
  have hk0 : k0 = r.mem.read64 (r3.regs.read 2#5 + r3.regs.read 20#5) := by rw [← ha3]; exact hr.memZ.read64 hz3
  let l4 : State := { l with pc := 0xa35b50#64, pstate := ps, regs := ((l.regs.write 20#5 off).write 8#5 iNext).write 21#5 k0 }
  let r4 : State := { r with pc := 0xa35b50#64, pstate := ps, regs := ((r.regs.write 20#5 off).write 8#5 iNext).write 21#5 k0 }
  have stL3 : HwS l3 l4 := by
    have := hwStep_of_fetch (s := l3) hr.liveL (fetchMem_of_loaded hr.loadL hfL1d8 hdL1d8) (by intro h; cases h)
    rw [exec_ldr64_reg l3 (by decide) (by decide) (by decide) hcr3L] at this; simpa [l4, l3, k0, State.advancePC, setR] using this
  have stR3 : HwS r3 r4 := by
    have := hwStep_of_fetch (s := r3) hr.liveR (fetchMem_of_loaded hr.loadRH hfR1d8 hdR1d8) (by intro h; cases h)
    rw [exec_ldr64_reg r3 (by decide) (by decide) (by decide) hcr3R] at this; simpa [r4, r3, k0, hk0, State.advancePC, setR] using this
  have sL4 := Core.Steps.trans sL3 (.step ⟨memDL_of (s := l3) 0xa35b4c#64 rfl (by decide), hr.liveL⟩ stL3 (.refl _))
  have sR4 := Core.Steps.trans sR3 (.step ⟨memDR_of (s := r3) 0xa35b4c#64 rfl (by decide), hr.liveR⟩ stR3 (.refl _))
  have runL4 := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) (.step ⟨memDL_of (s := l3) 0xa35b4c#64 rfl (by decide), hr.liveL⟩ stL3 (.refl _)) runL3
  -- 1dc
  obtain ⟨_, hfL1dc, hdL1dc⟩ := Option.bind_eq_some_iff.mp dL.i1dc
  obtain ⟨_, hfR1dc, hdR1dc⟩ := Option.bind_eq_some_iff.mp dR.i1dc
  have hz4 := hr.avoidsZ l4 sL4 (l4.regs.read 18#5 + l4.regs.read 20#5) (by simp [tailDataAddr, l4])
  have ha4 : l4.regs.read 18#5 + l4.regs.read 20#5 = r4.regs.read 18#5 + r4.regs.read 20#5 := by
    simp [l4, r4, read_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 21#5), read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 21#5),
      read_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 20#5),
      read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 8#5), rEq 18#5 (by decide) (by decide) (by decide) (by decide)]
  have hcr4L : l4.mem.canRead (l4.regs.read 18#5 + l4.regs.read 20#5) 8 = true := by
    obtain ⟨_, hst, rest⟩ := run_step_of_inD runL4 ⟨memDL_of (s := l4) 0xa35b50#64 rfl (by decide), hr.liveL⟩
    have hinv := hwStep_inv_fetch (s := l4) (fetchMem_of_loaded hr.loadL hfL1dc hdL1dc) (by intro h; cases h) hst
    exact canRead_of_ldr64_reg_running (by decide) (by decide) (hinv ▸ run_next_running rest hrunF)
  have hcr4R : r4.mem.canRead (r4.regs.read 18#5 + r4.regs.read 20#5) 8 = true := by
    rw [← ha4, ← permEqZ_canRead hr.permEq hz4]; exact hcr4L
  let k1 := l.mem.read64 (l4.regs.read 18#5 + l4.regs.read 20#5)
  have hk1 : k1 = r.mem.read64 (r4.regs.read 18#5 + r4.regs.read 20#5) := by rw [← ha4]; exact hr.memZ.read64 hz4
  let l5 : State := { l with pc := 0xa35b54#64, pstate := ps, regs := (((l.regs.write 20#5 off).write 8#5 iNext).write 21#5 k0).write 23#5 k1 }
  let r5 : State := { r with pc := 0xa35b54#64, pstate := ps, regs := (((r.regs.write 20#5 off).write 8#5 iNext).write 21#5 k0).write 23#5 k1 }
  have stL4 : HwS l4 l5 := by
    have := hwStep_of_fetch (s := l4) hr.liveL (fetchMem_of_loaded hr.loadL hfL1dc hdL1dc) (by intro h; cases h)
    rw [exec_ldr64_reg l4 (by decide) (by decide) (by decide) hcr4L] at this; simpa [l5, l4, k1, State.advancePC, setR] using this
  have stR4 : HwS r4 r5 := by
    have := hwStep_of_fetch (s := r4) hr.liveR (fetchMem_of_loaded hr.loadRH hfR1dc hdR1dc) (by intro h; cases h)
    rw [exec_ldr64_reg r4 (by decide) (by decide) (by decide) hcr4R] at this; simpa [r5, r4, k1, hk1, State.advancePC, setR] using this
  have hm5 : MidLS Z l r f 0xa35b54#64 ps l5 r5 := {
    sL := Core.Steps.trans sL4 (.step ⟨memDL_of (s := l4) 0xa35b50#64 rfl (by decide), hr.liveL⟩ stL4 (.refl _))
    sR := Core.Steps.trans sR4 (.step ⟨memDR_of (s := r4) 0xa35b50#64 rfl (by decide), hr.liveR⟩ stR4 (.refl _))
    runL := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) (.step ⟨memDL_of (s := l4) 0xa35b50#64 rfl (by decide), hr.liveL⟩ stL4 (.refl _)) runL4
    pcL := rfl, pcR := rfl, liveL := hr.liveL, liveR := hr.liveR, spL := rfl, spR := rfl
    memL := rfl, memR := rfl, psL := rfl, psR := rfl
    rEq := fun j h28 => by
      by_cases h23 : j = 23#5
      · subst h23; simp [l5, r5]
      · by_cases h21 : j = 21#5
        · subst h21; simp [l5, r5, read_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 23#5)]
        · by_cases h8 : j = 8#5
          · subst h8; simp [l5, r5, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 23#5), read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 21#5)]
          · by_cases h20 : j = 20#5
            · subst h20; simp [l5, r5, read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 23#5), read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 21#5), read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 8#5)]
            · simp [l5, r5, read_write_ne _ h23, read_write_ne _ h21, read_write_ne _ h8, read_write_ne _ h20, rEq j h20 h21 h23 h28]
    r8 := by simp [l5, iNext, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 23#5), read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 21#5)]
    r22 := by simp [l5, read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 23#5), read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 21#5), read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 20#5)] }
  -- Now chain 1e0..260 via opaque `MidLS` helpers (each step takes < 2ms)!
  obtain ⟨l6, r6, hm6, d0_6, _⟩ := mid_ldrD (by decide) (by decide) rfl (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i1e0 dR.i1e0 hm5 (hr.avoidsZ l5 hm5.sL _ (by simp [tailDataAddr, hm5.pcL])) hrunF
  obtain ⟨l7, r7, hm7, d2_7, vp7⟩ := mid_ldrD (by decide) (by decide) rfl (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i1e4 dR.i1e4 hm6 (hr.avoidsZ l6 hm6.sL _ (by simp [tailDataAddr, hm6.pcL])) hrunF
  have d0_7 := vEq_step d0_6 (vp7 0#5 (by decide))
  obtain ⟨l8, r8, hm8, d1_8, vp8⟩ := mid_ldrU (by decide) (by decide) rfl (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i1e8 dR.i1e8 hm7 (hr.avoidsZ l7 hm7.sL _ (by simp [tailDataAddr, hm7.pcL])) hrunF
  have d0_8 := vEq_step d0_7 (vp8 0#5 (by decide)); have d2_8 := vEq_step d2_7 (vp8 2#5 (by decide))
  obtain ⟨l9, r9, hm9, vp9⟩ := mid_ldrX (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i1ec dR.i1ec hm8 (by decide) (hr.avoidsZ l8 hm8.sL _ (by simp [tailDataAddr, hm8.pcL])) hrunF
  have d0_9 := vEq_step d0_8 (vp9 0#5); have d1_9 := vEq_step d1_8 (vp9 1#5); have d2_9 := vEq_step d2_8 (vp9 2#5)
  obtain ⟨l10, r10, hm10, d3_10, vp10⟩ := mid_ldrU (by decide) (by decide) rfl (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i1f0 dR.i1f0 hm9 (hr.avoidsZ l9 hm9.sL _ (by simp [tailDataAddr, hm9.pcL])) hrunF
  have d0_10 := vEq_step d0_9 (vp10 0#5 (by decide)); have d1_10 := vEq_step d1_9 (vp10 1#5 (by decide)); have d2_10 := vEq_step d2_9 (vp10 2#5 (by decide))
  obtain ⟨l11, r11, hm11, vp11⟩ := mid_ldrX (next := 0xa35b6c#64) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i1f4 dR.i1f4 hm10 (by decide) (hr.avoidsZ l10 hm10.sL _ (by simp [tailDataAddr, hm10.pcL])) hrunF
  have d0_11 := vEq_step d0_10 (vp11 0#5); have d1_11 := vEq_step d1_10 (vp11 1#5); have d2_11 := vEq_step d2_10 (vp11 2#5); have d3_11 := vEq_step d3_10 (vp11 3#5)
  -- 1f8: fmul d0, d0, d1
  obtain ⟨l12, r12, hm12, d0_12, vp12⟩ : ∃ l' r', MidLS Z l r f 0xa35b70#64 ps l' r' ∧
      l'.readVReg64 0#5 = r'.readVReg64 0#5 ∧
      (∀ d : BitVec 5, d ≠ 0#5 → l'.readVReg64 d = l11.readVReg64 d ∧ r'.readVReg64 d = r11.readVReg64 d) := by
    obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dL.i1f8
    obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp dR.i1f8
    let v := fpMul64 (l11.readVReg64 0#5) (l11.readVReg64 1#5)
    let fl := evalFp2OpFlags64 0#4 (l11.readVReg64 0#5) (l11.readVReg64 1#5)
    let l' : State := { l11 with pc := 0xa35b70#64, vregs := l11.vregs.write 0#5 (v.zeroExtend 128), fpsr := l11.fpsr ||| fl }
    let r' : State := { r11 with pc := 0xa35b70#64, vregs := r11.vregs.write 0#5 (v.zeroExtend 128), fpsr := r11.fpsr ||| fl }
    have stL : HwS l11 l' := by
      have := hwStep_of_fetch (s := l11) hm11.liveL (fetchMem_of_loaded (hm11.memL ▸ hr.loadL) (hm11.pcL ▸ hfL) hdL) (by intro h; cases h)
      rw [exec_fmul64 l11 0#5 0#5 1#5] at this
      simpa only [l', v, fl, State.advancePC, State.orFpsr, setD, hm11.pcL,
        show (0xa35b6c#64 : Word) + 4#64 = 0xa35b70#64 by decide] using this
    have stR : HwS r11 r' := by
      have := hwStep_of_fetch (s := r11) hm11.liveR (fetchMem_of_loaded (hm11.memR ▸ hr.loadRH) (hm11.pcR ▸ hfR) hdR) (by intro h; cases h)
      rw [exec_fmul64 r11 0#5 0#5 1#5] at this
      simpa only [r', v, fl, d0_11, d1_11, State.advancePC, State.orFpsr, setD, hm11.pcR,
        show (0xa35b6c#64 : Word) + 4#64 = 0xa35b70#64 by decide] using this
    exact ⟨l', r', {
      sL := Core.Steps.trans hm11.sL (.step ⟨hm11.pcL ▸ (by decide : DL.mem 0xa35b6c#64), hm11.liveL⟩ stL (.refl _))
      sR := Core.Steps.trans hm11.sR (.step ⟨hm11.pcR ▸ (by decide : DR.mem 0xa35b6c#64), hm11.liveR⟩ stR (.refl _))
      runL := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) (.step ⟨hm11.pcL ▸ (by decide : DL.mem 0xa35b6c#64), hm11.liveL⟩ stL (.refl _)) hm11.runL
      pcL := rfl, pcR := rfl, liveL := hm11.liveL, liveR := hm11.liveR, spL := hm11.spL, spR := hm11.spR
      memL := hm11.memL, memR := hm11.memR, psL := hm11.psL, psR := hm11.psR
      rEq := hm11.rEq, r8 := hm11.r8, r22 := hm11.r22 },
      by simp only [State.readVReg64, State.readVReg128, l', r', vread64_write_eq],
      fun d hd => ⟨by simp only [State.readVReg64, State.readVReg128, l', vread64_write_ne _ hd],
      by simp only [State.readVReg64, State.readVReg128, r', vread64_write_ne _ hd]⟩⟩
  have d2_12 := vEq_step d2_11 (vp12 2#5 (by decide)); have d3_12 := vEq_step d3_11 (vp12 3#5 (by decide))
  obtain ⟨l13, r13, hm13, d1_13, vp13⟩ := mid_ldrD (by decide) (by decide) rfl (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i1fc dR.i1fc hm12 (hr.avoidsZ l12 hm12.sL _ (by simp [tailDataAddr, hm12.pcL])) hrunF
  have d0_13 := vEq_step d0_12 (vp13 0#5 (by decide)); have d2_13 := vEq_step d2_12 (vp13 2#5 (by decide)); have d3_13 := vEq_step d3_12 (vp13 3#5 (by decide))
  obtain ⟨l14, r14, hm14, d4_14, vp14⟩ := mid_ldrU (by decide) (by decide) rfl (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i200 dR.i200 hm13 (hr.avoidsZ l13 hm13.sL _ (by simp [tailDataAddr, hm13.pcL])) hrunF
  have d0_14 := vEq_step d0_13 (vp14 0#5 (by decide)); have d1_14 := vEq_step d1_13 (vp14 1#5 (by decide)); have d2_14 := vEq_step d2_13 (vp14 2#5 (by decide)); have d3_14 := vEq_step d3_13 (vp14 3#5 (by decide))
  obtain ⟨l15, r15, hm15, vp15⟩ := mid_ldrX (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i204 dR.i204 hm14 (by decide) (hr.avoidsZ l14 hm14.sL _ (by simp [tailDataAddr, hm14.pcL])) hrunF
  have d0_15 := vEq_step d0_14 (vp15 0#5); have d1_15 := vEq_step d1_14 (vp15 1#5); have d2_15 := vEq_step d2_14 (vp15 2#5); have d3_15 := vEq_step d3_14 (vp15 3#5); have d4_15 := vEq_step d4_14 (vp15 4#5)
  obtain ⟨l16, r16, hm16, d0_16, vp16⟩ := mid_fmadd rfl (by decide) (by decide) hr.loadL hr.loadRH dL.i208 dR.i208 hm15 d0_15 d2_15 d3_15
  have d1_16 := vEq_step d1_15 (vp16 1#5 (by decide)); have d4_16 := vEq_step d4_15 (vp16 4#5 (by decide))
  obtain ⟨l17, r17, hm17, d2_17, vp17⟩ := mid_ldrD (by decide) (by decide) rfl (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i20c dR.i20c hm16 (hr.avoidsZ l16 hm16.sL _ (by simp [tailDataAddr, hm16.pcL])) hrunF
  have d0_17 := vEq_step d0_16 (vp17 0#5 (by decide)); have d1_17 := vEq_step d1_16 (vp17 1#5 (by decide)); have d4_17 := vEq_step d4_16 (vp17 4#5 (by decide))
  obtain ⟨l18, r18, hm18, d3_18, vp18⟩ := mid_ldrD (by decide) (by decide) rfl (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i210 dR.i210 hm17 (hr.avoidsZ l17 hm17.sL _ (by simp [tailDataAddr, hm17.pcL])) hrunF
  have d0_18 := vEq_step d0_17 (vp18 0#5 (by decide)); have d1_18 := vEq_step d1_17 (vp18 1#5 (by decide)); have d2_18 := vEq_step d2_17 (vp18 2#5 (by decide)); have d4_18 := vEq_step d4_17 (vp18 4#5 (by decide))
  obtain ⟨l19, r19, hm19, d0_19, vp19⟩ := mid_fmadd rfl (by decide) (by decide) hr.loadL hr.loadRH dL.i214 dR.i214 hm18 d0_18 d1_18 d4_18
  have d2_19 := vEq_step d2_18 (vp19 2#5 (by decide)); have d3_19 := vEq_step d3_18 (vp19 3#5 (by decide))
  obtain ⟨l20, r20, hm20, d1_20, vp20⟩ := mid_ldrU (by decide) (by decide) rfl (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i218 dR.i218 hm19 (hr.avoidsZ l19 hm19.sL _ (by simp [tailDataAddr, hm19.pcL])) hrunF
  have d0_20 := vEq_step d0_19 (vp20 0#5 (by decide)); have d2_20 := vEq_step d2_19 (vp20 2#5 (by decide)); have d3_20 := vEq_step d3_19 (vp20 3#5 (by decide))
  obtain ⟨l21, r21, hm21, vp21⟩ := mid_ldrX (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i21c dR.i21c hm20 (by decide) (hr.avoidsZ l20 hm20.sL _ (by simp [tailDataAddr, hm20.pcL])) hrunF
  have d0_21 := vEq_step d0_20 (vp21 0#5); have d1_21 := vEq_step d1_20 (vp21 1#5); have d2_21 := vEq_step d2_20 (vp21 2#5); have d3_21 := vEq_step d3_20 (vp21 3#5)
  obtain ⟨l22, r22, hm22, d0_22, vp22⟩ := mid_fmadd rfl (by decide) (by decide) hr.loadL hr.loadRH dL.i220 dR.i220 hm21 d0_21 d2_21 d1_21
  have d3_22 := vEq_step d3_21 (vp22 3#5 (by decide))
  obtain ⟨l23, r23, hm23, d1_23, vp23⟩ := mid_ldrD (by decide) (by decide) rfl (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i224 dR.i224 hm22 (hr.avoidsZ l22 hm22.sL _ (by simp [tailDataAddr, hm22.pcL])) hrunF
  have d0_23 := vEq_step d0_22 (vp23 0#5 (by decide)); have d3_23 := vEq_step d3_22 (vp23 3#5 (by decide))
  obtain ⟨l24, r24, hm24, d2_24, vp24⟩ := mid_ldrU (by decide) (by decide) rfl (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i228 dR.i228 hm23 (hr.avoidsZ l23 hm23.sL _ (by simp [tailDataAddr, hm23.pcL])) hrunF
  have d0_24 := vEq_step d0_23 (vp24 0#5 (by decide)); have d1_24 := vEq_step d1_23 (vp24 1#5 (by decide)); have d3_24 := vEq_step d3_23 (vp24 3#5 (by decide))
  obtain ⟨l25, r25, hm25, vp25⟩ := mid_ldrX (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i22c dR.i22c hm24 (by decide) (hr.avoidsZ l24 hm24.sL _ (by simp [tailDataAddr, hm24.pcL])) hrunF
  have d0_25 := vEq_step d0_24 (vp25 0#5); have d1_25 := vEq_step d1_24 (vp25 1#5); have d2_25 := vEq_step d2_24 (vp25 2#5); have d3_25 := vEq_step d3_24 (vp25 3#5)
  obtain ⟨l26, r26, hm26, d0_26, vp26⟩ := mid_fmadd rfl (by decide) (by decide) hr.loadL hr.loadRH dL.i230 dR.i230 hm25 d0_25 d3_25 d1_25
  have d2_26 := vEq_step d2_25 (vp26 2#5 (by decide))
  obtain ⟨l27, r27, hm27, d1_27, vp27⟩ := mid_ldrD (by decide) (by decide) rfl (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i234 dR.i234 hm26 (hr.avoidsZ l26 hm26.sL _ (by simp [tailDataAddr, hm26.pcL])) hrunF
  have d0_27 := vEq_step d0_26 (vp27 0#5 (by decide)); have d2_27 := vEq_step d2_26 (vp27 2#5 (by decide))
  obtain ⟨l28, r28, hm28, d3_28, vp28⟩ := mid_ldrU (by decide) (by decide) rfl (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i238 dR.i238 hm27 (hr.avoidsZ l27 hm27.sL _ (by simp [tailDataAddr, hm27.pcL])) hrunF
  have d0_28 := vEq_step d0_27 (vp28 0#5 (by decide)); have d1_28 := vEq_step d1_27 (vp28 1#5 (by decide)); have d2_28 := vEq_step d2_27 (vp28 2#5 (by decide))
  obtain ⟨l29, r29, hm29, d4_29, vp29⟩ := mid_ldrU (by decide) (by decide) rfl (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i23c dR.i23c hm28 (hr.avoidsZ l28 hm28.sL _ (by simp [tailDataAddr, hm28.pcL])) hrunF
  have d0_29 := vEq_step d0_28 (vp29 0#5 (by decide)); have d1_29 := vEq_step d1_28 (vp29 1#5 (by decide)); have d2_29 := vEq_step d2_28 (vp29 2#5 (by decide)); have d3_29 := vEq_step d3_28 (vp29 3#5 (by decide))
  obtain ⟨l30, r30, hm30, vp30⟩ := mid_ldrX (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i240 dR.i240 hm29 (by decide) (hr.avoidsZ l29 hm29.sL _ (by simp [tailDataAddr, hm29.pcL])) hrunF
  have d0_30 := vEq_step d0_29 (vp30 0#5); have d1_30 := vEq_step d1_29 (vp30 1#5); have d2_30 := vEq_step d2_29 (vp30 2#5); have d3_30 := vEq_step d3_29 (vp30 3#5); have d4_30 := vEq_step d4_29 (vp30 4#5)
  obtain ⟨l31, r31, hm31, d0_31, vp31⟩ := mid_fmadd rfl (by decide) (by decide) hr.loadL hr.loadRH dL.i244 dR.i244 hm30 d0_30 d1_30 d2_30
  have d3_31 := vEq_step d3_30 (vp31 3#5 (by decide)); have d4_31 := vEq_step d4_30 (vp31 4#5 (by decide))
  obtain ⟨l32, r32, hm32, d1_32, vp32⟩ := mid_ldrD (by decide) (by decide) rfl (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i248 dR.i248 hm31 (hr.avoidsZ l31 hm31.sL _ (by simp [tailDataAddr, hm31.pcL])) hrunF
  have d0_32 := vEq_step d0_31 (vp32 0#5 (by decide)); have d3_32 := vEq_step d3_31 (vp32 3#5 (by decide)); have d4_32 := vEq_step d4_31 (vp32 4#5 (by decide))
  obtain ⟨l33, r33, hm33, d2_33, vp33⟩ := mid_ldrD (by decide) (by decide) rfl (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i24c dR.i24c hm32 (hr.avoidsZ l32 hm32.sL _ (by simp [tailDataAddr, hm32.pcL])) hrunF
  have d0_33 := vEq_step d0_32 (vp33 0#5 (by decide)); have d1_33 := vEq_step d1_32 (vp33 1#5 (by decide)); have d3_33 := vEq_step d3_32 (vp33 3#5 (by decide)); have d4_33 := vEq_step d4_32 (vp33 4#5 (by decide))
  obtain ⟨l34, r34, hm34, d0_34, vp34⟩ := mid_fmadd rfl (by decide) (by decide) hr.loadL hr.loadRH dL.i250 dR.i250 hm33 d0_33 d1_33 d3_33
  have d2_34 := vEq_step d2_33 (vp34 2#5 (by decide)); have d4_34 := vEq_step d4_33 (vp34 4#5 (by decide))
  obtain ⟨l35, r35, hm35, d1_35, vp35⟩ := mid_ldrD (by decide) (by decide) rfl (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i254 dR.i254 hm34 (hr.avoidsZ l34 hm34.sL _ (by simp [tailDataAddr, hm34.pcL])) hrunF
  have d0_35 := vEq_step d0_34 (vp35 0#5 (by decide)); have d2_35 := vEq_step d2_34 (vp35 2#5 (by decide)); have d4_35 := vEq_step d4_34 (vp35 4#5 (by decide))
  obtain ⟨l36, r36, hm36, d0_36, vp36⟩ := mid_fmadd rfl (by decide) (by decide) hr.loadL hr.loadRH dL.i258 dR.i258 hm35 d0_35 d2_35 d4_35
  have d1_36 := vEq_step d1_35 (vp36 1#5 (by decide))
  obtain ⟨l37, r37, hm37, d2_37, vp37⟩ := mid_ldrU (by decide) (by decide) rfl (by decide) (by decide) hr.loadL hr.loadRH hr.memZ hr.permEq dL.i25c dR.i25c hm36 (hr.avoidsZ l36 hm36.sL _ (by simp [tailDataAddr, hm36.pcL])) hrunF
  have d0_37 := vEq_step d0_36 (vp37 0#5 (by decide)); have d1_37 := vEq_step d1_36 (vp37 1#5 (by decide))
  obtain ⟨l38, r38, hm38, d0_38, _⟩ := mid_fmadd (next := 0xa35bd8#64) (by decide) (by decide) (by decide) hr.loadL hr.loadRH dL.i260 dR.i260 hm37 d0_37 d1_37 d2_37
  -- 264: str d0, [x0, x20]
  obtain ⟨_, hfL264, hdL264⟩ := Option.bind_eq_some_iff.mp dL.i264
  obtain ⟨_, hfR264, hdR264⟩ := Option.bind_eq_some_iff.mp dR.i264
  have hstAddrEq : l38.regs.read 0#5 + l38.regs.read 20#5 = r38.regs.read 0#5 + r38.regs.read 20#5 := by
    rw [hm38.rEq 0#5 (by decide), hm38.rEq 20#5 (by decide)]
  have hstZ := hr.avoidsZ l38 hm38.sL (l38.regs.read 0#5 + l38.regs.read 20#5) (by simp [tailDataAddr, hm38.pcL])
  have hcwL : l38.mem.canWrite (l38.regs.read 0#5 + l38.regs.read 20#5) 8 = true := by
    cases hm38.runL with
    | done hnot => exact absurd ⟨hm38.pcL ▸ (by decide : DL.mem 0xa35bd8#64), hm38.liveL⟩ hnot
    | step _ hst rest =>
      have hinv := hwStep_inv_fetch (s := l38) (fetchMem_of_loaded (hm38.memL ▸ hr.loadL) (hm38.pcL ▸ hfL264) hdL264) (by intro h; cases h) hst
      exact canWrite_of_strD_reg_running (by decide) (by decide) (hinv ▸ run_next_running rest hrunF)
  have hcwR : r38.mem.canWrite (r38.regs.read 0#5 + r38.regs.read 20#5) 8 = true := by
    rw [← hstAddrEq, hm38.memR, ← permEqZ_canWrite hr.permEq hstZ, ← hm38.memL]; exact hcwL
  let stAddr := l38.regs.read 0#5 + l38.regs.read 20#5
  let stVal := l38.readVReg64 0#5
  let l39 : State := { l38 with pc := 0xa35bdc#64, mem := l38.mem.write64 stAddr stVal }
  let r39 : State := { r38 with pc := 0xa35bdc#64, mem := r38.mem.write64 stAddr stVal }
  have stL38 : HwS l38 l39 := by
    have := hwStep_of_fetch (s := l38) hm38.liveL (fetchMem_of_loaded (hm38.memL ▸ hr.loadL) (hm38.pcL ▸ hfL264) hdL264) (by intro h; cases h)
    rw [exec_str_d_reg l38 0#5 (by decide) (by decide) hcwL] at this
    simpa only [l39, stAddr, stVal, State.advancePC, State.setMem, hm38.pcL,
      show (0xa35bd8#64 : Word) + 4#64 = 0xa35bdc#64 by decide] using this
  have stR38 : HwS r38 r39 := by
    have := hwStep_of_fetch (s := r38) hm38.liveR (fetchMem_of_loaded (hm38.memR ▸ hr.loadRH) (hm38.pcR ▸ hfR264) hdR264) (by intro h; cases h)
    rw [exec_str_d_reg r38 0#5 (by decide) (by decide) hcwR] at this
    simpa only [r39, stAddr, stVal, hstAddrEq, d0_38, State.advancePC, State.setMem, hm38.pcR,
      show (0xa35bd8#64 : Word) + 4#64 = 0xa35bdc#64 by decide] using this
  have sL39 := Core.Steps.trans hm38.sL (.step ⟨hm38.pcL ▸ (by decide : DL.mem 0xa35bd8#64), hm38.liveL⟩ stL38 (.refl _))
  have sR39 := Core.Steps.trans hm38.sR (.step ⟨hm38.pcR ▸ (by decide : DR.mem 0xa35bd8#64), hm38.liveR⟩ stR38 (.refl _))
  have runL39 := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) (.step ⟨hm38.pcL ▸ (by decide : DL.mem 0xa35bd8#64), hm38.liveL⟩ stL38 (.refl _)) hm38.runL
  have hloadL39 : npApplyOrigCode.LoadedA l39.mem := loadedA_write64 (hm38.memL ▸ hr.loadL) hcwL
  have hloadR39 : npApplyHookCode.LoadedA r39.mem := loadedA_write64 (hm38.memR ▸ hr.loadRH) (by rw [show stAddr = r38.regs.read 0#5 + r38.regs.read 20#5 from hstAddrEq]; exact hcwR)
  have hmemZ39 : MemZ Z l39.mem r39.mem := (hm38.memL ▸ hm38.memR ▸ hr.memZ).write64 stAddr stVal
  have hperm39 : PermEqZ Z l39.mem r39.mem := permEqZ_write64 (hm38.memL ▸ hm38.memR ▸ hr.permEq) stAddr stVal stVal
  -- 268: b.ne 0xa35b40
  obtain ⟨_, hfL268, hdL268⟩ := Option.bind_eq_some_iff.mp dL.i268
  obtain ⟨_, hfR268, hdR268⟩ := Option.bind_eq_some_iff.mp dR.i268
  have hneCond : ConditionHolds .NE ps = (l.regs.read 22#5 != l.regs.read 8#5 + 1#64) :=
    condNE_sub_eq _ _
  cases hcond : ConditionHolds .NE ps
  · let l40 : State := { l39 with pc := 0xa35be0#64 }
    let r40 : State := { r39 with pc := 0xa35be0#64 }
    have stL39 : HwS l39 l40 :=
      hwStep_bCond_fall (s := l39) hm38.liveL (fetchMem_of_loaded hloadL39 hfL268 hdL268) (hm38.psL ▸ hcond) rfl
    have stR39 : HwS r39 r40 :=
      hwStep_bCond_fall (s := r39) hm38.liveR (fetchMem_of_loaded hloadR39 hfR268 hdR268) (hm38.psR ▸ hcond) rfl
    refine ⟨l40, r40, Core.Steps.trans sL39 (.step ⟨memDL_of (s := l39) 0xa35bdc#64 rfl (by decide), hm38.liveL⟩ stL39 (.refl _)),
      Core.Steps.trans sR39 (.step ⟨memDR_of (s := r39) 0xa35bdc#64 rfl (by decide), hm38.liveR⟩ stR39 (.refl _)),
      run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) (.step ⟨memDL_of (s := l39) 0xa35bdc#64 rfl (by decide), hm38.liveL⟩ stL39 (.refl _)) runL39,
      .inr ?_⟩
    exact ⟨rfl, rfl, hm38.liveL, hm38.liveR, hm38.spL.trans (hr.spEq.trans hm38.spR.symm), hmemZ39,
      hm38.rEq 0#5 (by decide), hm38.rEq 19#5 (by decide), hm38.rEq 22#5 (by decide),
      fun j hj => hm38.rEq j (by rcases hj with ⟨_, h2⟩ | rfl | rfl <;> first | decide | (intro h; subst h; simp at h2))⟩
  · have hneq : l.regs.read 22#5 ≠ l.regs.read 8#5 + 1#64 := by
      rw [hcond] at hneCond; simpa using hneCond.symm
    let l40 : State := { l39 with pc := 0xa35b40#64 }
    let r40 : State := { r39 with pc := 0xa35b40#64 }
    have stL39 : HwS l39 l40 :=
      hwStep_bCond_to (s := l39) hm38.liveL (fetchMem_of_loaded hloadL39 hfL268 hdL268) (hm38.psL ▸ hcond) (add_sub_cancel_bv _ _)
    have stR39 : HwS r39 r40 :=
      hwStep_bCond_to (s := r39) hm38.liveR (fetchMem_of_loaded hloadR39 hfR268 hdR268) (hm38.psR ▸ hcond) (add_sub_cancel_bv _ _)
    have sL40 := Core.Steps.trans sL39 (.step ⟨memDL_of (s := l39) 0xa35bdc#64 rfl (by decide), hm38.liveL⟩ stL39 (.refl _))
    have sR40 := Core.Steps.trans sR39 (.step ⟨memDR_of (s := r39) 0xa35bdc#64 rfl (by decide), hm38.liveR⟩ stR39 (.refl _))
    have runL40 := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) (.step ⟨memDL_of (s := l39) 0xa35bdc#64 rfl (by decide), hm38.liveL⟩ stL39 (.refl _)) runL39
    refine ⟨l40, r40, sL40, sR40, runL40, .inl ⟨hm38.r8, hm38.r22, hneq, ?_⟩⟩
    exact {
      pcL := rfl, pcR := rfl, liveL := hm38.liveL, liveR := hm38.liveR
      spEq := hm38.spL.trans (hr.spEq.trans hm38.spR.symm)
      memZ := hmemZ39, permEq := hperm39, loadL := hloadL39, loadRH := hloadR39
      regsAgree := fun j _ _ _ h28 => hm38.rEq j h28
      avoidsZ := fun s'' hst => hr.avoidsZ s'' (Core.Steps.trans sL40 hst) }

private def loopRem (n i : Word) : Nat :=
  if n == i then 2 ^ 64 else (n - i).toNat

private theorem loopRem_succ {n i : Word} (hne : n ≠ i + 1#64) :
    loopRem n (i + 1#64) < loopRem n i := by
  unfold loopRem
  have h1 : (n == i + 1#64) = false := by simp [hne]
  rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hni : n = i
  · subst hni; simp only [beq_self_eq_true, ↓reduceIte]; exact (n - (n + 1#64)).isLt
  · have h2 : (n == i) = false := by simp [hni]
    rw [h2]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hd : n - (i + 1#64) = (n - i) - 1#64 := by bv_decide
    rw [hd]
    have hnz : (n - i).toNat ≠ 0 := by
      intro hz; apply hni
      have h0 : n - i = 0#64 := by apply BitVec.eq_of_toNat_eq; simpa using hz
      bv_decide
    let d := n - i
    have hnz' : d.toNat ≠ 0 := hnz
    have hsub : (d - 1#64).toNat = d.toNat - 1 := by rw [BitVec.toNat_sub]; simp; omega
    change (d - 1#64).toNat < d.toNat; omega

/-- Universal lockstep: from ANY `LoopHeadRel` pair at `0xa35b40`, both exit at `0xa35be0` with `ExitObs`. -/
private theorem match_tail_lockstep {Z : Word → Prop} :
    ∀ (k : Nat) (l r f : State), LoopHeadRel Z l r →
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
        have h0 : l.regs.read 22#5 - l.regs.read 8#5 = 0#64 := by apply BitVec.eq_of_toNat_eq; simpa using hz
        have heq : l.regs.read 22#5 = l.regs.read 8#5 := by bv_decide
        simp [heq] at hne
      omega
  | k + 1, l, r, f, hr, hle, runL, hrunF => by
    obtain ⟨l', r', _, sR, runL', hres⟩ := lockstep_one_iter hr runL hrunF
    rcases hres with ⟨h8', h22', hneq, hr'⟩ | hobs
    · have hlt : loopRem (l'.regs.read 22#5) (l'.regs.read 8#5) < loopRem (l.regs.read 22#5) (l.regs.read 8#5) := by
        rw [h22', h8']; exact loopRem_succ hneq
      obtain ⟨g, runR', hobs⟩ := match_tail_lockstep k l' r' f hr' (by omega) runL' hrunF
      exact ⟨g, steps_trans_run sR runR', hobs⟩
    · have hfEq : f = l' := run_end_of_not_mem runL' (by rw [hobs.1]; show ¬ DL.mem 0xa35be0#64; decide)
      rw [hfEq]
      exact ⟨r', steps_trans_run sR (.done (fun h => absurd (hobs.2.1 ▸ h.1) (by show ¬ DR.mem 0xa35be0#64; decide))), hobs⟩

/-! ## 4. Original Scalar Iteration Semantics (`0xa35b40..0xa35bdc`) on In-Bounds Fast Path -/

private theorem shl3_lt_off8 {x : W} {n : Nat} (hn : 8 * n < 2 ^ 64)
    (hlt : x < BitVec.ofNat 64 n) :
    x <<< 3 = off8 x.toNat ∧ x.toNat < n := by
  have hx : x.toNat < n := by
    have h1 := BitVec.lt_def.mp hlt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
  refine ⟨?_, hx⟩
  apply BitVec.eq_of_toNat_eq
  simp only [off8, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have : x.toNat * 2 ^ 3 = 8 * x.toNat := by omega
  simp [Nat.shiftLeft_eq, this]

private theorem bounds_of_pair {m : Memory} {idx : W} {n i : Nat}
    (hn : 8 * n < 2 ^ 64) (hb : pairBoundsOk m idx n i = true) :
    (m.read64 (idx + off8 i) <<< 3 = off8 (m.read64 (idx + off8 i)).toNat ∧
     (m.read64 (idx + off8 i)).toNat < n) ∧
    (m.read64 (idx + off8 (i + 1)) <<< 3 = off8 (m.read64 (idx + off8 (i + 1))).toNat ∧
     (m.read64 (idx + off8 (i + 1))).toNat < n) := by
  have ⟨h1, h2⟩ := (ccmp_lo_pair_sound _ _ (BitVec.ofNat 64 n)).mp hb
  rw [← addr_off8_succ] at h2
  exact ⟨shl3_lt_off8 hn h1, shl3_lt_off8 hn h2⟩

/-- Flat mid-iteration state for `orig_scalar_iter` (zero nested `State` terms!). -/
private structure MidOrig (s0 : State) (pc : Word) (ps : PState) (off iNext : Word) (s : State) : Prop where
  steps : Core.Steps HwS (InD DL) s0 s
  pcEq : s.pc = pc
  live : s.status = .Running
  spEq : s.sp = s0.sp
  memEq : s.mem = s0.mem
  psEq : s.pstate = ps
  r8 : s.regs.read 8#5 = iNext
  r20 : s.regs.read 20#5 = off
  rO : ∀ j : BitVec 5, j ≠ 8#5 → j ≠ 20#5 → j ≠ 21#5 → j ≠ 23#5 → s.regs.read j = s0.regs.read j

-- `mo_ldrX21` / `mo_ldrX23`: load index into x21 or x23.
private theorem mo_ldrX21 {s0 s : State} {pc next off iNext : Word} {ps : PState} {rn : BitVec 5} {val : Word}
    (hn : rn ≠ 31#5) (hrn : rn ≠ 8#5 ∧ rn ≠ 20#5 ∧ rn ≠ 21#5 ∧ rn ≠ 23#5)
    (hnext : pc + 4#64 = next) (hDL : DL.mem pc) (hload : npApplyOrigCode.LoadedA s0.mem)
    (hdec : (npApplyOrigCode.fetch pc).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 21#5) (.RegOffset (.gpr rn) (.gpr 20#5) .UXTX 0)))
    (hm : MidOrig s0 pc ps off iNext s)
    (hcr : s0.mem.canRead (s0.regs.read rn + off) 8 = true)
    (hval : s0.mem.read64 (s0.regs.read rn + off) = val) :
    ∃ s', MidOrig s0 next ps off iNext s' ∧
      s'.regs.read 21#5 = val ∧ s'.regs.read 23#5 = s.regs.read 23#5 ∧
      (∀ d : BitVec 5, s'.readVReg64 d = s.readVReg64 d) := by
  obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hdec
  have ha : s.regs.read rn + s.regs.read 20#5 = s0.regs.read rn + off := by rw [hm.rO rn hrn.1 hrn.2.1 hrn.2.2.1 hrn.2.2.2, hm.r20]
  let s' : State := { s with pc := next, regs := s.regs.write 21#5 val }
  have hst : HwS s s' := by
    have := hwStep_of_fetch (s := s) hm.live (fetchMem_of_loaded (hm.memEq ▸ hload) (hm.pcEq ▸ hf) hd) (by intro h; cases h)
    rw [exec_ldr64_reg s (by decide) hn (by decide) (by rw [hm.memEq, ha]; exact hcr)] at this
    simpa only [s', State.advancePC, setR, hm.pcEq, hnext, hm.memEq, ha, hval] using this
  exact ⟨s', {
    steps := Core.Steps.trans hm.steps (.step ⟨hm.pcEq ▸ hDL, hm.live⟩ hst (.refl _))
    pcEq := rfl, live := hm.live, spEq := hm.spEq, memEq := hm.memEq, psEq := hm.psEq
    r8 := by simp [s', read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 21#5), hm.r8]
    r20 := by simp [s', read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 21#5), hm.r20]
    rO := fun j h8' h20' h21' h23' => by simp [s', read_write_ne _ h21', hm.rO j h8' h20' h21' h23'] },
    by simp [s'], by simp [s', read_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 21#5)], fun _ => rfl⟩

private theorem mo_ldrX23 {s0 s : State} {pc next off iNext : Word} {ps : PState} {rn : BitVec 5} {val : Word}
    (hn : rn ≠ 31#5) (hrn : rn ≠ 8#5 ∧ rn ≠ 20#5 ∧ rn ≠ 21#5 ∧ rn ≠ 23#5)
    (hnext : pc + 4#64 = next) (hDL : DL.mem pc) (hload : npApplyOrigCode.LoadedA s0.mem)
    (hdec : (npApplyOrigCode.fetch pc).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 23#5) (.RegOffset (.gpr rn) (.gpr 20#5) .UXTX 0)))
    (hm : MidOrig s0 pc ps off iNext s)
    (hcr : s0.mem.canRead (s0.regs.read rn + off) 8 = true)
    (hval : s0.mem.read64 (s0.regs.read rn + off) = val) :
    ∃ s', MidOrig s0 next ps off iNext s' ∧
      s'.regs.read 23#5 = val ∧ s'.regs.read 21#5 = s.regs.read 21#5 ∧
      (∀ d : BitVec 5, s'.readVReg64 d = s.readVReg64 d) := by
  obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hdec
  have ha : s.regs.read rn + s.regs.read 20#5 = s0.regs.read rn + off := by rw [hm.rO rn hrn.1 hrn.2.1 hrn.2.2.1 hrn.2.2.2, hm.r20]
  let s' : State := { s with pc := next, regs := s.regs.write 23#5 val }
  have hst : HwS s s' := by
    have := hwStep_of_fetch (s := s) hm.live (fetchMem_of_loaded (hm.memEq ▸ hload) (hm.pcEq ▸ hf) hd) (by intro h; cases h)
    rw [exec_ldr64_reg s (by decide) hn (by decide) (by rw [hm.memEq, ha]; exact hcr)] at this
    simpa only [s', State.advancePC, setR, hm.pcEq, hnext, hm.memEq, ha, hval] using this
  exact ⟨s', {
    steps := Core.Steps.trans hm.steps (.step ⟨hm.pcEq ▸ hDL, hm.live⟩ hst (.refl _))
    pcEq := rfl, live := hm.live, spEq := hm.spEq, memEq := hm.memEq, psEq := hm.psEq
    r8 := by simp [s', read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 23#5), hm.r8]
    r20 := by simp [s', read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 23#5), hm.r20]
    rO := fun j h8' h20' h21' h23' => by simp [s', read_write_ne _ h23', hm.rO j h8' h20' h21' h23'] },
    by simp [s'], by simp [s', read_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 23#5)], fun _ => rfl⟩

private theorem mo_ldrD {s0 s : State} {pc next off iNext : Word} {ps : PState} {rt rn : BitVec 5} {val : Word}
    (hn : rn ≠ 31#5) (hrn : rn ≠ 8#5 ∧ rn ≠ 20#5 ∧ rn ≠ 21#5 ∧ rn ≠ 23#5)
    (hnext : pc + 4#64 = next) (hDL : DL.mem pc) (hload : npApplyOrigCode.LoadedA s0.mem)
    (hdec : (npApplyOrigCode.fetch pc).bind Arm64.decode = some (.ldrSimd .D64 rt (.RegOffset (.gpr rn) (.gpr 20#5) .UXTX 0)))
    (hm : MidOrig s0 pc ps off iNext s)
    (hcr : s0.mem.canRead (s0.regs.read rn + off) 8 = true)
    (hval : s0.mem.read64 (s0.regs.read rn + off) = val) :
    ∃ s', MidOrig s0 next ps off iNext s' ∧
      s'.regs.read 21#5 = s.regs.read 21#5 ∧ s'.regs.read 23#5 = s.regs.read 23#5 ∧
      s'.readVReg64 rt = val ∧ (∀ d : BitVec 5, d ≠ rt → s'.readVReg64 d = s.readVReg64 d) := by
  obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hdec
  have ha : s.regs.read rn + s.regs.read 20#5 = s0.regs.read rn + off := by rw [hm.rO rn hrn.1 hrn.2.1 hrn.2.2.1 hrn.2.2.2, hm.r20]
  let s' : State := { s with pc := next, vregs := s.vregs.write rt (val.zeroExtend 128) }
  have hst : HwS s s' := by
    have := hwStep_of_fetch (s := s) hm.live (fetchMem_of_loaded (hm.memEq ▸ hload) (hm.pcEq ▸ hf) hd) (by intro h; cases h)
    rw [exec_ldr_d_reg s rt hn (by decide) (by rw [hm.memEq, ha]; exact hcr)] at this
    simpa only [s', State.advancePC, setD, hm.pcEq, hnext, hm.memEq, ha, hval] using this
  exact ⟨s', {
    steps := Core.Steps.trans hm.steps (.step ⟨hm.pcEq ▸ hDL, hm.live⟩ hst (.refl _))
    pcEq := rfl, live := hm.live, spEq := hm.spEq, memEq := hm.memEq, psEq := hm.psEq
    r8 := hm.r8, r20 := hm.r20, rO := hm.rO },
    rfl, rfl, by simp only [State.readVReg64, State.readVReg128, s', vread64_write_eq],
    fun d hd => by simp only [State.readVReg64, State.readVReg128, s', vread64_write_ne _ hd]⟩

private theorem mo_ldrU {s0 s : State} {pc next off iNext : Word} {ps : PState} {rt rm : BitVec 5} {k val : Word}
    (hm' : rm ≠ 31#5) (hnext : pc + 4#64 = next) (hDL : DL.mem pc) (hload : npApplyOrigCode.LoadedA s0.mem)
    (hdec : (npApplyOrigCode.fetch pc).bind Arm64.decode = some (.ldrSimd .D64 rt (.RegOffset (.gpr 19#5) (.gpr rm) .UXTX 3)))
    (hm : MidOrig s0 pc ps off iNext s) (hrm : s.regs.read rm = k)
    (hcr : s0.mem.canRead (s0.regs.read 19#5 + (k <<< 3)) 8 = true)
    (hval : s0.mem.read64 (s0.regs.read 19#5 + (k <<< 3)) = val) :
    ∃ s', MidOrig s0 next ps off iNext s' ∧
      s'.regs.read 21#5 = s.regs.read 21#5 ∧ s'.regs.read 23#5 = s.regs.read 23#5 ∧
      s'.readVReg64 rt = val ∧ (∀ d : BitVec 5, d ≠ rt → s'.readVReg64 d = s.readVReg64 d) := by
  obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hdec
  have ha : s.regs.read 19#5 + (s.regs.read rm <<< 3) = s0.regs.read 19#5 + (k <<< 3) := by
    rw [hm.rO 19#5 (by decide) (by decide) (by decide) (by decide), hrm]
  let s' : State := { s with pc := next, vregs := s.vregs.write rt (val.zeroExtend 128) }
  have hst : HwS s s' := by
    have := hwStep_of_fetch (s := s) hm.live (fetchMem_of_loaded (hm.memEq ▸ hload) (hm.pcEq ▸ hf) hd) (by intro h; cases h)
    rw [exec_ldr_d_reg_lsl3 s rt (by decide) hm' (by rw [hm.memEq, ha]; exact hcr)] at this
    simpa only [s', State.advancePC, setD, hm.pcEq, hnext, hm.memEq, ha, hval] using this
  exact ⟨s', {
    steps := Core.Steps.trans hm.steps (.step ⟨hm.pcEq ▸ hDL, hm.live⟩ hst (.refl _))
    pcEq := rfl, live := hm.live, spEq := hm.spEq, memEq := hm.memEq, psEq := hm.psEq
    r8 := hm.r8, r20 := hm.r20, rO := hm.rO },
    rfl, rfl, by simp only [State.readVReg64, State.readVReg128, s', vread64_write_eq],
    fun d hd => by simp only [State.readVReg64, State.readVReg128, s', vread64_write_ne _ hd]⟩

private theorem mo_fmadd {s0 s : State} {pc next off iNext : Word} {ps : PState} {rn rm : BitVec 5} {va vn vm : Word}
    (hnext : pc + 4#64 = next) (hDL : DL.mem pc) (hload : npApplyOrigCode.LoadedA s0.mem)
    (hdec : (npApplyOrigCode.fetch pc).bind Arm64.decode = some (.fpDataProc3 1#2 false rm false 0#5 rn 0#5))
    (hm : MidOrig s0 pc ps off iNext s)
    (h0 : s.readVReg64 0#5 = va) (hn : s.readVReg64 rn = vn) (hm' : s.readVReg64 rm = vm) :
    ∃ s', MidOrig s0 next ps off iNext s' ∧
      s'.regs.read 21#5 = s.regs.read 21#5 ∧ s'.regs.read 23#5 = s.regs.read 23#5 ∧
      s'.readVReg64 0#5 = fpFma64 va vn vm ∧ (∀ d : BitVec 5, d ≠ 0#5 → s'.readVReg64 d = s.readVReg64 d) := by
  obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hdec
  let v := fpFma64 va vn vm
  let fl := evalFp3OpFlags64 false false vn vm va
  let s' : State := { s with pc := next, vregs := s.vregs.write 0#5 (v.zeroExtend 128), fpsr := s.fpsr ||| fl }
  have hst : HwS s s' := by
    have := hwStep_of_fetch (s := s) hm.live (fetchMem_of_loaded (hm.memEq ▸ hload) (hm.pcEq ▸ hf) hd) (by intro h; cases h)
    rw [exec_fmadd64 s 0#5 rn rm 0#5] at this
    simpa only [s', v, fl, h0, hn, hm', State.advancePC, State.orFpsr, setD, hm.pcEq, hnext] using this
  exact ⟨s', {
    steps := Core.Steps.trans hm.steps (.step ⟨hm.pcEq ▸ hDL, hm.live⟩ hst (.refl _))
    pcEq := rfl, live := hm.live, spEq := hm.spEq, memEq := hm.memEq, psEq := hm.psEq
    r8 := hm.r8, r20 := hm.r20, rO := hm.rO },
    rfl, rfl, by simp only [State.readVReg64, State.readVReg128, s', v, vread64_write_eq],
    fun d hd => by simp only [State.readVReg64, State.readVReg128, s', vread64_write_ne _ hd]⟩

/-- One scalar iteration of `npApplyOrigCode` (`0xa35b40..0xa35bdc`) transforms `s.mem`
    into `npApplyScalarStep p s.mem i` when all 8 neighbor indices at `i` are in `[0, n)`. -/
private theorem orig_scalar_iter {Z : Word → Prop} {s : State} {n i : Nat}
    (hn32 : n < 2 ^ 32) (hi : i < n)
    (hpc : s.pc = 0xa35b40#64) (hrun : s.status = .Running)
    (hload : npApplyOrigCode.LoadedA s.mem)
    (h22 : s.regs.read 22#5 = BitVec.ofNat 64 n)
    (h8 : s.regs.read 8#5 = BitVec.ofNat 64 i)
    (hfm : FastMemOk Z (makePtrs s.regs (s.regs.read 19#5)) n s.mem)
    (hb0 : (s.mem.read64 (s.regs.read 2#5 + off8 i)).toNat < n)
    (hb1 : (s.mem.read64 (s.regs.read 18#5 + off8 i)).toNat < n)
    (hb2 : (s.mem.read64 (s.regs.read 4#5 + off8 i)).toNat < n)
    (hb3 : (s.mem.read64 (s.regs.read 1#5 + off8 i)).toNat < n)
    (hb5 : (s.mem.read64 (s.regs.read 6#5 + off8 i)).toNat < n)
    (hb6 : (s.mem.read64 (s.regs.read 3#5 + off8 i)).toNat < n)
    (hb7 : (s.mem.read64 (s.regs.read 5#5 + off8 i)).toNat < n)
    (hb8 : (s.mem.read64 (s.regs.read 7#5 + off8 i)).toNat < n) :
    let p := makePtrs s.regs (s.regs.read 19#5)
    ∃ s', Core.Steps HwS (InD DL) s s' ∧
      s'.pc = (if i + 1 < n then 0xa35b40#64 else 0xa35be0#64) ∧
      s'.status = .Running ∧ s'.sp = s.sp ∧
      s'.mem = npApplyScalarStep p s.mem i ∧
      s'.regs.read 8#5 = BitVec.ofNat 64 (i + 1) ∧
      (∀ j : BitVec 5, j ≠ 8#5 → j ≠ 20#5 → j ≠ 21#5 → j ≠ 23#5 → s'.regs.read j = s.regs.read j) := by
  let p := makePtrs s.regs (s.regs.read 19#5)
  have dL := origLoop_dec
  have hn64 : 8 * n < 2 ^ 64 := by omega
  have hi64 : 8 * i < 2 ^ 64 := by omega
  have hcrU : ∀ w : Word, w.toNat < n → s.mem.canRead (s.regs.read 19#5 + (w <<< 3)) 8 = true := fun w hw => by
    have hsh : w <<< 3 = off8 w.toNat := by
      apply BitVec.eq_of_toNat_eq
      simp only [off8, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      exact congrArg (· % 2 ^ 64) (by omega)
    rw [hsh]; exact hfm.rdU w.toNat hw
  have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  -- 1cc..1d4
  let off := off8 i
  let iNext := BitVec.ofNat 64 (i + 1)
  let ps := (AddWithCarry64 (BitVec.ofNat 64 n) (~~~iNext) true).2
  let s1 : State := { s with pc := 0xa35b44#64, regs := s.regs.write 20#5 off }
  let s2 : State := { s with pc := 0xa35b48#64, regs := (s.regs.write 20#5 off).write 8#5 iNext }
  let s3 : State := { s with pc := 0xa35b4c#64, regs := (s.regs.write 20#5 off).write 8#5 iNext, pstate := ps }
  have st0 : HwS s s1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dL.i1cc
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd) (by intro h; cases h)
    rw [exec_lsl3_64 s (by decide) (by decide)] at this
    simpa [s1, off, h8, ofNat_shl3 i hi64, hpc, State.advancePC, setR] using this
  have st1 : HwS s1 s2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dL.i1d0
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_add_imm64 s1 (by decide) (by decide) 1#12] at this
    simpa [s2, s1, iNext, h8, hi1, State.advancePC, setR, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 20#5)] using this
  have st2 : HwS s2 s3 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dL.i1d4
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hload hf hd) (by intro h; cases h)
    rw [exec_cmp_reg s2 (by decide) (by decide)] at this
    simpa [s3, s2, ps, h22, State.advancePC, State.setPState, read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 20#5)] using this
  have hm3 : MidOrig s 0xa35b4c#64 ps off iNext s3 := {
    steps := .step ⟨memDL_of 0xa35b40#64 hpc (by decide), hrun⟩ st0
      (.step ⟨memDL_of 0xa35b44#64 rfl (by decide), hrun⟩ st1
      (.step ⟨memDL_of 0xa35b48#64 rfl (by decide), hrun⟩ st2 (.refl _)))
    pcEq := rfl, live := hrun, spEq := rfl, memEq := rfl, psEq := rfl
    r8 := by simp [s3]
    r20 := by simp [s3, read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 8#5)]
    rO := fun j h8' h20' _ _ => by simp [s3, read_write_ne _ h8', read_write_ne _ h20'] }
  let k0 := s.mem.read64 (p.idx0 + off); let k1 := s.mem.read64 (p.idx1 + off)
  let k2 := s.mem.read64 (p.idx2 + off); let k3 := s.mem.read64 (p.idx3 + off)
  let k5 := s.mem.read64 (p.idx5 + off); let k6 := s.mem.read64 (p.idx6 + off)
  let k7 := s.mem.read64 (p.idx7 + off); let k8 := s.mem.read64 (p.idx8 + off)
  let vc0 := s.mem.read64 (p.c0 + off); let vc1 := s.mem.read64 (p.c1 + off)
  let vc2 := s.mem.read64 (p.c2 + off); let vc3 := s.mem.read64 (p.c3 + off)
  let vc4 := s.mem.read64 (p.c4 + off); let vc5 := s.mem.read64 (p.c5 + off)
  let vc6 := s.mem.read64 (p.c6 + off); let vc7 := s.mem.read64 (p.c7 + off)
  let vc8 := s.mem.read64 (p.c8 + off)
  let vu0 := s.mem.read64 (p.u + (k0 <<< 3)); let vu1 := s.mem.read64 (p.u + (k1 <<< 3))
  let vu2 := s.mem.read64 (p.u + (k2 <<< 3)); let vu3 := s.mem.read64 (p.u + (k3 <<< 3))
  let vu4 := s.mem.read64 (p.u + off)
  let vu5 := s.mem.read64 (p.u + (k5 <<< 3)); let vu6 := s.mem.read64 (p.u + (k6 <<< 3))
  let vu7 := s.mem.read64 (p.u + (k7 <<< 3)); let vu8 := s.mem.read64 (p.u + (k8 <<< 3))
  let a0 := fpMul64 vc0 vu0
  let a1 := fpFma64 a0 vc1 vu1; let a2 := fpFma64 a1 vc2 vu2; let a3 := fpFma64 a2 vc3 vu3
  let a4 := fpFma64 a3 vc4 vu4; let a5 := fpFma64 a4 vc5 vu5; let a6 := fpFma64 a5 vc6 vu6
  let a7 := fpFma64 a6 vc7 vu7; let a8 := fpFma64 a7 vc8 vu8
  -- Opaque chain 1d8..260 (zero nested State terms!)
  obtain ⟨s4, hm4, r21_4, _, _⟩ := mo_ldrX21 (by decide) ⟨by decide, by decide, by decide, by decide⟩ rfl (by decide) hload dL.i1d8 hm3 (hfm.rdIdx0 i hi) rfl
  obtain ⟨s5, hm5, r23_5, r21_5, _⟩ := mo_ldrX23 (by decide) ⟨by decide, by decide, by decide, by decide⟩ rfl (by decide) hload dL.i1dc hm4 (hfm.rdIdx1 i hi) rfl
  rw [r21_4] at r21_5
  obtain ⟨s6, hm6, r21_6, r23_6, d0_6, _⟩ := mo_ldrD (by decide) ⟨by decide, by decide, by decide, by decide⟩ rfl (by decide) hload dL.i1e0 hm5 (hfm.rdC0 i hi) rfl
  rw [r21_5] at r21_6; rw [r23_5] at r23_6
  obtain ⟨s7, hm7, r21_7, r23_7, d2_7, vp7⟩ := mo_ldrD (by decide) ⟨by decide, by decide, by decide, by decide⟩ rfl (by decide) hload dL.i1e4 hm6 (hfm.rdC1 i hi) rfl
  rw [r21_6] at r21_7; rw [r23_6] at r23_7; have d0_7 : s7.readVReg64 0#5 = vc0 := (vp7 0#5 (by decide)).trans d0_6
  obtain ⟨s8, hm8, _, r23_8, d1_8, vp8⟩ := mo_ldrU (by decide) rfl (by decide) hload dL.i1e8 hm7 r21_7 (hcrU k0 hb0) rfl
  rw [r23_7] at r23_8; have d0_8 := (vp8 0#5 (by decide)).trans d0_7; have d2_8 := (vp8 2#5 (by decide)).trans d2_7
  obtain ⟨s9, hm9, r21_9, r23_9, vp9⟩ := mo_ldrX21 (by decide) ⟨by decide, by decide, by decide, by decide⟩ rfl (by decide) hload dL.i1ec hm8 (hfm.rdIdx2 i hi) rfl
  rw [r23_8] at r23_9; have d0_9 := (vp9 0#5).trans d0_8; have d1_9 := (vp9 1#5).trans d1_8; have d2_9 := (vp9 2#5).trans d2_8
  obtain ⟨s10, hm10, r21_10, _, d3_10, vp10⟩ := mo_ldrU (by decide) rfl (by decide) hload dL.i1f0 hm9 r23_9 (hcrU k1 hb1) rfl
  rw [r21_9] at r21_10; have d0_10 := (vp10 0#5 (by decide)).trans d0_9; have d1_10 := (vp10 1#5 (by decide)).trans d1_9; have d2_10 := (vp10 2#5 (by decide)).trans d2_9
  obtain ⟨s11, hm11, r23_11, r21_11, vp11⟩ := mo_ldrX23 (next := 0xa35b6c#64) (by decide) ⟨by decide, by decide, by decide, by decide⟩ (by decide) (by decide) hload dL.i1f4 hm10 (hfm.rdIdx6 i hi) rfl
  rw [r21_10] at r21_11; have d0_11 := (vp11 0#5).trans d0_10; have d1_11 := (vp11 1#5).trans d1_10; have d2_11 := (vp11 2#5).trans d2_10; have d3_11 := (vp11 3#5).trans d3_10
  -- 1f8: fmul d0, d0, d1
  obtain ⟨s12, hm12, r21_12, r23_12, d0_12, vp12⟩ : ∃ s', MidOrig s 0xa35b70#64 ps off iNext s' ∧
      s'.regs.read 21#5 = k2 ∧ s'.regs.read 23#5 = k6 ∧ s'.readVReg64 0#5 = a0 ∧
      (∀ d : BitVec 5, d ≠ 0#5 → s'.readVReg64 d = s11.readVReg64 d) := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dL.i1f8
    let s' : State := { s11 with pc := 0xa35b70#64, vregs := s11.vregs.write 0#5 (a0.zeroExtend 128), fpsr := s11.fpsr ||| evalFp2OpFlags64 0#4 vc0 vu0 }
    have hst : HwS s11 s' := by
      have := hwStep_of_fetch (s := s11) hm11.live (fetchMem_of_loaded (hm11.memEq ▸ hload) (hm11.pcEq ▸ hf) hd) (by intro h; cases h)
      rw [exec_fmul64 s11 0#5 0#5 1#5] at this
      simpa only [s', a0, vu0, k0, p, makePtrs, d0_11, d1_11, State.advancePC, State.orFpsr, setD, hm11.pcEq,
        show (0xa35b6c#64 : Word) + 4#64 = 0xa35b70#64 by decide] using this
    exact ⟨s', {
      steps := Core.Steps.trans hm11.steps (.step ⟨hm11.pcEq ▸ (by decide : DL.mem 0xa35b6c#64), hm11.live⟩ hst (.refl _))
      pcEq := rfl, live := hm11.live, spEq := hm11.spEq, memEq := hm11.memEq, psEq := hm11.psEq
      r8 := hm11.r8, r20 := hm11.r20, rO := hm11.rO }, r21_11, r23_11,
      by simp only [State.readVReg64, State.readVReg128, s', vread64_write_eq],
      fun d hd => by simp only [State.readVReg64, State.readVReg128, s', vread64_write_ne _ hd]⟩
  have d2_12 := (vp12 2#5 (by decide)).trans d2_11; have d3_12 := (vp12 3#5 (by decide)).trans d3_11
  obtain ⟨s13, hm13, r21_13, r23_13, d1_13, vp13⟩ := mo_ldrD (by decide) ⟨by decide, by decide, by decide, by decide⟩ rfl (by decide) hload dL.i1fc hm12 (hfm.rdC2 i hi) rfl
  rw [r21_12] at r21_13; rw [r23_12] at r23_13; have d0_13 := (vp13 0#5 (by decide)).trans d0_12; have d2_13 := (vp13 2#5 (by decide)).trans d2_12; have d3_13 := (vp13 3#5 (by decide)).trans d3_12
  obtain ⟨s14, hm14, _, r23_14, d4_14, vp14⟩ := mo_ldrU (by decide) rfl (by decide) hload dL.i200 hm13 r21_13 (hcrU k2 hb2) rfl
  rw [r23_13] at r23_14; have d0_14 := (vp14 0#5 (by decide)).trans d0_13; have d1_14 := (vp14 1#5 (by decide)).trans d1_13; have d2_14 := (vp14 2#5 (by decide)).trans d2_13; have d3_14 := (vp14 3#5 (by decide)).trans d3_13
  obtain ⟨s15, hm15, r21_15, r23_15, vp15⟩ := mo_ldrX21 (by decide) ⟨by decide, by decide, by decide, by decide⟩ rfl (by decide) hload dL.i204 hm14 (hfm.rdIdx3 i hi) rfl
  rw [r23_14] at r23_15; have d0_15 := (vp15 0#5).trans d0_14; have d1_15 := (vp15 1#5).trans d1_14; have d2_15 := (vp15 2#5).trans d2_14; have d3_15 := (vp15 3#5).trans d3_14; have d4_15 := (vp15 4#5).trans d4_14
  obtain ⟨s16, hm16, r21_16, r23_16, d0_16, vp16⟩ := mo_fmadd rfl (by decide) hload dL.i208 hm15 d0_15 d2_15 d3_15
  rw [r21_15] at r21_16; rw [r23_15] at r23_16; have d1_16 := (vp16 1#5 (by decide)).trans d1_15; have d4_16 := (vp16 4#5 (by decide)).trans d4_15
  obtain ⟨s17, hm17, r21_17, r23_17, d2_17, vp17⟩ := mo_ldrD (by decide) ⟨by decide, by decide, by decide, by decide⟩ rfl (by decide) hload dL.i20c hm16 (hfm.rdC3 i hi) rfl
  rw [r21_16] at r21_17; rw [r23_16] at r23_17; have d0_17 := (vp17 0#5 (by decide)).trans d0_16; have d1_17 := (vp17 1#5 (by decide)).trans d1_16; have d4_17 := (vp17 4#5 (by decide)).trans d4_16
  obtain ⟨s18, hm18, r21_18, r23_18, d3_18, vp18⟩ := mo_ldrD (by decide) ⟨by decide, by decide, by decide, by decide⟩ rfl (by decide) hload dL.i210 hm17 (hfm.rdC4 i hi) rfl
  rw [r21_17] at r21_18; rw [r23_17] at r23_18; have d0_18 := (vp18 0#5 (by decide)).trans d0_17; have d1_18 := (vp18 1#5 (by decide)).trans d1_17; have d2_18 := (vp18 2#5 (by decide)).trans d2_17; have d4_18 := (vp18 4#5 (by decide)).trans d4_17
  obtain ⟨s19, hm19, r21_19, r23_19, d0_19, vp19⟩ := mo_fmadd rfl (by decide) hload dL.i214 hm18 d0_18 d1_18 d4_18
  rw [r21_18] at r21_19; rw [r23_18] at r23_19; have d2_19 := (vp19 2#5 (by decide)).trans d2_18; have d3_19 := (vp19 3#5 (by decide)).trans d3_18
  obtain ⟨s20, hm20, _, r23_20, d1_20, vp20⟩ := mo_ldrU (by decide) rfl (by decide) hload dL.i218 hm19 r21_19 (hcrU k3 hb3) rfl
  rw [r23_19] at r23_20; have d0_20 := (vp20 0#5 (by decide)).trans d0_19; have d2_20 := (vp20 2#5 (by decide)).trans d2_19; have d3_20 := (vp20 3#5 (by decide)).trans d3_19
  obtain ⟨s21, hm21, r21_21, r23_21, vp21⟩ := mo_ldrX21 (by decide) ⟨by decide, by decide, by decide, by decide⟩ rfl (by decide) hload dL.i21c hm20 (hfm.rdIdx5 i hi) rfl
  rw [r23_20] at r23_21; have d0_21 := (vp21 0#5).trans d0_20; have d1_21 := (vp21 1#5).trans d1_20; have d2_21 := (vp21 2#5).trans d2_20; have d3_21 := (vp21 3#5).trans d3_20
  obtain ⟨s22, hm22, r21_22, r23_22, d0_22, vp22⟩ := mo_fmadd rfl (by decide) hload dL.i220 hm21 d0_21 d2_21 d1_21
  rw [r21_21] at r21_22; rw [r23_21] at r23_22; have d3_22 := (vp22 3#5 (by decide)).trans d3_21
  obtain ⟨s23, hm23, r21_23, r23_23, d1_23, vp23⟩ := mo_ldrD (by decide) ⟨by decide, by decide, by decide, by decide⟩ rfl (by decide) hload dL.i224 hm22 (hfm.rdU i hi) rfl
  rw [r21_22] at r21_23; rw [r23_22] at r23_23; have d0_23 := (vp23 0#5 (by decide)).trans d0_22; have d3_23 := (vp23 3#5 (by decide)).trans d3_22
  obtain ⟨s24, hm24, _, r23_24, d2_24, vp24⟩ := mo_ldrU (by decide) rfl (by decide) hload dL.i228 hm23 r21_23 (hcrU k5 hb5) rfl
  rw [r23_23] at r23_24; have d0_24 := (vp24 0#5 (by decide)).trans d0_23; have d1_24 := (vp24 1#5 (by decide)).trans d1_23; have d3_24 := (vp24 3#5 (by decide)).trans d3_23
  obtain ⟨s25, hm25, r21_25, r23_25, vp25⟩ := mo_ldrX21 (by decide) ⟨by decide, by decide, by decide, by decide⟩ rfl (by decide) hload dL.i22c hm24 (hfm.rdIdx7 i hi) rfl
  rw [r23_24] at r23_25; have d0_25 := (vp25 0#5).trans d0_24; have d1_25 := (vp25 1#5).trans d1_24; have d2_25 := (vp25 2#5).trans d2_24; have d3_25 := (vp25 3#5).trans d3_24
  obtain ⟨s26, hm26, r21_26, r23_26, d0_26, vp26⟩ := mo_fmadd rfl (by decide) hload dL.i230 hm25 d0_25 d3_25 d1_25
  rw [r21_25] at r21_26; rw [r23_25] at r23_26; have d2_26 := (vp26 2#5 (by decide)).trans d2_25
  obtain ⟨s27, hm27, r21_27, r23_27, d1_27, vp27⟩ := mo_ldrD (by decide) ⟨by decide, by decide, by decide, by decide⟩ rfl (by decide) hload dL.i234 hm26 (hfm.rdC5 i hi) rfl
  rw [r21_26] at r21_27; rw [r23_26] at r23_27; have d0_27 := (vp27 0#5 (by decide)).trans d0_26; have d2_27 := (vp27 2#5 (by decide)).trans d2_26
  obtain ⟨s28, hm28, r21_28, _, d3_28, vp28⟩ := mo_ldrU (by decide) rfl (by decide) hload dL.i238 hm27 r23_27 (hcrU k6 hb6) rfl
  rw [r21_27] at r21_28; have d0_28 := (vp28 0#5 (by decide)).trans d0_27; have d1_28 := (vp28 1#5 (by decide)).trans d1_27; have d2_28 := (vp28 2#5 (by decide)).trans d2_27
  obtain ⟨s29, hm29, _, _, d4_29, vp29⟩ := mo_ldrU (by decide) rfl (by decide) hload dL.i23c hm28 r21_28 (hcrU k7 hb7) rfl
  have d0_29 := (vp29 0#5 (by decide)).trans d0_28; have d1_29 := (vp29 1#5 (by decide)).trans d1_28; have d2_29 := (vp29 2#5 (by decide)).trans d2_28; have d3_29 := (vp29 3#5 (by decide)).trans d3_28
  obtain ⟨s30, hm30, r21_30, _, vp30⟩ := mo_ldrX21 (by decide) ⟨by decide, by decide, by decide, by decide⟩ rfl (by decide) hload dL.i240 hm29 (hfm.rdIdx8 i hi) rfl
  have d0_30 := (vp30 0#5).trans d0_29; have d1_30 := (vp30 1#5).trans d1_29; have d2_30 := (vp30 2#5).trans d2_29; have d3_30 := (vp30 3#5).trans d3_29; have d4_30 := (vp30 4#5).trans d4_29
  obtain ⟨s31, hm31, r21_31, _, d0_31, vp31⟩ := mo_fmadd rfl (by decide) hload dL.i244 hm30 d0_30 d1_30 d2_30
  rw [r21_30] at r21_31; have d3_31 := (vp31 3#5 (by decide)).trans d3_30; have d4_31 := (vp31 4#5 (by decide)).trans d4_30
  obtain ⟨s32, hm32, r21_32, _, d1_32, vp32⟩ := mo_ldrD (by decide) ⟨by decide, by decide, by decide, by decide⟩ rfl (by decide) hload dL.i248 hm31 (hfm.rdC6 i hi) rfl
  rw [r21_31] at r21_32; have d0_32 := (vp32 0#5 (by decide)).trans d0_31; have d3_32 := (vp32 3#5 (by decide)).trans d3_31; have d4_32 := (vp32 4#5 (by decide)).trans d4_31
  obtain ⟨s33, hm33, r21_33, _, d2_33, vp33⟩ := mo_ldrD (by decide) ⟨by decide, by decide, by decide, by decide⟩ rfl (by decide) hload dL.i24c hm32 (hfm.rdC7 i hi) rfl
  rw [r21_32] at r21_33; have d0_33 := (vp33 0#5 (by decide)).trans d0_32; have d1_33 := (vp33 1#5 (by decide)).trans d1_32; have d3_33 := (vp33 3#5 (by decide)).trans d3_32; have d4_33 := (vp33 4#5 (by decide)).trans d4_32
  obtain ⟨s34, hm34, r21_34, _, d0_34, vp34⟩ := mo_fmadd rfl (by decide) hload dL.i250 hm33 d0_33 d1_33 d3_33
  rw [r21_33] at r21_34; have d2_34 := (vp34 2#5 (by decide)).trans d2_33; have d4_34 := (vp34 4#5 (by decide)).trans d4_33
  obtain ⟨s35, hm35, r21_35, _, d1_35, vp35⟩ := mo_ldrD (by decide) ⟨by decide, by decide, by decide, by decide⟩ rfl (by decide) hload dL.i254 hm34 (hfm.rdC8 i hi) rfl
  rw [r21_34] at r21_35; have d0_35 := (vp35 0#5 (by decide)).trans d0_34; have d2_35 := (vp35 2#5 (by decide)).trans d2_34; have d4_35 := (vp35 4#5 (by decide)).trans d4_34
  obtain ⟨s36, hm36, r21_36, _, d0_36, vp36⟩ := mo_fmadd rfl (by decide) hload dL.i258 hm35 d0_35 d2_35 d4_35
  rw [r21_35] at r21_36; have d1_36 := (vp36 1#5 (by decide)).trans d1_35
  obtain ⟨s37, hm37, _, _, d2_37, vp37⟩ := mo_ldrU (by decide) rfl (by decide) hload dL.i25c hm36 r21_36 (hcrU k8 hb8) rfl
  have d0_37 := (vp37 0#5 (by decide)).trans d0_36; have d1_37 := (vp37 1#5 (by decide)).trans d1_36
  obtain ⟨s38, hm38, _, _, d0_38, _⟩ := mo_fmadd (next := 0xa35bd8#64) (by decide) (by decide) hload dL.i260 hm37 d0_37 d1_37 d2_37
  -- 264: str d0, [x0, x20]
  let m' := npApplyScalarStep p s.mem i
  have hm'Eq : s.mem.write64 (p.ret + off) a8 = m' := rfl
  have haddr38 : s38.regs.read 0#5 + s38.regs.read 20#5 = p.ret + off := by
    rw [hm38.rO 0#5 (by decide) (by decide) (by decide) (by decide), hm38.r20]; rfl
  have d0_38' : s38.readVReg64 0#5 = a8 := d0_38
  let s39 : State := { s38 with pc := 0xa35bdc#64, mem := m' }
  have st38 : HwS s38 s39 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp dL.i264
    have hst := hwStep_of_fetch (s := s38) hm38.live (fetchMem_of_loaded (hm38.memEq ▸ hload) (hm38.pcEq ▸ hf) hd) (by intro h; cases h)
    rw [exec_str_d_reg s38 0#5 (by decide) (by decide) (by rw [hm38.memEq, haddr38]; exact hfm.wrRet i hi)] at hst
    simpa only [s39, State.advancePC, State.setMem, hm38.pcEq, hm38.memEq, haddr38, d0_38', hm'Eq,
      show (0xa35bd8#64 : Word) + 4#64 = 0xa35bdc#64 by decide] using hst
  have hS39 := Core.Steps.trans hm38.steps (.step ⟨hm38.pcEq ▸ (by decide : DL.mem 0xa35bd8#64), hm38.live⟩ st38 (.refl _))
  have hload39 : npApplyOrigCode.LoadedA s39.mem := loadedA_write64 hload (hfm.wrRet i hi)
  -- 268: b.ne 0xa35b40
  obtain ⟨_, hf268, hd268⟩ := Option.bind_eq_some_iff.mp dL.i268
  have hneCond : ConditionHolds .NE ps = decide (i + 1 < n) := by
    rw [condNE_sub_eq (BitVec.ofNat 64 n) iNext]
    by_cases hlt : i + 1 < n
    · have hne : BitVec.ofNat 64 n ≠ BitVec.ofNat 64 (i + 1) := by
        intro heq; have := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)] at this; omega
      simp [iNext, hlt, hne]
    · have heq : i + 1 = n := by omega
      simp [iNext, heq]
  by_cases hlt : i + 1 < n
  · have hc : ConditionHolds .NE ps = true := by rw [hneCond]; simp [hlt]
    let s40 : State := { s39 with pc := 0xa35b40#64 }
    have st39 : HwS s39 s40 := hwStep_bCond_to (s := s39) hm38.live (fetchMem_of_loaded hload39 hf268 hd268) (hm38.psEq ▸ hc) (add_sub_cancel_bv _ _)
    exact ⟨s40, Core.Steps.trans hS39 (.step ⟨memDL_of 0xa35bdc#64 rfl (by decide), hm38.live⟩ st39 (.refl _)),
      by simp [s40, hlt], hm38.live, hm38.spEq, rfl, hm38.r8, hm38.rO⟩
  · have hc : ConditionHolds .NE ps = false := by rw [hneCond]; simp [hlt]
    let s40 : State := { s39 with pc := 0xa35be0#64 }
    have st39 : HwS s39 s40 := hwStep_bCond_fall (s := s39) hm38.live (fetchMem_of_loaded hload39 hf268 hd268) (hm38.psEq ▸ hc) rfl
    exact ⟨s40, Core.Steps.trans hS39 (.step ⟨memDL_of 0xa35bdc#64 rfl (by decide), hm38.live⟩ st39 (.refl _)),
      by simp [s40, hlt], hm38.live, hm38.spEq, rfl, hm38.r8, hm38.rO⟩

/-! ## 5. The 18 `CHECK_DISJOINT` Guards (`0x1f00558..0x1f00798`) -/

private structure GuardDec (pc : Word) (b : BitVec 5) : Prop where
  i0 : (npApplyOptCode.fetch pc).bind Arm64.decode = some (.addSubShift .W64 .ADDS (.gpr 21#5) (.gpr 0#5) (.gpr 20#5) .LSL 0)
  i1 : (npApplyOptCode.fetch (pc + 4#64)).bind Arm64.decode = some (.bCond .CS (0x1f0090c#64 - (pc + 4#64)))
  i2 : (npApplyOptCode.fetch (pc + 8#64)).bind Arm64.decode = some (.addSubShift .W64 .ADDS (.gpr 23#5) (.gpr b) (.gpr 20#5) .LSL 0)
  i3 : (npApplyOptCode.fetch (pc + 12#64)).bind Arm64.decode = some (.bCond .CS (0x1f0090c#64 - (pc + 12#64)))
  i4 : (npApplyOptCode.fetch (pc + 16#64)).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 21#5) (.gpr b) .LSL 0)
  i5 : (npApplyOptCode.fetch (pc + 20#64)).bind Arm64.decode = some (.bCond .LS 12#64)
  i6 : (npApplyOptCode.fetch (pc + 24#64)).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 23#5) (.gpr 0#5) .LSL 0)
  i7 : (npApplyOptCode.fetch (pc + 28#64)).bind Arm64.decode = some (.bCond .HI (0x1f0090c#64 - (pc + 28#64)))

private theorem g1_dec  : GuardDec 0x1f00558#64 19#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g2_dec  : GuardDec 0x1f00578#64 1#5  := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g3_dec  : GuardDec 0x1f00598#64 2#5  := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g4_dec  : GuardDec 0x1f005b8#64 3#5  := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g5_dec  : GuardDec 0x1f005d8#64 4#5  := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g6_dec  : GuardDec 0x1f005f8#64 5#5  := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g7_dec  : GuardDec 0x1f00618#64 6#5  := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g8_dec  : GuardDec 0x1f00638#64 7#5  := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g9_dec  : GuardDec 0x1f00658#64 9#5  := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g10_dec : GuardDec 0x1f00678#64 10#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g11_dec : GuardDec 0x1f00698#64 11#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g12_dec : GuardDec 0x1f006b8#64 12#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g13_dec : GuardDec 0x1f006d8#64 13#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g14_dec : GuardDec 0x1f006f8#64 14#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g15_dec : GuardDec 0x1f00718#64 15#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g16_dec : GuardDec 0x1f00738#64 16#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g17_dec : GuardDec 0x1f00758#64 17#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g18_dec : GuardDec 0x1f00778#64 18#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem memDR_opt {a : Word} (h1 : a.toNat ≥ 0x1f00540) (h2 : a.toNat < 0x1f00920) : DR.mem a := by
  unfold DR Machine.Dom.mem; simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
  right
  have hsub : (a - 0x1f00540#64).toNat = a.toNat - 0x1f00540 := by
    rw [BitVec.toNat_sub]; simp; omega
  omega

private theorem stepG_np {s0 : State} {pc next : Word} {b : BitVec 5} {v1 v2 : Word} {ps : PState}
    (hb : b ≠ 31#5) (hb21 : b ≠ 21#5) (hb23 : b ≠ 23#5)
    (hrun : s0.status = .Running) (hload : npApplyOptCode.LoadedA s0.mem)
    (hnext : pc + 32#64 = next)
    (hD : ∀ k < 8, DR.mem (pc + BitVec.ofNat 64 (4 * k)))
    (hd : GuardDec pc b) :
    let s : State := { s0 with pc := pc, pstate := ps, regs := (s0.regs.write 21#5 v1).write 23#5 v2 }
    ∃ v1' v2' ps',
      if checkDisjointPasses (s0.regs.read 0#5) (s0.regs.read 20#5) (s0.regs.read b) (s0.regs.read 20#5) then
        Core.Steps HwS (InD DR) s { s0 with pc := next, pstate := ps', regs := (s0.regs.write 21#5 v1').write 23#5 v2' }
      else
        Core.Steps HwS (InD DR) s { s0 with pc := 0x1f0090c#64, pstate := ps', regs := (s0.regs.write 21#5 v1').write 23#5 v2' } := by
  let s : State := { s0 with pc := pc, pstate := ps, regs := (s0.regs.write 21#5 v1).write 23#5 v2 }
  have hst := steps_check_disjoint (D := DR) (c := npApplyOptCode) (s := s) (pc := pc) (failPc := 0x1f0090c#64)
    (a := 0#5) (alen := 20#5) (b := b) (blen := 20#5) (t1 := 21#5) (t2 := 23#5)
    (by decide) (by decide) hb (by decide) (by decide) (by decide)
    ⟨by decide, by decide, hb21.symm, by decide, by decide, by decide, hb23.symm, by decide, by decide⟩
    rfl hrun hload hD hd.i0 hd.i1 hd.i2 hd.i3 hd.i4 hd.i5 hd.i6 hd.i7
  obtain ⟨u1, u2, psu, hres⟩ := hst
  have hr0 : s.regs.read 0#5 = s0.regs.read 0#5 := by
    simp [s, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 23#5), read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 21#5)]
  have hr20 : s.regs.read 20#5 = s0.regs.read 20#5 := by
    simp [s, read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 23#5), read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 21#5)]
  have hrb : s.regs.read b = s0.regs.read b := by simp [s, read_write_ne _ hb23, read_write_ne _ hb21]
  have hreg : (s.regs.write 21#5 u1).write 23#5 u2 = (s0.regs.write 21#5 u1).write 23#5 u2 := by
    apply RegFile.ext; funext i
    change ((s.regs.write 21#5 u1).write 23#5 u2).read i = ((s0.regs.write 21#5 u1).write 23#5 u2).read i
    by_cases h23 : i = 23#5
    · subst h23; simp
    · by_cases h21 : i = 21#5
      · subst h21; simp [read_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 23#5)]
      · simp [s, read_write_ne _ h23, read_write_ne _ h21]
  refine ⟨u1, u2, psu, ?_⟩
  rw [hr0, hr20, hrb] at hres
  cases hc : checkDisjointPasses (s0.regs.read 0#5) (s0.regs.read 20#5) (s0.regs.read b) (s0.regs.read 20#5)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hres ⊢; simpa only [s, hreg] using hres
  · simp only [hc, ↓reduceIte] at hres ⊢; simpa only [s, hreg, hnext] using hres.2

/-- Executes all 18 `CHECK_DISJOINT` guards (`0x1f00558..0x1f00798`), branching to `0x1f0090c` on any failure. -/
private theorem run_18_guards {s0 : State} {n : Nat}
    (hpc : s0.pc = 0x1f00558#64) (hrun : s0.status = .Running)
    (hload : npApplyOptCode.LoadedA s0.mem)
    (h20 : s0.regs.read 20#5 = BitVec.ofNat 64 (8 * n)) :
    let p := makePtrs s0.regs (s0.regs.read 19#5)
    ∃ v1 v2 ps,
      (npApplyGuards p n = true ∧
        Core.Steps HwS (InD DR) s0 { s0 with pc := 0x1f00798#64, pstate := ps, regs := (s0.regs.write 21#5 v1).write 23#5 v2 }) ∨
      Core.Steps HwS (InD DR) s0 { s0 with pc := 0x1f0090c#64, pstate := ps, regs := (s0.regs.write 21#5 v1).write 23#5 v2 } := by
  have hDR : ∀ (base : Word), base.toNat ≥ 0x1f00540 → base.toNat + 32 ≤ 0x1f00920 →
      ∀ k < 8, DR.mem (base + BitVec.ofNat 64 (4 * k)) := fun base h1 h2 k hk =>
    memDR_opt (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  let sInit : State := { s0 with pc := 0x1f00558#64, pstate := s0.pstate, regs := (s0.regs.write 21#5 (s0.regs.read 21#5)).write 23#5 (s0.regs.read 23#5) }
  have hbase : sInit = s0 := by
    have hr : (s0.regs.write 21#5 (s0.regs.read 21#5)).write 23#5 (s0.regs.read 23#5) = s0.regs := by
      apply RegFile.ext; funext i
      change ((s0.regs.write 21#5 (s0.regs.read 21#5)).write 23#5 (s0.regs.read 23#5)).read i = s0.regs.read i
      by_cases h23 : i = 23#5
      · subst h23; simp
      · by_cases h21 : i = 21#5
        · subst h21; simp [read_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 23#5)]
        · simp [read_write_ne _ h23, read_write_ne _ h21]
    cases s0; simp_all [sInit]
  obtain ⟨u1, v1, ps1, h1⟩ := stepG_np (s0 := s0) (pc := 0x1f00558#64) (next := 0x1f00578#64) (b := 19#5)
    (v1 := s0.regs.read 21#5) (v2 := s0.regs.read 23#5) (ps := s0.pstate)
    (by decide) (by decide) (by decide) hrun hload rfl (hDR _ (by decide) (by decide)) g1_dec
  change (if _ then Core.Steps HwS (InD DR) sInit _ else Core.Steps HwS (InD DR) sInit _) at h1
  rw [hbase] at h1
  cases c1 : checkDisjointPasses (s0.regs.read 0#5) (s0.regs.read 20#5) (s0.regs.read 19#5) (s0.regs.read 20#5)
  · simp only [c1, Bool.false_eq_true, ↓reduceIte] at h1; exact ⟨u1, v1, ps1, .inr h1⟩
  simp only [c1, ↓reduceIte] at h1
  obtain ⟨u2, v2, ps2, h2⟩ := stepG_np (s0 := s0) (pc := 0x1f00578#64) (next := 0x1f00598#64) (b := 1#5) (v1 := u1) (v2 := v1) (ps := ps1) (by decide) (by decide) (by decide) hrun hload rfl (hDR _ (by decide) (by decide)) g2_dec
  cases c2 : checkDisjointPasses (s0.regs.read 0#5) (s0.regs.read 20#5) (s0.regs.read 1#5) (s0.regs.read 20#5)
  · simp only [c2, Bool.false_eq_true, ↓reduceIte] at h2; exact ⟨u2, v2, ps2, .inr (Core.Steps.trans h1 h2)⟩
  simp only [c2, ↓reduceIte] at h2; have p2 := Core.Steps.trans h1 h2
  obtain ⟨u3, v3, ps3, h3⟩ := stepG_np (s0 := s0) (pc := 0x1f00598#64) (next := 0x1f005b8#64) (b := 2#5) (v1 := u2) (v2 := v2) (ps := ps2) (by decide) (by decide) (by decide) hrun hload rfl (hDR _ (by decide) (by decide)) g3_dec
  cases c3 : checkDisjointPasses (s0.regs.read 0#5) (s0.regs.read 20#5) (s0.regs.read 2#5) (s0.regs.read 20#5)
  · simp only [c3, Bool.false_eq_true, ↓reduceIte] at h3; exact ⟨u3, v3, ps3, .inr (Core.Steps.trans p2 h3)⟩
  simp only [c3, ↓reduceIte] at h3; have p3 := Core.Steps.trans p2 h3
  obtain ⟨u4, v4, ps4, h4⟩ := stepG_np (s0 := s0) (pc := 0x1f005b8#64) (next := 0x1f005d8#64) (b := 3#5) (v1 := u3) (v2 := v3) (ps := ps3) (by decide) (by decide) (by decide) hrun hload rfl (hDR _ (by decide) (by decide)) g4_dec
  cases c4 : checkDisjointPasses (s0.regs.read 0#5) (s0.regs.read 20#5) (s0.regs.read 3#5) (s0.regs.read 20#5)
  · simp only [c4, Bool.false_eq_true, ↓reduceIte] at h4; exact ⟨u4, v4, ps4, .inr (Core.Steps.trans p3 h4)⟩
  simp only [c4, ↓reduceIte] at h4; have p4 := Core.Steps.trans p3 h4
  obtain ⟨u5, v5, ps5, h5⟩ := stepG_np (s0 := s0) (pc := 0x1f005d8#64) (next := 0x1f005f8#64) (b := 4#5) (v1 := u4) (v2 := v4) (ps := ps4) (by decide) (by decide) (by decide) hrun hload rfl (hDR _ (by decide) (by decide)) g5_dec
  cases c5 : checkDisjointPasses (s0.regs.read 0#5) (s0.regs.read 20#5) (s0.regs.read 4#5) (s0.regs.read 20#5)
  · simp only [c5, Bool.false_eq_true, ↓reduceIte] at h5; exact ⟨u5, v5, ps5, .inr (Core.Steps.trans p4 h5)⟩
  simp only [c5, ↓reduceIte] at h5; have p5 := Core.Steps.trans p4 h5
  obtain ⟨u6, v6, ps6, h6⟩ := stepG_np (s0 := s0) (pc := 0x1f005f8#64) (next := 0x1f00618#64) (b := 5#5) (v1 := u5) (v2 := v5) (ps := ps5) (by decide) (by decide) (by decide) hrun hload rfl (hDR _ (by decide) (by decide)) g6_dec
  cases c6 : checkDisjointPasses (s0.regs.read 0#5) (s0.regs.read 20#5) (s0.regs.read 5#5) (s0.regs.read 20#5)
  · simp only [c6, Bool.false_eq_true, ↓reduceIte] at h6; exact ⟨u6, v6, ps6, .inr (Core.Steps.trans p5 h6)⟩
  simp only [c6, ↓reduceIte] at h6; have p6 := Core.Steps.trans p5 h6
  obtain ⟨u7, v7, ps7, h7⟩ := stepG_np (s0 := s0) (pc := 0x1f00618#64) (next := 0x1f00638#64) (b := 6#5) (v1 := u6) (v2 := v6) (ps := ps6) (by decide) (by decide) (by decide) hrun hload rfl (hDR _ (by decide) (by decide)) g7_dec
  cases c7 : checkDisjointPasses (s0.regs.read 0#5) (s0.regs.read 20#5) (s0.regs.read 6#5) (s0.regs.read 20#5)
  · simp only [c7, Bool.false_eq_true, ↓reduceIte] at h7; exact ⟨u7, v7, ps7, .inr (Core.Steps.trans p6 h7)⟩
  simp only [c7, ↓reduceIte] at h7; have p7 := Core.Steps.trans p6 h7
  obtain ⟨u8, v8, ps8, h8⟩ := stepG_np (s0 := s0) (pc := 0x1f00638#64) (next := 0x1f00658#64) (b := 7#5) (v1 := u7) (v2 := v7) (ps := ps7) (by decide) (by decide) (by decide) hrun hload rfl (hDR _ (by decide) (by decide)) g8_dec
  cases c8 : checkDisjointPasses (s0.regs.read 0#5) (s0.regs.read 20#5) (s0.regs.read 7#5) (s0.regs.read 20#5)
  · simp only [c8, Bool.false_eq_true, ↓reduceIte] at h8; exact ⟨u8, v8, ps8, .inr (Core.Steps.trans p7 h8)⟩
  simp only [c8, ↓reduceIte] at h8; have p8 := Core.Steps.trans p7 h8
  obtain ⟨u9, v9, ps9, h9⟩ := stepG_np (s0 := s0) (pc := 0x1f00658#64) (next := 0x1f00678#64) (b := 9#5) (v1 := u8) (v2 := v8) (ps := ps8) (by decide) (by decide) (by decide) hrun hload rfl (hDR _ (by decide) (by decide)) g9_dec
  cases c9 : checkDisjointPasses (s0.regs.read 0#5) (s0.regs.read 20#5) (s0.regs.read 9#5) (s0.regs.read 20#5)
  · simp only [c9, Bool.false_eq_true, ↓reduceIte] at h9; exact ⟨u9, v9, ps9, .inr (Core.Steps.trans p8 h9)⟩
  simp only [c9, ↓reduceIte] at h9; have p9 := Core.Steps.trans p8 h9
  obtain ⟨u10, v10, ps10, h10⟩ := stepG_np (s0 := s0) (pc := 0x1f00678#64) (next := 0x1f00698#64) (b := 10#5) (v1 := u9) (v2 := v9) (ps := ps9) (by decide) (by decide) (by decide) hrun hload rfl (hDR _ (by decide) (by decide)) g10_dec
  cases c10 : checkDisjointPasses (s0.regs.read 0#5) (s0.regs.read 20#5) (s0.regs.read 10#5) (s0.regs.read 20#5)
  · simp only [c10, Bool.false_eq_true, ↓reduceIte] at h10; exact ⟨u10, v10, ps10, .inr (Core.Steps.trans p9 h10)⟩
  simp only [c10, ↓reduceIte] at h10; have p10 := Core.Steps.trans p9 h10
  obtain ⟨u11, v11, ps11, h11⟩ := stepG_np (s0 := s0) (pc := 0x1f00698#64) (next := 0x1f006b8#64) (b := 11#5) (v1 := u10) (v2 := v10) (ps := ps10) (by decide) (by decide) (by decide) hrun hload rfl (hDR _ (by decide) (by decide)) g11_dec
  cases c11 : checkDisjointPasses (s0.regs.read 0#5) (s0.regs.read 20#5) (s0.regs.read 11#5) (s0.regs.read 20#5)
  · simp only [c11, Bool.false_eq_true, ↓reduceIte] at h11; exact ⟨u11, v11, ps11, .inr (Core.Steps.trans p10 h11)⟩
  simp only [c11, ↓reduceIte] at h11; have p11 := Core.Steps.trans p10 h11
  obtain ⟨u12, v12, ps12, h12⟩ := stepG_np (s0 := s0) (pc := 0x1f006b8#64) (next := 0x1f006d8#64) (b := 12#5) (v1 := u11) (v2 := v11) (ps := ps11) (by decide) (by decide) (by decide) hrun hload rfl (hDR _ (by decide) (by decide)) g12_dec
  cases c12 : checkDisjointPasses (s0.regs.read 0#5) (s0.regs.read 20#5) (s0.regs.read 12#5) (s0.regs.read 20#5)
  · simp only [c12, Bool.false_eq_true, ↓reduceIte] at h12; exact ⟨u12, v12, ps12, .inr (Core.Steps.trans p11 h12)⟩
  simp only [c12, ↓reduceIte] at h12; have p12 := Core.Steps.trans p11 h12
  obtain ⟨u13, v13, ps13, h13⟩ := stepG_np (s0 := s0) (pc := 0x1f006d8#64) (next := 0x1f006f8#64) (b := 13#5) (v1 := u12) (v2 := v12) (ps := ps12) (by decide) (by decide) (by decide) hrun hload rfl (hDR _ (by decide) (by decide)) g13_dec
  cases c13 : checkDisjointPasses (s0.regs.read 0#5) (s0.regs.read 20#5) (s0.regs.read 13#5) (s0.regs.read 20#5)
  · simp only [c13, Bool.false_eq_true, ↓reduceIte] at h13; exact ⟨u13, v13, ps13, .inr (Core.Steps.trans p12 h13)⟩
  simp only [c13, ↓reduceIte] at h13; have p13 := Core.Steps.trans p12 h13
  obtain ⟨u14, v14, ps14, h14⟩ := stepG_np (s0 := s0) (pc := 0x1f006f8#64) (next := 0x1f00718#64) (b := 14#5) (v1 := u13) (v2 := v13) (ps := ps13) (by decide) (by decide) (by decide) hrun hload rfl (hDR _ (by decide) (by decide)) g14_dec
  cases c14 : checkDisjointPasses (s0.regs.read 0#5) (s0.regs.read 20#5) (s0.regs.read 14#5) (s0.regs.read 20#5)
  · simp only [c14, Bool.false_eq_true, ↓reduceIte] at h14; exact ⟨u14, v14, ps14, .inr (Core.Steps.trans p13 h14)⟩
  simp only [c14, ↓reduceIte] at h14; have p14 := Core.Steps.trans p13 h14
  obtain ⟨u15, v15, ps15, h15⟩ := stepG_np (s0 := s0) (pc := 0x1f00718#64) (next := 0x1f00738#64) (b := 15#5) (v1 := u14) (v2 := v14) (ps := ps14) (by decide) (by decide) (by decide) hrun hload rfl (hDR _ (by decide) (by decide)) g15_dec
  cases c15 : checkDisjointPasses (s0.regs.read 0#5) (s0.regs.read 20#5) (s0.regs.read 15#5) (s0.regs.read 20#5)
  · simp only [c15, Bool.false_eq_true, ↓reduceIte] at h15; exact ⟨u15, v15, ps15, .inr (Core.Steps.trans p14 h15)⟩
  simp only [c15, ↓reduceIte] at h15; have p15 := Core.Steps.trans p14 h15
  obtain ⟨u16, v16, ps16, h16⟩ := stepG_np (s0 := s0) (pc := 0x1f00738#64) (next := 0x1f00758#64) (b := 16#5) (v1 := u15) (v2 := v15) (ps := ps15) (by decide) (by decide) (by decide) hrun hload rfl (hDR _ (by decide) (by decide)) g16_dec
  cases c16 : checkDisjointPasses (s0.regs.read 0#5) (s0.regs.read 20#5) (s0.regs.read 16#5) (s0.regs.read 20#5)
  · simp only [c16, Bool.false_eq_true, ↓reduceIte] at h16; exact ⟨u16, v16, ps16, .inr (Core.Steps.trans p15 h16)⟩
  simp only [c16, ↓reduceIte] at h16; have p16 := Core.Steps.trans p15 h16
  obtain ⟨u17, v17, ps17, h17⟩ := stepG_np (s0 := s0) (pc := 0x1f00758#64) (next := 0x1f00778#64) (b := 17#5) (v1 := u16) (v2 := v16) (ps := ps16) (by decide) (by decide) (by decide) hrun hload rfl (hDR _ (by decide) (by decide)) g17_dec
  cases c17 : checkDisjointPasses (s0.regs.read 0#5) (s0.regs.read 20#5) (s0.regs.read 17#5) (s0.regs.read 20#5)
  · simp only [c17, Bool.false_eq_true, ↓reduceIte] at h17; exact ⟨u17, v17, ps17, .inr (Core.Steps.trans p16 h17)⟩
  simp only [c17, ↓reduceIte] at h17; have p17 := Core.Steps.trans p16 h17
  obtain ⟨u18, v18, ps18, h18⟩ := stepG_np (s0 := s0) (pc := 0x1f00778#64) (next := 0x1f00798#64) (b := 18#5) (v1 := u17) (v2 := v17) (ps := ps17) (by decide) (by decide) (by decide) hrun hload rfl (hDR _ (by decide) (by decide)) g18_dec
  cases c18 : checkDisjointPasses (s0.regs.read 0#5) (s0.regs.read 20#5) (s0.regs.read 18#5) (s0.regs.read 20#5)
  · simp only [c18, Bool.false_eq_true, ↓reduceIte] at h18; exact ⟨u18, v18, ps18, .inr (Core.Steps.trans p17 h18)⟩
  simp only [c18, ↓reduceIte] at h18
  refine ⟨u18, v18, ps18, .inl ⟨?_, Core.Steps.trans p17 h18⟩⟩
  rw [h20] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18
  simp [npApplyGuards, makePtrs, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18]

/-! ## 6. Reusable Indirect Tap Macro & 2-Way NEON Vector Loop (`.Lnp_vec`) -/

private structure TapDec (pc : Word) (rIdx rC vC vG : BitVec 5) (isMul : Bool) : Prop where
  i0 : (npApplyOptCode.fetch pc).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 21#5) (.gpr rIdx) (.gpr 20#5) .LSL 0)
  i1 : (npApplyOptCode.fetch (pc + 4#64)).bind Arm64.decode = some (.ldp .W64 false (.gpr 21#5) (.gpr 23#5) (.Offset (.gpr 21#5) 0#64))
  i2 : (npApplyOptCode.fetch (pc + 8#64)).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 21#5) (.gpr 22#5) .LSL 0)
  i3 : (npApplyOptCode.fetch (pc + 12#64)).bind Arm64.decode = some (.condCompareReg .W64 true (.gpr 23#5) (.gpr 22#5) 2#4 .CC)
  i4 : (npApplyOptCode.fetch (pc + 16#64)).bind Arm64.decode = some (.bCond .CS (0x1f00900#64 - (pc + 16#64)))
  i5 : (npApplyOptCode.fetch (pc + 20#64)).bind Arm64.decode = some (.ldrSimd .Q128 vC (.RegOffset (.gpr rC) (.gpr 20#5) .UXTX 0))
  i6 : (npApplyOptCode.fetch (pc + 24#64)).bind Arm64.decode = some (.ldrSimd .D64 vG (.RegOffset (.gpr 19#5) (.gpr 21#5) .UXTX 3))
  i7 : (npApplyOptCode.fetch (pc + 28#64)).bind Arm64.decode = some (.ldrSimd .D64 5#5 (.RegOffset (.gpr 19#5) (.gpr 23#5) .UXTX 3))
  i8 : (npApplyOptCode.fetch (pc + 32#64)).bind Arm64.decode = some (.simdPermute true 3#2 5#5 3#3 vG vG)
  i9 : (npApplyOptCode.fetch (pc + 36#64)).bind Arm64.decode = some (if isMul
        then .simdThreeSame true true 1#2 vG 0b11011#5 vC 0#5
        else .simdThreeSame true false 1#2 vG 0b11001#5 vC 0#5)

private theorem tap0_dec : TapDec 0x1f007a4#64 2#5  13#5 0#5 1#5 true  := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem tap1_dec : TapDec 0x1f007cc#64 18#5 9#5  2#5 3#5 false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem tap2_dec : TapDec 0x1f007f4#64 4#5  11#5 1#5 4#5 false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem tap3_dec : TapDec 0x1f0081c#64 1#5  10#5 2#5 1#5 false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem tap5_dec : TapDec 0x1f00850#64 6#5  12#5 1#5 2#5 false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem tap6_dec : TapDec 0x1f00878#64 3#5  14#5 1#5 3#5 false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem tap7_dec : TapDec 0x1f008a0#64 5#5  16#5 2#5 4#5 false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem tap8_dec : TapDec 0x1f008c8#64 7#5  17#5 1#5 2#5 false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Executes ONE 10-instruction indirect tap (`0x1f007a4..0x1f008ec`). -/
private theorem steps_np_tap {s : State} {pc next : Word} {rIdx rC vC vG : BitVec 5} {isMul : Bool} {n i : Nat}
    (hrIdx : rIdx ≠ 31#5) (hrC : rC ≠ 31#5) (hrC21 : rC ≠ 21#5) (hrC23 : rC ≠ 23#5)
    (hvCG : vC ≠ vG) (hvC5 : vC ≠ 5#5) (hvG5 : vG ≠ 5#5)
    (hMulOk : isMul = true ∨ (vC ≠ 0#5 ∧ vG ≠ 0#5))
    (hpc : s.pc = pc) (hnext : pc + 40#64 = next) (hrun : s.status = .Running)
    (hload : npApplyOptCode.LoadedA s.mem)
    (hD : ∀ k < 10, DR.mem (pc + BitVec.ofNat 64 (4 * k)))
    (hd : TapDec pc rIdx rC vC vG isMul)
    (hn32 : n < 2 ^ 32) (_hi : i + 1 < n)
    (h22 : s.regs.read 22#5 = BitVec.ofNat 64 n)
    (h20 : s.regs.read 20#5 = off8 i)
    (hrdIdx0 : s.mem.canRead (s.regs.read rIdx + off8 i) 8 = true)
    (hrdIdx1 : s.mem.canRead (s.regs.read rIdx + off8 (i + 1)) 8 = true)
    (hrdC0 : s.mem.canRead (s.regs.read rC + off8 i) 8 = true)
    (hrdC1 : s.mem.canRead (s.regs.read rC + off8 (i + 1)) 8 = true)
    (hrdU : ∀ j < n, s.mem.canRead (s.regs.read 19#5 + off8 j) 8 = true) :
    let idx := s.regs.read rIdx
    let cPtr := s.regs.read rC
    let uPtr := s.regs.read 19#5
    (pairBoundsOk s.mem idx n i = true ∧
      ∃ s', Core.Steps HwS (InD DR) s s' ∧
        s'.pc = next ∧ s'.status = .Running ∧ s'.sp = s.sp ∧ s'.mem = s.mem ∧
        (∀ j : BitVec 5, j ≠ 21#5 → j ≠ 23#5 → s'.regs.read j = s.regs.read j) ∧
        s'.readVReg128 0#5 = (if isMul
          then neonFmul2d (s.mem.read128 (cPtr + off8 i)) (gather2d s.mem uPtr idx i)
          else neonFmla2d (s.readVReg128 0#5) (s.mem.read128 (cPtr + off8 i)) (gather2d s.mem uPtr idx i))) ∨
    (pairBoundsOk s.mem idx n i = false ∧
      ∃ s', Core.Steps HwS (InD DR) s s' ∧
        s'.pc = 0x1f00900#64 ∧ s'.status = .Running ∧ s'.sp = s.sp ∧ s'.mem = s.mem ∧
        (∀ j : BitVec 5, j ≠ 21#5 → j ≠ 23#5 → s'.regs.read j = s.regs.read j)) := by
  let idx := s.regs.read rIdx
  let cPtr := s.regs.read rC
  let uPtr := s.regs.read 19#5
  have hpc4 : pc + 4#64 + 4#64 = pc + 8#64 := by bv_decide
  have hpc20 : pc + 8#64 + 12#64 = pc + 20#64 := by bv_decide
  have hpc24 : pc + 20#64 + 4#64 = pc + 24#64 := by bv_decide
  have hpc28 : pc + 24#64 + 4#64 = pc + 28#64 := by bv_decide
  have hpc32 : pc + 28#64 + 4#64 = pc + 32#64 := by bv_decide
  have hpc36 : pc + 32#64 + 4#64 = pc + 36#64 := by bv_decide
  have hpc40 : pc + 36#64 + 4#64 = next := by rw [← hnext]; bv_decide
  let s1 : State := { s with pc := pc + 4#64, regs := s.regs.write 21#5 (idx + off8 i) }
  have st0 : HwS s s1 := by
    obtain ⟨_, hf, hd0⟩ := Option.bind_eq_some_iff.mp hd.i0
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hload (hpc ▸ hf) hd0) (by intro h; cases h)
    rw [exec_add_reg0 s (by decide) hrIdx (by decide)] at this
    simpa [s1, idx, h20, hpc, State.advancePC, setR] using this
  let k0 := s.mem.read64 (idx + off8 i)
  let k1 := s.mem.read64 (idx + off8 i + 8#64)
  let s2 : State := { s with pc := pc + 8#64, regs := (s.regs.write 21#5 k0).write 23#5 k1 }
  have st1 : HwS s1 s2 := by
    obtain ⟨_, hf, hd1⟩ := Option.bind_eq_some_iff.mp hd.i1
    have hcr0 : s1.mem.canRead (s1.regs.read 21#5 + 0#64) 8 = true := by simpa [s1, idx] using hrdIdx0
    have hcr1 : s1.mem.canRead (s1.regs.read 21#5 + 0#64 + 8#64) 8 = true := by
      simpa [s1, idx, ← addr_off8_succ] using hrdIdx1
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hload hf hd1) (by intro h; cases h)
    rw [exec_ldp64_off s1 (by decide) (by decide) (by decide) 0#64 hcr0 hcr1] at this
    simpa [s2, s1, k0, k1, hpc4, State.advancePC, setR] using this
  have s2_reg : ∀ j : BitVec 5, j ≠ 21#5 → j ≠ 23#5 → s2.regs.read j = s.regs.read j := by
    intro j h21 h23; simp [s2, read_write_ne _ h23, read_write_ne _ h21]
  have s2_21 : s2.regs.read 21#5 = k0 := by simp [s2, read_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 23#5)]
  have s2_23 : s2.regs.read 23#5 = k1 := by simp [s2]
  have s2_22 : s2.regs.read 22#5 = BitVec.ofNat 64 n := by rw [s2_reg 22#5 (by decide) (by decide), h22]
  have s2_20 : s2.regs.read 20#5 = off8 i := by rw [s2_reg 20#5 (by decide) (by decide), h20]
  have hS02 : Core.Steps HwS (InD DR) s s2 :=
    .step ⟨by rw [hpc]; simpa using hD 0 (by omega), hrun⟩ st0
    (.step ⟨hD 1 (by omega), hrun⟩ st1 (.refl _))
  have hbp := steps_bounds_pair (D := DR) (c := npApplyOptCode) (s := s2)
    (pc := pc + 8#64) (failPc := 0x1f00900#64) (r1 := 21#5) (r2 := 23#5) (rN := 22#5)
    (by decide) (by decide) (by decide) rfl hrun hload
    (fun k hk => by
      have ha : pc + 8#64 + BitVec.ofNat 64 (4 * k) = pc + BitVec.ofNat 64 (4 * (k + 2)) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [ha]; exact hD (k + 2) (by omega))
    hd.i2 (by rw [pc_add8_add4]; exact hd.i3) (by rw [pc_add8_add8]; exact hd.i4)
  dsimp only at hbp
  rw [s2_21, s2_23, s2_22] at hbp
  change if pairBoundsOk s.mem idx n i then _ else _ at hbp
  cases hok : pairBoundsOk s.mem idx n i
  · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hbp
    exact .inr ⟨hok, _, Core.Steps.trans hS02 hbp, rfl, hrun, rfl, rfl, s2_reg⟩
  · simp only [hok, ↓reduceIte] at hbp
    rw [hpc20] at hbp
    have hS05 := Core.Steps.trans hS02 hbp
    let ps2 := if ConditionHolds .CC (AddWithCarry64 k0 (~~~BitVec.ofNat 64 n) true).2
      then (AddWithCarry64 k1 (~~~BitVec.ofNat 64 n) true).2 else PState.ofBits4 2#4
    let s5 : State := { s2 with pc := pc + 20#64, pstate := ps2 }
    have hn64 : 8 * n < 2 ^ 64 := by omega
    have ⟨⟨hsh0, hlt0⟩, ⟨hsh1, hlt1⟩⟩ := bounds_of_pair hn64 hok
    rw [addr_off8_succ] at hsh1 hlt1
    let vcVal := s.mem.read128 (cPtr + off8 i)
    let vu0 := s.mem.read64 (uPtr + (k0 <<< 3))
    let vu1 := s.mem.read64 (uPtr + (k1 <<< 3))
    let vgVal := gather2d s.mem uPtr idx i
    let s6 : State := { s5 with pc := pc + 24#64, vregs := s.vregs.write vC vcVal }
    let s7 : State := { s5 with pc := pc + 28#64, vregs := (s.vregs.write vC vcVal).write vG (vu0.zeroExtend 128) }
    let s8 : State := { s5 with pc := pc + 32#64, vregs := ((s.vregs.write vC vcVal).write vG (vu0.zeroExtend 128)).write 5#5 (vu1.zeroExtend 128) }
    let s9 : State := { s5 with pc := pc + 36#64, vregs := (((s.vregs.write vC vcVal).write vG (vu0.zeroExtend 128)).write 5#5 (vu1.zeroExtend 128)).write vG vgVal }
    have st5 : HwS s5 s6 := by
      obtain ⟨_, hf, hd5⟩ := Option.bind_eq_some_iff.mp hd.i5
      have hcr : s5.mem.canRead (s5.regs.read rC + s5.regs.read 20#5) 16 = true := by
        simp only [s5, s2_reg rC hrC21 hrC23, s2_20]
        exact canRead16_of_pair hrdC0 (by rw [← addr_off8_succ]; exact hrdC1)
      have := hwStep_of_fetch (s := s5) hrun (fetchMem_of_loaded hload hf hd5) (by intro h; cases h)
      rw [exec_ldr_q_reg s5 vC hrC (by decide) hcr] at this
      simpa only [s6, s5, s2, vcVal, cPtr, s2_reg rC hrC21 hrC23, s2_20, hpc24, State.advancePC, setV] using this
    have st6 : HwS s6 s7 := by
      obtain ⟨_, hf, hd6⟩ := Option.bind_eq_some_iff.mp hd.i6
      have hcr : s6.mem.canRead (s6.regs.read 19#5 + (s6.regs.read 21#5 <<< 3)) 8 = true := by
        simp only [s6, s5, s2_reg 19#5 (by decide) (by decide), s2_21]; rw [hsh0]; exact hrdU _ hlt0
      have := hwStep_of_fetch (s := s6) hrun (fetchMem_of_loaded hload hf hd6) (by intro h; cases h)
      rw [exec_ldr_d_reg_lsl3 s6 vG (by decide) (by decide) hcr] at this
      simpa only [s7, s6, s5, vu0, uPtr, s2_reg 19#5 (by decide) (by decide), s2_21, hpc28, State.advancePC, setD] using this
    have st7 : HwS s7 s8 := by
      obtain ⟨_, hf, hd7⟩ := Option.bind_eq_some_iff.mp hd.i7
      have hcr : s7.mem.canRead (s7.regs.read 19#5 + (s7.regs.read 23#5 <<< 3)) 8 = true := by
        simp only [s7, s5, s2_reg 19#5 (by decide) (by decide), s2_23]; rw [hsh1]; exact hrdU _ hlt1
      have := hwStep_of_fetch (s := s7) hrun (fetchMem_of_loaded hload hf hd7) (by intro h; cases h)
      rw [exec_ldr_d_reg_lsl3 s7 5#5 (by decide) (by decide) hcr] at this
      simpa only [s8, s7, s5, vu1, uPtr, s2_reg 19#5 (by decide) (by decide), s2_23, hpc32, State.advancePC, setD] using this
    have st8 : HwS s8 s9 := by
      obtain ⟨_, hf, hd8⟩ := Option.bind_eq_some_iff.mp hd.i8
      have := hwStep_of_fetch (s := s8) hrun (fetchMem_of_loaded hload hf hd8) (by intro h; cases h)
      rw [exec_zip1_2d s8 vG vG 5#5] at this
      have hrvG : s8.readVReg64 vG = vu0 := by simp only [State.readVReg64, State.readVReg128, s8, vread64_write_ne _ hvG5, vread64_write_eq]
      have hrv5 : s8.readVReg64 5#5 = vu1 := by simp only [State.readVReg64, State.readVReg128, s8, vread64_write_eq]
      rw [hrvG, hrv5] at this
      simpa only [s9, s8, vgVal, gather2d, vu0, vu1, k0, k1, hpc36, State.advancePC, setV] using this
    have hr9_vC : s9.readVReg128 vC = vcVal := by
      simp only [State.readVReg128, s9, vread_write_ne _ hvCG, vread_write_ne _ hvC5, vread_write_eq]
    have hr9_vG : s9.readVReg128 vG = vgVal := by simp only [State.readVReg128, s9, vread_write_eq]
    obtain ⟨_, hf9, hd9⟩ := Option.bind_eq_some_iff.mp hd.i9
    cases isMul
    · have ⟨hvC0, hvG0⟩ : vC ≠ 0#5 ∧ vG ≠ 0#5 := by
        rcases hMulOk with h | h
        · exact absurd h (by decide)
        · exact h
      simp only [Bool.false_eq_true, ↓reduceIte] at hd9
      have hr9_v0 : s9.readVReg128 0#5 = s.readVReg128 0#5 := by
        simp only [State.readVReg128, s9, vread_write_ne _ hvG0.symm, vread_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 5#5), vread_write_ne _ hvC0.symm]
      let res := simdFpThreeSame true false 1#2 0b11001#5 (s.readVReg128 0#5) vcVal vgVal
      let s10 : State := { s9 with pc := next, vregs := s9.vregs.write 0#5 res.1, fpsr := s9.fpsr ||| res.2 }
      have st9 : HwS s9 s10 := by
        have := hwStep_of_fetch (s := s9) hrun (fetchMem_of_loaded hload hf9 hd9) (by intro h; cases h)
        rw [exec_fmla_2d s9 0#5 vC vG, hr9_v0, hr9_vC, hr9_vG] at this
        simpa only [s10, s9, res, hpc40, State.advancePC, State.orFpsr, setV] using this
      have hS := Core.Steps.trans hS05 (.step ⟨hD 5 (by omega), hrun⟩ st5 (.step ⟨hD 6 (by omega), hrun⟩ st6
        (.step ⟨hD 7 (by omega), hrun⟩ st7 (.step ⟨hD 8 (by omega), hrun⟩ st8 (.step ⟨hD 9 (by omega), hrun⟩ st9 (.refl _))))))
      exact .inl ⟨hok, s10, hS, rfl, hrun, rfl, rfl, s2_reg, by simp only [State.readVReg128, s10, vread_write_eq]; rfl⟩
    · simp only [↓reduceIte] at hd9
      let res := simdFpThreeSame true true 1#2 0b11011#5 (s9.readVReg128 0#5) vcVal vgVal
      let s10 : State := { s9 with pc := next, vregs := s9.vregs.write 0#5 res.1, fpsr := s9.fpsr ||| res.2 }
      have st9 : HwS s9 s10 := by
        have := hwStep_of_fetch (s := s9) hrun (fetchMem_of_loaded hload hf9 hd9) (by intro h; cases h)
        rw [exec_fmul_2d s9 0#5 vC vG, hr9_vC, hr9_vG] at this
        simpa only [s10, s9, res, hpc40, State.advancePC, State.orFpsr, setV] using this
      have hS := Core.Steps.trans hS05 (.step ⟨hD 5 (by omega), hrun⟩ st5 (.step ⟨hD 6 (by omega), hrun⟩ st6
        (.step ⟨hD 7 (by omega), hrun⟩ st7 (.step ⟨hD 8 (by omega), hrun⟩ st8 (.step ⟨hD 9 (by omega), hrun⟩ st9 (.refl _))))))
      refine .inl ⟨hok, s10, hS, rfl, hrun, rfl, rfl, s2_reg, ?_⟩
      simp only [State.readVReg128, s10, vread_write_eq, res, ↓reduceIte]
      exact fmul_2d_dst_irrel _ _ _

/-- One 2-way NEON iteration of `.Lnp_vec` (`0x1f007a4..0x1f008fc`). -/
private theorem opt_vec_iter {Z : Word → Prop} {s : State} {n i : Nat}
    (hn32 : n < 2 ^ 32) (hi : i + 1 < n)
    (hpc : s.pc = 0x1f007a4#64) (hrun : s.status = .Running)
    (hload : npApplyOptCode.LoadedA s.mem)
    (h22 : s.regs.read 22#5 = BitVec.ofNat 64 n)
    (h20 : s.regs.read 20#5 = off8 i)
    (h28 : s.regs.read 28#5 = off8 (2 * (n / 2)))
    (hfm : FastMemOk Z (makePtrs s.regs (s.regs.read 19#5)) n s.mem) :
    let p := makePtrs s.regs (s.regs.read 19#5)
    (npApplyBoundsOk p n i s.mem = true ∧
      ∃ s', Core.Steps HwS (InD DR) s s' ∧
        s'.pc = (if i + 2 < 2 * (n / 2) then 0x1f007a4#64 else 0x1f00900#64) ∧
        s'.status = .Running ∧ s'.sp = s.sp ∧
        s'.mem = npApplyVecStep p s.mem i ∧
        s'.regs.read 20#5 = off8 (i + 2) ∧
        (∀ j : BitVec 5, j ≠ 20#5 → j ≠ 21#5 → j ≠ 23#5 → s'.regs.read j = s.regs.read j)) ∨
    ∃ s', Core.Steps HwS (InD DR) s s' ∧
      s'.pc = 0x1f00900#64 ∧ s'.status = .Running ∧ s'.sp = s.sp ∧ s'.mem = s.mem ∧
      (∀ j : BitVec 5, j ≠ 21#5 → j ≠ 23#5 → s'.regs.read j = s.regs.read j) := by
  let p := makePtrs s.regs (s.regs.read 19#5)
  have hi0 : i < n := by omega
  have hDR : ∀ (base : Word), base.toNat ≥ 0x1f007a4 → base.toNat + 40 ≤ 0x1f00920 →
      ∀ k < 10, DR.mem (base + BitVec.ofNat 64 (4 * k)) := fun base h1 h2 k hk =>
    memDR_opt (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have h0 := steps_np_tap (s := s) (pc := 0x1f007a4#64) (next := 0x1f007cc#64)
    (rIdx := 2#5) (rC := 13#5) (vC := 0#5) (vG := 1#5) (isMul := true) (n := n) (i := i)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
    hpc rfl hrun hload (hDR _ (by decide) (by decide)) tap0_dec hn32 hi h22 h20
    (hfm.rdIdx0 i hi0) (hfm.rdIdx0 (i + 1) hi) (hfm.rdC0 i hi0) (hfm.rdC0 (i + 1) hi) hfm.rdU
  cases h0 with
  | inr hFb0 => rcases hFb0 with ⟨_, sFb, hSFb, hpcFb, hrunFb, hspFb, hmemFb, hregFb⟩; exact .inr ⟨sFb, hSFb, hpcFb, hrunFb, hspFb, hmemFb, hregFb⟩
  | inl hOk0 =>
  rcases hOk0 with ⟨hb0, s1, hS1, hpc1, hrun1, hsp1, hmem1, hreg1, hv0_1⟩
  have h1 := steps_np_tap (s := s1) (pc := 0x1f007cc#64) (next := 0x1f007f4#64)
    (rIdx := 18#5) (rC := 9#5) (vC := 2#5) (vG := 3#5) (isMul := false) (n := n) (i := i)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr ⟨by decide, by decide⟩)
    hpc1 rfl hrun1 (hmem1 ▸ hload) (hDR _ (by decide) (by decide)) tap1_dec hn32 hi
    (by rw [hreg1 22#5 (by decide) (by decide), h22]) (by rw [hreg1 20#5 (by decide) (by decide), h20])
    (by rw [hmem1, hreg1 18#5 (by decide) (by decide)]; exact hfm.rdIdx1 i hi0)
    (by rw [hmem1, hreg1 18#5 (by decide) (by decide)]; exact hfm.rdIdx1 (i + 1) hi)
    (by rw [hmem1, hreg1 9#5 (by decide) (by decide)]; exact hfm.rdC1 i hi0)
    (by rw [hmem1, hreg1 9#5 (by decide) (by decide)]; exact hfm.rdC1 (i + 1) hi)
    (fun j hj => by rw [hmem1, hreg1 19#5 (by decide) (by decide)]; exact hfm.rdU j hj)
  cases h1 with
  | inr hFb1 => rcases hFb1 with ⟨_, sFb, hSFb, hpcFb, hrunFb, hspFb, hmemFb, hregFb⟩; exact .inr ⟨sFb, Core.Steps.trans hS1 hSFb, hpcFb, hrunFb, hspFb.trans hsp1, hmemFb.trans hmem1, fun j h21 h23 => (hregFb j h21 h23).trans (hreg1 j h21 h23)⟩
  | inl hOk1 =>
  rcases hOk1 with ⟨hb1, s2, hS2, hpc2, hrun2, hsp2, hmem2, hreg2, hv0_2⟩
  have hS02 := Core.Steps.trans hS1 hS2; have hmem02 := hmem2.trans hmem1; have hsp02 := hsp2.trans hsp1
  have hreg02 : ∀ j, j ≠ 21#5 → j ≠ 23#5 → s2.regs.read j = s.regs.read j := fun j h21 h23 => (hreg2 j h21 h23).trans (hreg1 j h21 h23)
  have h2 := steps_np_tap (s := s2) (pc := 0x1f007f4#64) (next := 0x1f0081c#64)
    (rIdx := 4#5) (rC := 11#5) (vC := 1#5) (vG := 4#5) (isMul := false) (n := n) (i := i)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr ⟨by decide, by decide⟩)
    hpc2 rfl hrun2 (hmem02 ▸ hload) (hDR _ (by decide) (by decide)) tap2_dec hn32 hi
    (by rw [hreg02 22#5 (by decide) (by decide), h22]) (by rw [hreg02 20#5 (by decide) (by decide), h20])
    (by rw [hmem02, hreg02 4#5 (by decide) (by decide)]; exact hfm.rdIdx2 i hi0)
    (by rw [hmem02, hreg02 4#5 (by decide) (by decide)]; exact hfm.rdIdx2 (i + 1) hi)
    (by rw [hmem02, hreg02 11#5 (by decide) (by decide)]; exact hfm.rdC2 i hi0)
    (by rw [hmem02, hreg02 11#5 (by decide) (by decide)]; exact hfm.rdC2 (i + 1) hi)
    (fun j hj => by rw [hmem02, hreg02 19#5 (by decide) (by decide)]; exact hfm.rdU j hj)
  cases h2 with
  | inr hFb2 => rcases hFb2 with ⟨_, sFb, hSFb, hpcFb, hrunFb, hspFb, hmemFb, hregFb⟩; exact .inr ⟨sFb, Core.Steps.trans hS02 hSFb, hpcFb, hrunFb, hspFb.trans hsp02, hmemFb.trans hmem02, fun j h21 h23 => (hregFb j h21 h23).trans (hreg02 j h21 h23)⟩
  | inl hOk2 =>
  rcases hOk2 with ⟨hb2, s3, hS3, hpc3, hrun3, hsp3, hmem3, hreg3, hv0_3⟩
  have hS03 := Core.Steps.trans hS02 hS3; have hmem03 := hmem3.trans hmem02; have hsp03 := hsp3.trans hsp02
  have hreg03 : ∀ j, j ≠ 21#5 → j ≠ 23#5 → s3.regs.read j = s.regs.read j := fun j h21 h23 => (hreg3 j h21 h23).trans (hreg02 j h21 h23)
  have h3 := steps_np_tap (s := s3) (pc := 0x1f0081c#64) (next := 0x1f00844#64)
    (rIdx := 1#5) (rC := 10#5) (vC := 2#5) (vG := 1#5) (isMul := false) (n := n) (i := i)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr ⟨by decide, by decide⟩)
    hpc3 rfl hrun3 (hmem03 ▸ hload) (hDR _ (by decide) (by decide)) tap3_dec hn32 hi
    (by rw [hreg03 22#5 (by decide) (by decide), h22]) (by rw [hreg03 20#5 (by decide) (by decide), h20])
    (by rw [hmem03, hreg03 1#5 (by decide) (by decide)]; exact hfm.rdIdx3 i hi0)
    (by rw [hmem03, hreg03 1#5 (by decide) (by decide)]; exact hfm.rdIdx3 (i + 1) hi)
    (by rw [hmem03, hreg03 10#5 (by decide) (by decide)]; exact hfm.rdC3 i hi0)
    (by rw [hmem03, hreg03 10#5 (by decide) (by decide)]; exact hfm.rdC3 (i + 1) hi)
    (fun j hj => by rw [hmem03, hreg03 19#5 (by decide) (by decide)]; exact hfm.rdU j hj)
  cases h3 with
  | inr hFb3 => rcases hFb3 with ⟨_, sFb, hSFb, hpcFb, hrunFb, hspFb, hmemFb, hregFb⟩; exact .inr ⟨sFb, Core.Steps.trans hS03 hSFb, hpcFb, hrunFb, hspFb.trans hsp03, hmemFb.trans hmem03, fun j h21 h23 => (hregFb j h21 h23).trans (hreg03 j h21 h23)⟩
  | inl hOk3 =>
  rcases hOk3 with ⟨hb3, s4, hS4, hpc4, hrun4, hsp4, hmem4, hreg4, hv0_4⟩
  have hS04 := Core.Steps.trans hS03 hS4; have hmem04 := hmem4.trans hmem03; have hsp04 := hsp4.trans hsp03
  have hreg04 : ∀ j, j ≠ 21#5 → j ≠ 23#5 → s4.regs.read j = s.regs.read j := fun j h21 h23 => (hreg4 j h21 h23).trans (hreg03 j h21 h23)
  -- Center (0x1f00844..0x1f0084c)
  have hf844 : (npApplyOptCode.fetch 0x1f00844#64).bind Arm64.decode = some (.ldrSimd .Q128 3#5 (.RegOffset (.gpr 15#5) (.gpr 20#5) .UXTX 0)) := rfl
  have hf848 : (npApplyOptCode.fetch 0x1f00848#64).bind Arm64.decode = some (.ldrSimd .Q128 1#5 (.RegOffset (.gpr 19#5) (.gpr 20#5) .UXTX 0)) := rfl
  have hf84c : (npApplyOptCode.fetch 0x1f0084c#64).bind Arm64.decode = some (.simdThreeSame true false 1#2 1#5 0b11001#5 3#5 0#5) := rfl
  let vc4 := s.mem.read128 (p.c4 + off8 i); let vu4 := s.mem.read128 (p.u + off8 i)
  let s4a : State := { s4 with pc := 0x1f00848#64, vregs := s4.vregs.write 3#5 vc4 }
  let s4b : State := { s4 with pc := 0x1f0084c#64, vregs := (s4.vregs.write 3#5 vc4).write 1#5 vu4 }
  let res4 := simdFpThreeSame true false 1#2 0b11001#5 (s4.readVReg128 0#5) vc4 vu4
  let s4c : State := { s4 with pc := 0x1f00850#64, vregs := ((s4.vregs.write 3#5 vc4).write 1#5 vu4).write 0#5 res4.1, fpsr := s4.fpsr ||| res4.2 }
  have st4a : HwS s4 s4a := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hf844
    have hcr : s4.mem.canRead (s4.regs.read 15#5 + s4.regs.read 20#5) 16 = true := by
      rw [hmem04, hreg04 15#5 (by decide) (by decide), hreg04 20#5 (by decide) (by decide), h20]
      exact canRead16_of_pair (hfm.rdC4 i hi0) (by rw [← addr_off8_succ]; exact hfm.rdC4 (i + 1) hi)
    have := hwStep_of_fetch (s := s4) hrun4 (fetchMem_of_loaded (hmem04 ▸ hload) (hpc4 ▸ hf) hd) (by intro h; cases h)
    rw [exec_ldr_q_reg s4 3#5 (by decide) (by decide) hcr] at this
    simpa only [s4a, vc4, p, makePtrs, hmem04, hreg04 15#5 (by decide) (by decide), hreg04 20#5 (by decide) (by decide), h20, hpc4, State.advancePC, setV,
      show (0x1f00844#64 : Word) + 4#64 = 0x1f00848#64 by decide] using this
  have st4b : HwS s4a s4b := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hf848
    have hcr : s4a.mem.canRead (s4a.regs.read 19#5 + s4a.regs.read 20#5) 16 = true := by
      simp only [s4a, hmem04, hreg04 19#5 (by decide) (by decide), hreg04 20#5 (by decide) (by decide), h20]
      exact canRead16_of_pair (hfm.rdU i hi0) (by rw [← addr_off8_succ]; exact hfm.rdU (i + 1) hi)
    have := hwStep_of_fetch (s := s4a) hrun4 (fetchMem_of_loaded (hmem04 ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_ldr_q_reg s4a 1#5 (by decide) (by decide) hcr] at this
    simpa only [s4b, s4a, vu4, p, makePtrs, hmem04, hreg04 19#5 (by decide) (by decide), hreg04 20#5 (by decide) (by decide), h20, State.advancePC, setV,
      show (0x1f00848#64 : Word) + 4#64 = 0x1f0084c#64 by decide] using this
  have st4c : HwS s4b s4c := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hf84c
    have := hwStep_of_fetch (s := s4b) hrun4 (fetchMem_of_loaded (hmem04 ▸ hload) hf hd) (by intro h; cases h)
    rw [exec_fmla_2d s4b 0#5 3#5 1#5] at this
    have hr0 : s4b.readVReg128 0#5 = s4.readVReg128 0#5 := by
      simp only [State.readVReg128, s4b, vread_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), vread_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]
    have hr3 : s4b.readVReg128 3#5 = vc4 := by
      simp only [State.readVReg128, s4b, vread_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 1#5), vread_write_eq]
    have hr1 : s4b.readVReg128 1#5 = vu4 := by simp only [State.readVReg128, s4b, vread_write_eq]
    rw [hr0, hr3, hr1] at this
    simpa only [s4c, s4b, res4, State.advancePC, State.orFpsr, setV,
      show (0x1f0084c#64 : Word) + 4#64 = 0x1f00850#64 by decide] using this
  have hS04c := Core.Steps.trans hS04 (.step ⟨memDR_of 0x1f00844#64 hpc4 (by decide), hrun4⟩ st4a
    (.step ⟨memDR_of 0x1f00848#64 rfl (by decide), hrun4⟩ st4b (.step ⟨memDR_of 0x1f0084c#64 rfl (by decide), hrun4⟩ st4c (.refl _))))
  have hv0_4c : s4c.readVReg128 0#5 = neonFmla2d (s4.readVReg128 0#5) vc4 vu4 := by
    simp only [State.readVReg128, s4c, vread_write_eq]; rfl
  -- Taps 5..8
  have h5 := steps_np_tap (s := s4c) (pc := 0x1f00850#64) (next := 0x1f00878#64)
    (rIdx := 6#5) (rC := 12#5) (vC := 1#5) (vG := 2#5) (isMul := false) (n := n) (i := i)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr ⟨by decide, by decide⟩)
    rfl rfl hrun4 (hmem04 ▸ hload) (hDR _ (by decide) (by decide)) tap5_dec hn32 hi
    (by simp [s4c, hreg04 22#5 (by decide) (by decide), h22]) (by simp [s4c, hreg04 20#5 (by decide) (by decide), h20])
    (by simp [s4c, hmem04, hreg04 6#5 (by decide) (by decide)]; exact hfm.rdIdx5 i hi0)
    (by simp [s4c, hmem04, hreg04 6#5 (by decide) (by decide)]; exact hfm.rdIdx5 (i + 1) hi)
    (by simp [s4c, hmem04, hreg04 12#5 (by decide) (by decide)]; exact hfm.rdC5 i hi0)
    (by simp [s4c, hmem04, hreg04 12#5 (by decide) (by decide)]; exact hfm.rdC5 (i + 1) hi)
    (fun j hj => by simp [s4c, hmem04, hreg04 19#5 (by decide) (by decide)]; exact hfm.rdU j hj)
  cases h5 with
  | inr hFb5 => rcases hFb5 with ⟨_, sFb, hSFb, hpcFb, hrunFb, hspFb, hmemFb, hregFb⟩; exact .inr ⟨sFb, Core.Steps.trans hS04c hSFb, hpcFb, hrunFb, hspFb.trans hsp04, hmemFb.trans hmem04, fun j h21 h23 => (hregFb j h21 h23).trans (hreg04 j h21 h23)⟩
  | inl hOk5 =>
  rcases hOk5 with ⟨hb5, s5, hS5, hpc5, hrun5, hsp5, hmem5, hreg5, hv0_5⟩
  have hS05 := Core.Steps.trans hS04c hS5; have hmem05 := hmem5.trans hmem04; have hsp05 := hsp5.trans hsp04
  have hreg05 : ∀ j, j ≠ 21#5 → j ≠ 23#5 → s5.regs.read j = s.regs.read j := fun j h21 h23 => (hreg5 j h21 h23).trans (hreg04 j h21 h23)
  have h6 := steps_np_tap (s := s5) (pc := 0x1f00878#64) (next := 0x1f008a0#64)
    (rIdx := 3#5) (rC := 14#5) (vC := 1#5) (vG := 3#5) (isMul := false) (n := n) (i := i)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr ⟨by decide, by decide⟩)
    hpc5 rfl hrun5 (hmem05 ▸ hload) (hDR _ (by decide) (by decide)) tap6_dec hn32 hi
    (by rw [hreg05 22#5 (by decide) (by decide), h22]) (by rw [hreg05 20#5 (by decide) (by decide), h20])
    (by rw [hmem05, hreg05 3#5 (by decide) (by decide)]; exact hfm.rdIdx6 i hi0)
    (by rw [hmem05, hreg05 3#5 (by decide) (by decide)]; exact hfm.rdIdx6 (i + 1) hi)
    (by rw [hmem05, hreg05 14#5 (by decide) (by decide)]; exact hfm.rdC6 i hi0)
    (by rw [hmem05, hreg05 14#5 (by decide) (by decide)]; exact hfm.rdC6 (i + 1) hi)
    (fun j hj => by rw [hmem05, hreg05 19#5 (by decide) (by decide)]; exact hfm.rdU j hj)
  cases h6 with
  | inr hFb6 => rcases hFb6 with ⟨_, sFb, hSFb, hpcFb, hrunFb, hspFb, hmemFb, hregFb⟩; exact .inr ⟨sFb, Core.Steps.trans hS05 hSFb, hpcFb, hrunFb, hspFb.trans hsp05, hmemFb.trans hmem05, fun j h21 h23 => (hregFb j h21 h23).trans (hreg05 j h21 h23)⟩
  | inl hOk6 =>
  rcases hOk6 with ⟨hb6, s6, hS6, hpc6, hrun6, hsp6, hmem6, hreg6, hv0_6⟩
  have hS06 := Core.Steps.trans hS05 hS6; have hmem06 := hmem6.trans hmem05; have hsp06 := hsp6.trans hsp05
  have hreg06 : ∀ j, j ≠ 21#5 → j ≠ 23#5 → s6.regs.read j = s.regs.read j := fun j h21 h23 => (hreg6 j h21 h23).trans (hreg05 j h21 h23)
  have h7 := steps_np_tap (s := s6) (pc := 0x1f008a0#64) (next := 0x1f008c8#64)
    (rIdx := 5#5) (rC := 16#5) (vC := 2#5) (vG := 4#5) (isMul := false) (n := n) (i := i)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr ⟨by decide, by decide⟩)
    hpc6 rfl hrun6 (hmem06 ▸ hload) (hDR _ (by decide) (by decide)) tap7_dec hn32 hi
    (by rw [hreg06 22#5 (by decide) (by decide), h22]) (by rw [hreg06 20#5 (by decide) (by decide), h20])
    (by rw [hmem06, hreg06 5#5 (by decide) (by decide)]; exact hfm.rdIdx7 i hi0)
    (by rw [hmem06, hreg06 5#5 (by decide) (by decide)]; exact hfm.rdIdx7 (i + 1) hi)
    (by rw [hmem06, hreg06 16#5 (by decide) (by decide)]; exact hfm.rdC7 i hi0)
    (by rw [hmem06, hreg06 16#5 (by decide) (by decide)]; exact hfm.rdC7 (i + 1) hi)
    (fun j hj => by rw [hmem06, hreg06 19#5 (by decide) (by decide)]; exact hfm.rdU j hj)
  cases h7 with
  | inr hFb7 => rcases hFb7 with ⟨_, sFb, hSFb, hpcFb, hrunFb, hspFb, hmemFb, hregFb⟩; exact .inr ⟨sFb, Core.Steps.trans hS06 hSFb, hpcFb, hrunFb, hspFb.trans hsp06, hmemFb.trans hmem06, fun j h21 h23 => (hregFb j h21 h23).trans (hreg06 j h21 h23)⟩
  | inl hOk7 =>
  rcases hOk7 with ⟨hb7, s7, hS7, hpc7, hrun7, hsp7, hmem7, hreg7, hv0_7⟩
  have hS07 := Core.Steps.trans hS06 hS7; have hmem07 := hmem7.trans hmem06; have hsp07 := hsp7.trans hsp06
  have hreg07 : ∀ j, j ≠ 21#5 → j ≠ 23#5 → s7.regs.read j = s.regs.read j := fun j h21 h23 => (hreg7 j h21 h23).trans (hreg06 j h21 h23)
  have h8 := steps_np_tap (s := s7) (pc := 0x1f008c8#64) (next := 0x1f008f0#64)
    (rIdx := 7#5) (rC := 17#5) (vC := 1#5) (vG := 2#5) (isMul := false) (n := n) (i := i)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr ⟨by decide, by decide⟩)
    hpc7 rfl hrun7 (hmem07 ▸ hload) (hDR _ (by decide) (by decide)) tap8_dec hn32 hi
    (by rw [hreg07 22#5 (by decide) (by decide), h22]) (by rw [hreg07 20#5 (by decide) (by decide), h20])
    (by rw [hmem07, hreg07 7#5 (by decide) (by decide)]; exact hfm.rdIdx8 i hi0)
    (by rw [hmem07, hreg07 7#5 (by decide) (by decide)]; exact hfm.rdIdx8 (i + 1) hi)
    (by rw [hmem07, hreg07 17#5 (by decide) (by decide)]; exact hfm.rdC8 i hi0)
    (by rw [hmem07, hreg07 17#5 (by decide) (by decide)]; exact hfm.rdC8 (i + 1) hi)
    (fun j hj => by rw [hmem07, hreg07 19#5 (by decide) (by decide)]; exact hfm.rdU j hj)
  cases h8 with
  | inr hFb8 => rcases hFb8 with ⟨_, sFb, hSFb, hpcFb, hrunFb, hspFb, hmemFb, hregFb⟩; exact .inr ⟨sFb, Core.Steps.trans hS07 hSFb, hpcFb, hrunFb, hspFb.trans hsp07, hmemFb.trans hmem07, fun j h21 h23 => (hregFb j h21 h23).trans (hreg07 j h21 h23)⟩
  | inl hOk8 =>
  rcases hOk8 with ⟨hb8, s8, hS8, hpc8, hrun8, hsp8, hmem8, hreg8, hv0_8⟩
  have hS08 := Core.Steps.trans hS07 hS8; have hmem08 := hmem8.trans hmem07; have hsp08 := hsp8.trans hsp07
  have hreg08 : ∀ j, j ≠ 21#5 → j ≠ 23#5 → s8.regs.read j = s.regs.read j := fun j h21 h23 => (hreg8 j h21 h23).trans (hreg07 j h21 h23)
  have hAllBounds : npApplyBoundsOk p n i s.mem = true := by
    rw [hmem1, hreg1 18#5 (by decide) (by decide)] at hb1
    rw [hmem02, hreg02 4#5 (by decide) (by decide)] at hb2
    rw [hmem03, hreg03 1#5 (by decide) (by decide)] at hb3
    rw [hmem04, hreg04 6#5 (by decide) (by decide)] at hb5
    rw [hmem05, hreg05 3#5 (by decide) (by decide)] at hb6
    rw [hmem06, hreg06 5#5 (by decide) (by decide)] at hb7
    rw [hmem07, hreg07 7#5 (by decide) (by decide)] at hb8
    simp [npApplyBoundsOk, p, makePtrs, hb0, hb1, hb2, hb3, hb5, hb6, hb7, hb8]
  have hv0_final : s8.readVReg128 0#5 =
      let off := off8 i
      let v0 := neonFmul2d (s.mem.read128 (p.c0 + off)) (gather2d s.mem p.u p.idx0 i)
      let v1 := neonFmla2d v0 (s.mem.read128 (p.c1 + off)) (gather2d s.mem p.u p.idx1 i)
      let v2 := neonFmla2d v1 (s.mem.read128 (p.c2 + off)) (gather2d s.mem p.u p.idx2 i)
      let v3 := neonFmla2d v2 (s.mem.read128 (p.c3 + off)) (gather2d s.mem p.u p.idx3 i)
      let v4 := neonFmla2d v3 (s.mem.read128 (p.c4 + off)) (s.mem.read128 (p.u + off))
      let v5 := neonFmla2d v4 (s.mem.read128 (p.c5 + off)) (gather2d s.mem p.u p.idx5 i)
      let v6 := neonFmla2d v5 (s.mem.read128 (p.c6 + off)) (gather2d s.mem p.u p.idx6 i)
      let v7 := neonFmla2d v6 (s.mem.read128 (p.c7 + off)) (gather2d s.mem p.u p.idx7 i)
      neonFmla2d v7 (s.mem.read128 (p.c8 + off)) (gather2d s.mem p.u p.idx8 i) := by
    simp only [Bool.false_eq_true, ↓reduceIte] at hv0_1 hv0_2 hv0_3 hv0_4 hv0_5 hv0_6 hv0_7 hv0_8
    have hmem4c : s4c.mem = s.mem := hmem04
    have hreg4c : ∀ j, j ≠ 21#5 → j ≠ 23#5 → s4c.regs.read j = s.regs.read j := hreg04
    rw [hv0_8, hmem07, hreg07 17#5 (by decide) (by decide), hreg07 19#5 (by decide) (by decide), hreg07 7#5 (by decide) (by decide),
      hv0_7, hmem06, hreg06 16#5 (by decide) (by decide), hreg06 19#5 (by decide) (by decide), hreg06 5#5 (by decide) (by decide),
      hv0_6, hmem05, hreg05 14#5 (by decide) (by decide), hreg05 19#5 (by decide) (by decide), hreg05 3#5 (by decide) (by decide),
      hv0_5, hmem4c, hreg4c 12#5 (by decide) (by decide), hreg4c 19#5 (by decide) (by decide), hreg4c 6#5 (by decide) (by decide),
      hv0_4c,
      hv0_4, hmem03, hreg03 10#5 (by decide) (by decide), hreg03 19#5 (by decide) (by decide), hreg03 1#5 (by decide) (by decide),
      hv0_3, hmem02, hreg02 11#5 (by decide) (by decide), hreg02 19#5 (by decide) (by decide), hreg02 4#5 (by decide) (by decide),
      hv0_2, hmem1, hreg1 9#5 (by decide) (by decide), hreg1 19#5 (by decide) (by decide), hreg1 18#5 (by decide) (by decide),
      hv0_1]
    rfl
  -- 0x1f008f0..0x1f008fc
  have hf8f0 : (npApplyOptCode.fetch 0x1f008f0#64).bind Arm64.decode = some (.strSimd .Q128 0#5 (.RegOffset (.gpr 0#5) (.gpr 20#5) .UXTX 0)) := rfl
  have hf8f4 : (npApplyOptCode.fetch 0x1f008f4#64).bind Arm64.decode = some (.addSubImm .W64 .ADD (.gpr 20#5) (.gpr 20#5) 16#12 false) := rfl
  have hf8f8 : (npApplyOptCode.fetch 0x1f008f8#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 20#5) (.gpr 28#5) .LSL 0) := rfl
  have hf8fc : (npApplyOptCode.fetch 0x1f008fc#64).bind Arm64.decode = some (.bCond .CC (0x1f007a4#64 - 0x1f008fc#64)) := rfl
  let m' := npApplyVecStep p s.mem i
  let s9 : State := { s8 with pc := 0x1f008f4#64, mem := m' }
  have st8 : HwS s8 s9 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hf8f0
    have hcw : s8.mem.canWrite (s8.regs.read 0#5 + s8.regs.read 20#5) 16 = true := by
      rw [hmem08, hreg08 0#5 (by decide) (by decide), hreg08 20#5 (by decide) (by decide), h20]
      exact canWrite16_of_pair (hfm.wrRet i hi0) (by rw [← addr_off8_succ]; exact hfm.wrRet (i + 1) hi)
    have := hwStep_of_fetch (s := s8) hrun8 (fetchMem_of_loaded (hmem08 ▸ hload) (hpc8 ▸ hf) hd) (by intro h; cases h)
    rw [exec_str_q_reg s8 0#5 (by decide) (by decide) hcw] at this
    have haddr : s8.regs.read 0#5 + s8.regs.read 20#5 = p.ret + off8 i := by
      rw [hreg08 0#5 (by decide) (by decide), hreg08 20#5 (by decide) (by decide), h20]; rfl
    rw [hmem08, haddr, hv0_final] at this
    simpa only [s9, m', npApplyVecStep, State.advancePC, State.setMem, hpc8,
      show (0x1f008f0#64 : Word) + 4#64 = 0x1f008f4#64 by decide] using this
  have hload9 : npApplyOptCode.LoadedA s9.mem :=
    loadedA_write128 hload (hfm.wrRet i hi0) (by rw [← addr_off8_succ]; exact hfm.wrRet (i + 1) hi)
  let s10 : State := { s8 with pc := 0x1f008f8#64, mem := m', regs := s8.regs.write 20#5 (off8 (i + 2)) }
  have st9 : HwS s9 s10 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hf8f4
    have := hwStep_of_fetch (s := s9) hrun8 (fetchMem_of_loaded hload9 hf hd) (by intro h; cases h)
    rw [exec_add_imm64 s9 (by decide) (by decide) 16#12] at this
    have hr20 : s9.regs.read 20#5 = off8 i := by simp [s9, hreg08 20#5 (by decide) (by decide), h20]
    rw [hr20] at this
    simpa only [s10, s9, State.advancePC, setR, show (16#12 : BitVec 12).zeroExtend 64 = 16#64 by decide, off8_add16,
      show (0x1f008f4#64 : Word) + 4#64 = 0x1f008f8#64 by decide] using this
  let psLoop := (AddWithCarry64 (off8 (i + 2)) (~~~off8 (2 * (n / 2))) true).2
  let s11 : State := { s8 with pc := 0x1f008fc#64, mem := m', regs := s8.regs.write 20#5 (off8 (i + 2)), pstate := psLoop }
  have st10 : HwS s10 s11 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hf8f8
    have := hwStep_of_fetch (s := s10) hrun8 (fetchMem_of_loaded hload9 hf hd) (by intro h; cases h)
    rw [exec_cmp_reg s10 (by decide) (by decide)] at this
    have hr28 : s10.regs.read 28#5 = off8 (2 * (n / 2)) := by
      simp [s10, read_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 20#5), hreg08 28#5 (by decide) (by decide), h28]
    simpa only [s11, s10, psLoop, read_write_eq, hr28, State.advancePC, State.setPState,
      show (0x1f008f8#64 : Word) + 4#64 = 0x1f008fc#64 by decide] using this
  have hS011 := Core.Steps.trans hS08 (.step ⟨memDR_of 0x1f008f0#64 hpc8 (by decide), hrun8⟩ st8
    (.step ⟨memDR_of 0x1f008f4#64 rfl (by decide), hrun8⟩ st9 (.step ⟨memDR_of 0x1f008f8#64 rfl (by decide), hrun8⟩ st10 (.refl _))))
  have hccCond : ConditionHolds .CC psLoop = decide (i + 2 < 2 * (n / 2)) := by
    rw [condCC_sub_eq]
    by_cases hlt : i + 2 < 2 * (n / 2)
    · rw [decide_eq_true hlt, decide_eq_true]
      rw [BitVec.lt_def]; simp only [off8, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 8 * (i + 2) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 8 * (2 * (n / 2)) < 2 ^ 64)]; omega
    · rw [decide_eq_false hlt, decide_eq_false]
      rw [BitVec.lt_def]; simp only [off8, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 8 * (i + 2) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 8 * (2 * (n / 2)) < 2 ^ 64)]; omega
  obtain ⟨_, hf8fc', hd8fc'⟩ := Option.bind_eq_some_iff.mp hf8fc
  have hreg11 : ∀ j : BitVec 5, j ≠ 20#5 → j ≠ 21#5 → j ≠ 23#5 → s11.regs.read j = s.regs.read j := by
    intro j h20' h21' h23'; simp [s11, read_write_ne _ h20', hreg08 j h21' h23']
  have h20_11 : s11.regs.read 20#5 = off8 (i + 2) := by simp [s11]
  by_cases hlt : i + 2 < 2 * (n / 2)
  · have hc : ConditionHolds .CC psLoop = true := by rw [hccCond]; simp [hlt]
    let s12 : State := { s11 with pc := 0x1f007a4#64 }
    have st11 : HwS s11 s12 := hwStep_bCond_to (s := s11) hrun8 (fetchMem_of_loaded hload9 hf8fc' hd8fc') hc (add_sub_cancel_bv _ _)
    exact .inl ⟨hAllBounds, s12, Core.Steps.trans hS011 (.step ⟨memDR_of 0x1f008fc#64 rfl (by decide), hrun8⟩ st11 (.refl _)),
      by simp [s12, hlt], hrun8, hsp08, rfl, h20_11, hreg11⟩
  · have hc : ConditionHolds .CC psLoop = false := by rw [hccCond]; simp [hlt]
    let s12 : State := { s11 with pc := 0x1f00900#64 }
    have st11 : HwS s11 s12 := hwStep_bCond_fall (s := s11) hrun8 (fetchMem_of_loaded hload9 hf8fc' hd8fc') hc rfl
    exact .inl ⟨hAllBounds, s12, Core.Steps.trans hS011 (.step ⟨memDR_of 0x1f008fc#64 rfl (by decide), hrun8⟩ st11 (.refl _)),
      by simp [s12, hlt], hrun8, hsp08, rfl, h20_11, hreg11⟩

/-! ## 7. Main Run Matching & Standard NoCompiler Theorems -/

private theorem match_vec_loop {Z : Word → Prop} {p : NpApplyPtrs} {n : Nat}
    (hn2 : n ≥ 2) (hn32 : n < 2 ^ 32) (hguards : npApplyGuards p n = true) :
    ∀ (k i : Nat) (l r f : State),
      i + 2 * k = 2 * (n / 2) → k ≥ 1 →
      l.pc = 0xa35b40#64 → r.pc = 0x1f007a4#64 →
      l.status = .Running → r.status = .Running → l.sp = r.sp →
      MemZ Z l.mem r.mem → PermEqZ Z l.mem r.mem →
      npApplyOrigCode.LoadedA l.mem → npApplyHookCode.LoadedA r.mem → npApplyOptCode.LoadedA r.mem →
      FastMemOk Z p n l.mem →
      makePtrs l.regs (l.regs.read 19#5) = p →
      l.regs.read 22#5 = BitVec.ofNat 64 n →
      l.regs.read 8#5 = BitVec.ofNat 64 i →
      r.regs.read 20#5 = off8 i →
      r.regs.read 28#5 = off8 (2 * (n / 2)) →
      (∀ j : BitVec 5, j ≠ 8#5 → j ≠ 20#5 → j ≠ 21#5 → j ≠ 23#5 → j ≠ 28#5 → l.regs.read j = r.regs.read j) →
      (∀ s', Core.Steps HwS (InD DL) l s' → ∀ a, tailDataAddr s' = some a → ∀ k < 8, ¬ Z (a + BitVec.ofNat 64 k)) →
      Core.Run HwS (InD DL) l f → f.status = .Running →
      ∃ g, Core.Run HwS (InD DR) r g ∧ ExitObs Z f g := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ hk; omega
  | succ k ih =>
    intro i l r f hik _ hpcL hpcR hrunL hrunR hspEq hmemZ hperm hloadL hloadRH hloadRO
      hfmL hpL h22L h8L h20R h28R hregs havoids runL hrunF
    have hi1 : i + 1 < n := by omega
    have hi0 : i < n := by omega
    have hn64 : 8 * n < 2 ^ 64 := by omega
    have hpR : makePtrs r.regs (r.regs.read 19#5) = p := by
      rw [← hpL]; unfold makePtrs
      congr 1 <;> exact (hregs _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
    have hfmR : FastMemOk Z (makePtrs r.regs (r.regs.read 19#5)) n r.mem := by
      rw [hpR]; exact hfmL.transfer hperm
    have h22R : r.regs.read 22#5 = BitVec.ofNat 64 n := by
      rw [← hregs 22#5 (by decide) (by decide) (by decide) (by decide) (by decide), h22L]
    have finish900_fb : ∀ (idx : Nat) (lCur rCur : State),
        idx < n → lCur.pc = 0xa35b40#64 → rCur.pc = 0x1f00900#64 →
        lCur.status = .Running → rCur.status = .Running → lCur.sp = rCur.sp →
        MemZ Z lCur.mem rCur.mem → PermEqZ Z lCur.mem rCur.mem →
        npApplyOrigCode.LoadedA lCur.mem → npApplyHookCode.LoadedA rCur.mem → npApplyOptCode.LoadedA rCur.mem →
        lCur.regs.read 22#5 = BitVec.ofNat 64 n → lCur.regs.read 8#5 = BitVec.ofNat 64 idx →
        rCur.regs.read 20#5 = off8 idx →
        (∀ j : BitVec 5, j ≠ 8#5 → j ≠ 20#5 → j ≠ 21#5 → j ≠ 23#5 → j ≠ 28#5 → lCur.regs.read j = rCur.regs.read j) →
        (∀ s', Core.Steps HwS (InD DL) lCur s' → ∀ a, tailDataAddr s' = some a → ∀ k < 8, ¬ Z (a + BitVec.ofNat 64 k)) →
        Core.Run HwS (InD DL) lCur f →
        ∃ g, Core.Run HwS (InD DR) rCur g ∧ ExitObs Z f g := by
      intro idx lCur rCur hidx hpcLC hpcRC hrunLC hrunRC hspC hmemZC hpermC hloadLC hloadRHC hloadROC
        h22C h8C h20C hregC havC runLC
      have hf900 : (npApplyOptCode.fetch 0x1f00900#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 8#5) (.gpr 20#5) 3 63) := rfl
      have hf904 : (npApplyOptCode.fetch 0x1f00904#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 8#5) (.gpr 22#5) .LSL 0) := rfl
      have hf908 : (npApplyOptCode.fetch 0x1f00908#64).bind Arm64.decode = some (.bCond .CS (0x1f00910#64 - 0x1f00908#64)) := rfl
      have hf90c : (npApplyOptCode.fetch 0x1f0090c#64).bind Arm64.decode = some (.b (0xa35b40#64 - 0x1f0090c#64)) := rfl
      let rA : State := { rCur with pc := 0x1f00904#64, regs := rCur.regs.write 8#5 (BitVec.ofNat 64 idx) }
      have stA : HwS rCur rA := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hf900
        have := hwStep_of_fetch (s := rCur) hrunRC (fetchMem_of_loaded hloadROC (hpcRC ▸ hf) hd) (by intro h; cases h)
        rw [exec_lsr3_64 rCur (by decide) (by decide)] at this
        simpa only [rA, h20C, off8_lsr3 idx (by omega), hpcRC, State.advancePC, setR,
          show (0x1f00900#64 : Word) + 4#64 = 0x1f00904#64 by decide] using this
      let psA := (AddWithCarry64 (BitVec.ofNat 64 idx) (~~~BitVec.ofNat 64 n) true).2
      let rB : State := { rA with pc := 0x1f00908#64, pstate := psA }
      have stB : HwS rA rB := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hf904
        have := hwStep_of_fetch (s := rA) hrunRC (fetchMem_of_loaded hloadROC hf hd) (by intro h; cases h)
        rw [exec_cmp_reg rA (by decide) (by decide)] at this
        have h22A : rA.regs.read 22#5 = BitVec.ofNat 64 n := by
          simp [rA, read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 8#5), ← hregC 22#5 (by decide) (by decide) (by decide) (by decide) (by decide), h22C]
        simpa only [rB, rA, psA, read_write_eq, h22A, State.advancePC, State.setPState,
          show (0x1f00904#64 : Word) + 4#64 = 0x1f00908#64 by decide] using this
      have hcsF : ConditionHolds .CS psA = false := by
        rw [condCS_sub_eq, decide_eq_false_iff_not, BitVec.le_def]
        simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
        omega
      let rC : State := { rB with pc := 0x1f0090c#64 }
      have stC : HwS rB rC := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hf908
        exact hwStep_bCond_fall (s := rB) hrunRC (fetchMem_of_loaded hloadROC hf hd) hcsF rfl
      let rD : State := { rC with pc := 0xa35b40#64 }
      have stD : HwS rC rD := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hf90c
        exact hwStep_b_to (s := rC) hrunRC (fetchMem_of_loaded hloadROC hf hd)
      have hHead : LoopHeadRel Z lCur rD := {
        pcL := hpcLC, pcR := rfl, liveL := hrunLC, liveR := hrunRC, spEq := hspC
        memZ := hmemZC, permEq := hpermC, loadL := hloadLC, loadRH := hloadRHC
        regsAgree := fun j h20' h21' h23' h28' => by
          by_cases h8' : j = 8#5
          · subst h8'; simp [rD, rC, rB, rA, h8C]
          · simp [rD, rC, rB, rA, read_write_ne _ h8', hregC j h8' h20' h21' h23' h28']
        avoidsZ := havC }
      obtain ⟨g, runD, hobs⟩ := match_tail_lockstep (loopRem (lCur.regs.read 22#5) (lCur.regs.read 8#5)) lCur rD f hHead (Nat.le_refl _) runLC hrunF
      exact ⟨g, .step ⟨memDR_of 0x1f00900#64 hpcRC (by decide), hrunRC⟩ stA
        (.step ⟨memDR_of 0x1f00904#64 rfl (by decide), hrunRC⟩ stB
        (.step ⟨memDR_of 0x1f00908#64 rfl (by decide), hrunRC⟩ stC
        (.step ⟨memDR_of 0x1f0090c#64 rfl (by decide), hrunRC⟩ stD runD))), hobs⟩
    have hVec := opt_vec_iter hn32 hi1 hpcR hrunR hloadRO h22R h20R h28R hfmR
    rcases hVec with ⟨hBndR, r', hSR, hpcR', hrunR', hspR', hmemR', h20R', hregR'⟩ | ⟨rFb, hSFb, hpcFb, hrunFb, hspFb, hmemFb, hregFb⟩
    · have hBndL : npApplyBoundsOk p n i l.mem = true := by
        have hpairEq : ∀ idxPtr : Word,
            (∀ k < 8, ¬ Z (idxPtr + off8 i + BitVec.ofNat 64 k)) →
            (∀ k < 8, ¬ Z (idxPtr + off8 (i + 1) + BitVec.ofNat 64 k)) →
            pairBoundsOk l.mem idxPtr n i = pairBoundsOk r.mem idxPtr n i := fun idxPtr hz0 hz1 => by
          unfold pairBoundsOk; dsimp only; rw [hmemZ.read64 hz0, ← addr_off8_succ, hmemZ.read64 hz1]
        rw [hpR] at hBndR; rw [← hBndR]; unfold npApplyBoundsOk
        rw [hpairEq p.idx0 (fun k hk => (hfmL.missZ i hi0 k hk).2.1) (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.1),
            hpairEq p.idx1 (fun k hk => (hfmL.missZ i hi0 k hk).2.2.1) (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.2.1),
            hpairEq p.idx2 (fun k hk => (hfmL.missZ i hi0 k hk).2.2.2.1) (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.2.2.1),
            hpairEq p.idx3 (fun k hk => (hfmL.missZ i hi0 k hk).2.2.2.2.1) (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.2.2.2.1),
            hpairEq p.idx5 (fun k hk => (hfmL.missZ i hi0 k hk).2.2.2.2.2.1) (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.2.2.2.2.1),
            hpairEq p.idx6 (fun k hk => (hfmL.missZ i hi0 k hk).2.2.2.2.2.2.1) (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.2.2.2.2.2.1),
            hpairEq p.idx7 (fun k hk => (hfmL.missZ i hi0 k hk).2.2.2.2.2.2.2.1) (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.2.2.2.2.2.2.1),
            hpairEq p.idx8 (fun k hk => (hfmL.missZ i hi0 k hk).2.2.2.2.2.2.2.2.1) (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.2.2.2.2.2.2.2.1)]
      unfold npApplyBoundsOk at hBndL; simp only [Bool.and_eq_true] at hBndL
      rcases hBndL with ⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb5⟩, hb6⟩, hb7⟩, hb8⟩
      have ⟨⟨hsh00, hlt00⟩, ⟨hsh01, hlt01⟩⟩ := bounds_of_pair hn64 hb0
      have ⟨⟨hsh10, hlt10⟩, ⟨hsh11, hlt11⟩⟩ := bounds_of_pair hn64 hb1
      have ⟨⟨hsh20, hlt20⟩, ⟨hsh21, hlt21⟩⟩ := bounds_of_pair hn64 hb2
      have ⟨⟨hsh30, hlt30⟩, ⟨hsh31, hlt31⟩⟩ := bounds_of_pair hn64 hb3
      have ⟨⟨hsh50, hlt50⟩, ⟨hsh51, hlt51⟩⟩ := bounds_of_pair hn64 hb5
      have ⟨⟨hsh60, hlt60⟩, ⟨hsh61, hlt61⟩⟩ := bounds_of_pair hn64 hb6
      have ⟨⟨hsh70, hlt70⟩, ⟨hsh71, hlt71⟩⟩ := bounds_of_pair hn64 hb7
      have ⟨⟨hsh80, hlt80⟩, ⟨hsh81, hlt81⟩⟩ := bounds_of_pair hn64 hb8
      have hg' := hguards; unfold npApplyGuards at hg'; simp only [Bool.and_eq_true] at hg'
      rcases hg' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, g0⟩, g1⟩, g2⟩, g3⟩, g5⟩, g6⟩, g7⟩, g8⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      obtain ⟨l1, hSL1, hpcL1, hrunL1, hspL1, hmemL1, h8L1, hregL1⟩ :=
        orig_scalar_iter (Z := Z) (s := l) (n := n) (i := i) hn32 hi0 hpcL hrunL hloadL h22L h8L (hpL.symm ▸ hfmL)
          (by rw [← hpL] at hlt00; exact hlt00) (by rw [← hpL] at hlt10; exact hlt10)
          (by rw [← hpL] at hlt20; exact hlt20) (by rw [← hpL] at hlt30; exact hlt30)
          (by rw [← hpL] at hlt50; exact hlt50) (by rw [← hpL] at hlt60; exact hlt60)
          (by rw [← hpL] at hlt70; exact hlt70) (by rw [← hpL] at hlt80; exact hlt80)
      rw [hpL] at hmemL1
      have hpcL1' : l1.pc = 0xa35b40#64 := by rw [hpcL1]; simp [hi1]
      have hloadL1 : npApplyOrigCode.LoadedA l1.mem := by rw [hmemL1]; exact loadedA_write64 hloadL (hfmL.wrRet i hi0)
      have hfmL1 : FastMemOk Z p n l1.mem := by rw [hmemL1]; exact hfmL.write64 _ _
      have hpL1 : makePtrs l1.regs (l1.regs.read 19#5) = p := by
        rw [← hpL]; unfold makePtrs; congr 1 <;> exact hregL1 _ (by decide) (by decide) (by decide) (by decide)
      have h22L1 : l1.regs.read 22#5 = BitVec.ofNat 64 n := by rw [hregL1 22#5 (by decide) (by decide) (by decide) (by decide), h22L]
      have hidxUnch : ∀ (idxPtr : Word), checkDisjointPasses p.ret (BitVec.ofNat 64 (8 * n)) idxPtr (BitVec.ofNat 64 (8 * n)) = true →
          l1.mem.read64 (idxPtr + off8 (i + 1)) = l.mem.read64 (idxPtr + off8 (i + 1)) := fun idxPtr hgd => by
        rw [hmemL1]; unfold npApplyScalarStep
        exact read64_write64_disjoint l.mem (elem8_disjoint_of_ranges hn64 (checkDisjoint_sound _ _ _ _ hgd) hi0 hi1) _
      obtain ⟨l2, hSL2, hpcL2, hrunL2, hspL2, hmemL2, h8L2, hregL2⟩ :=
        orig_scalar_iter (Z := Z) (s := l1) (n := n) (i := i + 1) hn32 hi1 hpcL1' hrunL1 hloadL1 h22L1 h8L1 (hpL1.symm ▸ hfmL1)
          (by have : l1.regs.read 2#5 = p.idx0 := by rw [← hpL1]; rfl
              rw [this, hidxUnch p.idx0 g0]; exact hlt01)
          (by have : l1.regs.read 18#5 = p.idx1 := by rw [← hpL1]; rfl
              rw [this, hidxUnch p.idx1 g1]; exact hlt11)
          (by have : l1.regs.read 4#5 = p.idx2 := by rw [← hpL1]; rfl
              rw [this, hidxUnch p.idx2 g2]; exact hlt21)
          (by have : l1.regs.read 1#5 = p.idx3 := by rw [← hpL1]; rfl
              rw [this, hidxUnch p.idx3 g3]; exact hlt31)
          (by have : l1.regs.read 6#5 = p.idx5 := by rw [← hpL1]; rfl
              rw [this, hidxUnch p.idx5 g5]; exact hlt51)
          (by have : l1.regs.read 3#5 = p.idx6 := by rw [← hpL1]; rfl
              rw [this, hidxUnch p.idx6 g6]; exact hlt61)
          (by have : l1.regs.read 5#5 = p.idx7 := by rw [← hpL1]; rfl
              rw [this, hidxUnch p.idx7 g7]; exact hlt71)
          (by have : l1.regs.read 7#5 = p.idx8 := by rw [← hpL1]; rfl
              rw [this, hidxUnch p.idx8 g8]; exact hlt81)
      rw [hpL1] at hmemL2
      have hSL02 := Core.Steps.trans hSL1 hSL2
      have runL2 := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) hSL02 runL
      rw [hpR] at hmemR' hBndR
      have hVecEq := npApply_vec_eq_two_scalar p n i r.mem hn64 hi1 hguards hBndR
      have hmemZ1 : MemZ Z l1.mem (npApplyScalarStep p r.mem i) := by
        rw [hmemL1]
        exact npApplyScalarStep_memZ hmemZ
          (fun k hk => (hfmL.missZ i hi0 k hk).2.1) (fun k hk => (hfmL.missZ i hi0 k hk).2.2.1)
          (fun k hk => (hfmL.missZ i hi0 k hk).2.2.2.1) (fun k hk => (hfmL.missZ i hi0 k hk).2.2.2.2.1)
          (fun k hk => (hfmL.missZ i hi0 k hk).2.2.2.2.2.1) (fun k hk => (hfmL.missZ i hi0 k hk).2.2.2.2.2.2.1)
          (fun k hk => (hfmL.missZ i hi0 k hk).2.2.2.2.2.2.2.1) (fun k hk => (hfmL.missZ i hi0 k hk).2.2.2.2.2.2.2.2.1)
          (fun k hk => (hfmL.missZ i hi0 k hk).2.2.2.2.2.2.2.2.2.1) (fun k hk => (hfmL.missZ i hi0 k hk).2.2.2.2.2.2.2.2.2.2.1)
          (fun k hk => (hfmL.missZ i hi0 k hk).2.2.2.2.2.2.2.2.2.2.2.1) (fun k hk => (hfmL.missZ i hi0 k hk).2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun k hk => (hfmL.missZ i hi0 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun k hk => (hfmL.missZ i hi0 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun k hk => (hfmL.missZ i hi0 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun k hk => (hfmL.missZ i hi0 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun k hk => (hfmL.missZ i hi0 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun k hk => (hfmL.missZ i hi0 k hk).1)
          (fun k hk => by rw [hsh00]; exact (hfmL.missZ _ hlt00 k hk).1) (fun k hk => by rw [hsh10]; exact (hfmL.missZ _ hlt10 k hk).1)
          (fun k hk => by rw [hsh20]; exact (hfmL.missZ _ hlt20 k hk).1) (fun k hk => by rw [hsh30]; exact (hfmL.missZ _ hlt30 k hk).1)
          (fun k hk => by rw [hsh50]; exact (hfmL.missZ _ hlt50 k hk).1) (fun k hk => by rw [hsh60]; exact (hfmL.missZ _ hlt60 k hk).1)
          (fun k hk => by rw [hsh70]; exact (hfmL.missZ _ hlt70 k hk).1) (fun k hk => by rw [hsh80]; exact (hfmL.missZ _ hlt80 k hk).1)
      have hmemZ2 : MemZ Z l2.mem r'.mem := by
        rw [hmemL2, hmemR', hVecEq]
        exact npApplyScalarStep_memZ hmemZ1
          (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.1) (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.2.1)
          (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.2.2.1) (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.2.2.2.1)
          (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.2.2.2.2.1) (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.2.2.2.2.2.1)
          (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.2.2.2.2.2.2.1) (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.2.2.2.2.2.2.2.1)
          (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.2.2.2.2.2.2.2.2.1) (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.2.2.2.2.2.2.2.2.2.1)
          (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.2.2.2.2.2.2.2.2.2.2.1) (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun k hk => (hfmL.missZ (i+1) hi1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun k hk => (hfmL.missZ (i+1) hi1 k hk).1)
          (fun k hk => by rw [hidxUnch p.idx0 g0, hsh01]; exact (hfmL.missZ _ hlt01 k hk).1)
          (fun k hk => by rw [hidxUnch p.idx1 g1, hsh11]; exact (hfmL.missZ _ hlt11 k hk).1)
          (fun k hk => by rw [hidxUnch p.idx2 g2, hsh21]; exact (hfmL.missZ _ hlt21 k hk).1)
          (fun k hk => by rw [hidxUnch p.idx3 g3, hsh31]; exact (hfmL.missZ _ hlt31 k hk).1)
          (fun k hk => by rw [hidxUnch p.idx5 g5, hsh51]; exact (hfmL.missZ _ hlt51 k hk).1)
          (fun k hk => by rw [hidxUnch p.idx6 g6, hsh61]; exact (hfmL.missZ _ hlt61 k hk).1)
          (fun k hk => by rw [hidxUnch p.idx7 g7, hsh71]; exact (hfmL.missZ _ hlt71 k hk).1)
          (fun k hk => by rw [hidxUnch p.idx8 g8, hsh81]; exact (hfmL.missZ _ hlt81 k hk).1)
      have hperm2 : PermEqZ Z l2.mem r'.mem := by
        rw [hmemL2, hmemL1, hmemR', hVecEq]
        unfold npApplyScalarStep
        exact permEqZ_write64 (permEqZ_write64 hperm _ _ _) _ _ _
      have hwrR0 : r.mem.canWrite (p.ret + off8 i) 8 = true := by rw [hpR] at hfmR; exact hfmR.wrRet i hi0
      have hwrR1 : r.mem.canWrite (p.ret + off8 i + 8#64) 8 = true := by rw [hpR] at hfmR; rw [← addr_off8_succ]; exact hfmR.wrRet (i + 1) hi1
      have hloadL2 : npApplyOrigCode.LoadedA l2.mem := by rw [hmemL2]; exact loadedA_write64 hloadL1 (hfmL1.wrRet (i + 1) hi1)
      have hloadRH' : npApplyHookCode.LoadedA r'.mem := by rw [hmemR']; exact loadedA_write128 hloadRH hwrR0 hwrR1
      have hloadRO' : npApplyOptCode.LoadedA r'.mem := by rw [hmemR']; exact loadedA_write128 hloadRO hwrR0 hwrR1
      have hfmL2 : FastMemOk Z p n l2.mem := by rw [hmemL2]; exact hfmL1.write64 _ _
      have hreg2 : ∀ j : BitVec 5, j ≠ 8#5 → j ≠ 20#5 → j ≠ 21#5 → j ≠ 23#5 → j ≠ 28#5 → l2.regs.read j = r'.regs.read j := by
        intro j h8' h20' h21' h23' h28'
        rw [hregL2 j h8' h20' h21' h23', hregL1 j h8' h20' h21' h23', hregs j h8' h20' h21' h23' h28', hregR' j h20' h21' h23']
      have h22L2 : l2.regs.read 22#5 = BitVec.ofNat 64 n := by rw [hregL2 22#5 (by decide) (by decide) (by decide) (by decide), h22L1]
      have hsp2 : l2.sp = r'.sp := by rw [hspL2, hspL1, hspEq, hspR']
      have hpL2 : makePtrs l2.regs (l2.regs.read 19#5) = p := by
        rw [← hpL1]; unfold makePtrs; congr 1 <;> exact hregL2 _ (by decide) (by decide) (by decide) (by decide)
      cases k with
      | zero =>
        have hpcR900 : r'.pc = 0x1f00900#64 := by rw [hpcR']; simp [show ¬ (i + 2 < 2 * (n / 2)) by omega]
        by_cases heven : i + 2 < n
        · have hpcL2' : l2.pc = 0xa35b40#64 := by rw [hpcL2]; simp [heven]
          obtain ⟨g, runTail, hobs⟩ := finish900_fb (i + 2) l2 r' heven hpcL2' hpcR900 hrunL2 hrunR' hsp2
            hmemZ2 hperm2 hloadL2 hloadRH' hloadRO' h22L2 h8L2 h20R' hreg2
            (fun s' hst => havoids s' (Core.Steps.trans hSL02 hst)) runL2
          exact ⟨g, steps_trans_run hSR runTail, hobs⟩
        · have hi2Eq : i + 2 = n := by omega
          have hpcL2' : l2.pc = 0xa35be0#64 := by rw [hpcL2]; simp [heven]
          have hfEq : f = l2 := run_end_of_not_mem runL2 (by rw [hpcL2']; show ¬ DL.mem 0xa35be0#64; decide)
          have hf900 : (npApplyOptCode.fetch 0x1f00900#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 8#5) (.gpr 20#5) 3 63) := rfl
          have hf904 : (npApplyOptCode.fetch 0x1f00904#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 8#5) (.gpr 22#5) .LSL 0) := rfl
          have hf908 : (npApplyOptCode.fetch 0x1f00908#64).bind Arm64.decode = some (.bCond .CS (0x1f00910#64 - 0x1f00908#64)) := rfl
          have hf910 : (npApplyOptCode.fetch 0x1f00910#64).bind Arm64.decode = some (.b (0xa35be0#64 - 0x1f00910#64)) := rfl
          let rA : State := { r' with pc := 0x1f00904#64, regs := r'.regs.write 8#5 (BitVec.ofNat 64 n) }
          have stA : HwS r' rA := by
            obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hf900
            have := hwStep_of_fetch (s := r') hrunR' (fetchMem_of_loaded hloadRO' (hpcR900 ▸ hf) hd) (by intro h; cases h)
            rw [exec_lsr3_64 r' (by decide) (by decide)] at this
            simpa only [rA, h20R', hi2Eq, off8_lsr3 n hn64, hpcR900, State.advancePC, setR,
              show (0x1f00900#64 : Word) + 4#64 = 0x1f00904#64 by decide] using this
          let psA := (AddWithCarry64 (BitVec.ofNat 64 n) (~~~BitVec.ofNat 64 n) true).2
          let rB : State := { rA with pc := 0x1f00908#64, pstate := psA }
          have stB : HwS rA rB := by
            obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hf904
            have := hwStep_of_fetch (s := rA) hrunR' (fetchMem_of_loaded hloadRO' hf hd) (by intro h; cases h)
            rw [exec_cmp_reg rA (by decide) (by decide)] at this
            have h22A : rA.regs.read 22#5 = BitVec.ofNat 64 n := by
              simp [rA, read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 8#5), ← hreg2 22#5 (by decide) (by decide) (by decide) (by decide) (by decide), h22L2]
            simpa only [rB, rA, psA, read_write_eq, h22A, State.advancePC, State.setPState,
              show (0x1f00904#64 : Word) + 4#64 = 0x1f00908#64 by decide] using this
          have hcsT : ConditionHolds .CS psA = true := by rw [condCS_sub_eq]; exact decide_eq_true (BitVec.le_refl _)
          let rC : State := { rB with pc := 0x1f00910#64 }
          have stC : HwS rB rC := by
            obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hf908
            exact hwStep_bCond_to (s := rB) hrunR' (fetchMem_of_loaded hloadRO' hf hd) hcsT (add_sub_cancel_bv _ _)
          let rD : State := { rC with pc := 0xa35be0#64 }
          have stD : HwS rC rD := by
            obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hf910
            exact hwStep_b_to (s := rC) hrunR' (fetchMem_of_loaded hloadRO' hf hd)
          refine ⟨rD, steps_trans_run hSR
            (.step ⟨memDR_of 0x1f00900#64 hpcR900 (by decide), hrunR'⟩ stA
            (.step ⟨memDR_of 0x1f00904#64 rfl (by decide), hrunR'⟩ stB
            (.step ⟨memDR_of 0x1f00908#64 rfl (by decide), hrunR'⟩ stC
            (.step ⟨memDR_of 0x1f00910#64 rfl (by decide), hrunR'⟩ stD
            (.done (fun h => absurd h.1 (by show ¬ DR.mem 0xa35be0#64; decide))))))), ?_⟩
          rw [hfEq]
          exact ⟨hpcL2', rfl, hrunL2, hrunR', hsp2, hmemZ2,
            by simp [rD, rC, rB, rA, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 8#5), hreg2 0#5 (by decide) (by decide) (by decide) (by decide) (by decide)],
            by simp [rD, rC, rB, rA, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 8#5), hreg2 19#5 (by decide) (by decide) (by decide) (by decide) (by decide)],
            by simp [rD, rC, rB, rA, read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 8#5), hreg2 22#5 (by decide) (by decide) (by decide) (by decide) (by decide)],
            fun j hj => by
              have h8' : j ≠ 8#5 := by rcases hj with ⟨h1, _⟩ | rfl | rfl <;> first | decide | (intro h; subst h; simp at h1)
              have h20' : j ≠ 20#5 := by rcases hj with ⟨h1, _⟩ | rfl | rfl <;> first | decide | (intro h; subst h; simp at h1)
              have h21' : j ≠ 21#5 := by rcases hj with ⟨h1, _⟩ | rfl | rfl <;> first | decide | (intro h; subst h; simp at h1)
              have h23' : j ≠ 23#5 := by rcases hj with ⟨h1, _⟩ | rfl | rfl <;> first | decide | (intro h; subst h; simp at h1)
              have h28' : j ≠ 28#5 := by rcases hj with ⟨_, h2⟩ | rfl | rfl <;> first | decide | (intro h; subst h; simp at h2)
              simp [rD, rC, rB, rA, read_write_ne _ h8', hreg2 j h8' h20' h21' h23' h28']⟩
      | succ k' =>
        have hltV : i + 2 < 2 * (n / 2) := by omega
        have hltN : i + 2 < n := by omega
        have hpcL2' : l2.pc = 0xa35b40#64 := by rw [hpcL2]; simp [hltN]
        have hpcR2' : r'.pc = 0x1f007a4#64 := by rw [hpcR']; simp [hltV]
        have h28R' : r'.regs.read 28#5 = off8 (2 * (n / 2)) := by rw [hregR' 28#5 (by decide) (by decide) (by decide), h28R]
        obtain ⟨g, runRest, hobs⟩ := ih (i + 2) l2 r' f (by omega) (by omega) hpcL2' hpcR2' hrunL2 hrunR' hsp2
          hmemZ2 hperm2 hloadL2 hloadRH' hloadRO' hfmL2 hpL2 h22L2 h8L2 h20R' h28R' hreg2
          (fun s' hst => havoids s' (Core.Steps.trans hSL02 hst)) runL2 hrunF
        exact ⟨g, steps_trans_run hSR runRest, hobs⟩
    · obtain ⟨g, runFb, hobs⟩ := finish900_fb i l rFb hi0 hpcL hpcFb hrunL hrunFb (hspEq.trans hspFb.symm)
        (hmemFb.symm ▸ hmemZ) (hmemFb.symm ▸ hperm) hloadL (hmemFb.symm ▸ hloadRH) (hmemFb.symm ▸ hloadRO)
        h22L h8L (by rw [hregFb 20#5 (by decide) (by decide), h20R])
        (fun j h8' h20' h21' h23' h28' => (hregs j h8' h20' h21' h23' h28').trans (hregFb j h21' h23').symm)
        havoids runL
      exact ⟨g, steps_trans_run hSFb runFb, hobs⟩

/-- Main run-matching theorem for `NinePointLinearOp::apply` (`0xa35b3c..0xa35be0` vs `nc_np_apply`). -/
theorem npApply_match_run {Z : Word → Prop} (l r f : State)
    (he : EntryRel Z l r) (runL : Core.Run HwS (InD DL) l f) (hrunF : f.status = .Running) :
    ∃ g, Core.Run HwS (InD DR) r g ∧ ExitObs Z f g := by
  have hfL1c8 : (npApplyOrigCode.fetch 0xa35b3c#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 19#5) (.Offset (.gpr 20#5) 0#64)) := rfl
  have hfH1c8 : (npApplyHookCode.fetch 0xa35b3c#64).bind Arm64.decode = some (.b (0x1f00540#64 - 0xa35b3c#64)) := rfl
  have hfO540 : (npApplyOptCode.fetch 0x1f00540#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 19#5) (.Offset (.gpr 20#5) 0#64)) := rfl
  have hfO544 : (npApplyOptCode.fetch 0x1f00544#64).bind Arm64.decode = some (.addSubImm .W64 .SUBS .xzr (.gpr 22#5) 2#12 false) := rfl
  have hfO548 : (npApplyOptCode.fetch 0x1f00548#64).bind Arm64.decode = some (.bCond .CC (0x1f0090c#64 - 0x1f00548#64)) := rfl
  have hfO54c : (npApplyOptCode.fetch 0x1f0054c#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 20#5) (.gpr 22#5) 32 63) := rfl
  have hfO550 : (npApplyOptCode.fetch 0x1f00550#64).bind Arm64.decode = some (.cbz .W64 true (.gpr 20#5) (0x1f0090c#64 - 0x1f00550#64)) := rfl
  have hfO554 : (npApplyOptCode.fetch 0x1f00554#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 20#5) (.gpr 22#5) 61 60) := rfl
  have hfO798 : (npApplyOptCode.fetch 0x1f00798#64).bind Arm64.decode = some (.logicalImm .W64 .AND (.gpr 28#5) (.gpr 22#5) 0xfffffffffffffffe#64) := rfl
  have hfO79c : (npApplyOptCode.fetch 0x1f0079c#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 28#5) (.gpr 28#5) 61 60) := rfl
  have hfO7a0 : (npApplyOptCode.fetch 0x1f007a0#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 20#5) .xzr .xzr .LSL 0) := rfl
  have hfO90c : (npApplyOptCode.fetch 0x1f0090c#64).bind Arm64.decode = some (.b (0xa35b40#64 - 0x1f0090c#64)) := rfl
  have hzU : ∀ k < 8, ¬ Z (l.regs.read 20#5 + BitVec.ofNat 64 k) :=
    he.avoidsZ l (.refl _) _ (by simp [tailDataAddr, he.pcL])
  have hrdUL : l.mem.canRead (l.regs.read 20#5 + 0#64) 8 = true := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hfL1c8
    cases runL with
    | done hnot => exact absurd ⟨memDL_of 0xa35b3c#64 he.pcL (by decide), he.liveL⟩ hnot
    | step _ hst rest =>
      have hinv := hwStep_inv_fetch (s := l) (fetchMem_of_loaded he.loadL (he.pcL ▸ hf) hd) (by intro h; cases h) hst
      exact canRead_of_ldr64_off_running (by decide) (hinv ▸ run_next_running rest hrunF)
  have hrdUR : r.mem.canRead (r.regs.read 20#5 + 0#64) 8 = true := by
    rw [← he.regsEq, ← permEqZ_canRead he.permEq (by simpa using hzU)]; exact hrdUL
  let uPtr := l.mem.read64 (l.regs.read 20#5)
  have huEq : uPtr = r.mem.read64 (r.regs.read 20#5) := by rw [← he.regsEq]; exact he.memZ.read64 hzU
  let l1 : State := { l with pc := 0xa35b40#64, regs := l.regs.write 19#5 uPtr }
  let r0 : State := { r with pc := 0x1f00540#64 }
  let r1 : State := { r with pc := 0x1f00544#64, regs := r.regs.write 19#5 uPtr }
  have stL0 : HwS l l1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hfL1c8
    have := hwStep_of_fetch (s := l) he.liveL (fetchMem_of_loaded he.loadL (he.pcL ▸ hf) hd) (by intro h; cases h)
    rw [exec_ldr64_off l (by decide) (by decide) 0#64 hrdUL] at this; simpa [l1, uPtr, he.pcL, State.advancePC, setR] using this
  have stRb : HwS r r0 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hfH1c8
    have hfm := fetchMem_of_loaded he.loadRH hf hd
    rw [← he.pcR] at hfm
    exact hwStep_b_to (s := r) he.liveR hfm
  have stR0 : HwS r0 r1 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hfO540
    have := hwStep_of_fetch (s := r0) he.liveR (fetchMem_of_loaded he.loadRO hf hd) (by intro h; cases h)
    rw [exec_ldr64_off r0 (by decide) (by decide) 0#64 (by simpa [r0] using hrdUR)] at this
    simpa [r1, r0, uPtr, huEq, State.advancePC, setR] using this
  have sToL1 : Core.Steps HwS (InD DL) l l1 := .step ⟨memDL_of 0xa35b3c#64 he.pcL (by decide), he.liveL⟩ stL0 (.refl _)
  have runL1 := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) sToL1 runL
  have sToR1 : Core.Steps HwS (InD DR) r r1 :=
    .step ⟨memDR_of 0xa35b3c#64 he.pcR (by decide), he.liveR⟩ stRb (.step ⟨memDR_of 0x1f00540#64 rfl (by decide), he.liveR⟩ stR0 (.refl _))
  have finishPreFb : ∀ (rFb : State),
      rFb.pc = 0x1f0090c#64 → rFb.status = .Running → rFb.sp = r.sp → rFb.mem = r.mem →
      (∀ j : BitVec 5, j ≠ 20#5 → j ≠ 21#5 → j ≠ 23#5 → j ≠ 28#5 → rFb.regs.read j = r1.regs.read j) →
      ∃ g, Core.Run HwS (InD DR) rFb g ∧ ExitObs Z f g := by
    intro rFb hpcFb hrunFb hspFb hmemFb hregFb
    let rAt1cc : State := { rFb with pc := 0xa35b40#64 }
    have stB : HwS rFb rAt1cc := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hfO90c
      have hfm := fetchMem_of_loaded (hmemFb ▸ he.loadRO) hf hd
      rw [← hpcFb] at hfm
      exact hwStep_b_to (s := rFb) hrunFb hfm
    have hHead : LoopHeadRel Z l1 rAt1cc := {
      pcL := rfl, pcR := rfl, liveL := he.liveL, liveR := hrunFb, spEq := he.spEq.trans hspFb.symm
      memZ := hmemFb ▸ he.memZ, permEq := hmemFb ▸ he.permEq
      loadL := he.loadL, loadRH := hmemFb ▸ he.loadRH
      regsAgree := fun j h20' h21' h23' h28' => by
        rw [show rAt1cc.regs.read j = rFb.regs.read j from rfl, hregFb j h20' h21' h23' h28']
        simp [l1, r1, he.regsEq]
      avoidsZ := fun s' hst => he.avoidsZ s' (Core.Steps.trans sToL1 hst) }
    obtain ⟨g, runR', hobs⟩ := match_tail_lockstep (loopRem (l1.regs.read 22#5) (l1.regs.read 8#5)) l1 rAt1cc f hHead (Nat.le_refl _) runL1 hrunF
    exact ⟨g, .step ⟨memDR_of 0x1f0090c#64 hpcFb (by decide), hrunFb⟩ stB runR', hobs⟩
  let nw := l.regs.read 22#5; let n := nw.toNat
  have hnwNat : nw = BitVec.ofNat 64 n := by apply BitVec.eq_of_toNat_eq; simp [n]
  let ps2 := (AddWithCarry64 nw (~~~2#64) true).2
  let r2 : State := { r1 with pc := 0x1f00548#64, pstate := ps2 }
  have stR1 : HwS r1 r2 := by
    obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hfO544
    have := hwStep_of_fetch (s := r1) he.liveR (fetchMem_of_loaded he.loadRO hf hd) (by intro h; cases h)
    rw [exec_cmp_imm64 r1 (by decide) 2#12] at this
    simpa [r2, r1, ps2, nw, he.regsEq, read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 19#5), State.advancePC, State.setPState] using this
  have hlo2 : ConditionHolds .CC ps2 = decide (n < 2) := by
    rw [condCC_sub_eq]
    by_cases h : n < 2
    · rw [decide_eq_true h, decide_eq_true]; rw [BitVec.lt_def]; simpa [n] using h
    · rw [decide_eq_false h, decide_eq_false]; rw [BitVec.lt_def]; simpa [n] using h
  by_cases hn2 : n < 2
  · have hc : ConditionHolds .CC ps2 = true := by rw [hlo2]; simp [hn2]
    let rFb : State := { r2 with pc := 0x1f0090c#64 }
    have stR2 : HwS r2 rFb := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hfO548
      exact hwStep_bCond_to (s := r2) he.liveR (fetchMem_of_loaded he.loadRO hf hd) hc (add_sub_cancel_bv _ _)
    obtain ⟨g, runFb, hobs⟩ := finishPreFb rFb rfl he.liveR rfl rfl (fun _ _ _ _ _ => rfl)
    exact ⟨g, steps_trans_run (Core.Steps.trans sToR1 (.step ⟨memDR_of 0x1f00544#64 rfl (by decide), he.liveR⟩ stR1
      (.step ⟨memDR_of 0x1f00548#64 rfl (by decide), he.liveR⟩ stR2 (.refl _)))) runFb, hobs⟩
  · have hge2 : n ≥ 2 := by omega
    have hc : ConditionHolds .CC ps2 = false := by rw [hlo2]; simp [hn2]
    let r3 : State := { r2 with pc := 0x1f0054c#64 }
    have stR2 : HwS r2 r3 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hfO548
      exact hwStep_bCond_fall (s := r2) he.liveR (fetchMem_of_loaded he.loadRO hf hd) hc rfl
    let r4 : State := { r3 with pc := 0x1f00550#64, regs := r3.regs.write 20#5 (nw >>> 32) }
    have stR3 : HwS r3 r4 := by
      obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hfO54c
      have := hwStep_of_fetch (s := r3) he.liveR (fetchMem_of_loaded he.loadRO hf hd) (by intro h; cases h)
      rw [exec_lsr32_64 r3 (by decide) (by decide)] at this
      simpa [r4, r3, r2, r1, nw, he.regsEq, read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 19#5), State.advancePC, setR] using this
    have sToR4 : Core.Steps HwS (InD DR) r r4 :=
      Core.Steps.trans sToR1 (.step ⟨memDR_of 0x1f00544#64 rfl (by decide), he.liveR⟩ stR1
        (.step ⟨memDR_of 0x1f00548#64 rfl (by decide), he.liveR⟩ stR2 (.step ⟨memDR_of 0x1f0054c#64 rfl (by decide), he.liveR⟩ stR3 (.refl _))))
    have hhi32 : (nw >>> 32 = 0#64) ↔ n < 2 ^ 32 := by
      constructor
      · intro h; have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at ht; simp only [BitVec.toNat_ofNat] at ht
        change n / 2 ^ 32 = 0 at ht; omega
      · intro hlt; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; simp only [BitVec.toNat_ofNat]
        change n / 2 ^ 32 = 0; omega
    by_cases hn32 : n < 2 ^ 32
    · have hshr0 : (nw >>> 32 != 0#64) = false := by simp [hhi32.mpr hn32]
      let r5 : State := { r4 with pc := 0x1f00554#64 }
      have stR4 : HwS r4 r5 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hfO550
        exact hwStep_cbz64_fall (s := r4) (isNZ := true) (r := 20#5) (by decide) he.liveR
          (fetchMem_of_loaded he.loadRO hf hd) (by simp [r4, hshr0]) rfl
      have hlen8 : nw <<< 3 = BitVec.ofNat 64 (8 * n) := by rw [hnwNat]; exact ofNat_shl3 n (by omega)
      let r6 : State := { r5 with pc := 0x1f00558#64, regs := r5.regs.write 20#5 (BitVec.ofNat 64 (8 * n)) }
      have stR5 : HwS r5 r6 := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hfO554
        have := hwStep_of_fetch (s := r5) he.liveR (fetchMem_of_loaded he.loadRO hf hd) (by intro h; cases h)
        rw [exec_lsl3_64 r5 (by decide) (by decide)] at this
        have h22_5 : r5.regs.read 22#5 = nw := by
          simp [r5, r4, r3, r2, r1, nw, he.regsEq, read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 20#5), read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 19#5)]
        rw [h22_5, hlen8] at this; simpa [r6, r5, State.advancePC, setR] using this
      have sToR6 : Core.Steps HwS (InD DR) r r6 :=
        Core.Steps.trans sToR4 (.step ⟨memDR_of 0x1f00550#64 rfl (by decide), he.liveR⟩ stR4 (.step ⟨memDR_of 0x1f00554#64 rfl (by decide), he.liveR⟩ stR5 (.refl _)))
      obtain ⟨v1, v2, psG, hGuardsRes⟩ := run_18_guards (s0 := r6) (n := n) rfl he.liveR he.loadRO (by simp [r6])
      rcases hGuardsRes with ⟨hGuards, hSGuards⟩ | hSGuardsFb
      · let r7 : State := { r6 with pc := 0x1f00798#64, pstate := psG, regs := (r6.regs.write 21#5 v1).write 23#5 v2 }
        have hr7_o : ∀ j : BitVec 5, j ≠ 20#5 → j ≠ 21#5 → j ≠ 23#5 → r7.regs.read j = r1.regs.read j := by
          intro j h20' h21' h23'; simp [r7, r6, r5, r4, r3, r2, read_write_ne _ h23', read_write_ne _ h21', read_write_ne _ h20']
        have h22_7 : r7.regs.read 22#5 = BitVec.ofNat 64 n := by
          rw [hr7_o 22#5 (by decide) (by decide) (by decide)]; simp [r1, he.regsEq, read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 19#5), ← hnwNat, nw]
        let r8 : State := { r7 with pc := 0x1f0079c#64, regs := r7.regs.write 28#5 (BitVec.ofNat 64 (2 * (n / 2))) }
        have stR7 : HwS r7 r8 := by
          obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hfO798
          have := hwStep_of_fetch (s := r7) he.liveR (fetchMem_of_loaded he.loadRO hf hd) (by intro h; cases h)
          rw [exec_and_imm64 r7 (by decide) (by decide) 0xfffffffffffffffe#64, h22_7, and_neg2_eq n hn32] at this
          simpa [r8, r7, State.advancePC, setR] using this
        let r9 : State := { r8 with pc := 0x1f007a0#64, regs := r8.regs.write 28#5 (off8 (2 * (n / 2))) }
        have stR8 : HwS r8 r9 := by
          obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hfO79c
          have := hwStep_of_fetch (s := r8) he.liveR (fetchMem_of_loaded he.loadRO hf hd) (by intro h; cases h)
          rw [exec_lsl3_64 r8 (by decide) (by decide)] at this
          simpa [r9, r8, ofNat_shl3 (2 * (n / 2)) (by omega), State.advancePC, setR] using this
        let r10 : State := { r9 with pc := 0x1f007a4#64, regs := r9.regs.write 20#5 (off8 0) }
        have stR9 : HwS r9 r10 := by
          obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hfO7a0
          have := hwStep_of_fetch (s := r9) he.liveR (fetchMem_of_loaded he.loadRO hf hd) (by intro h; cases h)
          rw [exec_movz64_reg r9 (by decide)] at this; simpa [r10, r9, off8, State.advancePC, setR] using this
        have sToR10 : Core.Steps HwS (InD DR) r r10 :=
          Core.Steps.trans (Core.Steps.trans sToR6 hSGuards)
            (.step ⟨memDR_of 0x1f00798#64 rfl (by decide), he.liveR⟩ stR7
            (.step ⟨memDR_of 0x1f0079c#64 rfl (by decide), he.liveR⟩ stR8
            (.step ⟨memDR_of 0x1f007a0#64 rfl (by decide), he.liveR⟩ stR9 (.refl _))))
        let p := makePtrs l.regs uPtr
        have hpR6 : makePtrs r6.regs (r6.regs.read 19#5) = p := by
          have hr6_o : ∀ j : BitVec 5, j ≠ 20#5 → j ≠ 19#5 → r6.regs.read j = l.regs.read j := by
            intro j h20' h19'; simp [r6, r5, r4, r3, r2, r1, he.regsEq, read_write_ne _ h20', read_write_ne _ h19']
          have hr6_19 : r6.regs.read 19#5 = uPtr := by simp [r6, r5, r4, r3, r2, r1, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 20#5)]
          unfold makePtrs p; rw [hr6_19]; congr 1 <;> exact hr6_o _ (by decide) (by decide)
        rw [hpR6] at hGuards
        have hfm : FastMemOk Z p n l.mem := he.fastMem hge2 hn32 hGuards
        have hpL1 : makePtrs l1.regs (l1.regs.read 19#5) = p := by
          simp [l1, p, makePtrs, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 19#5),
            read_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 19#5), read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 19#5),
            read_write_ne _ (by decide : (3#5 : BitVec 5) ≠ 19#5), read_write_ne _ (by decide : (4#5 : BitVec 5) ≠ 19#5),
            read_write_ne _ (by decide : (5#5 : BitVec 5) ≠ 19#5), read_write_ne _ (by decide : (6#5 : BitVec 5) ≠ 19#5),
            read_write_ne _ (by decide : (7#5 : BitVec 5) ≠ 19#5), read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 19#5),
            read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 19#5), read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 19#5),
            read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 19#5), read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 19#5),
            read_write_ne _ (by decide : (14#5 : BitVec 5) ≠ 19#5), read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 19#5),
            read_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 19#5), read_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 19#5),
            read_write_ne _ (by decide : (18#5 : BitVec 5) ≠ 19#5)]
        obtain ⟨g, runVec, hobs⟩ := match_vec_loop (Z := Z) (p := p) (n := n) hge2 hn32 hGuards (n / 2) 0 l1 r10 f
          (by omega) (by omega) rfl rfl he.liveL he.liveR he.spEq he.memZ he.permEq he.loadL he.loadRH he.loadRO
          hfm hpL1
          (by simp [l1, read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 19#5), ← hnwNat, nw])
          (by simp [l1, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 19#5), he.r8Zero])
          (by simp [r10]) (by simp [r10, r9, read_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 20#5)])
          (fun j _ h20' h21' h23' h28' => by
            simp only [r10, r9, r8, read_write_ne _ h20', read_write_ne _ h28', hr7_o j h20' h21' h23']
            simp [l1, r1, he.regsEq])
          (fun s' hst => he.avoidsZ s' (Core.Steps.trans sToL1 hst)) runL1 hrunF
        exact ⟨g, steps_trans_run sToR10 runVec, hobs⟩
      · let rFb : State := { r6 with pc := 0x1f0090c#64, pstate := psG, regs := (r6.regs.write 21#5 v1).write 23#5 v2 }
        obtain ⟨g, runFb, hobs⟩ := finishPreFb rFb rfl he.liveR rfl rfl (fun j h20' h21' h23' _ => by
          simp [rFb, r6, r5, r4, r3, r2, read_write_ne _ h23', read_write_ne _ h21', read_write_ne _ h20'])
        exact ⟨g, steps_trans_run (Core.Steps.trans sToR6 hSGuardsFb) runFb, hobs⟩
    · have hshrNz : (nw >>> 32 != 0#64) = true := by
        have hne : nw >>> 32 ≠ 0#64 := fun hz => hn32 (hhi32.mp hz)
        simp [hne]
      let rFb : State := { r4 with pc := 0x1f0090c#64 }
      have stR4 : HwS r4 rFb := by
        obtain ⟨_, hf, hd⟩ := Option.bind_eq_some_iff.mp hfO550
        exact hwStep_cbz64_to (s := r4) (isNZ := true) (r := 20#5) (by decide) he.liveR
          (fetchMem_of_loaded he.loadRO hf hd) (by simp [r4, hshrNz]) (add_sub_cancel_bv _ _)
      obtain ⟨g, runFb, hobs⟩ := finishPreFb rFb rfl he.liveR rfl rfl (fun j h20' _ _ _ => by
        simp [rFb, r4, r3, r2, read_write_ne _ h20'])
      exact ⟨g, steps_trans_run (Core.Steps.trans sToR4 (.step ⟨memDR_of 0x1f00550#64 rfl (by decide), he.liveR⟩ stR4 (.refl _))) runFb, hobs⟩

/-- Strengthened entry relation requiring normal (non-faulting) termination of the original run. -/
def SafeEntryRel (Z : Word → Prop) (l r : State) : Prop :=
  EntryRel Z l r ∧ ∀ f, Core.Run HwS (InD DL) l f → f.status = .Running

/-- **Standard NoCompiler Region Contract** for `NinePointLinearOp::apply`. -/
def npApplyContract (Z : Word → Prop) : Core.RegionContract State where
  Rin l r := SafeEntryRel Z l r
  Rout _ _ l r := ExitObs Z l r

/-- **Standard NoCompiler `Core.RelSim`** for `NinePointLinearOp::apply`. -/
theorem npApply_relSim (Z : Word → Prop) (l0 r0 : State) :
    Core.RelSim HwS HwS (InD DL) (InD DR)
      (relSimInv (InD DL) (InD DR) (SafeEntryRel Z) (fun _ _ => ExitObs Z) l0 r0)
      (ExitObs Z) :=
  relSim_of_run_match
    (fun _ _ h => ⟨⟨memDL_of 0xa35b3c#64 h.1.pcL (by decide), h.1.liveL⟩,
                   ⟨memDR_of 0xa35b3c#64 h.1.pcR (by decide), h.1.liveR⟩⟩)
    (fun l r f h runL => npApply_match_run l r f h.1 runL (h.2 f runL))
    l0 r0

/-- **Standard NoCompiler `Core.RegionRefines`** for `NinePointLinearOp::apply`. -/
theorem npApply_regionRefines (Z : Word → Prop) :
    Core.RegionRefines HwS HwS (InD DL) (InD DR) (npApplyContract Z) :=
  regionRefines_of_run_match (hwStep_det Arm64.noSyscalls (InD DR))
    (fun _ _ h => ⟨⟨memDL_of 0xa35b3c#64 h.1.pcL (by decide), h.1.liveL⟩,
                   ⟨memDR_of 0xa35b3c#64 h.1.pcR (by decide), h.1.liveR⟩⟩)
    (fun l r f h runL => npApply_match_run l r f h.1 runL (h.2 f runL))

/-- **Standard NoCompiler `Core.PartialEquiv`** for `NinePointLinearOp::apply`. -/
theorem npApply_partialEquiv (Z : Word → Prop) (l0 r0 : State) (h0 : SafeEntryRel Z l0 r0) :
    Core.PartialEquiv HwS (InD DL) HwS (InD DR)
      (fun _ => l0) (fun _ => r0) (fun _ => True) (fun _ => ExitObs Z) :=
  (npApply_regionRefines Z l0 r0 h0).1

/-- **Standard NoCompiler `Core.CondTotalRefine`** for `NinePointLinearOp::apply`. -/
theorem npApply_condTotalRefine (Z : Word → Prop) (l0 r0 : State) (h0 : SafeEntryRel Z l0 r0) :
    Core.CondTotalRefine HwS HwS (InD DL) (InD DR) (ExitObs Z) l0 r0 :=
  (npApply_relSim Z l0 r0).condTotalRefine (hwStep_det Arm64.noSyscalls (InD DR)) (.inl ⟨rfl, rfl, h0⟩)

#print axioms npApply_regionRefines
#print axioms npApply_partialEquiv
#print axioms npApply_condTotalRefine

end QuantLib.NpApplyEquiv
