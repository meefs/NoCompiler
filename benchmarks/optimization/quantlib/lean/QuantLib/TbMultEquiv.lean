import NoCompiler.ISA.AArch64.Model.Adequacy
import NoCompiler.ISA.AArch64.Rel.Spec
import NoCompiler.Core.RelComposition
import QuantLib.Code
import QuantLib.Steps
import QuantLib.InstrLemmas
import QuantLib.Stencils
import Std.Tactic.BVDecide

/-!
# Standard NoCompiler Machine-Code Equivalence Proof: `TripleBandLinearOp::mult`

Connects the actual ELF machine code (`tbMultOrigCode` at `0x19e32f4..0x19e3330` vs
`tbMultHookCode` + `tbMultOptCode` at `0x1f000e0..0x1f00330`) directly on **NoCompiler's
standard `NoCompiler.ISA.AArch64.HwStep`** (`HwS`) to `QuantLib.Stencils.tbMult_full_equiv`,
discharging all four standard NoCompiler theorems:
- `tbMult_relSim` (`NoCompiler.Core.RelSim`)
- `tbMult_regionRefines` (`NoCompiler.Core.RegionRefines`)
- `tbMult_partialEquiv` (`NoCompiler.Core.PartialEquiv`)
- `tbMult_condTotalRefine` (`NoCompiler.Core.CondTotalRefine`)

Observable postcondition at `0x19e3330` (function epilogue):
- `pc = 0x19e3330`, `status = .Running`
- ALL AAPCS64 callee-saved GPRs (`x19..x29, sp`) and `x30` identical
- EVERY byte of memory outside the patched code zone `Z` bit-for-bit identical!
- Explicitly excluded (per `NoCompiler.ISA.AArch64.Rel.Spec.Obs.Eq`): caller-saved scratch
  regs `x0, x1, x9, x16, x17`, volatile SIMD `v0, v1`, NZCV flags, and sticky `FPSR`.
-/
namespace QuantLib.TbMultEquiv

open NoCompiler NoCompiler.Core NoCompiler.ISA.AArch64 Arm64
open QuantLib.Code QuantLib.Steps QuantLib.Guards QuantLib.Stencils

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

abbrev W := Word

/-- Original `TripleBandLinearOp::mult` loop domain (`0x19e32f4..0x19e3330`). -/
def DL : Dom := [(0x19e32f4#64, 0x3c)]
/-- Patched domain: original slot (hook + untouched scalar fallback) + placed `nc_tb_mult`. -/
def DR : Dom := [(0x19e32f4#64, 0x3c), (0x1f000e0#64, 0x250)]

private theorem memDL_of {s : State} (a : Word) (h : s.pc = a) (ha : DL.mem a) : DL.mem s.pc := h ▸ ha
private theorem memDR_of {s : State} (a : Word) (h : s.pc = a) (ha : DR.mem a) : DR.mem s.pc := h ▸ ha

private theorem add_sub_cancel_bv (a b : Word) : a + (b - a) = b := by bv_decide

private theorem hwStep_b_to {s : State} {target : Word} (hrun : s.status = .Running)
    (hf : NoCompiler.ISA.AArch64.fetchMem s.mem s.pc = some (.b (target - s.pc))) :
    HwS s { s with pc := target } := by
  have := hwStep_of_fetch (s := s) hrun hf (by intro h; cases h)
  rw [exec_b] at this
  simpa only [State.setPC, add_sub_cancel_bv] using this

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

/-- Standard NoCompiler observation: callee-saved GPRs `x19..x29, sp` + memory outside `Z`. -/
def obs : NoCompiler.ISA.AArch64.Rel.Obs := ⟨[], 0⟩

/-- Observable exit relation at `0x19e3330` (modulo patched code zone `Z`). -/
def ExitObs (Z : Word → Prop) (l r : State) : Prop :=
  l.pc = 0x19e3330#64 ∧ r.pc = 0x19e3330#64 ∧
  l.status = .Running ∧ r.status = .Running ∧
  l.sp = r.sp ∧
  MemZ Z l.mem r.mem ∧
  (∀ j : BitVec 5, j.toNat ≥ 18 → l.regs.read j = r.regs.read j)

/-- Memory-permission precondition for the 7 double arrays of length `n` and `x19+56`. -/
structure MemOk (Z : Word → Prop) (p : MultPtrs) (x19 : Word) (n : Nat) (m : Memory) : Prop where
  hdrRead  : m.canRead (x19 + 56#64) 8 = true
  hdrMissZ : ∀ k < 8, ¬ Z (x19 + 56#64 + BitVec.ofNat 64 k)
  rdR      : ∀ i < n, m.canRead (p.r + off8 i) 8 = true
  rdL      : ∀ i < n, m.canRead (p.l + off8 i) 8 = true
  rdD      : ∀ i < n, m.canRead (p.d + off8 i) 8 = true
  rdU      : ∀ i < n, m.canRead (p.u + off8 i) 8 = true
  wrRL     : ∀ i < n, m.canWrite (p.rl + off8 i) 8 = true
  wrRD     : ∀ i < n, m.canWrite (p.rd + off8 i) 8 = true
  wrRU     : ∀ i < n, m.canWrite (p.ru + off8 i) 8 = true
  missZ    : ∀ i < n, ∀ k < 8,
    ¬ Z (p.r + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.l + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.d + off8 i + BitVec.ofNat 64 k) ∧
    ¬ Z (p.u + off8 i + BitVec.ofNat 64 k)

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
      unfold Memory.allPerm at hk ⊢
      simp only [Bool.and_eq_true] at hk ⊢
      refine ⟨hk.1, ih hk.2 ?_⟩
      have ha : (b + 1#64) + BitVec.ofNat 64 k = b + BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rwa [ha]
  exact joinPerm (k := 8) (n := 8) h0 h1

private theorem memOk_write64 {Z : Word → Prop} {p : MultPtrs} {x19 : Word} {n : Nat} {m : Memory}
    (h : MemOk Z p x19 n m) (a v : Word) : MemOk Z p x19 n (m.write64 a v) where
  hdrRead := canRead_write64 h.hdrRead
  hdrMissZ := h.hdrMissZ
  rdR := fun i hi => canRead_write64 (h.rdR i hi)
  rdL := fun i hi => canRead_write64 (h.rdL i hi)
  rdD := fun i hi => canRead_write64 (h.rdD i hi)
  rdU := fun i hi => canRead_write64 (h.rdU i hi)
  wrRL := fun i hi => canWrite_write64 (h.wrRL i hi)
  wrRD := fun i hi => canWrite_write64 (h.wrRD i hi)
  wrRU := fun i hi => canWrite_write64 (h.wrRU i hi)
  missZ := h.missZ

private theorem memOk_write128 {Z : Word → Prop} {p : MultPtrs} {x19 : Word} {n : Nat} {m : Memory}
    (h : MemOk Z p x19 n m) (a : Word) (v : BitVec 128) : MemOk Z p x19 n (m.write128 a v) := by
  rw [write128_eq]; exact memOk_write64 (memOk_write64 h _ _) _ _

/-! ## 1. Exact Machine-Code Characterization of Original Scalar Loop (`0x19e32f8..0x19e3330`)

Parameterized over ANY `D` containing `[0x19e32f8, 0x19e3330)` and ANY `c : Code` holding the
untouched 14 loop words, so it proves BOTH the original binary AND the patched binary's
fallback / odd-tail path!
-/

/-- The 14 untouched scalar loop instructions at `0x19e32f8..0x19e3330`. -/
def HasOrigLoop (c : Code) : Prop :=
  (c.fetch 0x19e32f8#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 17#5) (.gpr 9#5) 61 60) ∧
  (c.fetch 0x19e32fc#64).bind Arm64.decode = some (.addSubImm .W32 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false) ∧
  (c.fetch 0x19e3300#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 8#5) (.gpr 9#5) .LSL 0) ∧
  (c.fetch 0x19e3304#64).bind Arm64.decode = some (.ldrSimd .D64 0#5 (.RegOffset (.gpr 10#5) (.gpr 17#5) .UXTX 0)) ∧
  (c.fetch 0x19e3308#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.RegOffset (.gpr 11#5) (.gpr 17#5) .UXTX 0)) ∧
  (c.fetch 0x19e330c#64).bind Arm64.decode = some (.fpDataProc2 1#2 1#5 0#4 0#5 1#5) ∧
  (c.fetch 0x19e3310#64).bind Arm64.decode = some (.strSimd .D64 1#5 (.RegOffset (.gpr 13#5) (.gpr 17#5) .UXTX 0)) ∧
  (c.fetch 0x19e3314#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.RegOffset (.gpr 12#5) (.gpr 17#5) .UXTX 0)) ∧
  (c.fetch 0x19e3318#64).bind Arm64.decode = some (.fpDataProc2 1#2 1#5 0#4 0#5 1#5) ∧
  (c.fetch 0x19e331c#64).bind Arm64.decode = some (.strSimd .D64 1#5 (.RegOffset (.gpr 14#5) (.gpr 17#5) .UXTX 0)) ∧
  (c.fetch 0x19e3320#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.RegOffset (.gpr 15#5) (.gpr 17#5) .UXTX 0)) ∧
  (c.fetch 0x19e3324#64).bind Arm64.decode = some (.fpDataProc2 1#2 1#5 0#4 0#5 0#5) ∧
  (c.fetch 0x19e3328#64).bind Arm64.decode = some (.strSimd .D64 0#5 (.RegOffset (.gpr 16#5) (.gpr 17#5) .UXTX 0)) ∧
  (c.fetch 0x19e332c#64).bind Arm64.decode = some (.bCond .HI (-52#64))

theorem origCode_hasLoop : HasOrigLoop tbMultOrigCode := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl,
          by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩

theorem hookCode_hasLoop : HasOrigLoop tbMultHookCode := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl,
          by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩

private theorem hi_iff_lt (n m : Nat) (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) :
    ConditionHolds .HI (AddWithCarry64 (BitVec.ofNat 64 n) (~~~(BitVec.ofNat 64 m)) true).2 = decide (m < n) := by
  have h1 : ∀ a b : BitVec 64,
      ConditionHolds .HI (AddWithCarry64 a (~~~b) true).2 = b.ult a := by
    intro a b; unfold ConditionHolds AddWithCarry64; dsimp only; bv_decide
  rw [h1]
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm]

private theorem lo_iff_lt (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ConditionHolds .CC (AddWithCarry64 (BitVec.ofNat 64 a) (~~~(BitVec.ofNat 64 b)) true).2 = decide (a < b) := by
  have h1 : ∀ x y : BitVec 64,
      ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = x.ult y := by
    intro x y; unfold ConditionHolds AddWithCarry64; dsimp only; bv_decide
  rw [h1]
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem hs_iff_ge (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 a) (~~~(BitVec.ofNat 64 b)) true).2 = decide (b ≤ a) := by
  have h1 : ∀ x y : BitVec 64,
      ConditionHolds .CS (AddWithCarry64 x (~~~y) true).2 = y.ule x := by
    intro x y; unfold ConditionHolds AddWithCarry64; dsimp only; bv_decide
  rw [h1]
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem ofNat_lsl3 (i : Nat) : (BitVec.ofNat 64 i) <<< 3 = off8 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [off8, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have : (i % 2 ^ 64) * 2 ^ 3 % 2 ^ 64 = (8 * i) % 2 ^ 64 := by omega
  simp [Nat.mul_comm]

private theorem add32_ofNat (i : Nat) (hi : i + 1 < 2 ^ 32) :
    ((BitVec.ofNat 64 i).truncate 32 + (1#12).zeroExtend 32).zeroExtend 64 = BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Extract `MultPtrs` from the live pointer registers of `TripleBandLinearOp::mult`. -/
def ptrsOf (s : State) : MultPtrs where
  r  := s.regs.read 10#5
  l  := s.regs.read 11#5
  d  := s.regs.read 12#5
  u  := s.regs.read 15#5
  rl := s.regs.read 13#5
  rd := s.regs.read 14#5
  ru := s.regs.read 16#5

/-- One scalar iteration of the decoded original loop (`0x19e32f8..0x19e332c`) executes
    exact `tbMultScalarStep` on `HwS`! -/
theorem orig_scalar_iter {D : Dom} {c : Code} {Z : Word → Prop} (hloop : HasOrigLoop c)
    (hD : ∀ k < 14, D.mem (0x19e32f8#64 + BitVec.ofNat 64 (4 * k)))
    {s : State} {n i : Nat}
    (hpc : s.pc = 0x19e32f8#64) (hrun : s.status = .Running)
    (hl : c.LoadedA s.mem)
    (hn32 : n < 2 ^ 32) (hi : i < n)
    (hx8 : s.regs.read 8#5 = BitVec.ofNat 64 n)
    (hx9 : s.regs.read 9#5 = BitVec.ofNat 64 i)
    (hmok : MemOk Z (ptrsOf s) (s.regs.read 19#5) n s.mem) :
    ∃ v0 v1 fpsr' ps',
      Core.Steps HwS (InD D) s
        { s with
          pc := if i + 1 < n then 0x19e32f8#64 else 0x19e3330#64
          regs := (s.regs.write 17#5 (off8 i)).write 9#5 (BitVec.ofNat 64 (i + 1))
          vregs := (s.vregs.write 0#5 v0).write 1#5 v1
          pstate := ps'
          fpsr := fpsr'
          mem := tbMultScalarStep (ptrsOf s) s.mem i } := by
  rcases hloop with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  obtain ⟨w0, hf0, hd0⟩ := Option.bind_eq_some_iff.mp h0
  obtain ⟨w1, hf1, hd1⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨w2, hf2, hd2⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨w3, hf3, hd3⟩ := Option.bind_eq_some_iff.mp h3
  obtain ⟨w4, hf4, hd4⟩ := Option.bind_eq_some_iff.mp h4
  obtain ⟨w5, hf5, hd5⟩ := Option.bind_eq_some_iff.mp h5
  obtain ⟨w6, hf6, hd6⟩ := Option.bind_eq_some_iff.mp h6
  obtain ⟨w7, hf7, hd7⟩ := Option.bind_eq_some_iff.mp h7
  obtain ⟨w8, hf8, hd8⟩ := Option.bind_eq_some_iff.mp h8
  obtain ⟨w9, hf9, hd9⟩ := Option.bind_eq_some_iff.mp h9
  obtain ⟨w10, hf10, hd10⟩ := Option.bind_eq_some_iff.mp h10
  obtain ⟨w11, hf11, hd11⟩ := Option.bind_eq_some_iff.mp h11
  obtain ⟨w12, hf12, hd12⟩ := Option.bind_eq_some_iff.mp h12
  obtain ⟨w13, hf13, hd13⟩ := Option.bind_eq_some_iff.mp h13
  let p := ptrsOf s
  let off := off8 i
  let rf1 := s.regs.write 17#5 off
  let rf2 := rf1.write 9#5 (BitVec.ofNat 64 (i + 1))
  let ps := (AddWithCarry64 (BitVec.ofNat 64 n) (~~~(BitVec.ofNat 64 (i + 1))) true).2
  let rv := s.mem.read64 (p.r + off)
  let lv := s.mem.read64 (p.l + off)
  let rlVal := fpMul64 rv lv
  let m1 := s.mem.write64 (p.rl + off) rlVal
  let dv := m1.read64 (p.d + off)
  let rdVal := fpMul64 rv dv
  let m2 := m1.write64 (p.rd + off) rdVal
  let uv := m2.read64 (p.u + off)
  let ruVal := fpMul64 rv uv
  let m3 := m2.write64 (p.ru + off) ruVal
  let f1 := s.fpsr ||| evalFp2OpFlags64 0#4 rv lv
  let f2 := f1 ||| evalFp2OpFlags64 0#4 rv dv
  let f3 := f2 ||| evalFp2OpFlags64 0#4 rv uv
  have hrf2 : ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 17#5 → rf2.read r = s.regs.read r := by
    intro r h9 h17; simp [rf2, rf1, read_write_ne _ h9, read_write_ne _ h17]
  have hrf2_17 : rf2.read 17#5 = off := by simp [rf2, rf1, read_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 9#5)]
  have hrf2_9 : rf2.read 9#5 = BitVec.ofNat 64 (i + 1) := by simp [rf2]
  have hrf2_8 : rf2.read 8#5 = BitVec.ofNat 64 n := by rw [hrf2 8#5 (by decide) (by decide), hx8]
  have hm1_l : c.LoadedA m1 := loadedA_write64 hl (hmok.wrRL i hi)
  have hm2_l : c.LoadedA m2 := loadedA_write64 hm1_l (canWrite_write64 (hmok.wrRD i hi))
  have hm3_l : c.LoadedA m3 := loadedA_write64 hm2_l (canWrite_write64 (canWrite_write64 (hmok.wrRU i hi)))
  -- Build the 14 intermediate states cleanly
  let s1  : State := { s with pc := 0x19e32fc#64, regs := rf1 }
  let s2  : State := { s with pc := 0x19e3300#64, regs := rf2 }
  let s3  : State := { s with pc := 0x19e3304#64, regs := rf2, pstate := ps }
  let s4  : State := { s3 with pc := 0x19e3308#64, vregs := s.vregs.write 0#5 (rv.zeroExtend 128) }
  let s5  : State := { s4 with pc := 0x19e330c#64, vregs := (s.vregs.write 0#5 (rv.zeroExtend 128)).write 1#5 (lv.zeroExtend 128) }
  let s6  : State := { s5 with pc := 0x19e3310#64, vregs := (s.vregs.write 0#5 (rv.zeroExtend 128)).write 1#5 (rlVal.zeroExtend 128), fpsr := f1 }
  let s7  : State := { s6 with pc := 0x19e3314#64, mem := m1 }
  let s8  : State := { s7 with pc := 0x19e3318#64, vregs := (s.vregs.write 0#5 (rv.zeroExtend 128)).write 1#5 (dv.zeroExtend 128) }
  let s9  : State := { s8 with pc := 0x19e331c#64, vregs := (s.vregs.write 0#5 (rv.zeroExtend 128)).write 1#5 (rdVal.zeroExtend 128), fpsr := f2 }
  let s10 : State := { s9 with pc := 0x19e3320#64, mem := m2 }
  let s11 : State := { s10 with pc := 0x19e3324#64, vregs := (s.vregs.write 0#5 (rv.zeroExtend 128)).write 1#5 (uv.zeroExtend 128) }
  let s12 : State := { s11 with pc := 0x19e3328#64, vregs := ((s.vregs.write 0#5 (rv.zeroExtend 128)).write 1#5 (uv.zeroExtend 128)).write 0#5 (ruVal.zeroExtend 128), fpsr := f3 }
  let s13 : State := { s12 with pc := 0x19e332c#64, mem := m3 }
  let s14 : State := { s13 with pc := if i + 1 < n then 0x19e32f8#64 else 0x19e3330#64 }
  have st0 : HwS s s1 := by
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hl (hpc ▸ hf0) hd0) (by intro h; cases h)
    rw [exec_lsl3_64 s (by decide) (by decide)] at this
    simpa [s1, rf1, off, State.advancePC, setR, hpc, hx9, ofNat_lsl3] using this
  have st1 : HwS s1 s2 := by
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hl hf1 hd1) (by intro h; cases h)
    rw [exec_add_imm32 s1 (by decide) (by decide) 1#12] at this
    have hread9 : s1.regs.read 9#5 = BitVec.ofNat 64 i := by
      simp [s1, rf1, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 17#5), hx9]
    rw [hread9, add32_ofNat i (by omega)] at this
    simpa [s1, s2, rf2, rf1, State.advancePC, setR] using this
  have st2 : HwS s2 s3 := by
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hl hf2 hd2) (by intro h; cases h)
    rw [exec_cmp_reg s2 (by decide) (by decide)] at this
    simpa [s2, s3, ps, State.advancePC, State.setPState, hrf2_8, hrf2_9] using this
  have st3 : HwS s3 s4 := by
    have hr : s3.mem.canRead (s3.regs.read 10#5 + s3.regs.read 17#5) 8 = true := by
      simpa [s3, off, ptrsOf, hrf2 10#5 (by decide) (by decide), hrf2_17] using hmok.rdR i hi
    have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hl hf3 hd3) (by intro h; cases h)
    rw [exec_ldr_d_reg s3 0#5 (by decide) (by decide) hr] at this
    simpa [s3, s4, p, rv, ptrsOf, State.advancePC, setD, hrf2 10#5 (by decide) (by decide), hrf2_17] using this
  have st4 : HwS s4 s5 := by
    have hr : s4.mem.canRead (s4.regs.read 11#5 + s4.regs.read 17#5) 8 = true := by
      simpa [s4, s3, off, ptrsOf, hrf2 11#5 (by decide) (by decide), hrf2_17] using hmok.rdL i hi
    have := hwStep_of_fetch (s := s4) hrun (fetchMem_of_loaded hl hf4 hd4) (by intro h; cases h)
    rw [exec_ldr_d_reg s4 1#5 (by decide) (by decide) hr] at this
    simpa [s4, s5, s3, p, lv, ptrsOf, State.advancePC, setD, hrf2 11#5 (by decide) (by decide), hrf2_17] using this
  have st5 : HwS s5 s6 := by
    have := hwStep_of_fetch (s := s5) hrun (fetchMem_of_loaded hl hf5 hd5) (by intro h; cases h)
    rw [exec_fmul64 s5 1#5 0#5 1#5] at this
    have hr0 : s5.readVReg64 0#5 = rv := by
      show (setD (setD s3 0#5 rv) 1#5 lv).readVReg64 0#5 = rv
      rw [readVReg64_setD_ne _ (by decide), readVReg64_setD_eq]
    have hr1 : s5.readVReg64 1#5 = lv := by
      show (setD (setD s3 0#5 rv) 1#5 lv).readVReg64 1#5 = lv
      rw [readVReg64_setD_eq]
    simpa [s5, s6, s4, s3, rlVal, f1, State.advancePC, State.orFpsr, setD, hr0, hr1, vreg_write_same] using this
  have st6 : HwS s6 s7 := by
    have hw : s6.mem.canWrite (s6.regs.read 13#5 + s6.regs.read 17#5) 8 = true := by
      simpa [s6, s5, s4, s3, off, ptrsOf, hrf2 13#5 (by decide) (by decide), hrf2_17] using hmok.wrRL i hi
    have := hwStep_of_fetch (s := s6) hrun (fetchMem_of_loaded hl hf6 hd6) (by intro h; cases h)
    rw [exec_str_d_reg s6 1#5 (by decide) (by decide) hw] at this
    have hr1 : s6.readVReg64 1#5 = rlVal := by
      show (setD (setD { s3 with fpsr := f1 } 0#5 rv) 1#5 rlVal).readVReg64 1#5 = rlVal
      rw [readVReg64_setD_eq]
    simpa [s6, s7, s5, s4, s3, p, m1, ptrsOf, State.advancePC, State.setMem, hr1,
      hrf2 13#5 (by decide) (by decide), hrf2_17] using this
  have st7 : HwS s7 s8 := by
    have hr : s7.mem.canRead (s7.regs.read 12#5 + s7.regs.read 17#5) 8 = true := by
      simpa [s7, s6, s5, s4, s3, m1, off, p, ptrsOf, hrf2 12#5 (by decide) (by decide), hrf2_17] using canRead_write64 (hmok.rdD i hi)
    have := hwStep_of_fetch (s := s7) hrun (fetchMem_of_loaded hm1_l hf7 hd7) (by intro h; cases h)
    rw [exec_ldr_d_reg s7 1#5 (by decide) (by decide) hr] at this
    simpa [s7, s8, s6, s5, s4, s3, p, dv, ptrsOf, State.advancePC, setD,
      hrf2 12#5 (by decide) (by decide), hrf2_17, vreg_write_same] using this
  have st8 : HwS s8 s9 := by
    have := hwStep_of_fetch (s := s8) hrun (fetchMem_of_loaded hm1_l hf8 hd8) (by intro h; cases h)
    rw [exec_fmul64 s8 1#5 0#5 1#5] at this
    have hr0 : s8.readVReg64 0#5 = rv := by
      show (setD (setD { s7 with vregs := s.vregs } 0#5 rv) 1#5 dv).readVReg64 0#5 = rv
      rw [readVReg64_setD_ne _ (by decide), readVReg64_setD_eq]
    have hr1 : s8.readVReg64 1#5 = dv := by
      show (setD (setD { s7 with vregs := s.vregs } 0#5 rv) 1#5 dv).readVReg64 1#5 = dv
      rw [readVReg64_setD_eq]
    simpa [s8, s9, s7, s6, s5, s4, s3, rdVal, f2, State.advancePC, State.orFpsr, setD, hr0, hr1, vreg_write_same] using this
  have st9 : HwS s9 s10 := by
    have hw : s9.mem.canWrite (s9.regs.read 14#5 + s9.regs.read 17#5) 8 = true := by
      simpa [s9, s8, s7, s6, s5, s4, s3, m1, off, p, ptrsOf, hrf2 14#5 (by decide) (by decide), hrf2_17] using canWrite_write64 (hmok.wrRD i hi)
    have := hwStep_of_fetch (s := s9) hrun (fetchMem_of_loaded hm1_l hf9 hd9) (by intro h; cases h)
    rw [exec_str_d_reg s9 1#5 (by decide) (by decide) hw] at this
    have hr1 : s9.readVReg64 1#5 = rdVal := by
      show (setD (setD { s8 with fpsr := f2, vregs := s.vregs } 0#5 rv) 1#5 rdVal).readVReg64 1#5 = rdVal
      rw [readVReg64_setD_eq]
    simpa [s9, s10, s8, s7, s6, s5, s4, s3, p, m2, ptrsOf, State.advancePC, State.setMem, hr1,
      hrf2 14#5 (by decide) (by decide), hrf2_17] using this
  have st10 : HwS s10 s11 := by
    have hr : s10.mem.canRead (s10.regs.read 15#5 + s10.regs.read 17#5) 8 = true := by
      simpa [s10, s9, s8, s7, s6, s5, s4, s3, m2, m1, off, p, ptrsOf, hrf2 15#5 (by decide) (by decide), hrf2_17] using
        canRead_write64 (canRead_write64 (hmok.rdU i hi))
    have := hwStep_of_fetch (s := s10) hrun (fetchMem_of_loaded hm2_l hf10 hd10) (by intro h; cases h)
    rw [exec_ldr_d_reg s10 1#5 (by decide) (by decide) hr] at this
    simpa [s10, s11, s9, s8, s7, s6, s5, s4, s3, p, uv, ptrsOf, State.advancePC, setD,
      hrf2 15#5 (by decide) (by decide), hrf2_17, vreg_write_same] using this
  have st11 : HwS s11 s12 := by
    have := hwStep_of_fetch (s := s11) hrun (fetchMem_of_loaded hm2_l hf11 hd11) (by intro h; cases h)
    rw [exec_fmul64 s11 0#5 0#5 1#5] at this
    have hr0 : s11.readVReg64 0#5 = rv := by
      show (setD (setD { s10 with vregs := s.vregs } 0#5 rv) 1#5 uv).readVReg64 0#5 = rv
      rw [readVReg64_setD_ne _ (by decide), readVReg64_setD_eq]
    have hr1 : s11.readVReg64 1#5 = uv := by
      show (setD (setD { s10 with vregs := s.vregs } 0#5 rv) 1#5 uv).readVReg64 1#5 = uv
      rw [readVReg64_setD_eq]
    simpa [s11, s12, s10, s9, s8, s7, s6, s5, s4, s3, ruVal, f3, State.advancePC, State.orFpsr, setD, hr0, hr1] using this
  have st12 : HwS s12 s13 := by
    have hw : s12.mem.canWrite (s12.regs.read 16#5 + s12.regs.read 17#5) 8 = true := by
      simpa [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, m2, m1, off, p, ptrsOf, hrf2 16#5 (by decide) (by decide), hrf2_17] using
        canWrite_write64 (canWrite_write64 (hmok.wrRU i hi))
    have := hwStep_of_fetch (s := s12) hrun (fetchMem_of_loaded hm2_l hf12 hd12) (by intro h; cases h)
    rw [exec_str_d_reg s12 0#5 (by decide) (by decide) hw] at this
    have hr0 : s12.readVReg64 0#5 = ruVal := by
      show (setD s11 0#5 ruVal).readVReg64 0#5 = ruVal
      rw [readVReg64_setD_eq]
    simpa [s12, s13, s11, s10, s9, s8, s7, s6, s5, s4, s3, p, m3, ptrsOf, State.advancePC, State.setMem, hr0,
      hrf2 16#5 (by decide) (by decide), hrf2_17] using this
  have st13 : HwS s13 s14 := by
    have := hwStep_of_fetch (s := s13) hrun (fetchMem_of_loaded hm3_l hf13 hd13) (by intro h; cases h)
    rw [exec_bCond] at this
    have hcond : ConditionHolds .HI ps = decide (i + 1 < n) := hi_iff_lt n (i + 1) (by omega) (by omega)
    simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, hcond, State.setPC, State.advancePC] at this
    by_cases hlt : i + 1 < n
    · simp only [hlt, decide_true, ↓reduceIte] at this
      simpa [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, hlt] using this
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at this
      simpa [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, hlt] using this
  have hvComm : ((s.vregs.write 0#5 (rv.zeroExtend 128)).write 1#5 (uv.zeroExtend 128)).write 0#5 (ruVal.zeroExtend 128) =
      (s.vregs.write 0#5 (ruVal.zeroExtend 128)).write 1#5 (uv.zeroExtend 128) := by
    apply VRegFile.ext; funext k
    by_cases hk1 : k = 1#5
    · subst hk1; simp [VRegFile.write]
    · by_cases hk0 : k = 0#5
      · subst hk0; simp [VRegFile.write]
      · simp [VRegFile.write, hk1, hk0]
  have hD0 : D.mem 0x19e32f8#64 := by simpa using hD 0 (by omega)
  refine ⟨ruVal.zeroExtend 128, uv.zeroExtend 128, f3, ps, ?_⟩
  have hst : Core.Steps HwS (InD D) s s14 :=
    .step ⟨hpc ▸ hD0, hrun⟩ st0
    (.step ⟨hD 1 (by omega), hrun⟩ st1
    (.step ⟨hD 2 (by omega), hrun⟩ st2
    (.step ⟨hD 3 (by omega), hrun⟩ st3
    (.step ⟨hD 4 (by omega), hrun⟩ st4
    (.step ⟨hD 5 (by omega), hrun⟩ st5
    (.step ⟨hD 6 (by omega), hrun⟩ st6
    (.step ⟨hD 7 (by omega), hrun⟩ st7
    (.step ⟨hD 8 (by omega), hrun⟩ st8
    (.step ⟨hD 9 (by omega), hrun⟩ st9
    (.step ⟨hD 10 (by omega), hrun⟩ st10
    (.step ⟨hD 11 (by omega), hrun⟩ st11
    (.step ⟨hD 12 (by omega), hrun⟩ st12
    (.step ⟨hD 13 (by omega), hrun⟩ st13 (.refl _))))))))))))))
  have hmemEq : m3 = tbMultScalarStep (ptrsOf s) s.mem i := rfl
  simpa [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, hvComm, hmemEq] using hst

/-- Full scalar loop execution from `i` to `n` (`k = n - i` iterations, `k ≥ 1`) reaches `0x19e3330`
    with `mem := tbMultScalarLoop (ptrsOf s) i k s.mem`! -/
theorem orig_scalar_loop_steps {D : Dom} {c : Code} {Z : Word → Prop} (hloop : HasOrigLoop c)
    (hD : ∀ k < 14, D.mem (0x19e32f8#64 + BitVec.ofNat 64 (4 * k))) :
    ∀ (k i n : Nat) (s : State),
      k ≥ 1 → i + k = n → n < 2 ^ 32 →
      s.pc = 0x19e32f8#64 → s.status = .Running →
      c.LoadedA s.mem →
      s.regs.read 8#5 = BitVec.ofNat 64 n →
      s.regs.read 9#5 = BitVec.ofNat 64 i →
      MemOk Z (ptrsOf s) (s.regs.read 19#5) n s.mem →
      ∃ r17 v0 v1 fpsr' ps',
        Core.Steps HwS (InD D) s
          { s with
            pc := 0x19e3330#64
            regs := (s.regs.write 17#5 r17).write 9#5 (BitVec.ofNat 64 n)
            vregs := (s.vregs.write 0#5 v0).write 1#5 v1
            pstate := ps'
            fpsr := fpsr'
            mem := tbMultScalarLoop (ptrsOf s) i k s.mem } := by
  intro k
  induction k with
  | zero => intro _ _ _ hk; omega
  | succ k ih =>
    intro i n s _ hik hn32 hpc hrun hl hx8 hx9 hmok
    obtain ⟨v0, v1, f', ps', st⟩ := orig_scalar_iter hloop hD hpc hrun hl hn32 (by omega) hx8 hx9 hmok
    cases k with
    | zero =>
      have hni : ¬ (i + 1 < n) := by omega
      have heq : i + 1 = n := by omega
      simp only [hni, heq] at st
      exact ⟨off8 i, v0, v1, f', ps', by simpa [tbMultScalarLoop] using st⟩
    | succ k' =>
      have hlt : i + 1 < n := by omega
      simp only [hlt, ↓reduceIte] at st
      let s' : State := { s with
        pc := 0x19e32f8#64
        regs := (s.regs.write 17#5 (off8 i)).write 9#5 (BitVec.ofNat 64 (i + 1))
        vregs := (s.vregs.write 0#5 v0).write 1#5 v1
        pstate := ps'
        fpsr := f'
        mem := tbMultScalarStep (ptrsOf s) s.mem i }
      have hptrs : ptrsOf s' = ptrsOf s := by
        simp [ptrsOf, s', read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 9#5),
          read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 17#5),
          read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 9#5),
          read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 17#5),
          read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 9#5),
          read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 17#5),
          read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 9#5),
          read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 17#5),
          read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 9#5),
          read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 17#5),
          read_write_ne _ (by decide : (14#5 : BitVec 5) ≠ 9#5),
          read_write_ne _ (by decide : (14#5 : BitVec 5) ≠ 17#5),
          read_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 9#5),
          read_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 17#5)]
      have hl' : c.LoadedA s'.mem := by
        dsimp only [s', tbMultScalarStep]
        exact loadedA_write64 (loadedA_write64 (loadedA_write64 hl (hmok.wrRL i (by omega)))
          (canWrite_write64 (hmok.wrRD i (by omega))))
          (canWrite_write64 (canWrite_write64 (hmok.wrRU i (by omega))))
      have hmok' : MemOk Z (ptrsOf s') (s'.regs.read 19#5) n s'.mem := by
        rw [hptrs]
        have h19 : s'.regs.read 19#5 = s.regs.read 19#5 := by
          simp [s', read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 9#5),
            read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 17#5)]
        rw [h19]
        dsimp only [s', tbMultScalarStep]
        exact memOk_write64 (memOk_write64 (memOk_write64 hmok _ _) _ _) _ _
      have hx8' : s'.regs.read 8#5 = BitVec.ofNat 64 n := by
        simp [s', read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5),
          read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 17#5), hx8]
      have hx9' : s'.regs.read 9#5 = BitVec.ofNat 64 (i + 1) := by simp [s']
      obtain ⟨r17'', v0'', v1'', f'', ps'', st2⟩ :=
        ih (i + 1) n s' (by omega) (by omega) hn32 rfl hrun hl' hx8' hx9' hmok'
      refine ⟨r17'', v0'', v1'', f'', ps'', ?_⟩
      have hrf : ((s'.regs.write 17#5 r17'').write 9#5 (BitVec.ofNat 64 n)) =
          ((s.regs.write 17#5 r17'').write 9#5 (BitVec.ofNat 64 n)) := by
        apply RegFile.ext; funext r
        by_cases h9 : r = 9#5
        · subst h9; simp [RegFile.write]
        · by_cases h17 : r = 17#5
          · subst h17; simp [RegFile.write, h9]
          · simp [s', RegFile.write, h9, h17]
      have hvf : ((s'.vregs.write 0#5 v0'').write 1#5 v1'') =
          ((s.vregs.write 0#5 v0'').write 1#5 v1'') := by
        apply VRegFile.ext; funext r
        by_cases hr1 : r = 1#5
        · subst hr1; simp [VRegFile.write]
        · by_cases hr0 : r = 0#5
          · subst hr0; simp [VRegFile.write, hr1]
          · simp [s', VRegFile.write, hr1, hr0]
      have hjoin := Core.Steps.trans st st2
      have hmem : tbMultScalarLoop (ptrsOf s') (i + 1) (k' + 1) s'.mem =
          tbMultScalarLoop (ptrsOf s) i (k' + 1 + 1) s.mem := by
        rw [hptrs]; rfl
      simpa [s', hrf, hvf, hmem] using hjoin

/-! ## 2. Exact Machine-Code Characterization of Placed NEON `.2d` Loop (`0x1f002e4..0x1f00314`) -/

/-- One 2-way NEON `.2d` iteration at `0x1f002e4..0x1f00314` executes exact `tbMultVecStep` on `HwS`! -/
theorem opt_vec_iter {Z : Word → Prop} {s : State} {n i pairs : Nat}
    (hpc : s.pc = 0x1f002e4#64) (hrun : s.status = .Running)
    (hl : tbMultOptCode.LoadedA s.mem)
    (hn32 : n < 2 ^ 32) (hi : i + 2 ≤ 2 * pairs) (hp : 2 * pairs ≤ n)
    (hx0 : s.regs.read 0#5 = off8 i)
    (hx1 : s.regs.read 1#5 = off8 (2 * pairs))
    (hmok : MemOk Z (ptrsOf s) (s.regs.read 19#5) n s.mem) :
    ∃ v0 v1 fpsr' ps',
      Core.Steps HwS (InD DR) s
        { s with
          pc := if i + 2 < 2 * pairs then 0x1f002e4#64 else 0x1f00318#64
          regs := s.regs.write 0#5 (off8 (i + 2))
          vregs := (s.vregs.write 0#5 v0).write 1#5 v1
          pstate := ps'
          fpsr := fpsr'
          mem := tbMultVecStep (ptrsOf s) s.mem i } := by
  let p := ptrsOf s
  let off := off8 i
  have h0 : (tbMultOptCode.fetch 0x1f002e4#64).bind Arm64.decode = some (.ldrSimd .Q128 0#5 (.RegOffset (.gpr 10#5) (.gpr 0#5) .UXTX 0)) := by rfl
  have h1 : (tbMultOptCode.fetch 0x1f002e8#64).bind Arm64.decode = some (.ldrSimd .Q128 1#5 (.RegOffset (.gpr 11#5) (.gpr 0#5) .UXTX 0)) := by rfl
  have h2 : (tbMultOptCode.fetch 0x1f002ec#64).bind Arm64.decode = some (.simdThreeSame true true 1#2 1#5 0b11011#5 0#5 1#5) := by rfl
  have h3 : (tbMultOptCode.fetch 0x1f002f0#64).bind Arm64.decode = some (.strSimd .Q128 1#5 (.RegOffset (.gpr 13#5) (.gpr 0#5) .UXTX 0)) := by rfl
  have h4 : (tbMultOptCode.fetch 0x1f002f4#64).bind Arm64.decode = some (.ldrSimd .Q128 1#5 (.RegOffset (.gpr 12#5) (.gpr 0#5) .UXTX 0)) := by rfl
  have h5 : (tbMultOptCode.fetch 0x1f002f8#64).bind Arm64.decode = some (.simdThreeSame true true 1#2 1#5 0b11011#5 0#5 1#5) := by rfl
  have h6 : (tbMultOptCode.fetch 0x1f002fc#64).bind Arm64.decode = some (.strSimd .Q128 1#5 (.RegOffset (.gpr 14#5) (.gpr 0#5) .UXTX 0)) := by rfl
  have h7 : (tbMultOptCode.fetch 0x1f00300#64).bind Arm64.decode = some (.ldrSimd .Q128 1#5 (.RegOffset (.gpr 15#5) (.gpr 0#5) .UXTX 0)) := by rfl
  have h8 : (tbMultOptCode.fetch 0x1f00304#64).bind Arm64.decode = some (.simdThreeSame true true 1#2 1#5 0b11011#5 0#5 0#5) := by rfl
  have h9 : (tbMultOptCode.fetch 0x1f00308#64).bind Arm64.decode = some (.strSimd .Q128 0#5 (.RegOffset (.gpr 16#5) (.gpr 0#5) .UXTX 0)) := by rfl
  have h10 : (tbMultOptCode.fetch 0x1f0030c#64).bind Arm64.decode = some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 16#12 false) := by rfl
  have h11 : (tbMultOptCode.fetch 0x1f00310#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 1#5) .LSL 0) := by rfl
  have h12 : (tbMultOptCode.fetch 0x1f00314#64).bind Arm64.decode = some (.bCond .CC (-48#64)) := by rfl
  obtain ⟨w0, hf0, hd0⟩ := Option.bind_eq_some_iff.mp h0
  obtain ⟨w1, hf1, hd1⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨w2, hf2, hd2⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨w3, hf3, hd3⟩ := Option.bind_eq_some_iff.mp h3
  obtain ⟨w4, hf4, hd4⟩ := Option.bind_eq_some_iff.mp h4
  obtain ⟨w5, hf5, hd5⟩ := Option.bind_eq_some_iff.mp h5
  obtain ⟨w6, hf6, hd6⟩ := Option.bind_eq_some_iff.mp h6
  obtain ⟨w7, hf7, hd7⟩ := Option.bind_eq_some_iff.mp h7
  obtain ⟨w8, hf8, hd8⟩ := Option.bind_eq_some_iff.mp h8
  obtain ⟨w9, hf9, hd9⟩ := Option.bind_eq_some_iff.mp h9
  obtain ⟨w10, hf10, hd10⟩ := Option.bind_eq_some_iff.mp h10
  obtain ⟨w11, hf11, hd11⟩ := Option.bind_eq_some_iff.mp h11
  obtain ⟨w12, hf12, hd12⟩ := Option.bind_eq_some_iff.mp h12
  have haddr : ∀ base : Word, (base + off8 i) + 8#64 = base + off8 (i + 1) := fun base => by
    apply BitVec.eq_of_toNat_eq; simp [off8, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hrR16 : s.mem.canRead (p.r + off) 16 = true :=
    canRead16_of_pair (hmok.rdR i (by omega)) (by rw [haddr]; exact hmok.rdR (i + 1) (by omega))
  have hrL16 : s.mem.canRead (p.l + off) 16 = true :=
    canRead16_of_pair (hmok.rdL i (by omega)) (by rw [haddr]; exact hmok.rdL (i + 1) (by omega))
  have hwRL16 : s.mem.canWrite (p.rl + off) 16 = true :=
    canWrite16_of_pair (hmok.wrRL i (by omega)) (by rw [haddr]; exact hmok.wrRL (i + 1) (by omega))
  have hrD16 : s.mem.canRead (p.d + off) 16 = true :=
    canRead16_of_pair (hmok.rdD i (by omega)) (by rw [haddr]; exact hmok.rdD (i + 1) (by omega))
  have hwRD16 : s.mem.canWrite (p.rd + off) 16 = true :=
    canWrite16_of_pair (hmok.wrRD i (by omega)) (by rw [haddr]; exact hmok.wrRD (i + 1) (by omega))
  have hrU16 : s.mem.canRead (p.u + off) 16 = true :=
    canRead16_of_pair (hmok.rdU i (by omega)) (by rw [haddr]; exact hmok.rdU (i + 1) (by omega))
  have hwRU16 : s.mem.canWrite (p.ru + off) 16 = true :=
    canWrite16_of_pair (hmok.wrRU i (by omega)) (by rw [haddr]; exact hmok.wrRU (i + 1) (by omega))
  let vr := s.mem.read128 (p.r + off)
  let vl := s.mem.read128 (p.l + off)
  let r1 := simdFpThreeSame true true 1#2 0b11011#5 vl vr vl
  let m1 := s.mem.write128 (p.rl + off) r1.1
  let vd := m1.read128 (p.d + off)
  let r2 := simdFpThreeSame true true 1#2 0b11011#5 vd vr vd
  let m2 := m1.write128 (p.rd + off) r2.1
  let vu := m2.read128 (p.u + off)
  let r3 := simdFpThreeSame true true 1#2 0b11011#5 vr vr vu
  let m3 := m2.write128 (p.ru + off) r3.1
  have hr1_eq : r1.1 = neonFmul2d vr vl := rfl
  have hr2_eq : r2.1 = neonFmul2d vr vd := rfl
  have hr3_eq : r3.1 = neonFmul2d vr vu := rfl
  have hm1_l : tbMultOptCode.LoadedA m1 := loadedA_write128 hl hwRL16
  have hm2_l : tbMultOptCode.LoadedA m2 := loadedA_write128 hm1_l (canWrite_write128 hwRD16)
  have hm3_l : tbMultOptCode.LoadedA m3 := loadedA_write128 hm2_l (canWrite_write128 (canWrite_write128 hwRU16))
  let f1 := s.fpsr ||| r1.2
  let f2 := f1 ||| r2.2
  let f3 := f2 ||| r3.2
  let ps := (AddWithCarry64 (off8 (i + 2)) (~~~(off8 (2 * pairs))) true).2
  let s1  : State := { s with pc := 0x1f002e8#64, vregs := s.vregs.write 0#5 vr }
  let s2  : State := { s1 with pc := 0x1f002ec#64, vregs := (s.vregs.write 0#5 vr).write 1#5 vl }
  let s3  : State := { s2 with pc := 0x1f002f0#64, vregs := (s.vregs.write 0#5 vr).write 1#5 r1.1, fpsr := f1 }
  let s4  : State := { s3 with pc := 0x1f002f4#64, mem := m1 }
  let s5  : State := { s4 with pc := 0x1f002f8#64, vregs := (s.vregs.write 0#5 vr).write 1#5 vd }
  let s6  : State := { s5 with pc := 0x1f002fc#64, vregs := (s.vregs.write 0#5 vr).write 1#5 r2.1, fpsr := f2 }
  let s7  : State := { s6 with pc := 0x1f00300#64, mem := m2 }
  let s8  : State := { s7 with pc := 0x1f00304#64, vregs := (s.vregs.write 0#5 vr).write 1#5 vu }
  let s9  : State := { s8 with pc := 0x1f00308#64, vregs := ((s.vregs.write 0#5 vr).write 1#5 vu).write 0#5 r3.1, fpsr := f3 }
  let s10 : State := { s9 with pc := 0x1f0030c#64, mem := m3 }
  let s11 : State := { s10 with pc := 0x1f00310#64, regs := s.regs.write 0#5 (off8 (i + 2)) }
  let s12 : State := { s11 with pc := 0x1f00314#64, pstate := ps }
  let s13 : State := { s12 with pc := if i + 2 < 2 * pairs then 0x1f002e4#64 else 0x1f00318#64 }
  have hadd16 : off + (16#12 : BitVec 12).zeroExtend 64 = off8 (i + 2) := by
    apply BitVec.eq_of_toNat_eq; simp [off, off8, BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have st0 : HwS s s1 := by
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hl (hpc ▸ hf0) hd0) (by intro h; cases h)
    rw [exec_ldr_q_reg s 0#5 (by decide) (by decide) (by simpa [p, ptrsOf, hx0, off] using hrR16)] at this
    simpa [s1, p, vr, ptrsOf, State.advancePC, setV, hpc, hx0, off] using this
  have st1 : HwS s1 s2 := by
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hl hf1 hd1) (by intro h; cases h)
    rw [exec_ldr_q_reg s1 1#5 (by decide) (by decide) (by simpa [s1, p, ptrsOf, hx0, off] using hrL16)] at this
    simpa [s1, s2, p, vl, ptrsOf, State.advancePC, setV, hx0, off] using this
  have st2 : HwS s2 s3 := by
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hl hf2 hd2) (by intro h; cases h)
    rw [exec_fmul_2d s2 1#5 0#5 1#5] at this
    have hv0 : s2.readVReg128 0#5 = vr := by
      show (setV (setV s 0#5 vr) 1#5 vl).readVReg128 0#5 = vr
      rw [readVReg128_setV_ne _ (by decide), readVReg128_setV_eq]
    have hv1 : s2.readVReg128 1#5 = vl := by
      show (setV (setV s 0#5 vr) 1#5 vl).readVReg128 1#5 = vl; rw [readVReg128_setV_eq]
    simpa [s2, s3, s1, r1, f1, State.advancePC, State.orFpsr, setV, hv0, hv1, vreg_write_same] using this
  have st3 : HwS s3 s4 := by
    have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hl hf3 hd3) (by intro h; cases h)
    rw [exec_str_q_reg s3 1#5 (by decide) (by decide) (by simpa [s3, s2, s1, p, ptrsOf, hx0, off] using hwRL16)] at this
    have hv1 : s3.readVReg128 1#5 = r1.1 := by
      show (setV (setV { s with fpsr := f1 } 0#5 vr) 1#5 r1.1).readVReg128 1#5 = r1.1; rw [readVReg128_setV_eq]
    simpa [s3, s4, s2, s1, p, m1, ptrsOf, State.advancePC, State.setMem, hv1, hx0, off] using this
  have st4 : HwS s4 s5 := by
    have := hwStep_of_fetch (s := s4) hrun (fetchMem_of_loaded hm1_l hf4 hd4) (by intro h; cases h)
    rw [exec_ldr_q_reg s4 1#5 (by decide) (by decide) (by simpa [s4, s3, s2, s1, p, ptrsOf, hx0, off] using canRead_write128 hrD16)] at this
    simpa [s4, s5, s3, s2, s1, p, vd, ptrsOf, State.advancePC, setV, hx0, off, vreg_write_same] using this
  have st5 : HwS s5 s6 := by
    have := hwStep_of_fetch (s := s5) hrun (fetchMem_of_loaded hm1_l hf5 hd5) (by intro h; cases h)
    rw [exec_fmul_2d s5 1#5 0#5 1#5] at this
    have hv0 : s5.readVReg128 0#5 = vr := by
      show (setV (setV { s4 with vregs := s.vregs } 0#5 vr) 1#5 vd).readVReg128 0#5 = vr
      rw [readVReg128_setV_ne _ (by decide), readVReg128_setV_eq]
    have hv1 : s5.readVReg128 1#5 = vd := by
      show (setV (setV { s4 with vregs := s.vregs } 0#5 vr) 1#5 vd).readVReg128 1#5 = vd; rw [readVReg128_setV_eq]
    simpa [s5, s6, s4, s3, s2, s1, r2, f2, State.advancePC, State.orFpsr, setV, hv0, hv1, vreg_write_same] using this
  have st6 : HwS s6 s7 := by
    have := hwStep_of_fetch (s := s6) hrun (fetchMem_of_loaded hm1_l hf6 hd6) (by intro h; cases h)
    rw [exec_str_q_reg s6 1#5 (by decide) (by decide) (by simpa [s6, s5, s4, s3, s2, s1, p, ptrsOf, hx0, off] using canWrite_write128 hwRD16)] at this
    have hv1 : s6.readVReg128 1#5 = r2.1 := by
      show (setV (setV { s5 with fpsr := f2, vregs := s.vregs } 0#5 vr) 1#5 r2.1).readVReg128 1#5 = r2.1; rw [readVReg128_setV_eq]
    simpa [s6, s7, s5, s4, s3, s2, s1, p, m2, ptrsOf, State.advancePC, State.setMem, hv1, hx0, off] using this
  have st7 : HwS s7 s8 := by
    have := hwStep_of_fetch (s := s7) hrun (fetchMem_of_loaded hm2_l hf7 hd7) (by intro h; cases h)
    rw [exec_ldr_q_reg s7 1#5 (by decide) (by decide) (by simpa [s7, s6, s5, s4, s3, s2, s1, p, ptrsOf, hx0, off] using canRead_write128 (canRead_write128 hrU16))] at this
    simpa [s7, s8, s6, s5, s4, s3, s2, s1, p, vu, ptrsOf, State.advancePC, setV, hx0, off, vreg_write_same] using this
  have st8 : HwS s8 s9 := by
    have := hwStep_of_fetch (s := s8) hrun (fetchMem_of_loaded hm2_l hf8 hd8) (by intro h; cases h)
    rw [exec_fmul_2d s8 0#5 0#5 1#5] at this
    have hv0 : s8.readVReg128 0#5 = vr := by
      show (setV (setV { s7 with vregs := s.vregs } 0#5 vr) 1#5 vu).readVReg128 0#5 = vr
      rw [readVReg128_setV_ne _ (by decide), readVReg128_setV_eq]
    have hv1 : s8.readVReg128 1#5 = vu := by
      show (setV (setV { s7 with vregs := s.vregs } 0#5 vr) 1#5 vu).readVReg128 1#5 = vu; rw [readVReg128_setV_eq]
    simpa [s8, s9, s7, s6, s5, s4, s3, s2, s1, r3, f3, State.advancePC, State.orFpsr, setV, hv0, hv1] using this
  have st9 : HwS s9 s10 := by
    have := hwStep_of_fetch (s := s9) hrun (fetchMem_of_loaded hm2_l hf9 hd9) (by intro h; cases h)
    rw [exec_str_q_reg s9 0#5 (by decide) (by decide) (by simpa [s9, s8, s7, s6, s5, s4, s3, s2, s1, p, ptrsOf, hx0, off] using canWrite_write128 (canWrite_write128 hwRU16))] at this
    have hv0 : s9.readVReg128 0#5 = r3.1 := by
      show (setV s8 0#5 r3.1).readVReg128 0#5 = r3.1; rw [readVReg128_setV_eq]
    simpa [s9, s10, s8, s7, s6, s5, s4, s3, s2, s1, p, m3, ptrsOf, State.advancePC, State.setMem, hv0, hx0, off] using this
  have st10 : HwS s10 s11 := by
    have := hwStep_of_fetch (s := s10) hrun (fetchMem_of_loaded hm3_l hf10 hd10) (by intro h; cases h)
    rw [exec_add_imm64 s10 (by decide) (by decide) 16#12] at this
    have hread0 : s10.regs.read 0#5 = off8 i := by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hx0]
    have hadd16' : off8 i + (16#12).zeroExtend 64 = off8 (i + 2) := by
      simpa using hadd16
    rw [hread0, hadd16'] at this
    simpa [s10, s11, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.advancePC, setR] using this
  have st11 : HwS s11 s12 := by
    have := hwStep_of_fetch (s := s11) hrun (fetchMem_of_loaded hm3_l hf11 hd11) (by intro h; cases h)
    rw [exec_cmp_reg s11 (by decide) (by decide)] at this
    simpa [s11, s12, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, ps, State.advancePC, State.setPState,
      read_write_eq, read_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 0#5), hx1] using this
  have st12 : HwS s12 s13 := by
    have := hwStep_of_fetch (s := s12) hrun (fetchMem_of_loaded hm3_l hf12 hd12) (by intro h; cases h)
    rw [exec_bCond] at this
    have hcond : ConditionHolds .CC ps = decide (i + 2 < 2 * pairs) := by
      have hlo := lo_iff_lt (8 * (i + 2)) (8 * (2 * pairs)) (by omega) (by omega)
      have hcmp : decide (8 * (i + 2) < 8 * (2 * pairs)) = decide (i + 2 < 2 * pairs) := by
        cases h : decide (i + 2 < 2 * pairs) <;> simp_all <;> omega
      simpa [ps, off8, hcmp] using hlo
    simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hcond, State.setPC, State.advancePC] at this
    by_cases hlt : i + 2 < 2 * pairs
    · simp only [hlt, decide_true, ↓reduceIte] at this
      simpa [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hlt] using this
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at this
      simpa [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hlt] using this
  have hvComm : ((s.vregs.write 0#5 vr).write 1#5 vu).write 0#5 r3.1 =
      (s.vregs.write 0#5 r3.1).write 1#5 vu := by
    apply VRegFile.ext; funext k
    by_cases hk1 : k = 1#5
    · subst hk1; simp [VRegFile.write]
    · by_cases hk0 : k = 0#5
      · subst hk0; simp [VRegFile.write]
      · simp [VRegFile.write, hk1, hk0]
  have hmemEq : m3 = tbMultVecStep (ptrsOf s) s.mem i := by
    simp only [m3, m2, m1, hr1_eq, hr2_eq, hr3_eq]; rfl
  refine ⟨r3.1, vu, f3, ps, ?_⟩
  have hst : Core.Steps HwS (InD DR) s s13 :=
    .step ⟨memDR_of 0x1f002e4#64 hpc (by decide), hrun⟩ st0
    (.step ⟨memDR_of 0x1f002e8#64 rfl (by decide), hrun⟩ st1
    (.step ⟨memDR_of 0x1f002ec#64 rfl (by decide), hrun⟩ st2
    (.step ⟨memDR_of 0x1f002f0#64 rfl (by decide), hrun⟩ st3
    (.step ⟨memDR_of 0x1f002f4#64 rfl (by decide), hrun⟩ st4
    (.step ⟨memDR_of 0x1f002f8#64 rfl (by decide), hrun⟩ st5
    (.step ⟨memDR_of 0x1f002fc#64 rfl (by decide), hrun⟩ st6
    (.step ⟨memDR_of 0x1f00300#64 rfl (by decide), hrun⟩ st7
    (.step ⟨memDR_of 0x1f00304#64 rfl (by decide), hrun⟩ st8
    (.step ⟨memDR_of 0x1f00308#64 rfl (by decide), hrun⟩ st9
    (.step ⟨memDR_of 0x1f0030c#64 rfl (by decide), hrun⟩ st10
    (.step ⟨memDR_of 0x1f00310#64 rfl (by decide), hrun⟩ st11
    (.step ⟨memDR_of 0x1f00314#64 rfl (by decide), hrun⟩ st12 (.refl _)))))))))))))
  simpa [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hvComm, hmemEq] using hst

/-- Full NEON vector loop induction (`pairs ≥ 1` iterations from `i = 0` to `2 * pairs`). -/
theorem opt_vec_loop_steps {Z : Word → Prop} :
    ∀ (rem i pairs n : Nat) (s : State),
      rem ≥ 1 → i + 2 * rem = 2 * pairs → 2 * pairs ≤ n → n < 2 ^ 32 →
      s.pc = 0x1f002e4#64 → s.status = .Running →
      tbMultOptCode.LoadedA s.mem →
      s.regs.read 0#5 = off8 i →
      s.regs.read 1#5 = off8 (2 * pairs) →
      MemOk Z (ptrsOf s) (s.regs.read 19#5) n s.mem →
      ∃ v0 v1 fpsr' ps',
        Core.Steps HwS (InD DR) s
          { s with
            pc := 0x1f00318#64
            regs := s.regs.write 0#5 (off8 (2 * pairs))
            vregs := (s.vregs.write 0#5 v0).write 1#5 v1
            pstate := ps'
            fpsr := fpsr'
            mem := tbMultVecLoop (ptrsOf s) i rem s.mem } := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h; omega
  | succ rem ih =>
    intro i pairs n s _ hrem hp hn32 hpc hrun hl hx0 hx1 hmok
    obtain ⟨v0, v1, f', ps', st⟩ := opt_vec_iter hpc hrun hl hn32 (by omega) hp hx0 hx1 hmok
    cases rem with
    | zero =>
      have hge : ¬ (i + 2 < 2 * pairs) := by omega
      have heq : i + 2 = 2 * pairs := by omega
      simp only [hge, heq] at st
      exact ⟨v0, v1, f', ps', by simpa [tbMultVecLoop] using st⟩
    | succ rem' =>
      have hlt : i + 2 < 2 * pairs := by omega
      simp only [hlt, ↓reduceIte] at st
      let s' : State := { s with
        pc := 0x1f002e4#64
        regs := s.regs.write 0#5 (off8 (i + 2))
        vregs := (s.vregs.write 0#5 v0).write 1#5 v1
        pstate := ps'
        fpsr := f'
        mem := tbMultVecStep (ptrsOf s) s.mem i }
      have hptrs : ptrsOf s' = ptrsOf s := by
        simp [ptrsOf, s', read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 0#5),
          read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 0#5),
          read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 0#5),
          read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 0#5),
          read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 0#5),
          read_write_ne _ (by decide : (14#5 : BitVec 5) ≠ 0#5),
          read_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 0#5)]
      have haddr : ∀ base : Word, (base + off8 i) + 8#64 = base + off8 (i + 1) := fun base => by
        apply BitVec.eq_of_toNat_eq; simp [off8, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hl' : tbMultOptCode.LoadedA s'.mem := by
        dsimp only [s', tbMultVecStep]
        have w1 : s.mem.canWrite ((ptrsOf s).rl + off8 i) 16 = true :=
          canWrite16_of_pair (hmok.wrRL i (by omega)) (by rw [haddr]; exact hmok.wrRL (i + 1) (by omega))
        have w2 : s.mem.canWrite ((ptrsOf s).rd + off8 i) 16 = true :=
          canWrite16_of_pair (hmok.wrRD i (by omega)) (by rw [haddr]; exact hmok.wrRD (i + 1) (by omega))
        have w3 : s.mem.canWrite ((ptrsOf s).ru + off8 i) 16 = true :=
          canWrite16_of_pair (hmok.wrRU i (by omega)) (by rw [haddr]; exact hmok.wrRU (i + 1) (by omega))
        exact loadedA_write128 (loadedA_write128 (loadedA_write128 hl w1) (canWrite_write128 w2))
          (canWrite_write128 (canWrite_write128 w3))
      have hmok' : MemOk Z (ptrsOf s') (s'.regs.read 19#5) n s'.mem := by
        rw [hptrs]
        have h19 : s'.regs.read 19#5 = s.regs.read 19#5 := by
          simp [s', read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 0#5)]
        rw [h19]
        dsimp only [s', tbMultVecStep]
        exact memOk_write128 (memOk_write128 (memOk_write128 hmok _ _) _ _) _ _
      have hx0' : s'.regs.read 0#5 = off8 (i + 2) := by simp [s']
      have hx1' : s'.regs.read 1#5 = off8 (2 * pairs) := by
        simp [s', read_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 0#5), hx1]
      obtain ⟨v0'', v1'', f'', ps'', st2⟩ :=
        ih (i + 2) pairs n s' (by omega) (by omega) hp hn32 rfl hrun hl' hx0' hx1' hmok'
      refine ⟨v0'', v1'', f'', ps'', ?_⟩
      have hrf : s'.regs.write 0#5 (off8 (2 * pairs)) = s.regs.write 0#5 (off8 (2 * pairs)) := by
        simp [s']
      have hvf : (s'.vregs.write 0#5 v0'').write 1#5 v1'' = (s.vregs.write 0#5 v0'').write 1#5 v1'' := by
        apply VRegFile.ext; funext r
        by_cases hr1 : r = 1#5
        · subst hr1; simp [VRegFile.write]
        · by_cases hr0 : r = 0#5
          · subst hr0; simp [VRegFile.write, hr1]
          · simp [s', VRegFile.write, hr1, hr0]
      have hmem : tbMultVecLoop (ptrsOf s') (i + 2) (rem' + 1) s'.mem =
          tbMultVecLoop (ptrsOf s) i (rem' + 1 + 1) s.mem := by
        rw [hptrs]; rfl
      simpa [s', hrf, hvf, hmem] using Core.Steps.trans st st2

/-! ## 3. Chaining the 15 `CHECK_DISJOINT` Guards (`0x1f000f8..0x1f002d8`) -/

/-- Helper to chain one `CHECK_DISJOINT` guard at `pc` with scratch `x0, x1` and length `x17`. -/
private theorem chain_disjoint {s : State} {pc : Word} {a b : BitVec 5}
    (ha : a ≠ 31#5) (hb : b ≠ 31#5)
    (ha0 : a ≠ 0#5) (ha1 : a ≠ 1#5) (hb0 : b ≠ 0#5) (hb1 : b ≠ 1#5)
    (hpc : s.pc = pc) (hrun : s.status = .Running) (hl : tbMultOptCode.LoadedA s.mem)
    (hD : ∀ k < 8, DR.mem (pc + BitVec.ofNat 64 (4 * k)))
    (hi0 : (tbMultOptCode.fetch pc).bind Arm64.decode = some (.addSubShift .W64 .ADDS (.gpr 0#5) (.gpr a) (.gpr 17#5) .LSL 0))
    (hi1 : (tbMultOptCode.fetch (pc + 4#64)).bind Arm64.decode = some (.bCond .CS (0x1f00324#64 - (pc + 4#64))))
    (hi2 : (tbMultOptCode.fetch (pc + 8#64)).bind Arm64.decode = some (.addSubShift .W64 .ADDS (.gpr 1#5) (.gpr b) (.gpr 17#5) .LSL 0))
    (hi3 : (tbMultOptCode.fetch (pc + 12#64)).bind Arm64.decode = some (.bCond .CS (0x1f00324#64 - (pc + 12#64))))
    (hi4 : (tbMultOptCode.fetch (pc + 16#64)).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr b) .LSL 0))
    (hi5 : (tbMultOptCode.fetch (pc + 20#64)).bind Arm64.decode = some (.bCond .LS 12#64))
    (hi6 : (tbMultOptCode.fetch (pc + 24#64)).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr a) .LSL 0))
    (hi7 : (tbMultOptCode.fetch (pc + 28#64)).bind Arm64.decode = some (.bCond .HI (0x1f00324#64 - (pc + 28#64)))) :
    ∃ v0 v1 ps,
      Core.Steps HwS (InD DR) s
        { s with
          pc := if checkDisjointPasses (s.regs.read a) (s.regs.read 17#5) (s.regs.read b) (s.regs.read 17#5)
                then pc + 32#64 else 0x1f00324#64
          pstate := ps
          regs := (s.regs.write 0#5 v0).write 1#5 v1 } := by
  have h := steps_check_disjoint (D := DR) (c := tbMultOptCode) (s := s) (pc := pc) (failPc := 0x1f00324#64)
    (a := a) (alen := 17#5) (b := b) (blen := 17#5) (t1 := 0#5) (t2 := 1#5)
    ha (by decide) hb (by decide) (by decide) (by decide)
    ⟨ha0.symm, by decide, hb0.symm, by decide, ha1.symm, by decide, hb1.symm, by decide, by decide⟩
    hpc hrun hl hD hi0 hi1 hi2 hi3 hi4 hi5 hi6 hi7
  obtain ⟨v0, v1, ps, hst⟩ := h
  refine ⟨v0, v1, ps, ?_⟩
  cases hchk : checkDisjointPasses (s.regs.read a) (s.regs.read 17#5) (s.regs.read b) (s.regs.read 17#5)
  · simp only [hchk, Bool.false_eq_true, ↓reduceIte] at hst ⊢; exact hst
  · simp only [hchk, ↓reduceIte] at hst ⊢; exact hst.2

private theorem collapse01 (rf : RegFile) (a1 b1 a2 b2 : Word) :
    (((rf.write 0#5 a1).write 1#5 b1).write 0#5 a2).write 1#5 b2 = (rf.write 0#5 a2).write 1#5 b2 := by
  apply RegFile.ext; funext r
  by_cases h1 : r = 1#5
  · subst h1; simp [RegFile.write]
  · by_cases h0 : r = 0#5
    · subst h0; simp [RegFile.write, h1]
    · simp [RegFile.write, h1, h0]

private theorem chain_guard_step {s : State} {prevCond : Bool} {pc : Word} {a b : BitVec 5} {len : Word}
    (ha : a ≠ 31#5) (hb : b ≠ 31#5) (ha0 : a ≠ 0#5) (ha1 : a ≠ 1#5) (hb0 : b ≠ 0#5) (hb1 : b ≠ 1#5)
    (hrun : s.status = .Running) (hl : tbMultOptCode.LoadedA s.mem)
    (hx17 : s.regs.read 17#5 = len)
    (hD : ∀ k < 8, DR.mem (pc + BitVec.ofNat 64 (4 * k)))
    (i0 : (tbMultOptCode.fetch pc).bind Arm64.decode = some (.addSubShift .W64 .ADDS (.gpr 0#5) (.gpr a) (.gpr 17#5) .LSL 0))
    (i1 : (tbMultOptCode.fetch (pc + 4#64)).bind Arm64.decode = some (.bCond .CS (0x1f00324#64 - (pc + 4#64))))
    (i2 : (tbMultOptCode.fetch (pc + 8#64)).bind Arm64.decode = some (.addSubShift .W64 .ADDS (.gpr 1#5) (.gpr b) (.gpr 17#5) .LSL 0))
    (i3 : (tbMultOptCode.fetch (pc + 12#64)).bind Arm64.decode = some (.bCond .CS (0x1f00324#64 - (pc + 12#64))))
    (i4 : (tbMultOptCode.fetch (pc + 16#64)).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr b) .LSL 0))
    (i5 : (tbMultOptCode.fetch (pc + 20#64)).bind Arm64.decode = some (.bCond .LS 12#64))
    (i6 : (tbMultOptCode.fetch (pc + 24#64)).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr a) .LSL 0))
    (i7 : (tbMultOptCode.fetch (pc + 28#64)).bind Arm64.decode = some (.bCond .HI (0x1f00324#64 - (pc + 28#64))))
    (hprev : ∃ v0 v1 ps, Core.Steps HwS (InD DR) s
      { s with pc := if prevCond then pc else 0x1f00324#64, pstate := ps, regs := (s.regs.write 0#5 v0).write 1#5 v1 }) :
    ∃ v0 v1 ps, Core.Steps HwS (InD DR) s
      { s with
        pc := if (prevCond && checkDisjointPasses (s.regs.read a) len (s.regs.read b) len) then pc + 32#64 else 0x1f00324#64
        pstate := ps
        regs := (s.regs.write 0#5 v0).write 1#5 v1 } := by
  obtain ⟨v0, v1, ps, st⟩ := hprev
  cases prevCond
  · exact ⟨v0, v1, ps, by simpa using st⟩
  · simp only [↓reduceIte, Bool.true_and] at st ⊢
    obtain ⟨v0', v1', ps', st'⟩ := chain_disjoint ha hb ha0 ha1 hb0 hb1 rfl hrun hl hD i0 i1 i2 i3 i4 i5 i6 i7
      (s := { s with pc := pc, pstate := ps, regs := (s.regs.write 0#5 v0).write 1#5 v1 })
    simp only [read_write_ne _ ha1, read_write_ne _ ha0, read_write_ne _ hb1, read_write_ne _ hb0,
      read_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 1#5),
      read_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 0#5), hx17] at st'
    exact ⟨v0', v1', ps', by simpa [collapse01] using Core.Steps.trans st st'⟩

/-- All 15 `CHECK_DISJOINT` blocks (`0x1f000f8..0x1f002d8`) either reach `0x1f002d8` iff
    `tbMultGuards (ptrsOf s) n = true`, or branch cleanly to `0x1f00324` (fallback)! -/
theorem opt_all_15_guards {s : State} {n : Nat}
    (hpc : s.pc = 0x1f000f8#64) (hrun : s.status = .Running)
    (hl : tbMultOptCode.LoadedA s.mem)
    (hx17 : s.regs.read 17#5 = BitVec.ofNat 64 (8 * n)) :
    ∃ v0 v1 ps,
      Core.Steps HwS (InD DR) s
        { s with
          pc := if tbMultGuards (ptrsOf s) n then 0x1f002d8#64 else 0x1f00324#64
          pstate := ps
          regs := (s.regs.write 0#5 v0).write 1#5 v1 } := by
  have hDR : ∀ pc : Word, (pc - 0x1f000e0#64).toNat + 32 ≤ 0x250 →
      ∀ k < 8, DR.mem (pc + BitVec.ofNat 64 (4 * k)) := by
    intro pc hpcB k hk
    unfold DR Machine.Dom.mem
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
    right
    have he : pc + BitVec.ofNat 64 (4 * k) - 0x1f000e0#64 = (pc - 0x1f000e0#64) + BitVec.ofNat 64 (4 * k) := by bv_decide
    rw [he, BitVec.toNat_add]
    have h4k : (BitVec.ofNat 64 (4 * k)).toNat = 4 * k := by simp; omega
    rw [h4k]
    have := Nat.mod_le ((pc - 0x1f000e0#64).toNat + 4 * k) (2 ^ 64)
    omega
  have g0 : ∃ v0 v1 ps, Core.Steps HwS (InD DR) s
      { s with pc := if true then 0x1f000f8#64 else 0x1f00324#64, pstate := ps, regs := (s.regs.write 0#5 v0).write 1#5 v1 } := by
    refine ⟨s.regs.read 0#5, s.regs.read 1#5, s.pstate, ?_⟩
    have hrf : (s.regs.write 0#5 (s.regs.read 0#5)).write 1#5 (s.regs.read 1#5) = s.regs := by
      apply RegFile.ext; funext r
      by_cases h1 : r = 1#5
      · subst h1; simp [RegFile.write, RegFile.read]
      · by_cases h0 : r = 0#5
        · subst h0; simp [RegFile.write, RegFile.read, h1]
        · simp [RegFile.write, h1, h0]
    have hs : { s with pc := 0x1f000f8#64, pstate := s.pstate, regs := (s.regs.write 0#5 (s.regs.read 0#5)).write 1#5 (s.regs.read 1#5) } = s := by
      cases s; simp only [hrf]; simp only at hpc; simp [hpc]
    simp only [↓reduceIte]
    rw [hs]
    exact Core.Steps.refl s
  have g1  := chain_guard_step (a := 13#5) (b := 10#5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrun hl hx17 (hDR _ (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl g0
  have g2  := chain_guard_step (a := 13#5) (b := 11#5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrun hl hx17 (hDR _ (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl g1
  have g3  := chain_guard_step (a := 13#5) (b := 12#5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrun hl hx17 (hDR _ (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl g2
  have g4  := chain_guard_step (a := 13#5) (b := 15#5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrun hl hx17 (hDR _ (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl g3
  have g5  := chain_guard_step (a := 13#5) (b := 14#5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrun hl hx17 (hDR _ (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl g4
  have g6  := chain_guard_step (a := 13#5) (b := 16#5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrun hl hx17 (hDR _ (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl g5
  have g7  := chain_guard_step (a := 14#5) (b := 10#5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrun hl hx17 (hDR _ (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl g6
  have g8  := chain_guard_step (a := 14#5) (b := 11#5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrun hl hx17 (hDR _ (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl g7
  have g9  := chain_guard_step (a := 14#5) (b := 12#5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrun hl hx17 (hDR _ (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl g8
  have g10 := chain_guard_step (a := 14#5) (b := 15#5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrun hl hx17 (hDR _ (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl g9
  have g11 := chain_guard_step (a := 14#5) (b := 16#5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrun hl hx17 (hDR _ (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl g10
  have g12 := chain_guard_step (a := 16#5) (b := 10#5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrun hl hx17 (hDR _ (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl g11
  have g13 := chain_guard_step (a := 16#5) (b := 11#5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrun hl hx17 (hDR _ (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl g12
  have g14 := chain_guard_step (a := 16#5) (b := 12#5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrun hl hx17 (hDR _ (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl g13
  have g15 := chain_guard_step (a := 16#5) (b := 15#5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrun hl hx17 (hDR _ (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl g14
  simpa [tbMultGuards, ptrsOf, Bool.true_and, Bool.and_assoc] using g15

/-! ## 4. Top-Level Entry Relation & Standard NoCompiler Equivalence Theorems -/

/-- Entry relation for `TripleBandLinearOp::mult` (`0x19e32f4`):
    - Both sides at `0x19e32f4`, running, identical GPRs/SP/VRegs, `x9 = 0`, `1 ≤ n < 2^32`.
    - Original image holds `tbMultOrigCode`; patched image holds `tbMultHookCode` + `tbMultOptCode`.
    - Memories agree outside code patch zone `Z`, with valid read/write permissions `MemOk`. -/
structure EntryRel (Z : Word → Prop) (l r : State) : Prop where
  pcL    : l.pc = 0x19e32f4#64
  pcR    : r.pc = 0x19e32f4#64
  liveL  : l.status = .Running
  liveR  : r.status = .Running
  regsEq : l.regs = r.regs
  spEq   : l.sp = r.sp
  memZ   : MemZ Z l.mem r.mem
  loadL  : tbMultOrigCode.LoadedA l.mem
  loadRH : tbMultHookCode.LoadedA r.mem
  loadRO : tbMultOptCode.LoadedA r.mem
  x9Zero : l.regs.read 9#5 = 0#64
  nPos   : 1 ≤ (l.regs.read 8#5).toNat
  nLt32  : (l.regs.read 8#5).toNat < 2 ^ 32
  memOkL : MemOk Z { ptrsOf l with ru := l.mem.read64 (l.regs.read 19#5 + 56#64) } (l.regs.read 19#5) (l.regs.read 8#5).toNat l.mem
  memOkR : MemOk Z { ptrsOf r with ru := r.mem.read64 (r.regs.read 19#5 + 56#64) } (r.regs.read 19#5) (r.regs.read 8#5).toNat r.mem

private theorem memZ_tbMultScalarStep {Z : Word → Prop} {p : MultPtrs} {x19 : Word} {n i : Nat}
    {m1 m2 : Memory} (hm : MemZ Z m1 m2) (hi : i < n) (hok : MemOk Z p x19 n m1) :
    MemZ Z (tbMultScalarStep p m1 i) (tbMultScalarStep p m2 i) := by
  dsimp only [tbMultScalarStep]
  have hr : m1.read64 (p.r + off8 i) = m2.read64 (p.r + off8 i) := hm.read64 (fun k hk => (hok.missZ i hi k hk).1)
  have hl : m1.read64 (p.l + off8 i) = m2.read64 (p.l + off8 i) := hm.read64 (fun k hk => (hok.missZ i hi k hk).2.1)
  let r1 := m1.read64 (p.r + off8 i)
  let m1a := m1.write64 (p.rl + off8 i) (fpMul64 r1 (m1.read64 (p.l + off8 i)))
  let m2a := m2.write64 (p.rl + off8 i) (fpMul64 (m2.read64 (p.r + off8 i)) (m2.read64 (p.l + off8 i)))
  have hma : MemZ Z m1a m2a := by
    show MemZ Z (m1.write64 _ _) (m2.write64 _ _); rw [← hr, ← hl]; exact hm.write64 _ _
  have hd : m1a.read64 (p.d + off8 i) = m2a.read64 (p.d + off8 i) :=
    hma.read64 (fun k hk => (hok.missZ i hi k hk).2.2.1)
  let m1b := m1a.write64 (p.rd + off8 i) (fpMul64 r1 (m1a.read64 (p.d + off8 i)))
  let m2b := m2a.write64 (p.rd + off8 i) (fpMul64 (m2.read64 (p.r + off8 i)) (m2a.read64 (p.d + off8 i)))
  have hmb : MemZ Z m1b m2b := by
    show MemZ Z (m1a.write64 _ _) (m2a.write64 _ _); rw [← hr, ← hd]; exact hma.write64 _ _
  have hu : m1b.read64 (p.u + off8 i) = m2b.read64 (p.u + off8 i) :=
    hmb.read64 (fun k hk => (hok.missZ i hi k hk).2.2.2)
  change MemZ Z (m1b.write64 (p.ru + off8 i) (fpMul64 (m1.read64 (p.r + off8 i)) (m1b.read64 (p.u + off8 i))))
    (m2b.write64 (p.ru + off8 i) (fpMul64 (m2.read64 (p.r + off8 i)) (m2b.read64 (p.u + off8 i))))
  rw [hr, hu]; exact hmb.write64 _ _

private theorem memZ_tbMultScalarLoop {Z : Word → Prop} {p : MultPtrs} {x19 : Word} {n : Nat} :
    ∀ (k i : Nat) (m1 m2 : Memory), i + k ≤ n → MemZ Z m1 m2 → MemOk Z p x19 n m1 →
      MemZ Z (tbMultScalarLoop p i k m1) (tbMultScalarLoop p i k m2) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hm _; exact hm
  | succ k ih =>
    intro i m1 m2 hik hm hok
    simp only [tbMultScalarLoop]
    apply ih (i + 1) _ _ (by omega) (memZ_tbMultScalarStep hm (by omega) hok)
    unfold tbMultScalarStep
    exact memOk_write64 (memOk_write64 (memOk_write64 hok _ _) _ _) _ _

private theorem dec_L0 : (tbMultOrigCode.fetch 0x19e32f4#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 19#5) 56#64)) := by rfl
private theorem dec_Rb : (tbMultHookCode.fetch 0x19e32f4#64).bind Arm64.decode = some (.b (0x1f000e0#64 - 0x19e32f4#64)) := by rfl
private theorem dec_Re0 : (tbMultOptCode.fetch 0x1f000e0#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 19#5) 56#64)) := by rfl
private theorem dec_Re4 : (tbMultOptCode.fetch 0x1f000e4#64).bind Arm64.decode = some (.addSubImm .W64 .SUBS .xzr (.gpr 8#5) 2#12 false) := by rfl
private theorem dec_Re8 : (tbMultOptCode.fetch 0x1f000e8#64).bind Arm64.decode = some (.bCond .CC (0x1f00324#64 - 0x1f000e8#64)) := by rfl
private theorem dec_Rec : (tbMultOptCode.fetch 0x1f000ec#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 17#5) (.gpr 8#5) 32 63) := by rfl
private theorem dec_Rf0 : (tbMultOptCode.fetch 0x1f000f0#64).bind Arm64.decode = some (.cbz .W64 true (.gpr 17#5) (0x1f00324#64 - 0x1f000f0#64)) := by rfl
private theorem dec_Rf4 : (tbMultOptCode.fetch 0x1f000f4#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 17#5) (.gpr 8#5) 61 60) := by rfl
private theorem dec_R2d8 : (tbMultOptCode.fetch 0x1f002d8#64).bind Arm64.decode = some (.logicalImm .W64 .AND (.gpr 1#5) (.gpr 8#5) 0xfffffffffffffffe#64) := by rfl
private theorem dec_R2dc : (tbMultOptCode.fetch 0x1f002dc#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 1#5) (.gpr 1#5) 61 60) := by rfl
private theorem dec_R2e0 : (tbMultOptCode.fetch 0x1f002e0#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr .xzr .LSL 0) := by rfl
private theorem dec_R318 : (tbMultOptCode.fetch 0x1f00318#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 0#5) 3 63) := by rfl
private theorem dec_R31c : (tbMultOptCode.fetch 0x1f0031c#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 9#5) (.gpr 8#5) .LSL 0) := by rfl
private theorem dec_R320 : (tbMultOptCode.fetch 0x1f00320#64).bind Arm64.decode = some (.bCond .CS (0x1f00328#64 - 0x1f00320#64)) := by rfl
private theorem dec_R324 : (tbMultOptCode.fetch 0x1f00324#64).bind Arm64.decode = some (.b (0x19e32f8#64 - 0x1f00324#64)) := by rfl
private theorem dec_R328 : (tbMultOptCode.fetch 0x1f00328#64).bind Arm64.decode = some (.b (0x19e3330#64 - 0x1f00328#64)) := by rfl

private theorem tbMult_DL_loop : ∀ k < 14, DL.mem (0x19e32f8#64 + BitVec.ofNat 64 (4 * k)) := by
  intro k hk; unfold DL Machine.Dom.mem
  simp only [List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq]
  have : (0x19e32f8#64 + BitVec.ofNat 64 (4 * k) - 0x19e32f4#64).toNat = 4 + 4 * k := by
    have hsub : 0x19e32f8#64 + BitVec.ofNat 64 (4 * k) - 0x19e32f4#64 = 4#64 + BitVec.ofNat 64 (4 * k) := by bv_decide
    rw [hsub, BitVec.toNat_add]; simp; omega
  omega

private theorem tbMult_DR_loop : ∀ k < 14, DR.mem (0x19e32f8#64 + BitVec.ofNat 64 (4 * k)) := by
  intro k hk; unfold DR Machine.Dom.mem
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
  left
  have hsub : 0x19e32f8#64 + BitVec.ofNat 64 (4 * k) - 0x19e32f4#64 = 4#64 + BitVec.ofNat 64 (4 * k) := by bv_decide
  rw [hsub, BitVec.toNat_add]; simp; omega

private theorem tbMult_vec_pres {Z : Word → Prop} {p : MultPtrs} {x19 : Word} {n : Nat}
    (c : Code) : ∀ (rem i : Nat) (m : Memory), i + 2 * rem ≤ n →
    c.LoadedA m → MemOk Z p x19 n m →
    c.LoadedA (tbMultVecLoop p i rem m) ∧ MemOk Z p x19 n (tbMultVecLoop p i rem m) := by
  intro rem
  induction rem with
  | zero => intro _ m _ hc hm; exact ⟨hc, hm⟩
  | succ rem ih =>
    intro i m hle hc hm
    simp only [tbMultVecLoop]
    have haddr : ∀ base : Word, (base + off8 i) + 8#64 = base + off8 (i + 1) := fun base => by
      apply BitVec.eq_of_toNat_eq; simp [off8, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have w1 : m.canWrite (p.rl + off8 i) 16 = true :=
      canWrite16_of_pair (hm.wrRL i (by omega)) (by rw [haddr]; exact hm.wrRL (i + 1) (by omega))
    have w2 : m.canWrite (p.rd + off8 i) 16 = true :=
      canWrite16_of_pair (hm.wrRD i (by omega)) (by rw [haddr]; exact hm.wrRD (i + 1) (by omega))
    have w3 : m.canWrite (p.ru + off8 i) 16 = true :=
      canWrite16_of_pair (hm.wrRU i (by omega)) (by rw [haddr]; exact hm.wrRU (i + 1) (by omega))
    apply ih (i + 2) _ (by omega)
    · unfold tbMultVecStep
      exact loadedA_write128 (loadedA_write128 (loadedA_write128 hc w1) (canWrite_write128 w2))
        (canWrite_write128 (canWrite_write128 w3))
    · unfold tbMultVecStep
      exact memOk_write128 (memOk_write128 (memOk_write128 hm _ _) _ _) _ _

private theorem tbMult_fast_branch {Z : Word → Prop} {l r f : State} {n : Nat} {p : MultPtrs}
    {r17L g0 g1 : Word} {v0L v1L : BitVec 128} {fL : BitVec 32} {psL gps : PState}
    (he : EntryRel Z l r)
    (hn : n = (l.regs.read 8#5).toNat) (hn2 : ¬ (n < 2))
    (hp : p = { ptrsOf l with ru := l.mem.read64 (l.regs.read 19#5 + 56#64) })
    (hruEq : l.mem.read64 (l.regs.read 19#5 + 56#64) = r.mem.read64 (r.regs.read 19#5 + 56#64))
    (hG : tbMultGuards p n = true)
    (hRunL_end : f = { l with
      pc := 0x19e3330#64
      regs := ((l.regs.write 16#5 (l.mem.read64 (l.regs.read 19#5 + 56#64))).write 17#5 r17L).write 9#5 (BitVec.ofNat 64 n)
      vregs := (l.vregs.write 0#5 v0L).write 1#5 v1L, pstate := psL, fpsr := fL
      mem := tbMultScalarLoop p 0 n l.mem })
    (r8 : State)
    (hr8 : r8 = { r with
      pc := 0x1f002d8#64
      pstate := gps
      regs := (((r.regs.write 16#5 (l.mem.read64 (l.regs.read 19#5 + 56#64))).write 17#5
        (BitVec.ofNat 64 (8 * n))).write 0#5 g0).write 1#5 g1 }) :
    ∃ g, Core.Run HwS (InD DR) r8 g ∧ ExitObs Z f g := by
  subst hr8
  have hnLt32 : n < 2 ^ 32 := hn ▸ he.nLt32
  have hnEq : (r.regs.read 8#5).toNat = n := by rw [hn, he.regsEq]
  have hx8R : r.regs.read 8#5 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [hnEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  obtain ⟨_, hf2d8, hd2d8⟩ := Option.bind_eq_some_iff.mp dec_R2d8
  obtain ⟨_, hf2dc, hd2dc⟩ := Option.bind_eq_some_iff.mp dec_R2dc
  obtain ⟨_, hf2e0, hd2e0⟩ := Option.bind_eq_some_iff.mp dec_R2e0
  obtain ⟨_, hf318, hd318⟩ := Option.bind_eq_some_iff.mp dec_R318
  obtain ⟨_, hf31c, hd31c⟩ := Option.bind_eq_some_iff.mp dec_R31c
  obtain ⟨_, hf320, hd320⟩ := Option.bind_eq_some_iff.mp dec_R320
  obtain ⟨_, hfR324, hdR324⟩ := Option.bind_eq_some_iff.mp dec_R324
  obtain ⟨_, hfR328, hdR328⟩ := Option.bind_eq_some_iff.mp dec_R328
  let ru := l.mem.read64 (l.regs.read 19#5 + 56#64)
  let rf7 := (r.regs.write 16#5 ru).write 17#5 (BitVec.ofNat 64 (8 * n))
  let r8  : State := { r with pc := 0x1f002d8#64, pstate := gps, regs := (rf7.write 0#5 g0).write 1#5 g1 }
  let r9  : State := { r with pc := 0x1f002dc#64, pstate := gps, regs := (rf7.write 0#5 g0).write 1#5 (BitVec.ofNat 64 (2 * (n / 2))) }
  let r10 : State := { r with pc := 0x1f002e0#64, pstate := gps, regs := (rf7.write 0#5 g0).write 1#5 (off8 (2 * (n / 2))) }
  let r11 : State := { r with pc := 0x1f002e4#64, pstate := gps, regs := ((rf7.write 0#5 g0).write 1#5 (off8 (2 * (n / 2)))).write 0#5 0#64 }
  have hand2 := and_neg2_eq n hnLt32
  have st2d8 : HwS r8 r9 := by
    have := hwStep_of_fetch (s := r8) he.liveR (fetchMem_of_loaded he.loadRO hf2d8 hd2d8) (by intro h; cases h)
    rw [exec_and_imm64 r8 (by decide) (by decide) 0xfffffffffffffffe#64] at this
    simpa [r8, r9, rf7, State.advancePC, setR,
      read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5),
      read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5),
      read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 17#5),
      read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5), hx8R, hand2, reg_write_same] using this
  have st2dc : HwS r9 r10 := by
    have := hwStep_of_fetch (s := r9) he.liveR (fetchMem_of_loaded he.loadRO hf2dc hd2dc) (by intro h; cases h)
    rw [exec_lsl3_64 r9 (by decide) (by decide)] at this
    simpa [r9, r10, State.advancePC, setR, read_write_eq, ofNat_lsl3, reg_write_same] using this
  have st2e0 : HwS r10 r11 := by
    have := hwStep_of_fetch (s := r10) he.liveR (fetchMem_of_loaded he.loadRO hf2e0 hd2e0) (by intro h; cases h)
    rw [exec_movz64_reg r10 (by decide)] at this
    simpa [r10, r11, State.advancePC, setR] using this
  have hptrsR11 : ptrsOf r11 = p := by
    rw [hp]; unfold ptrsOf
    simp [r11, rf7, ru, he.regsEq,
      read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 1#5),
      read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 17#5), read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 16#5),
      read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 1#5),
      read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 17#5), read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 16#5),
      read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 1#5),
      read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 17#5), read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 16#5),
      read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 1#5),
      read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 17#5), read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 16#5),
      read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 1#5),
      read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 17#5), read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 16#5),
      read_write_ne _ (by decide : (14#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (14#5 : BitVec 5) ≠ 1#5),
      read_write_ne _ (by decide : (14#5 : BitVec 5) ≠ 17#5), read_write_ne _ (by decide : (14#5 : BitVec 5) ≠ 16#5),
      read_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 0#5), read_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 1#5),
      read_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 17#5)]
  have hprR : p = { ptrsOf r with ru := r.mem.read64 (r.regs.read 19#5 + 56#64) } := by
    rw [hp]; simp [ptrsOf, ← he.regsEq, hruEq]
  have hmemOkR_n : MemOk Z p (r.regs.read 19#5) n r.mem := by
    rw [hprR, ← hnEq]; exact he.memOkR
  have hmemOkL_n : MemOk Z p (l.regs.read 19#5) n l.mem := by
    rw [hp, hn]; exact he.memOkL
  have hmokR11 : MemOk Z (ptrsOf r11) (r11.regs.read 19#5) n r11.mem := by
    rw [hptrsR11]
    have h19 : r11.regs.read 19#5 = r.regs.read 19#5 := by
      simp [r11, rf7, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 0#5),
        read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 1#5),
        read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 17#5),
        read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 16#5)]
    rw [h19]; exact hmemOkR_n
  obtain ⟨v0V, v1V, fV, psV, stVec⟩ := opt_vec_loop_steps (n / 2) 0 (n / 2) n r11
    (by omega) (by omega) (by omega) hnLt32 rfl he.liveR he.loadRO
    (by simp [r11, off8]) (by simp [r11, read_write_ne _ (by decide : (1#5 : BitVec 5) ≠ 0#5)]) hmokR11
  rw [hptrsR11] at stVec
  have hVecRO := (tbMult_vec_pres tbMultOptCode (n / 2) 0 r.mem (by omega) he.loadRO hmemOkR_n).1
  have hVecRH := (tbMult_vec_pres tbMultHookCode (n / 2) 0 r.mem (by omega) he.loadRH hmemOkR_n).1
  have hVecOk := (tbMult_vec_pres tbMultOptCode (n / 2) 0 r.mem (by omega) he.loadRO hmemOkR_n).2
  let mVec := tbMultVecLoop p 0 (n / 2) r.mem
  let vrV := (r.vregs.write 0#5 v0V).write 1#5 v1V
  let rf12 := r11.regs.write 0#5 (off8 (2 * (n / 2)))
  let rf13 := rf12.write 9#5 (BitVec.ofNat 64 (2 * (n / 2)))
  let r12 : State := { r with pc := 0x1f00318#64, regs := rf12, vregs := vrV, pstate := psV, fpsr := fV, mem := mVec }
  let r13 : State := { r with pc := 0x1f0031c#64, regs := rf13, vregs := vrV, pstate := psV, fpsr := fV, mem := mVec }
  let psEnd := (AddWithCarry64 (BitVec.ofNat 64 (2 * (n / 2))) (~~~(BitVec.ofNat 64 n)) true).2
  let r14 : State := { r with pc := 0x1f00320#64, regs := rf13, vregs := vrV, pstate := psEnd, fpsr := fV, mem := mVec }
  have hlsr3 : (off8 (2 * (n / 2))) >>> 3 = BitVec.ofNat 64 (2 * (n / 2)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [off8, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have st318 : HwS r12 r13 := by
    have := hwStep_of_fetch (s := r12) he.liveR (fetchMem_of_loaded hVecRO hf318 hd318) (by intro h; cases h)
    rw [exec_lsr3_64 r12 (by decide) (by decide)] at this
    simpa [r12, r13, rf12, rf13, State.advancePC, setR, read_write_eq, hlsr3] using this
  have st31c : HwS r13 r14 := by
    have := hwStep_of_fetch (s := r13) he.liveR (fetchMem_of_loaded hVecRO hf31c hd31c) (by intro h; cases h)
    rw [exec_cmp_reg r13 (by decide) (by decide)] at this
    simpa [r13, r14, rf13, rf12, r11, rf7, psEnd, State.advancePC, State.setPState, read_write_eq,
      read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5),
      read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5),
      read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5),
      read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 17#5),
      read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5), hx8R] using this
  have hhs : ConditionHolds .CS psEnd = decide (n ≤ 2 * (n / 2)) := hs_iff_ge (2 * (n / 2)) n (by omega) (by omega)
  have hExact := tbMult_full_equiv p n r.mem
  have hCondTrue : (n >= 2 && n < 2 ^ 32 && tbMultGuards p n) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega, hnLt32⟩, hG⟩
  unfold tbMultOpt at hExact
  simp only [hCondTrue, ↓reduceIte] at hExact
  have stAllVec : Core.Steps HwS (InD DR) r8 r14 :=
    .step ⟨memDR_of 0x1f002d8#64 rfl (by decide), he.liveR⟩ st2d8
    (.step ⟨memDR_of 0x1f002dc#64 rfl (by decide), he.liveR⟩ st2dc
    (.step ⟨memDR_of 0x1f002e0#64 rfl (by decide), he.liveR⟩ st2e0
    (Core.Steps.trans stVec
      (.step ⟨memDR_of 0x1f00318#64 rfl (by decide), he.liveR⟩ st318
      (.step ⟨memDR_of 0x1f0031c#64 rfl (by decide), he.liveR⟩ st31c (.refl _))))))
  by_cases hEven : n % 2 = 0
  · have hle : n ≤ 2 * (n / 2) := by omega
    have hmod : (n % 2 == 1) = false := by simp [hEven]
    simp only [hmod, Bool.false_eq_true, ↓reduceIte] at hExact
    let r15 : State := { r with pc := 0x1f00328#64, regs := rf13, vregs := vrV, pstate := psEnd, fpsr := fV, mem := mVec }
    let r16 : State := { r with pc := 0x19e3330#64, regs := rf13, vregs := vrV, pstate := psEnd, fpsr := fV, mem := mVec }
    have st320 : HwS r14 r15 := by
      have := hwStep_of_fetch (s := r14) he.liveR (fetchMem_of_loaded hVecRO hf320 hd320) (by intro h; cases h)
      rw [exec_bCond] at this; simpa [r14, r15, hhs, hle, State.setPC] using this
    have st328 : HwS r15 r16 :=
      hwStep_b_to (s := r15) (target := 0x19e3330#64) he.liveR (fetchMem_of_loaded hVecRO hfR328 hdR328)
    refine ⟨r16, steps_trans_run stAllVec (.step ⟨memDR_of 0x1f00320#64 rfl (by decide), he.liveR⟩ st320
      (.step ⟨memDR_of 0x1f00328#64 rfl (by decide), he.liveR⟩ st328 (.done (fun h => absurd h.1 (by show ¬ DR.mem 0x19e3330#64; decide))))), ?_⟩
    rw [hRunL_end]
    have hmZ : MemZ Z (tbMultScalarLoop p 0 n l.mem) mVec := by
      have := memZ_tbMultScalarLoop n 0 l.mem r.mem (by omega) he.memZ hmemOkL_n
      rwa [← hExact] at this
    refine ⟨rfl, rfl, he.liveL, he.liveR, he.spEq, hmZ, ?_⟩
    intro j hj
    have hj9 : j ≠ 9#5 := by intro h; subst h; simp at hj
    have hj17 : j ≠ 17#5 := by intro h; subst h; simp at hj
    have hj16 : j ≠ 16#5 := by intro h; subst h; simp at hj
    have hj0 : j ≠ 0#5 := by intro h; subst h; simp at hj
    have hj1 : j ≠ 1#5 := by intro h; subst h; simp at hj
    simp [r16, rf13, rf12, r11, rf7,
      read_write_ne _ hj9, read_write_ne _ hj17, read_write_ne _ hj16,
      read_write_ne _ hj0, read_write_ne _ hj1, he.regsEq]
  · have hnle : ¬ (n ≤ 2 * (n / 2)) := by omega
    have hmod : (n % 2 == 1) = true := by
      have h1 : n % 2 = 1 := by omega
      rw [h1]; rfl
    simp only [hmod, ↓reduceIte] at hExact
    let r15 : State := { r with pc := 0x1f00324#64, regs := rf13, vregs := vrV, pstate := psEnd, fpsr := fV, mem := mVec }
    let r16 : State := { r with pc := 0x19e32f8#64, regs := rf13, vregs := vrV, pstate := psEnd, fpsr := fV, mem := mVec }
    have st320 : HwS r14 r15 := by
      have := hwStep_of_fetch (s := r14) he.liveR (fetchMem_of_loaded hVecRO hf320 hd320) (by intro h; cases h)
      rw [exec_bCond] at this; simpa [r14, r15, hhs, hnle, State.advancePC] using this
    have st324 : HwS r15 r16 :=
      hwStep_b_to (s := r15) (target := 0x19e32f8#64) he.liveR (fetchMem_of_loaded hVecRO hfR324 hdR324)
    have hptrsR16 : ptrsOf r16 = p := by
      rw [← hptrsR11]; unfold ptrsOf
      simp [r16, rf13, rf12,
        read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 9#5), read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 0#5),
        read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 9#5), read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 0#5),
        read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 9#5), read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 0#5),
        read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 9#5), read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 0#5),
        read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 9#5), read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 0#5),
        read_write_ne _ (by decide : (14#5 : BitVec 5) ≠ 9#5), read_write_ne _ (by decide : (14#5 : BitVec 5) ≠ 0#5),
        read_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 9#5), read_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 0#5)]
    obtain ⟨r17T, v0T, v1T, fT, psT, stTail⟩ := orig_scalar_loop_steps (D := DR) hookCode_hasLoop tbMult_DR_loop
      1 (2 * (n / 2)) n r16 (by omega) (by omega) hnLt32 rfl he.liveR hVecRH
      (by simp [r16, rf13, rf12, r11, rf7,
            read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5),
            read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5),
            read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 1#5),
            read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 17#5),
            read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5), hx8R])
      (by simp [r16, rf13])
      (by
        rw [hptrsR16]
        have h19 : r16.regs.read 19#5 = r.regs.read 19#5 := by
          simp [r16, rf13, rf12, r11, rf7,
            read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 9#5),
            read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 0#5),
            read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 1#5),
            read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 17#5),
            read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 16#5)]
        rw [h19]; exact hVecOk)
    refine ⟨_, steps_trans_run stAllVec (.step ⟨memDR_of 0x1f00320#64 rfl (by decide), he.liveR⟩ st320
      (.step ⟨memDR_of 0x1f00324#64 rfl (by decide), he.liveR⟩ st324
        (steps_trans_run stTail (.done (fun h => absurd h.1 (by show ¬ DR.mem 0x19e3330#64; decide)))))), ?_⟩
    rw [hRunL_end, hptrsR16]
    have hmZ : MemZ Z (tbMultScalarLoop p 0 n l.mem) (tbMultScalarLoop p (2 * (n / 2)) 1 mVec) := by
      have := memZ_tbMultScalarLoop n 0 l.mem r.mem (by omega) he.memZ hmemOkL_n
      simpa [tbMultScalarLoop, mVec, hExact] using this
    refine ⟨rfl, rfl, he.liveL, he.liveR, he.spEq, hmZ, ?_⟩
    intro j hj
    have hj9 : j ≠ 9#5 := by intro h; subst h; simp at hj
    have hj17 : j ≠ 17#5 := by intro h; subst h; simp at hj
    have hj16 : j ≠ 16#5 := by intro h; subst h; simp at hj
    have hj0 : j ≠ 0#5 := by intro h; subst h; simp at hj
    have hj1 : j ≠ 1#5 := by intro h; subst h; simp at hj
    simp [r16, rf13, rf12, r11, rf7,
      read_write_ne _ hj9, read_write_ne _ hj17, read_write_ne _ hj16,
      read_write_ne _ hj0, read_write_ne _ hj1, he.regsEq]

/-- **Core Run-Matching Theorem** directly on `NoCompiler.ISA.AArch64.HwStep` (`HwS`):
    connects decoded `tbMultOrigCode` execution and decoded `tbMultHookCode + tbMultOptCode`
    execution (hook + `ldr x16` + size/bound checks + all 15 `CHECK_DISJOINT` guards +
    2-way NEON `.2d` loop + odd scalar tail + full fallback) to `Stencils.tbMult_full_equiv`! -/
theorem tbMult_match_run {Z : Word → Prop} (l r f : State) (he : EntryRel Z l r)
    (runL : Core.Run HwS (InD DL) l f) :
    ∃ g, Core.Run HwS (InD DR) r g ∧ ExitObs Z f g := by
  let n := (l.regs.read 8#5).toNat
  have hnEq : (r.regs.read 8#5).toNat = n := by simp [n, he.regsEq]
  have hx8L : l.regs.read 8#5 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq; simp [n]
  have hx8R : r.regs.read 8#5 = BitVec.ofNat 64 n := by rw [← he.regsEq, hx8L]
  have hruEq : l.mem.read64 (l.regs.read 19#5 + 56#64) = r.mem.read64 (r.regs.read 19#5 + 56#64) := by
    rw [← he.regsEq]; exact he.memZ.read64 he.memOkL.hdrMissZ
  let ru := l.mem.read64 (l.regs.read 19#5 + 56#64)
  let p : MultPtrs := { ptrsOf l with ru := ru }
  obtain ⟨_, hfL0, hdL0⟩ := Option.bind_eq_some_iff.mp dec_L0
  let l1 : State := { l with pc := 0x19e32f8#64, regs := l.regs.write 16#5 ru }
  have stL0 : HwS l l1 := by
    have := hwStep_of_fetch (s := l) he.liveL (fetchMem_of_loaded he.loadL (he.pcL ▸ hfL0) hdL0) (by intro h; cases h)
    rw [exec_ldr64_off l (by decide) (by decide) 56#64 he.memOkL.hdrRead] at this
    simpa [l1, ru, State.advancePC, setR, he.pcL] using this
  have hptrsL1 : ptrsOf l1 = p := by
    simp [ptrsOf, p, l1, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 16#5),
      read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 16#5),
      read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 16#5),
      read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 16#5),
      read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 16#5),
      read_write_ne _ (by decide : (14#5 : BitVec 5) ≠ 16#5), read_write_eq]
  obtain ⟨r17L, v0L, v1L, fL, psL, stLloop⟩ := orig_scalar_loop_steps (D := DL) origCode_hasLoop tbMult_DL_loop
    n 0 n l1 he.nPos (by omega) he.nLt32 rfl he.liveL he.loadL
    (by simp [l1, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5), hx8L])
    (by simp [l1, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 16#5), he.x9Zero])
    (by rw [hptrsL1]; simpa [l1, p, ru, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 16#5)] using he.memOkL)
  have hRunL_end : f = { l1 with
      pc := 0x19e3330#64
      regs := (l1.regs.write 17#5 r17L).write 9#5 (BitVec.ofNat 64 n)
      vregs := (l1.vregs.write 0#5 v0L).write 1#5 v1L
      pstate := psL, fpsr := fL, mem := tbMultScalarLoop p 0 n l.mem } := by
    have hfull := Core.Steps.step ⟨memDL_of 0x19e32f4#64 he.pcL (by decide), he.liveL⟩ stL0 stLloop
    have rRest := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) hfull runL
    have heq := run_end_of_not_mem rRest (by show ¬ DL.mem 0x19e3330#64; decide)
    simpa [l1, hptrsL1] using heq
  obtain ⟨_, hfRb, hdRb⟩ := Option.bind_eq_some_iff.mp dec_Rb
  obtain ⟨_, hfRe0, hdRe0⟩ := Option.bind_eq_some_iff.mp dec_Re0
  obtain ⟨_, hfRe4, hdRe4⟩ := Option.bind_eq_some_iff.mp dec_Re4
  obtain ⟨_, hfRe8, hdRe8⟩ := Option.bind_eq_some_iff.mp dec_Re8
  obtain ⟨_, hfRec, hdRec⟩ := Option.bind_eq_some_iff.mp dec_Rec
  obtain ⟨_, hfRf0, hdRf0⟩ := Option.bind_eq_some_iff.mp dec_Rf0
  obtain ⟨_, hfRf4, hdRf4⟩ := Option.bind_eq_some_iff.mp dec_Rf4
  obtain ⟨_, hfR324, hdR324⟩ := Option.bind_eq_some_iff.mp dec_R324
  let r1 : State := { r with pc := 0x1f000e0#64 }
  let r2 : State := { r with pc := 0x1f000e4#64, regs := r.regs.write 16#5 ru }
  let ps2 := (AddWithCarry64 (BitVec.ofNat 64 n) (~~~(BitVec.ofNat 64 2)) true).2
  let r3 : State := { r with pc := 0x1f000e8#64, regs := r.regs.write 16#5 ru, pstate := ps2 }
  have stRb : HwS r r1 :=
    hwStep_b_to (s := r) (target := 0x1f000e0#64) he.liveR (by rw [he.pcR]; exact fetchMem_of_loaded he.loadRH hfRb hdRb)
  have stRe0 : HwS r1 r2 := by
    have := hwStep_of_fetch (s := r1) he.liveR (fetchMem_of_loaded he.loadRO hfRe0 hdRe0) (by intro h; cases h)
    rw [exec_ldr64_off r1 (by decide) (by decide) 56#64 he.memOkR.hdrRead] at this
    simpa [r1, r2, ru, hruEq, State.advancePC, setR] using this
  have stRe4 : HwS r2 r3 := by
    have := hwStep_of_fetch (s := r2) he.liveR (fetchMem_of_loaded he.loadRO hfRe4 hdRe4) (by intro h; cases h)
    rw [exec_cmp_imm64 r2 (by decide) 2#12] at this
    simpa [r2, r3, ps2, State.advancePC, State.setPState, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5), hx8R] using this
  have hptrsR2 : ptrsOf r2 = p := by
    simp [ptrsOf, p, r2, he.regsEq, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 16#5),
      read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 16#5),
      read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 16#5),
      read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 16#5),
      read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 16#5),
      read_write_ne _ (by decide : (14#5 : BitVec 5) ≠ 16#5), read_write_eq]
  have finish_from_fb : ∀ (rf : RegFile) (ps' : PState),
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 17#5 → rf.read j = r2.regs.read j) →
      ∃ g, Core.Run HwS (InD DR) { r with pc := 0x1f00324#64, regs := rf, pstate := ps' } g ∧ ExitObs Z f g := by
    intro rf ps' hrf
    let u0 : State := { r with pc := 0x1f00324#64, regs := rf, pstate := ps' }
    let u1 : State := { r with pc := 0x19e32f8#64, regs := rf, pstate := ps' }
    have stFb : HwS u0 u1 :=
      hwStep_b_to (s := u0) (target := 0x19e32f8#64) he.liveR (fetchMem_of_loaded he.loadRO hfR324 hdR324)
    have hptrsU : ptrsOf u1 = p := by
      rw [← hptrsR2]; unfold ptrsOf
      simp [u1, hrf 10#5 (by decide) (by decide) (by decide), hrf 11#5 (by decide) (by decide) (by decide),
        hrf 12#5 (by decide) (by decide) (by decide), hrf 15#5 (by decide) (by decide) (by decide),
        hrf 13#5 (by decide) (by decide) (by decide), hrf 14#5 (by decide) (by decide) (by decide),
        hrf 16#5 (by decide) (by decide) (by decide)]
    obtain ⟨r17R, v0R, v1R, fR, psR, stLoopR⟩ := orig_scalar_loop_steps (D := DR) hookCode_hasLoop tbMult_DR_loop
      n 0 n u1 he.nPos (by omega) he.nLt32 rfl he.liveR he.loadRH
      (by simp [u1, hrf 8#5 (by decide) (by decide) (by decide), r2, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5), hx8R])
      (by simp [u1, hrf 9#5 (by decide) (by decide) (by decide), r2, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 16#5), ← he.regsEq, he.x9Zero])
      (by
        rw [hptrsU]
        have h19 : u1.regs.read 19#5 = r.regs.read 19#5 := by
          simp [u1, hrf 19#5 (by decide) (by decide) (by decide), r2, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 16#5)]
        rw [h19]
        have hpr : p = { ptrsOf r with ru := r.mem.read64 (r.regs.read 19#5 + 56#64) } := by
          simp [p, ptrsOf, he.regsEq, ru, hruEq]
        rw [hpr, ← hnEq]; exact he.memOkR)
    refine ⟨_, .step ⟨memDR_of 0x1f00324#64 rfl (by decide), he.liveR⟩ stFb
      (steps_trans_run stLoopR (.done (fun h => absurd h.1 (by show ¬ DR.mem 0x19e3330#64; decide)))), ?_⟩
    rw [hRunL_end, hptrsU]
    refine ⟨rfl, rfl, he.liveL, he.liveR, he.spEq, memZ_tbMultScalarLoop n 0 l.mem r.mem (by omega) he.memZ he.memOkL, ?_⟩
    intro j hj
    have hj9 : j ≠ 9#5 := by intro h; subst h; simp at hj
    have hj17 : j ≠ 17#5 := by intro h; subst h; simp at hj
    have hj16 : j ≠ 16#5 := by intro h; subst h; simp at hj
    have hj0 : j ≠ 0#5 := by intro h; subst h; simp at hj
    have hj1 : j ≠ 1#5 := by intro h; subst h; simp at hj
    simp [l1, u1, r2, read_write_ne _ hj9, read_write_ne _ hj17, hrf j hj0 hj1 hj17, read_write_ne _ hj16, he.regsEq]
  have hlo2 : ConditionHolds .CC ps2 = decide (n < 2) := lo_iff_lt n 2 (by omega) (by omega)
  by_cases hn2 : n < 2
  · have stRe8 : HwS r3 { r with pc := 0x1f00324#64, regs := r2.regs, pstate := ps2 } := by
      have := hwStep_of_fetch (s := r3) he.liveR (fetchMem_of_loaded he.loadRO hfRe8 hdRe8) (by intro h; cases h)
      rw [exec_bCond] at this
      simp only [r3, hlo2, hn2, decide_true, ↓reduceIte, State.setPC] at this
      exact this
    obtain ⟨g, runFb, hobs⟩ := finish_from_fb r2.regs ps2 (fun _ _ _ _ => rfl)
    exact ⟨g, .step ⟨memDR_of 0x19e32f4#64 he.pcR (by decide), he.liveR⟩ stRb
      (.step ⟨memDR_of 0x1f000e0#64 rfl (by decide), he.liveR⟩ stRe0
      (.step ⟨memDR_of 0x1f000e4#64 rfl (by decide), he.liveR⟩ stRe4
      (.step ⟨memDR_of 0x1f000e8#64 rfl (by decide), he.liveR⟩ stRe8 runFb))), hobs⟩
  · let r4 : State := { r with pc := 0x1f000ec#64, regs := r2.regs, pstate := ps2 }
    let r5 : State := { r with pc := 0x1f000f0#64, regs := r2.regs.write 17#5 0#64, pstate := ps2 }
    let r6 : State := { r with pc := 0x1f000f4#64, regs := r2.regs.write 17#5 0#64, pstate := ps2 }
    let r7 : State := { r with pc := 0x1f000f8#64, regs := r2.regs.write 17#5 (BitVec.ofNat 64 (8 * n)), pstate := ps2 }
    have stRe8 : HwS r3 r4 := by
      have := hwStep_of_fetch (s := r3) he.liveR (fetchMem_of_loaded he.loadRO hfRe8 hdRe8) (by intro h; cases h)
      rw [exec_bCond] at this
      simp only [r3, hlo2, hn2, decide_false, Bool.false_eq_true, ↓reduceIte, State.advancePC] at this
      exact this
    have hlsr0 : (BitVec.ofNat 64 n) >>> 32 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      have := he.nLt32; omega
    have stRec : HwS r4 r5 := by
      have := hwStep_of_fetch (s := r4) he.liveR (fetchMem_of_loaded he.loadRO hfRec hdRec) (by intro h; cases h)
      rw [exec_lsr32_64 r4 (by decide) (by decide)] at this
      simpa [r4, r5, r2, State.advancePC, setR, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5), hx8R, hlsr0] using this
    have stRf0 : HwS r5 r6 := by
      have := hwStep_of_fetch (s := r5) he.liveR (fetchMem_of_loaded he.loadRO hfRf0 hdRf0) (by intro h; cases h)
      rw [exec_cbz64 r5 true (by decide)] at this
      simpa [r5, r6, State.advancePC, read_write_eq] using this
    have stRf4 : HwS r6 r7 := by
      have := hwStep_of_fetch (s := r6) he.liveR (fetchMem_of_loaded he.loadRO hfRf4 hdRf4) (by intro h; cases h)
      rw [exec_lsl3_64 r6 (by decide) (by decide)] at this
      simpa [r6, r7, r2, State.advancePC, setR,
        read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 17#5),
        read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 16#5), hx8R, ofNat_lsl3, reg_write_same] using this
    have hptrsR7 : ptrsOf r7 = p := by
      rw [← hptrsR2]; unfold ptrsOf
      simp [r7, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 17#5),
        read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 17#5),
        read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 17#5),
        read_write_ne _ (by decide : (15#5 : BitVec 5) ≠ 17#5),
        read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 17#5),
        read_write_ne _ (by decide : (14#5 : BitVec 5) ≠ 17#5),
        read_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 17#5)]
    obtain ⟨g0, g1, gps, stGuards⟩ := opt_all_15_guards (s := r7) (n := n) rfl he.liveR he.loadRO (by simp [r7])
    rw [hptrsR7] at stGuards
    have stPrefix : Core.Steps HwS (InD DR) r r7 :=
      .step ⟨memDR_of 0x19e32f4#64 he.pcR (by decide), he.liveR⟩ stRb
      (.step ⟨memDR_of 0x1f000e0#64 rfl (by decide), he.liveR⟩ stRe0
      (.step ⟨memDR_of 0x1f000e4#64 rfl (by decide), he.liveR⟩ stRe4
      (.step ⟨memDR_of 0x1f000e8#64 rfl (by decide), he.liveR⟩ stRe8
      (.step ⟨memDR_of 0x1f000ec#64 rfl (by decide), he.liveR⟩ stRec
      (.step ⟨memDR_of 0x1f000f0#64 rfl (by decide), he.liveR⟩ stRf0
      (.step ⟨memDR_of 0x1f000f4#64 rfl (by decide), he.liveR⟩ stRf4 (.refl _)))))))
    cases hG : tbMultGuards p n
    · simp only [hG, Bool.false_eq_true, ↓reduceIte] at stGuards
      obtain ⟨g, runFb, hobs⟩ := finish_from_fb ((r7.regs.write 0#5 g0).write 1#5 g1) gps (fun j hj0 hj1 hj17 => by
        simp [r7, read_write_ne _ hj1, read_write_ne _ hj0, read_write_ne _ hj17])
      exact ⟨g, steps_trans_run (Core.Steps.trans stPrefix stGuards) runFb, hobs⟩
    · simp only [hG, ↓reduceIte] at stGuards
      obtain ⟨g, runFast, hobs⟩ := tbMult_fast_branch he rfl hn2 rfl hruEq hG hRunL_end
        { r7 with pc := 0x1f002d8#64, pstate := gps, regs := (r7.regs.write 0#5 g0).write 1#5 g1 } rfl
      exact ⟨g, steps_trans_run (Core.Steps.trans stPrefix stGuards) runFast, hobs⟩

/-- **Standard NoCompiler Region Contract** for `TripleBandLinearOp::mult`. -/
def tbMultContract (Z : Word → Prop) : Core.RegionContract State where
  Rin l r := EntryRel Z l r
  Rout _ _ l r := ExitObs Z l r

/-- **Standard NoCompiler `Core.RelSim`** for `TripleBandLinearOp::mult`. -/
theorem tbMult_relSim (Z : Word → Prop) (l0 r0 : State) :
    Core.RelSim HwS HwS (InD DL) (InD DR)
      (relSimInv (InD DL) (InD DR) (EntryRel Z) (fun _ _ => ExitObs Z) l0 r0)
      (ExitObs Z) :=
  relSim_of_run_match
    (fun l r he => ⟨⟨he.pcL ▸ by decide, he.liveL⟩, ⟨he.pcR ▸ by decide, he.liveR⟩⟩)
    (fun l r f he runL => tbMult_match_run l r f he runL)
    l0 r0

/-- **Standard NoCompiler `Core.RegionRefines`** for `TripleBandLinearOp::mult`. -/
theorem tbMult_regionRefines (Z : Word → Prop) :
    Core.RegionRefines HwS HwS (InD DL) (InD DR) (tbMultContract Z) :=
  regionRefines_of_run_match (hwStep_det Arm64.noSyscalls (InD DR))
    (fun l r he => ⟨⟨he.pcL ▸ by decide, he.liveL⟩, ⟨he.pcR ▸ by decide, he.liveR⟩⟩)
    (fun l r f he runL => tbMult_match_run l r f he runL)

/-- **Standard NoCompiler `Core.PartialEquiv`** for `TripleBandLinearOp::mult`. -/
theorem tbMult_partialEquiv (Z : Word → Prop) (l0 r0 : State) (he : EntryRel Z l0 r0) :
    Core.PartialEquiv HwS (InD DL) HwS (InD DR) (fun _ => l0) (fun _ => r0) (fun _ => True)
      (fun _ => ExitObs Z) :=
  (tbMult_regionRefines Z l0 r0 he).1

/-- **Standard NoCompiler `Core.CondTotalRefine`** for `TripleBandLinearOp::mult`. -/
theorem tbMult_condTotalRefine {Z : Word → Prop} {l0 r0 : State} (he : EntryRel Z l0 r0) :
    Core.CondTotalRefine HwS HwS (InD DL) (InD DR) (ExitObs Z) l0 r0 :=
  (tbMult_relSim Z l0 r0).condTotalRefine (hwStep_det Arm64.noSyscalls (InD DR)) (.inl ⟨rfl, rfl, he⟩)

/-- `ExitObs` with `Z = False` implies NoCompiler's standard `NoCompiler.ISA.AArch64.Rel.Obs.Eq`. -/
theorem exitObs_implies_obsEq (s0 l r : State) (h : ExitObs (fun _ => False) l r) :
    obs.Eq s0 l r := by
  obtain ⟨hpcL, hpcR, hstL, hstR, hsp, hm, hreg⟩ := h
  refine ⟨hpcL.trans hpcR.symm, hstL.trans hstR.symm, ?_, fun x _ => hm x not_false⟩
  intro rx hrx
  simp only [obs, NoCompiler.ISA.AArch64.preservedRegs, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hrx
  rcases hrx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold NoCompiler.ISA.AArch64.reg; split <;> first | exact hsp | (apply hreg; decide))

#print axioms tbMult_regionRefines
#print axioms tbMult_partialEquiv
#print axioms tbMult_condTotalRefine

end QuantLib.TbMultEquiv
