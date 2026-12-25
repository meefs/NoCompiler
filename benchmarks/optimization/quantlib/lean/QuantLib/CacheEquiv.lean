import NoCompiler.ISA.AArch64.Model.Adequacy
import NoCompiler.ISA.AArch64.Rel.Spec
import NoCompiler.Core.RelComposition
import QuantLib.Code
import QuantLib.Guards
import QuantLib.Steps
import QuantLib.InstrLemmas
import Std.Tactic.BVDecide

/-!
# Standard NoCompiler Machine-Code Equivalence Proof: `PathIndependentCache<double>::get`

Connects the actual ELF machine code (`cacheOrigCode` at `0x16c56a8..0x16c575c` vs
`cacheHookCode` + `cacheOptCode` at `0x1f00000..0x1f000e0`) directly on **NoCompiler's
standard `NoCompiler.ISA.AArch64.HwStep`** (`HwS`), discharging ALL FOUR standard NoCompiler
theorems across ALL 4 exits (fast-path `ret` + all 3 cold throw paths `0x16c575c`, `0x16c58a8`):
- `cache_relSim` (`NoCompiler.Core.RelSim`)
- `cache_regionRefines` (`NoCompiler.Core.RegionRefines`)
- `cache_partialEquiv` (`NoCompiler.Core.PartialEquiv`)
- `cache_condTotalRefine` (`NoCompiler.Core.CondTotalRefine`)

Key architectural insight (shrink-wrapping proof):
- Original pushes a 560-byte stack frame `[sp0 - 560, sp0)` (`stp..sub sp, sp, #496`) at entry,
  copies `x0 → x19`, runs the search loop, and pops the frame before `ret`.
- `nc_cache_get` runs the exact same search loop using `x0` directly with ZERO stack frame
  on the hot path, and materializes the identical 6-instruction prologue (and `mov x19, x0`
  when past `0x16c56c8`) on each of the 3 cold throw exits.
- Loop invariant: `MemZ Z l.mem (writePrologue sp0 rf0 r.mem)`!
  - Because `write64 (obj + 8)` commutes with `writePrologue sp0 rf0` (disjoint from the 64-byte
    saved-register frame), the invariant holds at every loop iteration for **arbitrary / unbounded**
    trip counts (proved by strong induction on step count of `Core.Run`), implies exact bit-for-bit
    state equality (including the stack frame!) on all 3 cold throw exits, and implies
    `NoCompiler.ISA.AArch64.Rel.Obs.Eq ⟨[0], 560⟩` (modulo code zone `Z`) on fast `ret`!
-/
namespace QuantLib.CacheEquiv

open NoCompiler NoCompiler.Core NoCompiler.ISA.AArch64 Arm64
open QuantLib.Code QuantLib.Guards QuantLib.Steps

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- Original `PathIndependentCache<double>::get` fast-path domain (`0x16c56a8..0x16c575c`, 45 words). -/
def DL : Dom := [(0x16c56a8#64, 0xb4)]
/-- Patched domain: original entry hook + placed `nc_cache_get` (`0x1f00000..0x1f000e0`, 56 words). -/
def DR : Dom := [(0x16c56a8#64, 0xb4), (0x1f00000#64, 0xe0)]

/-- Standard NoCompiler observation on fast return: return value `x0`, callee-saved GPRs,
    `sp`, and memory outside the 560-byte dead stack frame. -/
def obs : NoCompiler.ISA.AArch64.Rel.Obs := ⟨[0], 560⟩

private theorem memDL_of {s : State} (a : Word) (h : s.pc = a) (ha : DL.mem a) : DL.mem s.pc := h ▸ ha
private theorem memDR_of {s : State} (a : Word) (h : s.pc = a) (ha : DR.mem a) : DR.mem s.pc := h ▸ ha

private theorem memZ_trans {Z : Word → Prop} {m1 m2 m3 : Memory}
    (h12 : MemZ Z m1 m2) (h23 : MemZ Z m2 m3) : MemZ Z m1 m3 :=
  fun a ha => (h12 a ha).trans (h23 a ha)

private theorem memZ_weaken {Z1 Z2 : Word → Prop} {m1 m2 : Memory}
    (h : MemZ Z1 m1 m2) (hsub : ∀ a, Z1 a → Z2 a) : MemZ Z2 m1 m2 :=
  fun a ha => h a (fun h1 => ha (hsub a h1))

private theorem regFile_ext {a b : RegFile} (h : ∀ j : BitVec 5, a.read j = b.read j) : a = b := by
  apply RegFile.ext; funext j; exact h j

private theorem add_sub_cancel_bv (a b : Word) : a + (b - a) = b := by bv_decide

private theorem hwStep_b_to {s : State} {target : Word} (hrun : s.status = .Running)
    (hf : NoCompiler.ISA.AArch64.fetchMem s.mem s.pc = some (.b (target - s.pc))) :
    HwS s { s with pc := target } := by
  have := hwStep_of_fetch (s := s) hrun hf (by intro h; cases h)
  rw [exec_b] at this
  simpa only [State.setPC, add_sub_cancel_bv] using this

private theorem hwStep_bCond_to {s : State} {cond : CondCode} {off target : Word}
    (hrun : s.status = .Running)
    (hf : NoCompiler.ISA.AArch64.fetchMem s.mem s.pc = some (.bCond cond off))
    (hc : ConditionHolds cond s.pstate = true) (ht : s.pc + off = target) :
    HwS s { s with pc := target } := by
  have := hwStep_of_fetch (s := s) hrun hf (by intro h; cases h)
  rw [exec_bCond] at this
  simpa only [hc, ↓reduceIte, State.setPC, ht] using this

private theorem hwStep_cbz32_to {s : State} {isNZ : Bool} {r : BitVec 5} {target : Word}
    (hr : r ≠ 31#5) (hrun : s.status = .Running)
    (hf : NoCompiler.ISA.AArch64.fetchMem s.mem s.pc = some (.cbz .W32 isNZ (.gpr r) (target - s.pc)))
    (hc : (if isNZ then (s.regs.read r).truncate 32 != 0#32 else (s.regs.read r).truncate 32 == 0#32) = true) :
    HwS s { s with pc := target } := by
  have := hwStep_of_fetch (s := s) hrun hf (by intro h; cases h)
  rw [exec_cbz32 s isNZ hr] at this
  simpa only [hc, ↓reduceIte, State.setPC, add_sub_cancel_bv] using this

/-! ## 1. 64-Byte Saved-Register Stack Frame & Prologue Memory Operator -/

/-- The 64-byte callee-saved register frame `[sp0 - 64, sp0)` written by the original prologue. -/
def InFrame (sp0 a : Word) : Prop :=
  ∃ k : Nat, k < 64 ∧ a = sp0 - 64#64 + BitVec.ofNat 64 k

/-- Exact memory transformation of the 4 prologue stores at `sp0 - 64 .. sp0`. -/
def writePrologue (sp0 : Word) (rf : RegFile) (m : Memory) : Memory :=
  let m0 := m.write64 (sp0 - 64#64) (rf.read 29#5)
  let m1 := m0.write64 (sp0 - 56#64) (rf.read 30#5)
  let m2 := m1.write64 (sp0 - 48#64) (rf.read 28#5)
  let m3 := m2.write64 (sp0 - 32#64) (rf.read 22#5)
  let m4 := m3.write64 (sp0 - 24#64) (rf.read 21#5)
  let m5 := m4.write64 (sp0 - 16#64) (rf.read 20#5)
  m5.write64 (sp0 - 8#64) (rf.read 19#5)

private theorem read8_write64_outside (m : Memory) (a b v : Word)
    (hne : ∀ k < 8, b ≠ a + BitVec.ofNat 64 k) :
    (m.write64 a v).read8 b = m.read8 b := by
  unfold Memory.write64
  dsimp only
  rw [Steps.read8_write8_ne _ (hne 7 (by omega)), Steps.read8_write8_ne _ (hne 6 (by omega)),
      Steps.read8_write8_ne _ (hne 5 (by omega)), Steps.read8_write8_ne _ (hne 4 (by omega)),
      Steps.read8_write8_ne _ (hne 3 (by omega)), Steps.read8_write8_ne _ (hne 2 (by omega)),
      Steps.read8_write8_ne _ (hne 1 (by omega)), Steps.read8_write8_ne _ (hne 0 (by omega))]

private theorem memZ_write64_in_zone {Z : Word → Prop} (m : Memory) (a v : Word)
    (hz : ∀ k < 8, Z (a + BitVec.ofNat 64 k)) :
    MemZ Z (m.write64 a v) m := by
  intro b hnb
  exact read8_write64_outside m a b v (fun k hk heq => hnb (heq ▸ hz k hk))

private theorem off_in_frame (sp0 : Word) (off : Nat) (hoff : off + 8 ≤ 64) :
    ∀ k < 8, InFrame sp0 (sp0 - BitVec.ofNat 64 (64 - off) + BitVec.ofNat 64 k) := by
  intro k hk
  refine ⟨off + k, by omega, ?_⟩
  have h1 : sp0 - BitVec.ofNat 64 (64 - off) = sp0 - 64#64 + BitVec.ofNat 64 off := by
    have : BitVec.ofNat 64 (64 - off) + BitVec.ofNat 64 off = 64#64 := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    bv_omega
  rw [h1]
  have h2 : BitVec.ofNat 64 off + BitVec.ofNat 64 k = BitVec.ofNat 64 (off + k) := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [BitVec.add_assoc, h2]

theorem memZ_writePrologue_outside (Z : Word → Prop) (sp0 : Word) (rf : RegFile) (m : Memory) :
    MemZ (fun a => Z a ∨ InFrame sp0 a) (writePrologue sp0 rf m) m := by
  unfold writePrologue
  let m0 := m.write64 (sp0 - 64#64) (rf.read 29#5)
  let m1 := m0.write64 (sp0 - 56#64) (rf.read 30#5)
  let m2 := m1.write64 (sp0 - 48#64) (rf.read 28#5)
  let m3 := m2.write64 (sp0 - 32#64) (rf.read 22#5)
  let m4 := m3.write64 (sp0 - 24#64) (rf.read 21#5)
  let m5 := m4.write64 (sp0 - 16#64) (rf.read 20#5)
  have h0 := memZ_write64_in_zone (Z := fun a => Z a ∨ InFrame sp0 a) m  (sp0 - 64#64) (rf.read 29#5)
    (fun k hk => .inr (off_in_frame sp0 0 (by omega) k hk))
  have h1 := memZ_write64_in_zone (Z := fun a => Z a ∨ InFrame sp0 a) m0 (sp0 - 56#64) (rf.read 30#5)
    (fun k hk => .inr (off_in_frame sp0 8 (by omega) k hk))
  have h2 := memZ_write64_in_zone (Z := fun a => Z a ∨ InFrame sp0 a) m1 (sp0 - 48#64) (rf.read 28#5)
    (fun k hk => .inr (off_in_frame sp0 16 (by omega) k hk))
  have h3 := memZ_write64_in_zone (Z := fun a => Z a ∨ InFrame sp0 a) m2 (sp0 - 32#64) (rf.read 22#5)
    (fun k hk => .inr (off_in_frame sp0 32 (by omega) k hk))
  have h4 := memZ_write64_in_zone (Z := fun a => Z a ∨ InFrame sp0 a) m3 (sp0 - 24#64) (rf.read 21#5)
    (fun k hk => .inr (off_in_frame sp0 40 (by omega) k hk))
  have h5 := memZ_write64_in_zone (Z := fun a => Z a ∨ InFrame sp0 a) m4 (sp0 - 16#64) (rf.read 20#5)
    (fun k hk => .inr (off_in_frame sp0 48 (by omega) k hk))
  have h6 := memZ_write64_in_zone (Z := fun a => Z a ∨ InFrame sp0 a) m5 (sp0 - 8#64)  (rf.read 19#5)
    (fun k hk => .inr (off_in_frame sp0 56 (by omega) k hk))
  exact memZ_trans h6 (memZ_trans h5 (memZ_trans h4 (memZ_trans h3 (memZ_trans h2 (memZ_trans h1 h0)))))

theorem memZ_writePrologue_cong {Z : Word → Prop} {m1 m2 : Memory} (sp0 : Word) (rf : RegFile)
    (h : MemZ Z m1 m2) : MemZ Z (writePrologue sp0 rf m1) (writePrologue sp0 rf m2) := by
  unfold writePrologue; dsimp only
  exact ((((((h.write64 _ _).write64 _ _).write64 _ _).write64 _ _).write64 _ _).write64 _ _).write64 _ _

theorem writePrologue_comm_write64 (sp0 : Word) (rf : RegFile) (m : Memory) (a v : Word)
    (hdisj : ∀ j < 8, ¬ InFrame sp0 (a + BitVec.ofNat 64 j)) :
    (writePrologue sp0 rf m).write64 a v = writePrologue sp0 rf (m.write64 a v) := by
  have disjSlot : ∀ off, off + 8 ≤ 64 →
      Disjoint8 (sp0 - BitVec.ofNat 64 (64 - off)) a := by
    intro off hoff j k hj hk heq
    exact hdisj k hk (heq ▸ off_in_frame sp0 off hoff j hj)
  unfold writePrologue; dsimp only
  rw [QuantLib.Guards.write64_comm _ (disjSlot 56 (by omega)),
      QuantLib.Guards.write64_comm _ (disjSlot 48 (by omega)),
      QuantLib.Guards.write64_comm _ (disjSlot 40 (by omega)),
      QuantLib.Guards.write64_comm _ (disjSlot 32 (by omega)),
      QuantLib.Guards.write64_comm _ (disjSlot 16 (by omega)),
      QuantLib.Guards.write64_comm _ (disjSlot 8 (by omega)),
      QuantLib.Guards.write64_comm _ (disjSlot 0 (by omega))]

private theorem slot_disj (sp0 : Word) (o1 o2 : Nat) (h1 : o1 < 64) (h2 : o2 < 64)
    (hsep : o1 + 8 ≤ o2 ∨ o2 + 8 ≤ o1) :
    Disjoint8 (sp0 - 64#64 + BitVec.ofNat 64 o2) (sp0 - 64#64 + BitVec.ofNat 64 o1) := by
  intro k j hk hj heq
  have hbv : BitVec.ofNat 64 o2 + BitVec.ofNat 64 k = BitVec.ofNat 64 o1 + BitVec.ofNat 64 j := by bv_omega
  have := congrArg BitVec.toNat hbv
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  omega

theorem writePrologue_read_slots (sp0 : Word) (rf : RegFile) (m : Memory) :
    (writePrologue sp0 rf m).read64 (sp0 - 64#64) = rf.read 29#5 ∧
    (writePrologue sp0 rf m).read64 (sp0 - 56#64) = rf.read 30#5 ∧
    (writePrologue sp0 rf m).read64 (sp0 - 48#64) = rf.read 28#5 ∧
    (writePrologue sp0 rf m).read64 (sp0 - 32#64) = rf.read 22#5 ∧
    (writePrologue sp0 rf m).read64 (sp0 - 24#64) = rf.read 21#5 ∧
    (writePrologue sp0 rf m).read64 (sp0 - 16#64) = rf.read 20#5 ∧
    (writePrologue sp0 rf m).read64 (sp0 - 8#64)  = rf.read 19#5 := by
  have e0  : sp0 - 64#64 = sp0 - 64#64 + BitVec.ofNat 64 0  := by bv_omega
  have e8  : sp0 - 56#64 = sp0 - 64#64 + BitVec.ofNat 64 8  := by bv_omega
  have e16 : sp0 - 48#64 = sp0 - 64#64 + BitVec.ofNat 64 16 := by bv_omega
  have e32 : sp0 - 32#64 = sp0 - 64#64 + BitVec.ofNat 64 32 := by bv_omega
  have e40 : sp0 - 24#64 = sp0 - 64#64 + BitVec.ofNat 64 40 := by bv_omega
  have e48 : sp0 - 16#64 = sp0 - 64#64 + BitVec.ofNat 64 48 := by bv_omega
  have e56 : sp0 - 8#64  = sp0 - 64#64 + BitVec.ofNat 64 56 := by bv_omega
  unfold writePrologue; dsimp only
  rw [e0, e8, e16, e32, e40, e48, e56]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [read64_write64_disjoint _ (slot_disj sp0 0 56 (by omega) (by omega) (by omega)),
        read64_write64_disjoint _ (slot_disj sp0 0 48 (by omega) (by omega) (by omega)),
        read64_write64_disjoint _ (slot_disj sp0 0 40 (by omega) (by omega) (by omega)),
        read64_write64_disjoint _ (slot_disj sp0 0 32 (by omega) (by omega) (by omega)),
        read64_write64_disjoint _ (slot_disj sp0 0 16 (by omega) (by omega) (by omega)),
        read64_write64_disjoint _ (slot_disj sp0 0 8  (by omega) (by omega) (by omega)),
        read64_write64_eq]
  · rw [read64_write64_disjoint _ (slot_disj sp0 8 56 (by omega) (by omega) (by omega)),
        read64_write64_disjoint _ (slot_disj sp0 8 48 (by omega) (by omega) (by omega)),
        read64_write64_disjoint _ (slot_disj sp0 8 40 (by omega) (by omega) (by omega)),
        read64_write64_disjoint _ (slot_disj sp0 8 32 (by omega) (by omega) (by omega)),
        read64_write64_disjoint _ (slot_disj sp0 8 16 (by omega) (by omega) (by omega)),
        read64_write64_eq]
  · rw [read64_write64_disjoint _ (slot_disj sp0 16 56 (by omega) (by omega) (by omega)),
        read64_write64_disjoint _ (slot_disj sp0 16 48 (by omega) (by omega) (by omega)),
        read64_write64_disjoint _ (slot_disj sp0 16 40 (by omega) (by omega) (by omega)),
        read64_write64_disjoint _ (slot_disj sp0 16 32 (by omega) (by omega) (by omega)),
        read64_write64_eq]
  · rw [read64_write64_disjoint _ (slot_disj sp0 32 56 (by omega) (by omega) (by omega)),
        read64_write64_disjoint _ (slot_disj sp0 32 48 (by omega) (by omega) (by omega)),
        read64_write64_disjoint _ (slot_disj sp0 32 40 (by omega) (by omega) (by omega)),
        read64_write64_eq]
  · rw [read64_write64_disjoint _ (slot_disj sp0 40 56 (by omega) (by omega) (by omega)),
        read64_write64_disjoint _ (slot_disj sp0 40 48 (by omega) (by omega) (by omega)),
        read64_write64_eq]
  · rw [read64_write64_disjoint _ (slot_disj sp0 48 56 (by omega) (by omega) (by omega)),
        read64_write64_eq]
  · exact read64_write64_eq _ _ _

/-! ## 2. Reusable 6-Instruction Prologue Execution Lemma (Orig Entry & All 3 Cold Exits) -/

/-- Valid stack permissions for the 64-byte saved-register frame `[sp0 - 64, sp0)`. -/
structure StackOk (Z : Word → Prop) (sp0 : Word) (m : Memory) : Prop where
  aligned : sp0 &&& 15#64 = 0#64
  noWrap  : 560 ≤ sp0.toNat
  wr0  : m.canWrite (sp0 - 64#64) 8 = true
  wr8  : m.canWrite (sp0 - 56#64) 8 = true
  wr16 : m.canWrite (sp0 - 48#64) 8 = true
  wr32 : m.canWrite (sp0 - 32#64) 8 = true
  wr40 : m.canWrite (sp0 - 24#64) 8 = true
  wr48 : m.canWrite (sp0 - 16#64) 8 = true
  wr56 : m.canWrite (sp0 - 8#64)  8 = true
  rd0  : m.canRead  (sp0 - 64#64) 8 = true
  rd8  : m.canRead  (sp0 - 56#64) 8 = true
  rd16 : m.canRead  (sp0 - 48#64) 8 = true
  rd32 : m.canRead  (sp0 - 32#64) 8 = true
  rd40 : m.canRead  (sp0 - 24#64) 8 = true
  rd48 : m.canRead  (sp0 - 16#64) 8 = true
  rd56 : m.canRead  (sp0 - 8#64)  8 = true
  missZ : ∀ k < 64, ¬ Z (sp0 - 64#64 + BitVec.ofNat 64 k)

private theorem stackOk_write64 {Z : Word → Prop} {sp0 : Word} {m : Memory}
    (h : StackOk Z sp0 m) (a v : Word) : StackOk Z sp0 (m.write64 a v) where
  aligned := h.aligned
  noWrap := h.noWrap
  wr0 := canWrite_write64 h.wr0; wr8 := canWrite_write64 h.wr8; wr16 := canWrite_write64 h.wr16
  wr32 := canWrite_write64 h.wr32; wr40 := canWrite_write64 h.wr40; wr48 := canWrite_write64 h.wr48
  wr56 := canWrite_write64 h.wr56
  rd0 := canRead_write64 h.rd0; rd8 := canRead_write64 h.rd8; rd16 := canRead_write64 h.rd16
  rd32 := canRead_write64 h.rd32; rd40 := canRead_write64 h.rd40; rd48 := canRead_write64 h.rd48
  rd56 := canRead_write64 h.rd56
  missZ := h.missZ

private theorem sp_aligned_sub64 {sp0 : Word} (h : sp0 &&& 15#64 = 0#64) :
    (sp0 + (-64#64)) &&& 15#64 = 0#64 := by bv_decide

private theorem sp_aligned_sub560 {sp0 : Word} (h : sp0 &&& 15#64 = 0#64) :
    ((sp0 - 560#64) + (496#12).zeroExtend 64) &&& 15#64 = 0#64 := by bv_decide

private theorem sp_arith (sp0 : Word) :
    sp0 + (-64#64) = sp0 - 64#64 ∧
    (sp0 - 64#64) + 8#64 = sp0 - 56#64 ∧
    (sp0 - 64#64) + 16#64 = sp0 - 48#64 ∧
    (sp0 - 64#64) + 32#64 = sp0 - 32#64 ∧
    (sp0 - 32#64) + 8#64 = sp0 - 24#64 ∧
    (sp0 - 64#64) + 48#64 = sp0 - 16#64 ∧
    (sp0 - 16#64) + 8#64 = sp0 - 8#64 ∧
    (sp0 - 64#64) - (496#12).zeroExtend 64 = sp0 - 560#64 ∧
    (sp0 - 560#64) + (496#12).zeroExtend 64 = sp0 - 64#64 ∧
    (sp0 - 64#64) + 64#64 = sp0 := by
  refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega,
          by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩

private theorem loadedA_writePrologue {c : Code} {Z : Word → Prop} {sp0 : Word} {rf : RegFile} {m : Memory}
    (hl : c.LoadedA m) (hs : StackOk Z sp0 m) : c.LoadedA (writePrologue sp0 rf m) := by
  unfold writePrologue
  exact loadedA_write64 (loadedA_write64 (loadedA_write64 (loadedA_write64
    (loadedA_write64 (loadedA_write64 (loadedA_write64 hl hs.wr0)
    (canWrite_write64 hs.wr8)) (canWrite_write64 (canWrite_write64 hs.wr16)))
    (canWrite_write64 (canWrite_write64 (canWrite_write64 hs.wr32))))
    (canWrite_write64 (canWrite_write64 (canWrite_write64 (canWrite_write64 hs.wr40)))))
    (canWrite_write64 (canWrite_write64 (canWrite_write64 (canWrite_write64 (canWrite_write64 hs.wr48))))))
    (canWrite_write64 (canWrite_write64 (canWrite_write64 (canWrite_write64 (canWrite_write64 (canWrite_write64 hs.wr56))))))

/-- Executes the 6-instruction AAPCS64 prologue (`stp x29,x30,[sp,#-64]! .. sub sp,sp,#496`)
    at any base address `pc` (reused for original entry `0x16c56a8` and all 3 cold exits!). -/
theorem steps_prologue {D : Dom} {c : Code} {Z : Word → Prop} {s : State} {pc : Word}
    (hpc : s.pc = pc) (hrun : s.status = .Running) (hl : c.LoadedA s.mem)
    (hs : StackOk Z s.sp s.mem)
    (hD : ∀ k < 6, D.mem (pc + BitVec.ofNat 64 (4 * k)))
    (hi0 : (c.fetch pc).bind Arm64.decode = some (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-64#64))))
    (hi1 : (c.fetch (pc + 4#64)).bind Arm64.decode = some (.str .X64 (.gpr 28#5) (.Offset .sp 16#64)))
    (hi2 : (c.fetch (pc + 8#64)).bind Arm64.decode = some (.stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 32#64)))
    (hi3 : (c.fetch (pc + 12#64)).bind Arm64.decode = some (.stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 48#64)))
    (hi4 : (c.fetch (pc + 16#64)).bind Arm64.decode = some (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false))
    (hi5 : (c.fetch (pc + 20#64)).bind Arm64.decode = some (.addSubImm .W64 .SUB .sp .sp 496#12 false)) :
    Core.Steps HwS (InD D) s
      { s with
        pc := pc + 24#64
        sp := s.sp - 560#64
        regs := s.regs.write 29#5 (s.sp - 64#64)
        mem := writePrologue s.sp s.regs s.mem } := by
  obtain ⟨w0, hf0, hd0⟩ := Option.bind_eq_some_iff.mp hi0
  obtain ⟨w1, hf1, hd1⟩ := Option.bind_eq_some_iff.mp hi1
  obtain ⟨w2, hf2, hd2⟩ := Option.bind_eq_some_iff.mp hi2
  obtain ⟨w3, hf3, hd3⟩ := Option.bind_eq_some_iff.mp hi3
  obtain ⟨w4, hf4, hd4⟩ := Option.bind_eq_some_iff.mp hi4
  obtain ⟨w5, hf5, hd5⟩ := Option.bind_eq_some_iff.mp hi5
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, _, _⟩ := sp_arith s.sp
  have hpc8  : pc + 4#64  + 4#64 = pc + 8#64  := by bv_omega
  have hpc12 : pc + 8#64  + 4#64 = pc + 12#64 := by bv_omega
  have hpc16 : pc + 12#64 + 4#64 = pc + 16#64 := by bv_omega
  have hpc20 : pc + 16#64 + 4#64 = pc + 20#64 := by bv_omega
  have hpc24 : pc + 20#64 + 4#64 = pc + 24#64 := by bv_omega
  have hal0 : s.spAligned = true := by simp [State.spAligned, hs.aligned]
  have hal1 : (s.sp - 64#64) &&& 15#64 = 0#64 := by rw [← ha0]; exact sp_aligned_sub64 hs.aligned
  let m1 := (s.mem.write64 (s.sp - 64#64) (s.regs.read 29#5)).write64 (s.sp - 56#64) (s.regs.read 30#5)
  let m2 := m1.write64 (s.sp - 48#64) (s.regs.read 28#5)
  let m3 := (m2.write64 (s.sp - 32#64) (s.regs.read 22#5)).write64 (s.sp - 24#64) (s.regs.read 21#5)
  let m4 := (m3.write64 (s.sp - 16#64) (s.regs.read 20#5)).write64 (s.sp - 8#64) (s.regs.read 19#5)
  have hl1 : c.LoadedA m1 := loadedA_write64 (loadedA_write64 hl hs.wr0) (canWrite_write64 hs.wr8)
  have hl2 : c.LoadedA m2 := loadedA_write64 hl1 (canWrite_write64 (canWrite_write64 hs.wr16))
  have hl3 : c.LoadedA m3 := loadedA_write64 (loadedA_write64 hl2
    (canWrite_write64 (canWrite_write64 (canWrite_write64 hs.wr32))))
    (canWrite_write64 (canWrite_write64 (canWrite_write64 (canWrite_write64 hs.wr40))))
  have hl4 : c.LoadedA m4 := loadedA_write64 (loadedA_write64 hl3
    (canWrite_write64 (canWrite_write64 (canWrite_write64 (canWrite_write64 (canWrite_write64 hs.wr48))))))
    (canWrite_write64 (canWrite_write64 (canWrite_write64 (canWrite_write64 (canWrite_write64 (canWrite_write64 hs.wr56))))))
  let s1 : State := { s with pc := pc + 4#64, sp := s.sp - 64#64, mem := m1 }
  let s2 : State := { s with pc := pc + 8#64, sp := s.sp - 64#64, mem := m2 }
  let s3 : State := { s with pc := pc + 12#64, sp := s.sp - 64#64, mem := m3 }
  let s4 : State := { s with pc := pc + 16#64, sp := s.sp - 64#64, mem := m4 }
  let s5 : State := { s with pc := pc + 20#64, sp := s.sp - 64#64, regs := s.regs.write 29#5 (s.sp - 64#64), mem := m4 }
  let s6 : State := { s with pc := pc + 24#64, sp := s.sp - 560#64, regs := s.regs.write 29#5 (s.sp - 64#64), mem := m4 }
  have st0 : HwS s s1 := by
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hl (hpc ▸ hf0) hd0) (by intro h; cases h)
    rw [exec_stp64_sp_pre s (by decide) (by decide) (-64#64) hal0 (by rw [ha0]; exact hs.wr0) (by rw [ha0, ha1]; exact hs.wr8)] at this
    simpa only [s1, m1, ha0, ha1, State.advancePC, hpc] using this
  have st1 : HwS s1 s2 := by
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hl1 hf1 hd1) (by intro h; cases h)
    rw [exec_str64_sp s1 (by decide) 16#64 (by simp [s1, State.spAligned, hal1])
      (by simpa only [s1, ha2] using canWrite_write64 (canWrite_write64 hs.wr16))] at this
    simpa only [s1, s2, m2, ha2, hpc8, State.advancePC, State.setMem] using this
  have st2 : HwS s2 s3 := by
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hl2 hf2 hd2) (by intro h; cases h)
    rw [exec_stp64_sp_off s2 (by decide) (by decide) 32#64 (by simp [s2, State.spAligned, hal1])
      (by simpa only [s2, ha3] using canWrite_write64 (canWrite_write64 (canWrite_write64 hs.wr32)))
      (by simpa only [s2, ha3, ha4] using canWrite_write64 (canWrite_write64 (canWrite_write64 hs.wr40)))] at this
    simpa only [s2, s3, m3, ha3, ha4, hpc12, State.advancePC, State.setMem] using this
  have st3 : HwS s3 s4 := by
    have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hl3 hf3 hd3) (by intro h; cases h)
    rw [exec_stp64_sp_off s3 (by decide) (by decide) 48#64 (by simp [s3, State.spAligned, hal1])
      (by simpa only [s3, ha5] using canWrite_write64 (canWrite_write64 (canWrite_write64 (canWrite_write64 (canWrite_write64 hs.wr48)))))
      (by simpa only [s3, ha5, ha6] using canWrite_write64 (canWrite_write64 (canWrite_write64 (canWrite_write64 (canWrite_write64 hs.wr56)))))] at this
    simpa only [s3, s4, m4, ha5, ha6, hpc16, State.advancePC, State.setMem] using this
  have st4 : HwS s4 s5 := by
    have := hwStep_of_fetch (s := s4) hrun (fetchMem_of_loaded hl4 hf4 hd4) (by intro h; cases h)
    rw [exec_mov_to_sp_reg s4 (by decide)] at this
    simpa only [s4, s5, hpc20, State.advancePC, setR] using this
  have st5 : HwS s5 s6 := by
    have := hwStep_of_fetch (s := s5) hrun (fetchMem_of_loaded hl4 hf5 hd5) (by intro h; cases h)
    rw [exec_sub_sp_imm s5 496#12] at this
    simpa only [s5, s6, ha7, hpc24, State.advancePC] using this
  have hD0 : D.mem s.pc := by rw [hpc]; simpa using hD 0 (by omega)
  exact .step ⟨hD0, hrun⟩ st0
    (.step ⟨hD 1 (by omega), hrun⟩ st1
    (.step ⟨hD 2 (by omega), hrun⟩ st2
    (.step ⟨hD 3 (by omega), hrun⟩ st3
    (.step ⟨hD 4 (by omega), hrun⟩ st4
    (.step ⟨hD 5 (by omega), hrun⟩ st5 (.refl _))))))

/-! ## 3. Cache Object & Array Memory Preconditions -/

/-- Valid read/write permissions and stack-frame / code-zone disjointness for the cache object
    at `obj` and any accessed `times` / `values` array entries. -/
structure CacheMemOk (Z : Word → Prop) (sp0 obj : Word) (m : Memory) : Prop where
  stack : StackOk Z sp0 m
  -- Cache object fields (`obj + 0, 8, 16, 40, 48, 64, 88, 89`)
  rd0  : m.canRead (obj + 0#64) 8 = true
  rd8  : m.canRead (obj + 8#64) 8 = true
  wr8  : m.canWrite (obj + 8#64) 8 = true
  rd16 : m.canRead (obj + 16#64) 8 = true
  rd40 : m.canRead (obj + 40#64) 8 = true
  rd48 : m.canRead (obj + 48#64) 8 = true
  rd64 : m.canRead (obj + 64#64) 8 = true
  rd88 : m.canRead (obj + 88#64) 1 = true
  rd89 : m.canRead (obj + 89#64) 1 = true
  -- Disjoint from both code patch zone `Z` and the 64-byte stack frame `InFrame sp0`
  disj88 : ¬ Z (obj + 88#64) ∧ ¬ InFrame sp0 (obj + 88#64)
  disj89 : ¬ Z (obj + 89#64) ∧ ¬ InFrame sp0 (obj + 89#64)
  disj0  : ∀ k < 8, ¬ Z (obj + 0#64 + BitVec.ofNat 64 k) ∧ ¬ InFrame sp0 (obj + 0#64 + BitVec.ofNat 64 k)
  disj8  : ∀ k < 8, ¬ Z (obj + 8#64 + BitVec.ofNat 64 k) ∧ ¬ InFrame sp0 (obj + 8#64 + BitVec.ofNat 64 k)
  disj16 : ∀ k < 8, ¬ Z (obj + 16#64 + BitVec.ofNat 64 k) ∧ ¬ InFrame sp0 (obj + 16#64 + BitVec.ofNat 64 k)
  disj40 : ∀ k < 8, ¬ Z (obj + 40#64 + BitVec.ofNat 64 k) ∧ ¬ InFrame sp0 (obj + 40#64 + BitVec.ofNat 64 k)
  disj48 : ∀ k < 8, ¬ Z (obj + 48#64 + BitVec.ofNat 64 k) ∧ ¬ InFrame sp0 (obj + 48#64 + BitVec.ofNat 64 k)
  disj64 : ∀ k < 8, ¬ Z (obj + 64#64 + BitVec.ofNat 64 k) ∧ ¬ InFrame sp0 (obj + 64#64 + BitVec.ofNat 64 k)
  -- `times` array (`[obj + 40]`) and `values` array (`[obj + 64]`) readable & disjoint for accessed indices
  rdTimes : ∀ idx : Word, m.canRead (m.read64 (obj + 40#64) + (idx <<< 3)) 8 = true ∧
    ∀ k < 8, ¬ Z (m.read64 (obj + 40#64) + (idx <<< 3) + BitVec.ofNat 64 k) ∧
             ¬ InFrame sp0 (m.read64 (obj + 40#64) + (idx <<< 3) + BitVec.ofNat 64 k)
  rdVals  : ∀ idx : Word, m.canRead (m.read64 (obj + 64#64) + (idx <<< 3)) 8 = true ∧
    ∀ k < 8, ¬ Z (m.read64 (obj + 64#64) + (idx <<< 3) + BitVec.ofNat 64 k) ∧
             ¬ InFrame sp0 (m.read64 (obj + 64#64) + (idx <<< 3) + BitVec.ofNat 64 k)
  -- `[obj + 8]` does not alias `[obj + 40]` or `[obj + 64]` (distinct struct fields!)
  noAlias40 : ∀ j < 8, ∀ k < 8, (obj + 40#64) + BitVec.ofNat 64 j ≠ (obj + 8#64) + BitVec.ofNat 64 k
  noAlias64 : ∀ j < 8, ∀ k < 8, (obj + 64#64) + BitVec.ofNat 64 j ≠ (obj + 8#64) + BitVec.ofNat 64 k

private theorem cacheMemOk_write_idx {Z : Word → Prop} {sp0 obj : Word} {m : Memory}
    (h : CacheMemOk Z sp0 obj m) (v : Word) : CacheMemOk Z sp0 obj (m.write64 (obj + 8#64) v) where
  stack := stackOk_write64 h.stack _ _
  rd0 := canRead_write64 h.rd0; rd8 := canRead_write64 h.rd8; wr8 := canWrite_write64 h.wr8
  rd16 := canRead_write64 h.rd16; rd40 := canRead_write64 h.rd40; rd48 := canRead_write64 h.rd48
  rd64 := canRead_write64 h.rd64; rd88 := canRead_write64 h.rd88; rd89 := canRead_write64 h.rd89
  disj88 := h.disj88; disj89 := h.disj89
  disj0 := h.disj0; disj8 := h.disj8; disj16 := h.disj16
  disj40 := h.disj40; disj48 := h.disj48; disj64 := h.disj64
  rdTimes := fun idx => by
    rw [read64_write64_disjoint m (disjoint8_symm (fun j k hj hk => h.noAlias40 j hj k hk)) v]
    exact ⟨canRead_write64 (h.rdTimes idx).1, (h.rdTimes idx).2⟩
  rdVals := fun idx => by
    rw [read64_write64_disjoint m (disjoint8_symm (fun j k hj hk => h.noAlias64 j hj k hk)) v]
    exact ⟨canRead_write64 (h.rdVals idx).1, (h.rdVals idx).2⟩
  noAlias40 := h.noAlias40
  noAlias64 := h.noAlias64

private theorem cacheMemOk_writePrologue {Z : Word → Prop} {sp0 obj : Word} {rf : RegFile} {m : Memory}
    (h : CacheMemOk Z sp0 obj m) : CacheMemOk Z sp0 obj (writePrologue sp0 rf m) := by
  have hmem : MemZ (fun a => Z a ∨ InFrame sp0 a) (writePrologue sp0 rf m) m :=
    memZ_writePrologue_outside Z sp0 rf m
  have h40 : (writePrologue sp0 rf m).read64 (obj + 40#64) = m.read64 (obj + 40#64) :=
    hmem.read64 (fun k hk hbad => hbad.elim (h.disj40 k hk).1 (h.disj40 k hk).2)
  have h64 : (writePrologue sp0 rf m).read64 (obj + 64#64) = m.read64 (obj + 64#64) :=
    hmem.read64 (fun k hk hbad => hbad.elim (h.disj64 k hk).1 (h.disj64 k hk).2)
  have cr : ∀ {a n}, m.canRead a n = true → (writePrologue sp0 rf m).canRead a n = true := fun hr => by
    unfold writePrologue
    exact canRead_write64 (canRead_write64 (canRead_write64 (canRead_write64
      (canRead_write64 (canRead_write64 (canRead_write64 hr))))))
  have cw : ∀ {a n}, m.canWrite a n = true → (writePrologue sp0 rf m).canWrite a n = true := fun hw => by
    unfold writePrologue
    exact canWrite_write64 (canWrite_write64 (canWrite_write64 (canWrite_write64
      (canWrite_write64 (canWrite_write64 (canWrite_write64 hw))))))
  exact {
    stack := {
      aligned := h.stack.aligned, noWrap := h.stack.noWrap
      wr0 := cw h.stack.wr0, wr8 := cw h.stack.wr8, wr16 := cw h.stack.wr16
      wr32 := cw h.stack.wr32, wr40 := cw h.stack.wr40, wr48 := cw h.stack.wr48, wr56 := cw h.stack.wr56
      rd0 := cr h.stack.rd0, rd8 := cr h.stack.rd8, rd16 := cr h.stack.rd16
      rd32 := cr h.stack.rd32, rd40 := cr h.stack.rd40, rd48 := cr h.stack.rd48, rd56 := cr h.stack.rd56
      missZ := h.stack.missZ }
    rd0 := cr h.rd0, rd8 := cr h.rd8, wr8 := cw h.wr8, rd16 := cr h.rd16
    rd40 := cr h.rd40, rd48 := cr h.rd48, rd64 := cr h.rd64, rd88 := cr h.rd88, rd89 := cr h.rd89
    disj88 := h.disj88, disj89 := h.disj89, disj0 := h.disj0, disj8 := h.disj8, disj16 := h.disj16
    disj40 := h.disj40, disj48 := h.disj48, disj64 := h.disj64
    rdTimes := fun idx => by rw [h40]; exact ⟨cr (h.rdTimes idx).1, (h.rdTimes idx).2⟩
    rdVals := fun idx => by rw [h64]; exact ⟨cr (h.rdVals idx).1, (h.rdVals idx).2⟩
    noAlias40 := h.noAlias40, noAlias64 := h.noAlias64 }

/-! ## 4. Entry Relation, Exit Observation, and Step-Counted Run Induction -/

/-- Entry relation for `PathIndependentCache<double>::get` (`0x16c56a8`). -/
structure EntryRel (Z : Word → Prop) (l r : State) : Prop where
  pcL     : l.pc = 0x16c56a8#64
  pcR     : r.pc = 0x16c56a8#64
  liveL   : l.status = .Running
  liveR   : r.status = .Running
  regsEq  : l.regs = r.regs
  vregsEq : l.vregs = r.vregs
  spEq    : l.sp = r.sp
  pstateEq : l.pstate = r.pstate
  fpsrEq  : l.fpsr = r.fpsr
  memZ    : MemZ Z l.mem r.mem
  loadL   : cacheOrigCode.LoadedA l.mem
  loadRH  : cacheHookCode.LoadedA r.mem
  loadRO  : cacheOptCode.LoadedA r.mem
  retOut  : ¬ DR.mem (l.regs.read 30#5)
  memOkL  : CacheMemOk Z l.sp (l.regs.read 0#5) l.mem
  memOkR  : CacheMemOk Z r.sp (r.regs.read 0#5) r.mem

/-- Exit observation across ALL 4 exits:
    - **Fast `ret`** (`pc = x30`): identical `x0` return value, callee-saved GPRs `x18..x30`, `sp`,
      and memory outside `Z ∪ InFrame sp0` (which implies `Rel.Obs.Eq ⟨[0], 560⟩` modulo `Z`!).
    - **Cold throw exits** (`0x16c575c` or `0x16c58a8`): 100% identical `pc`, `status`, `sp`,
      ALL GPRs (`x0..x30`), ALL VRegs (`v0..v31`), `pstate`, `fpsr`, and ALL memory outside `Z`
      (INCLUDING the materialized 64-byte stack frame)! -/
def ExitObs (Z : Word → Prop) (l0 _r0 l r : State) : Prop :=
  (l.pc = l0.regs.read 30#5 ∧ r.pc = l0.regs.read 30#5 ∧
   l.status = .Running ∧ r.status = .Running ∧
   l.sp = l0.sp ∧ r.sp = l0.sp ∧
   l.regs.read 0#5 = r.regs.read 0#5 ∧
   (∀ j : BitVec 5, j.toNat ≥ 18 → l.regs.read j = r.regs.read j) ∧
   MemZ (fun a => Z a ∨ InFrame l0.sp a) l.mem r.mem)
  ∨
  ((l.pc = 0x16c575c#64 ∨ l.pc = 0x16c58a8#64) ∧ r.pc = l.pc ∧
   l.status = .Running ∧ r.status = .Running ∧
   l.sp = r.sp ∧ l.regs = r.regs ∧ l.vregs = r.vregs ∧
   l.pstate = r.pstate ∧ l.fpsr = r.fpsr ∧
   MemZ Z l.mem r.mem)

/-- Helper: step-counted `Core.Run` for strong induction over unbounded loop runs. -/
private inductive RunN {σ : Type} (step : σ → σ → Prop) (inD : σ → Prop) : Nat → σ → σ → Prop where
  | done {s} : ¬ inD s → RunN step inD 0 s s
  | step {n s s' t} : inD s → step s s' → RunN step inD n s' t → RunN step inD (n + 1) s t

private theorem run_to_runN {σ : Type} {step : σ → σ → Prop} {inD : σ → Prop} {s t : σ}
    (h : Core.Run step inD s t) : ∃ n, RunN step inD n s t := by
  induction h with
  | done hnot => exact ⟨0, .done hnot⟩
  | step hin hst _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .step hin hst hn⟩

private theorem runN_drop_step {σ : Type} {step : σ → σ → Prop} {inD : σ → Prop}
    (hdet : Core.Det step inD) {n : Nat} {s s' t : σ}
    (hst : step s s') (hr : RunN step inD n s t) (hin : inD s) :
    ∃ m, m < n ∧ RunN step inD m s' t := by
  cases hr with
  | done hnot => exact absurd hin hnot
  | step _ hst' hr' =>
    have heq := hdet s _ _ hin hst hst'
    subst heq
    exact ⟨_, Nat.lt_succ_self _, hr'⟩

private theorem runN_drop_steps {σ : Type} {step : σ → σ → Prop} {inD : σ → Prop}
    (hdet : Core.Det step inD) {n : Nat} {s s' t : σ}
    (hsts : Core.Steps step inD s s') (hr : RunN step inD n s t) :
    ∃ m, m ≤ n ∧ RunN step inD m s' t := by
  induction hsts generalizing n with
  | refl => exact ⟨n, Nat.le_refl n, hr⟩
  | step hin hst _ ih =>
    obtain ⟨m1, hlt, hr1⟩ := runN_drop_step hdet hst hr hin
    obtain ⟨m2, hle, hr2⟩ := ih hr1
    exact ⟨m2, by omega, hr2⟩

private theorem runN_to_run {σ : Type} {step : σ → σ → Prop} {inD : σ → Prop} {n : Nat} {s t : σ}
    (h : RunN step inD n s t) : Core.Run step inD s t := by
  induction h with
  | done hnot => exact .done hnot
  | step hin hst _ ih => exact .step hin hst ih

private theorem not_DL_of_not_DR {a : Word} (h : ¬ DR.mem a) : ¬ DL.mem a := by
  intro hL; apply h
  unfold DR Machine.Dom.mem; unfold DL Machine.Dom.mem at hL
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hL ⊢
  exact .inl hL

/-! ## 5. Lockstep Loop & Post-Loop Relation -/

/-- Shared invariant at both loop header `(0x16c56ec, 0x1f00028)` and post-loop `(0x16c570c, 0x1f00048)`. -/
structure MidRel (Z : Word → Prop) (sp0 : Word) (rf0 : RegFile) (l r : State) : Prop where
  liveL   : l.status = .Running
  liveR   : r.status = .Running
  spL     : l.sp = sp0 - 560#64
  spR     : r.sp = sp0
  x19L    : l.regs.read 19#5 = rf0.read 0#5
  x29L    : l.regs.read 29#5 = sp0 - 64#64
  x8Eq    : l.regs.read 8#5 = r.regs.read 8#5
  x9Eq    : l.regs.read 9#5 = r.regs.read 9#5
  x10Eq   : l.regs.read 10#5 = r.regs.read 10#5
  regsR   : ∀ j : BitVec 5, j ≠ 8#5 → j ≠ 9#5 → j ≠ 10#5 → r.regs.read j = rf0.read j
  regsL   : ∀ j : BitVec 5, j ≠ 8#5 → j ≠ 9#5 → j ≠ 10#5 → j ≠ 19#5 → j ≠ 29#5 → l.regs.read j = rf0.read j
  vregsEq : l.vregs = r.vregs
  fpsrEq  : l.fpsr = r.fpsr
  memInv  : MemZ Z l.mem (writePrologue sp0 rf0 r.mem)
  loadL   : cacheOrigCode.LoadedA l.mem
  loadRO  : cacheOptCode.LoadedA r.mem
  memOkL  : CacheMemOk Z sp0 (rf0.read 0#5) l.mem
  memOkR  : CacheMemOk Z sp0 (rf0.read 0#5) r.mem
  x9Times : l.regs.read 9#5 = l.mem.read64 (rf0.read 0#5 + 40#64)

/-- Helper: reading an 8-byte word disjoint from `Z` and `InFrame sp0` agrees between `l.mem` and `r.mem`. -/
private theorem midRel_read64_eq {Z : Word → Prop} {sp0 : Word} {rf0 : RegFile} {l r : State}
    (hm : MidRel Z sp0 rf0 l r) {a : Word}
    (hdisj : ∀ k < 8, ¬ Z (a + BitVec.ofNat 64 k) ∧ ¬ InFrame sp0 (a + BitVec.ofNat 64 k)) :
    l.mem.read64 a = r.mem.read64 a := by
  have h1 := hm.memInv.read64 (fun k hk => (hdisj k hk).1)
  have h2 := (memZ_writePrologue_outside Z sp0 rf0 r.mem).read64
    (fun k hk hbad => hbad.elim (hdisj k hk).1 (hdisj k hk).2)
  exact h1.trans h2

/-- Helper: reading the `times` pointer from `l.mem` equals reading it from `r.mem`. -/
private theorem midRel_times_eq {Z : Word → Prop} {sp0 : Word} {rf0 : RegFile} {l r : State}
    (hm : MidRel Z sp0 rf0 l r) :
    l.mem.read64 (rf0.read 0#5 + 40#64) = r.mem.read64 (rf0.read 0#5 + 40#64) :=
  midRel_read64_eq hm hm.memOkL.disj40

/-- Helper: reading a `times[idx]` double agrees between `l.mem` and `r.mem`. -/
private theorem midRel_times_at_eq {Z : Word → Prop} {sp0 : Word} {rf0 : RegFile} {l r : State}
    (hm : MidRel Z sp0 rf0 l r) (idx : Word) :
    l.mem.read64 (l.regs.read 9#5 + (idx <<< 3)) = r.mem.read64 (r.regs.read 9#5 + (idx <<< 3)) := by
  rw [← hm.x9Eq, hm.x9Times]
  exact midRel_read64_eq hm (hm.memOkL.rdTimes idx).2

/-- Helper: cold exit 3 from `0x1f00084` materializes exact prologue + `mov x19, x0` + `b 0x16c575c`. -/
private theorem opt_cold_exit_75c {Z : Word → Prop} {sp0 : Word} {rf0 : RegFile} {r : State}
    (hpc : r.pc = 0x1f00084#64) (hrun : r.status = .Running)
    (hl : cacheOptCode.LoadedA r.mem) (hsp : r.sp = sp0)
    (hs : StackOk Z sp0 r.mem)
    (hregs : ∀ j : BitVec 5, j ≠ 8#5 → j ≠ 9#5 → j ≠ 10#5 → r.regs.read j = rf0.read j) :
    Core.Steps HwS (InD DR) r
      { r with
        pc := 0x16c575c#64
        sp := sp0 - 560#64
        regs := (r.regs.write 29#5 (sp0 - 64#64)).write 19#5 (rf0.read 0#5)
        mem := writePrologue sp0 rf0 r.mem } := by
  have hD6 : ∀ k < 6, DR.mem (0x1f00084#64 + BitVec.ofNat 64 (4 * k)) := by
    intro k hk; unfold DR Machine.Dom.mem
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
    right
    have he : 0x1f00084#64 + BitVec.ofNat 64 (4 * k) - 0x1f00000#64 = 0x84#64 + BitVec.ofNat 64 (4 * k) := by bv_decide
    rw [he, BitVec.toNat_add]; simp; omega
  have stP := steps_prologue (D := DR) (c := cacheOptCode) (Z := Z) (s := r) (pc := 0x1f00084#64)
    hpc hrun hl (hsp ▸ hs) hD6 rfl rfl rfl rfl rfl rfl
  have hwp : writePrologue r.sp r.regs r.mem = writePrologue sp0 rf0 r.mem := by
    unfold writePrologue
    rw [hsp, hregs 29#5 (by decide) (by decide) (by decide), hregs 30#5 (by decide) (by decide) (by decide),
      hregs 28#5 (by decide) (by decide) (by decide), hregs 22#5 (by decide) (by decide) (by decide),
      hregs 21#5 (by decide) (by decide) (by decide), hregs 20#5 (by decide) (by decide) (by decide),
      hregs 19#5 (by decide) (by decide) (by decide)]
  rw [hwp, hsp] at stP
  let r1 : State :=
    { r with pc := 0x1f0009c#64, sp := sp0 - 560#64,
             regs := r.regs.write 29#5 (sp0 - 64#64), mem := writePrologue sp0 rf0 r.mem }
  let r2 : State :=
    { r with pc := 0x1f000a0#64, sp := sp0 - 560#64,
             regs := (r.regs.write 29#5 (sp0 - 64#64)).write 19#5 (rf0.read 0#5),
             mem := writePrologue sp0 rf0 r.mem }
  let r3 : State :=
    { r with pc := 0x16c575c#64, sp := sp0 - 560#64,
             regs := (r.regs.write 29#5 (sp0 - 64#64)).write 19#5 (rf0.read 0#5),
             mem := writePrologue sp0 rf0 r.mem }
  have hl1 : cacheOptCode.LoadedA r1.mem := loadedA_writePrologue hl hs
  have h9c : (cacheOptCode.fetch 0x1f0009c#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) := by rfl
  have ha0 : (cacheOptCode.fetch 0x1f000a0#64).bind Arm64.decode = some (.b (0x16c575c#64 - 0x1f000a0#64)) := by rfl
  obtain ⟨w9c, hf9c, hd9c⟩ := Option.bind_eq_some_iff.mp h9c
  obtain ⟨wa0, hfa0, hda0⟩ := Option.bind_eq_some_iff.mp ha0
  have st1 : HwS r1 r2 := by
    have := hwStep_of_fetch (s := r1) hrun (fetchMem_of_loaded hl1 hf9c hd9c) (by intro h; cases h)
    rw [exec_mov64 r1 (by decide) (by decide)] at this
    simpa [r1, r2, State.advancePC, setR, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 29#5),
      hregs 0#5 (by decide) (by decide) (by decide)] using this
  have st2 : HwS r2 r3 :=
    hwStep_b_to (s := r2) (target := 0x16c575c#64) hrun (fetchMem_of_loaded hl1 hfa0 hda0)
  exact Core.Steps.trans stP
    (.step ⟨memDR_of 0x1f0009c#64 rfl (by decide), hrun⟩ st1
    (.step ⟨memDR_of 0x1f000a0#64 rfl (by decide), hrun⟩ st2 (.refl _)))

/-- Helper: `MidRel` registers agree everywhere with `(r.regs.write 29 (sp0 - 64)).write 19 (rf0.read 0)`. -/
private theorem midRel_cold_regs_eq {Z : Word → Prop} {sp0 : Word} {rf0 : RegFile} {l r : State}
    (hm : MidRel Z sp0 rf0 l r) :
    l.regs = (r.regs.write 29#5 (sp0 - 64#64)).write 19#5 (rf0.read 0#5) := by
  apply regFile_ext; intro j
  by_cases h19 : j = 19#5
  · subst h19; simp [hm.x19L]
  · by_cases h29 : j = 29#5
    · subst h29; simp [read_write_ne _ h19, hm.x29L]
    · by_cases h8 : j = 8#5
      · subst h8; simp [read_write_ne _ h19, read_write_ne _ h29, hm.x8Eq]
      · by_cases h9 : j = 9#5
        · subst h9; simp [read_write_ne _ h19, read_write_ne _ h29, hm.x9Eq]
        · by_cases h10 : j = 10#5
          · subst h10; simp [read_write_ne _ h19, read_write_ne _ h29, hm.x10Eq]
          · simp [read_write_ne _ h19, read_write_ne _ h29, hm.regsL j h8 h9 h10 h19 h29, hm.regsR j h8 h9 h10]

/-- Post-loop straight-line matching from `(0x16c570c, 0x1f00048)` to either fast `ret` or cold exit `0x16c575c`! -/
theorem match_post_loop {Z : Word → Prop} {l0 r0 l r f : State}
    (hm : MidRel Z l0.sp l0.regs l r)
    (hpcL : l.pc = 0x16c570c#64) (hpcR : r.pc = 0x1f00048#64)
    (hretOut : ¬ DR.mem (l0.regs.read 30#5))
    (runL : Core.Run HwS (InD DL) l f) :
    ∃ g, Core.Run HwS (InD DR) r g ∧ ExitObs Z l0 r0 f g := by
  let sp0 := l0.sp
  let rf0 := l0.regs
  let obj := rf0.read 0#5
  -- Decode all post-loop instructions (orig `0x16c570c..0x16c5758`, opt `0x1f00048..0x1f00080`)
  have hL70c : (cacheOrigCode.fetch 0x16c570c#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 19#5) 0#64)) := by rfl
  have hL710 : (cacheOrigCode.fetch 0x16c5710#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 8#5) (.gpr 10#5) .LSL 0) := by rfl
  have hL714 : (cacheOrigCode.fetch 0x16c5714#64).bind Arm64.decode = some (.bCond .NE 12#64) := by rfl
  have hL718 : (cacheOrigCode.fetch 0x16c5718#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 8#5) .xzr .xzr .LSL 0) := by rfl
  have hL71c : (cacheOrigCode.fetch 0x16c571c#64).bind Arm64.decode = some (.str .X64 .xzr (.Offset (.gpr 19#5) 8#64)) := by rfl
  have hL720 : (cacheOrigCode.fetch 0x16c5720#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.RegOffset (.gpr 9#5) (.gpr 8#5) .UXTX 3)) := by rfl
  have hL724 : (cacheOrigCode.fetch 0x16c5724#64).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 2#5 0#5) := by rfl
  have hL728 : (cacheOrigCode.fetch 0x16c5728#64).bind Arm64.decode = some (.bCond .NE 52#64) := by rfl
  have hL72c : (cacheOrigCode.fetch 0x16c572c#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 19#5) 64#64)) := by rfl
  have hL730 : (cacheOrigCode.fetch 0x16c5730#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.RegOffset (.gpr 9#5) (.gpr 8#5) .UXTX 3)) := by rfl
  have hL734 : (cacheOrigCode.fetch 0x16c5734#64).bind Arm64.decode = some (.fpCompare 1#2 1#5 0#2 2#5 0#5) := by rfl
  have hL738 : (cacheOrigCode.fetch 0x16c5738#64).bind Arm64.decode = some (.bCond .NE 36#64) := by rfl
  have hL73c : (cacheOrigCode.fetch 0x16c573c#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 19#5) 16#64)) := by rfl
  have hL740 : (cacheOrigCode.fetch 0x16c5740#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 9#5) (.gpr 8#5) .LSL 3) := by rfl
  have hL744 : (cacheOrigCode.fetch 0x16c5744#64).bind Arm64.decode = some (.addSubImm .W64 .ADD .sp .sp 496#12 false) := by rfl
  have hL748 : (cacheOrigCode.fetch 0x16c5748#64).bind Arm64.decode = some (.ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset .sp 48#64)) := by rfl
  have hL74c : (cacheOrigCode.fetch 0x16c574c#64).bind Arm64.decode = some (.ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset .sp 32#64)) := by rfl
  have hL750 : (cacheOrigCode.fetch 0x16c5750#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 28#5) (.Offset .sp 16#64)) := by rfl
  have hL754 : (cacheOrigCode.fetch 0x16c5754#64).bind Arm64.decode = some (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 64#64)) := by rfl
  have hL758 : (cacheOrigCode.fetch 0x16c5758#64).bind Arm64.decode = some (.ret (.gpr 30#5)) := by rfl
  have hR048 : (cacheOptCode.fetch 0x1f00048#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 0#5) 0#64)) := by rfl
  have hR04c : (cacheOptCode.fetch 0x1f0004c#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 8#5) (.gpr 10#5) .LSL 0) := by rfl
  have hR050 : (cacheOptCode.fetch 0x1f00050#64).bind Arm64.decode = some (.bCond .NE 12#64) := by rfl
  have hR054 : (cacheOptCode.fetch 0x1f00054#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 8#5) .xzr .xzr .LSL 0) := by rfl
  have hR058 : (cacheOptCode.fetch 0x1f00058#64).bind Arm64.decode = some (.str .X64 .xzr (.Offset (.gpr 0#5) 8#64)) := by rfl
  have hR05c : (cacheOptCode.fetch 0x1f0005c#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.RegOffset (.gpr 9#5) (.gpr 8#5) .UXTX 3)) := by rfl
  have hR060 : (cacheOptCode.fetch 0x1f00060#64).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 2#5 0#5) := by rfl
  have hR064 : (cacheOptCode.fetch 0x1f00064#64).bind Arm64.decode = some (.bCond .NE 32#64) := by rfl
  have hR068 : (cacheOptCode.fetch 0x1f00068#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 64#64)) := by rfl
  have hR06c : (cacheOptCode.fetch 0x1f0006c#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.RegOffset (.gpr 9#5) (.gpr 8#5) .UXTX 3)) := by rfl
  have hR070 : (cacheOptCode.fetch 0x1f00070#64).bind Arm64.decode = some (.fpCompare 1#2 1#5 0#2 2#5 0#5) := by rfl
  have hR074 : (cacheOptCode.fetch 0x1f00074#64).bind Arm64.decode = some (.bCond .NE 16#64) := by rfl
  have hR078 : (cacheOptCode.fetch 0x1f00078#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 16#64)) := by rfl
  have hR07c : (cacheOptCode.fetch 0x1f0007c#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 9#5) (.gpr 8#5) .LSL 3) := by rfl
  have hR080 : (cacheOptCode.fetch 0x1f00080#64).bind Arm64.decode = some (.ret (.gpr 30#5)) := by rfl
  obtain ⟨_, hfL70c, hdL70c⟩ := Option.bind_eq_some_iff.mp hL70c
  obtain ⟨_, hfL710, hdL710⟩ := Option.bind_eq_some_iff.mp hL710
  obtain ⟨_, hfL714, hdL714⟩ := Option.bind_eq_some_iff.mp hL714
  obtain ⟨_, hfL718, hdL718⟩ := Option.bind_eq_some_iff.mp hL718
  obtain ⟨_, hfL71c, hdL71c⟩ := Option.bind_eq_some_iff.mp hL71c
  obtain ⟨_, hfL720, hdL720⟩ := Option.bind_eq_some_iff.mp hL720
  obtain ⟨_, hfL724, hdL724⟩ := Option.bind_eq_some_iff.mp hL724
  obtain ⟨_, hfL728, hdL728⟩ := Option.bind_eq_some_iff.mp hL728
  obtain ⟨_, hfL72c, hdL72c⟩ := Option.bind_eq_some_iff.mp hL72c
  obtain ⟨_, hfL730, hdL730⟩ := Option.bind_eq_some_iff.mp hL730
  obtain ⟨_, hfL734, hdL734⟩ := Option.bind_eq_some_iff.mp hL734
  obtain ⟨_, hfL738, hdL738⟩ := Option.bind_eq_some_iff.mp hL738
  obtain ⟨_, hfL73c, hdL73c⟩ := Option.bind_eq_some_iff.mp hL73c
  obtain ⟨_, hfL740, hdL740⟩ := Option.bind_eq_some_iff.mp hL740
  obtain ⟨_, hfL744, hdL744⟩ := Option.bind_eq_some_iff.mp hL744
  obtain ⟨_, hfL748, hdL748⟩ := Option.bind_eq_some_iff.mp hL748
  obtain ⟨_, hfL74c, hdL74c⟩ := Option.bind_eq_some_iff.mp hL74c
  obtain ⟨_, hfL750, hdL750⟩ := Option.bind_eq_some_iff.mp hL750
  obtain ⟨_, hfL754, hdL754⟩ := Option.bind_eq_some_iff.mp hL754
  obtain ⟨_, hfL758, hdL758⟩ := Option.bind_eq_some_iff.mp hL758
  obtain ⟨_, hfR048, hdR048⟩ := Option.bind_eq_some_iff.mp hR048
  obtain ⟨_, hfR04c, hdR04c⟩ := Option.bind_eq_some_iff.mp hR04c
  obtain ⟨_, hfR050, hdR050⟩ := Option.bind_eq_some_iff.mp hR050
  obtain ⟨_, hfR054, hdR054⟩ := Option.bind_eq_some_iff.mp hR054
  obtain ⟨_, hfR058, hdR058⟩ := Option.bind_eq_some_iff.mp hR058
  obtain ⟨_, hfR05c, hdR05c⟩ := Option.bind_eq_some_iff.mp hR05c
  obtain ⟨_, hfR060, hdR060⟩ := Option.bind_eq_some_iff.mp hR060
  obtain ⟨_, hfR064, hdR064⟩ := Option.bind_eq_some_iff.mp hR064
  obtain ⟨_, hfR068, hdR068⟩ := Option.bind_eq_some_iff.mp hR068
  obtain ⟨_, hfR06c, hdR06c⟩ := Option.bind_eq_some_iff.mp hR06c
  obtain ⟨_, hfR070, hdR070⟩ := Option.bind_eq_some_iff.mp hR070
  obtain ⟨_, hfR074, hdR074⟩ := Option.bind_eq_some_iff.mp hR074
  obtain ⟨_, hfR078, hdR078⟩ := Option.bind_eq_some_iff.mp hR078
  obtain ⟨_, hfR07c, hdR07c⟩ := Option.bind_eq_some_iff.mp hR07c
  obtain ⟨_, hfR080, hdR080⟩ := Option.bind_eq_some_iff.mp hR080
  -- Step 1: `ldr x10, [obj]; cmp x8, x10; b.ne` -> reaches `(0x16c5720, 0x1f0005c)` with updated `MidRel`!
  have hv0Eq : l.mem.read64 (obj + 0#64) = r.mem.read64 (obj + 0#64) := midRel_read64_eq hm hm.memOkL.disj0
  let v0 := l.mem.read64 (obj + 0#64)
  let ps1 := (AddWithCarry64 (l.regs.read 8#5) (~~~v0) true).2
  have hStepTo720 : ∃ l2 r2,
      Core.Steps HwS (InD DL) l l2 ∧ Core.Steps HwS (InD DR) r r2 ∧
      l2.pc = 0x16c5720#64 ∧ r2.pc = 0x1f0005c#64 ∧ MidRel Z sp0 rf0 l2 r2 := by
    let l1a : State := { l with pc := 0x16c5710#64, regs := l.regs.write 10#5 v0 }
    let l1b : State := { l with pc := 0x16c5714#64, regs := l.regs.write 10#5 v0, pstate := ps1 }
    let r1a : State := { r with pc := 0x1f0004c#64, regs := r.regs.write 10#5 v0 }
    let r1b : State := { r with pc := 0x1f00050#64, regs := r.regs.write 10#5 v0, pstate := ps1 }
    have stL0 : HwS l l1a := by
      have := hwStep_of_fetch (s := l) hm.liveL (fetchMem_of_loaded hm.loadL (hpcL ▸ hfL70c) hdL70c) (by intro h; cases h)
      rw [exec_ldr64_off l (by decide) (by decide) 0#64 (by simpa [hm.x19L] using hm.memOkL.rd0)] at this
      simpa [l1a, v0, obj, hm.x19L, hpcL, State.advancePC, setR] using this
    have stL1 : HwS l1a l1b := by
      have := hwStep_of_fetch (s := l1a) hm.liveL (fetchMem_of_loaded hm.loadL hfL710 hdL710) (by intro h; cases h)
      rw [exec_cmp_reg l1a (by decide) (by decide)] at this
      simpa [l1a, l1b, ps1, State.advancePC, State.setPState, read_write_eq,
        read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5)] using this
    have stR0 : HwS r r1a := by
      have hr0 : r.regs.read 0#5 = obj := hm.regsR 0#5 (by decide) (by decide) (by decide)
      have := hwStep_of_fetch (s := r) hm.liveR (fetchMem_of_loaded hm.loadRO (hpcR ▸ hfR048) hdR048) (by intro h; cases h)
      rw [exec_ldr64_off r (by decide) (by decide) 0#64 (by simpa [hr0] using hm.memOkR.rd0)] at this
      simpa [r1a, v0, hv0Eq, obj, hr0, hpcR, State.advancePC, setR] using this
    have stR1 : HwS r1a r1b := by
      have := hwStep_of_fetch (s := r1a) hm.liveR (fetchMem_of_loaded hm.loadRO hfR04c hdR04c) (by intro h; cases h)
      rw [exec_cmp_reg r1a (by decide) (by decide)] at this
      simpa [r1a, r1b, ps1, State.advancePC, State.setPState, read_write_eq,
        read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5), hm.x8Eq] using this
    cases hc : ConditionHolds .NE ps1
    · -- Equal: wrap index to 0 (`mov x8, xzr; str xzr, [obj, #8]`)
      let l1c : State := { l with pc := 0x16c5718#64, regs := l.regs.write 10#5 v0, pstate := ps1 }
      let l1d : State := { l with pc := 0x16c571c#64, regs := l1a.regs.write 8#5 0#64, pstate := ps1 }
      let l1e : State := { l with pc := 0x16c5720#64, regs := l1a.regs.write 8#5 0#64, pstate := ps1, mem := l.mem.write64 (obj + 8#64) 0#64 }
      let r1c : State := { r with pc := 0x1f00054#64, regs := r.regs.write 10#5 v0, pstate := ps1 }
      let r1d : State := { r with pc := 0x1f00058#64, regs := r1a.regs.write 8#5 0#64, pstate := ps1 }
      let r1e : State := { r with pc := 0x1f0005c#64, regs := r1a.regs.write 8#5 0#64, pstate := ps1, mem := r.mem.write64 (obj + 8#64) 0#64 }
      have stL2 : HwS l1b l1c := by
        have := hwStep_of_fetch (s := l1b) hm.liveL (fetchMem_of_loaded hm.loadL hfL714 hdL714) (by intro h; cases h)
        rw [exec_bCond] at this; simpa [l1b, l1c, hc, State.advancePC] using this
      have stL3 : HwS l1c l1d := by
        have := hwStep_of_fetch (s := l1c) hm.liveL (fetchMem_of_loaded hm.loadL hfL718 hdL718) (by intro h; cases h)
        rw [exec_movz64_reg l1c (by decide)] at this; simpa [l1c, l1d, l1b, State.advancePC, setR] using this
      have stL4 : HwS l1d l1e := by
        have h19 : l1d.regs.read 19#5 = obj := by
          simp [l1d, l1a, obj, rf0, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 8#5),
            read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 10#5), hm.x19L]
        have := hwStep_of_fetch (s := l1d) hm.liveL (fetchMem_of_loaded hm.loadL hfL71c hdL71c) (by intro h; cases h)
        rw [exec_str64_xzr_off l1d (by decide) 8#64 (by simpa [l1d, h19] using hm.memOkL.wr8)] at this
        simpa [l1d, l1e, h19, State.advancePC, State.setMem] using this
      have stR2 : HwS r1b r1c := by
        have := hwStep_of_fetch (s := r1b) hm.liveR (fetchMem_of_loaded hm.loadRO hfR050 hdR050) (by intro h; cases h)
        rw [exec_bCond] at this; simpa [r1b, r1c, hc, State.advancePC] using this
      have stR3 : HwS r1c r1d := by
        have := hwStep_of_fetch (s := r1c) hm.liveR (fetchMem_of_loaded hm.loadRO hfR054 hdR054) (by intro h; cases h)
        rw [exec_movz64_reg r1c (by decide)] at this; simpa [r1c, r1d, r1a, State.advancePC, setR] using this
      have stR4 : HwS r1d r1e := by
        have h0 : r1d.regs.read 0#5 = obj := by
          simp [r1d, r1a, obj, rf0, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 8#5),
            read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 10#5), hm.regsR 0#5 (by decide) (by decide) (by decide)]
        have := hwStep_of_fetch (s := r1d) hm.liveR (fetchMem_of_loaded hm.loadRO hfR058 hdR058) (by intro h; cases h)
        rw [exec_str64_xzr_off r1d (by decide) 8#64 (by simpa [r1d, h0] using hm.memOkR.wr8)] at this
        simpa [r1d, r1e, h0, State.advancePC, State.setMem] using this
      refine ⟨l1e, r1e,
        .step ⟨memDL_of 0x16c570c#64 hpcL (by decide), hm.liveL⟩ stL0
          (.step ⟨memDL_of 0x16c5710#64 rfl (by decide), hm.liveL⟩ stL1
          (.step ⟨memDL_of 0x16c5714#64 rfl (by decide), hm.liveL⟩ stL2
          (.step ⟨memDL_of 0x16c5718#64 rfl (by decide), hm.liveL⟩ stL3
          (.step ⟨memDL_of 0x16c571c#64 rfl (by decide), hm.liveL⟩ stL4 (.refl _))))),
        .step ⟨memDR_of 0x1f00048#64 hpcR (by decide), hm.liveR⟩ stR0
          (.step ⟨memDR_of 0x1f0004c#64 rfl (by decide), hm.liveR⟩ stR1
          (.step ⟨memDR_of 0x1f00050#64 rfl (by decide), hm.liveR⟩ stR2
          (.step ⟨memDR_of 0x1f00054#64 rfl (by decide), hm.liveR⟩ stR3
          (.step ⟨memDR_of 0x1f00058#64 rfl (by decide), hm.liveR⟩ stR4 (.refl _))))),
        rfl, rfl, {
          liveL := hm.liveL, liveR := hm.liveR, spL := hm.spL, spR := hm.spR
          x19L := by simp [l1e, l1a, rf0, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 10#5), hm.x19L]
          x29L := by simp [l1e, l1a, sp0, read_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 10#5), hm.x29L]
          x8Eq := by simp [l1e, r1e]
          x9Eq := by simp [l1e, l1a, r1e, r1a, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5), hm.x9Eq]
          x10Eq := by simp [l1e, l1a, r1e, r1a, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 8#5)]
          regsR := fun j h8 h9 h10 => by simp [r1e, r1a, rf0, read_write_ne _ h8, read_write_ne _ h10, hm.regsR j h8 h9 h10]
          regsL := fun j h8 h9 h10 h19 h29 => by simp [l1e, l1a, rf0, read_write_ne _ h8, read_write_ne _ h10, hm.regsL j h8 h9 h10 h19 h29]
          vregsEq := hm.vregsEq, fpsrEq := hm.fpsrEq
          memInv := by
            show MemZ Z (l.mem.write64 (obj + 8#64) 0#64) (writePrologue sp0 rf0 (r.mem.write64 (obj + 8#64) 0#64))
            rw [← writePrologue_comm_write64 sp0 rf0 r.mem (obj + 8#64) 0#64 (fun j hj => (hm.memOkR.disj8 j hj).2)]
            exact hm.memInv.write64 _ _
          loadL := loadedA_write64 hm.loadL hm.memOkL.wr8
          loadRO := loadedA_write64 hm.loadRO hm.memOkR.wr8
          memOkL := cacheMemOk_write_idx hm.memOkL 0#64
          memOkR := cacheMemOk_write_idx hm.memOkR 0#64
          x9Times := by
            simp only [l1e, l1a, rf0, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5)]
            rw [read64_write64_disjoint l.mem (disjoint8_symm (fun j k hj hk => hm.memOkL.noAlias40 j hj k hk)) 0#64]; exact hm.x9Times }⟩
    · -- Not equal: branch directly to `(0x16c5720, 0x1f0005c)`
      let l1c : State := { l1b with pc := 0x16c5720#64 }
      let r1c : State := { r1b with pc := 0x1f0005c#64 }
      have stL2 : HwS l1b l1c := by
        have := hwStep_of_fetch (s := l1b) hm.liveL (fetchMem_of_loaded hm.loadL hfL714 hdL714) (by intro h; cases h)
        rw [exec_bCond] at this; simpa [l1b, l1c, hc, State.setPC] using this
      have stR2 : HwS r1b r1c := by
        have := hwStep_of_fetch (s := r1b) hm.liveR (fetchMem_of_loaded hm.loadRO hfR050 hdR050) (by intro h; cases h)
        rw [exec_bCond] at this; simpa [r1b, r1c, hc, State.setPC] using this
      refine ⟨l1c, r1c,
        .step ⟨memDL_of 0x16c570c#64 hpcL (by decide), hm.liveL⟩ stL0
          (.step ⟨memDL_of 0x16c5710#64 rfl (by decide), hm.liveL⟩ stL1
          (.step ⟨memDL_of 0x16c5714#64 rfl (by decide), hm.liveL⟩ stL2 (.refl _))),
        .step ⟨memDR_of 0x1f00048#64 hpcR (by decide), hm.liveR⟩ stR0
          (.step ⟨memDR_of 0x1f0004c#64 rfl (by decide), hm.liveR⟩ stR1
          (.step ⟨memDR_of 0x1f00050#64 rfl (by decide), hm.liveR⟩ stR2 (.refl _))),
        rfl, rfl, {
          liveL := hm.liveL, liveR := hm.liveR, spL := hm.spL, spR := hm.spR
          x19L := by simp [l1c, l1b, rf0, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 10#5), hm.x19L]
          x29L := by simp [l1c, l1b, sp0, read_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 10#5), hm.x29L]
          x8Eq := by simp [l1c, l1b, r1c, r1b, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5), hm.x8Eq]
          x9Eq := by simp [l1c, l1b, r1c, r1b, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5), hm.x9Eq]
          x10Eq := by simp [l1c, l1b, r1c, r1b]
          regsR := fun j h8 h9 h10 => by simp [r1c, r1b, rf0, read_write_ne _ h10, hm.regsR j h8 h9 h10]
          regsL := fun j h8 h9 h10 h19 h29 => by simp [l1c, l1b, rf0, read_write_ne _ h10, hm.regsL j h8 h9 h10 h19 h29]
          vregsEq := hm.vregsEq, fpsrEq := hm.fpsrEq, memInv := hm.memInv
          loadL := hm.loadL, loadRO := hm.loadRO, memOkL := hm.memOkL, memOkR := hm.memOkR
          x9Times := by simp [l1c, l1b, rf0, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5), hm.x9Times] }⟩
  obtain ⟨l2, r2, stToL2, stToR2, hpcL2, hpcR2, hm2⟩ := hStepTo720
  have runL2 := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) stToL2 runL
  -- Step 2: `ldr d2, [x9, x8, lsl #3]; fcmp d2, d0; b.ne`
  have hd2_1_eq : l2.mem.read64 (l2.regs.read 9#5 + (l2.regs.read 8#5 <<< 3)) =
      r2.mem.read64 (r2.regs.read 9#5 + (r2.regs.read 8#5 <<< 3)) := by
    rw [← hm2.x8Eq]; exact midRel_times_at_eq hm2 (l2.regs.read 8#5)
  let d2_1 := l2.mem.read64 (l2.regs.read 9#5 + (l2.regs.read 8#5 <<< 3))
  let ps2 := evalFpCmp64 false d2_1 (l2.readVReg64 0#5)
  let f2 := l2.fpsr ||| evalFpCmpFlags64 false d2_1 (l2.readVReg64 0#5)
  let l3a : State := { l2 with pc := 0x16c5724#64, vregs := l2.vregs.write 2#5 (d2_1.zeroExtend 128) }
  let l3b : State := { l2 with pc := 0x16c5728#64, vregs := l2.vregs.write 2#5 (d2_1.zeroExtend 128), pstate := ps2, fpsr := f2 }
  let r3a : State := { r2 with pc := 0x1f00060#64, vregs := r2.vregs.write 2#5 (d2_1.zeroExtend 128) }
  let r3b : State := { r2 with pc := 0x1f00064#64, vregs := r2.vregs.write 2#5 (d2_1.zeroExtend 128), pstate := ps2, fpsr := f2 }
  have hrdT2L : l2.mem.canRead (l2.regs.read 9#5 + (l2.regs.read 8#5 <<< 3)) 8 = true := by
    rw [hm2.x9Times]; exact (hm2.memOkL.rdTimes (l2.regs.read 8#5)).1
  have hrdT2R : r2.mem.canRead (r2.regs.read 9#5 + (r2.regs.read 8#5 <<< 3)) 8 = true := by
    rw [← hm2.x9Eq, hm2.x9Times, midRel_times_eq hm2]; exact (hm2.memOkR.rdTimes (r2.regs.read 8#5)).1
  have stL2a : HwS l2 l3a := by
    have := hwStep_of_fetch (s := l2) hm2.liveL (fetchMem_of_loaded hm2.loadL (hpcL2 ▸ hfL720) hdL720) (by intro h; cases h)
    rw [exec_ldr_d_reg_lsl3 l2 2#5 (by decide) (by decide) hrdT2L] at this
    simpa [l3a, d2_1, hpcL2, State.advancePC, setD] using this
  have stL2b : HwS l3a l3b := by
    have := hwStep_of_fetch (s := l3a) hm2.liveL (fetchMem_of_loaded hm2.loadL hfL724 hdL724) (by intro h; cases h)
    rw [exec_fcmp_reg64 l3a 2#5 0#5] at this
    have h2 : l3a.readVReg64 2#5 = d2_1 := by show (setD l2 2#5 d2_1).readVReg64 2#5 = d2_1; rw [readVReg64_setD_eq]
    have h0 : l3a.readVReg64 0#5 = l2.readVReg64 0#5 := by show (setD l2 2#5 d2_1).readVReg64 0#5 = _; rw [readVReg64_setD_ne _ (by decide)]
    simpa [l3a, l3b, ps2, f2, h2, h0, State.advancePC, State.setPState, State.orFpsr] using this
  have stR2a : HwS r2 r3a := by
    have := hwStep_of_fetch (s := r2) hm2.liveR (fetchMem_of_loaded hm2.loadRO (hpcR2 ▸ hfR05c) hdR05c) (by intro h; cases h)
    rw [exec_ldr_d_reg_lsl3 r2 2#5 (by decide) (by decide) hrdT2R] at this
    simpa [r3a, d2_1, hd2_1_eq, hpcR2, State.advancePC, setD] using this
  have stR2b : HwS r3a r3b := by
    have := hwStep_of_fetch (s := r3a) hm2.liveR (fetchMem_of_loaded hm2.loadRO hfR060 hdR060) (by intro h; cases h)
    rw [exec_fcmp_reg64 r3a 2#5 0#5] at this
    have h2 : r3a.readVReg64 2#5 = d2_1 := by show (setD r2 2#5 d2_1).readVReg64 2#5 = d2_1; rw [readVReg64_setD_eq]
    have h0 : r3a.readVReg64 0#5 = l2.readVReg64 0#5 := by
      show (setD r2 2#5 d2_1).readVReg64 0#5 = _; rw [readVReg64_setD_ne _ (by decide)]
      simp [State.readVReg64, State.readVReg128, hm2.vregsEq]
    simpa [r3a, r3b, ps2, f2, h2, h0, hm2.fpsrEq, State.advancePC, State.setPState, State.orFpsr] using this
  cases hc2 : ConditionHolds .NE ps2
  · -- First fcmp matched: continue to `ldr x9, [obj, #64]; ldr d2, [x9, x8, lsl #3]; fcmp d2, d1; b.ne`
    let l3c : State := { l2 with pc := 0x16c572c#64, vregs := l2.vregs.write 2#5 (d2_1.zeroExtend 128), pstate := ps2, fpsr := f2 }
    let r3c : State := { r2 with pc := 0x1f00068#64, vregs := r2.vregs.write 2#5 (d2_1.zeroExtend 128), pstate := ps2, fpsr := f2 }
    have stL2c : HwS l3b l3c := by
      have := hwStep_of_fetch (s := l3b) hm2.liveL (fetchMem_of_loaded hm2.loadL hfL728 hdL728) (by intro h; cases h)
      rw [exec_bCond] at this; simpa [l3b, l3c, hc2, State.advancePC] using this
    have stR2c : HwS r3b r3c := by
      have := hwStep_of_fetch (s := r3b) hm2.liveR (fetchMem_of_loaded hm2.loadRO hfR064 hdR064) (by intro h; cases h)
      rw [exec_bCond] at this; simpa [r3b, r3c, hc2, State.advancePC] using this
    have hv64Eq : l2.mem.read64 (obj + 64#64) = r2.mem.read64 (obj + 64#64) := midRel_read64_eq hm2 hm2.memOkL.disj64
    let v64 := l2.mem.read64 (obj + 64#64)
    have hd2_2_eq : l2.mem.read64 (v64 + (l2.regs.read 8#5 <<< 3)) =
        r2.mem.read64 (v64 + (r2.regs.read 8#5 <<< 3)) := by
      rw [← hm2.x8Eq]; exact midRel_read64_eq hm2 (hm2.memOkL.rdVals (l2.regs.read 8#5)).2
    let d2_2 := l2.mem.read64 (v64 + (l2.regs.read 8#5 <<< 3))
    let ps3 := evalFpCmp64 false d2_2 (l2.readVReg64 1#5)
    let f3 := f2 ||| evalFpCmpFlags64 false d2_2 (l2.readVReg64 1#5)
    let l4a : State := { l2 with pc := 0x16c5730#64, regs := l2.regs.write 9#5 v64, vregs := l2.vregs.write 2#5 (d2_1.zeroExtend 128), pstate := ps2, fpsr := f2 }
    let l4b : State := { l2 with pc := 0x16c5734#64, regs := l2.regs.write 9#5 v64, vregs := l2.vregs.write 2#5 (d2_2.zeroExtend 128), pstate := ps2, fpsr := f2 }
    let l4c : State := { l2 with pc := 0x16c5738#64, regs := l2.regs.write 9#5 v64, vregs := l2.vregs.write 2#5 (d2_2.zeroExtend 128), pstate := ps3, fpsr := f3 }
    let r4a : State := { r2 with pc := 0x1f0006c#64, regs := r2.regs.write 9#5 v64, vregs := r2.vregs.write 2#5 (d2_1.zeroExtend 128), pstate := ps2, fpsr := f2 }
    let r4b : State := { r2 with pc := 0x1f00070#64, regs := r2.regs.write 9#5 v64, vregs := r2.vregs.write 2#5 (d2_2.zeroExtend 128), pstate := ps2, fpsr := f2 }
    let r4c : State := { r2 with pc := 0x1f00074#64, regs := r2.regs.write 9#5 v64, vregs := r2.vregs.write 2#5 (d2_2.zeroExtend 128), pstate := ps3, fpsr := f3 }
    have stL3a : HwS l3c l4a := by
      have := hwStep_of_fetch (s := l3c) hm2.liveL (fetchMem_of_loaded hm2.loadL hfL72c hdL72c) (by intro h; cases h)
      rw [exec_ldr64_off l3c (by decide) (by decide) 64#64 (by simpa [l3c, l3b, l3a, hm2.x19L] using hm2.memOkL.rd64)] at this
      simpa [l3c, l3b, l3a, l4a, v64, obj, hm2.x19L, State.advancePC, setR] using this
    have stL3b : HwS l4a l4b := by
      have := hwStep_of_fetch (s := l4a) hm2.liveL (fetchMem_of_loaded hm2.loadL hfL730 hdL730) (by intro h; cases h)
      rw [exec_ldr_d_reg_lsl3 l4a 2#5 (by decide) (by decide)
        (by simpa [l4a, l3c, l3b, l3a, v64, read_write_eq, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5)] using (hm2.memOkL.rdVals (l2.regs.read 8#5)).1)] at this
      simpa [l4a, l4b, l3c, l3b, l3a, d2_2, v64, State.advancePC, setD, vreg_write_same,
        read_write_eq, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5)] using this
    have stL3c : HwS l4b l4c := by
      have := hwStep_of_fetch (s := l4b) hm2.liveL (fetchMem_of_loaded hm2.loadL hfL734 hdL734) (by intro h; cases h)
      rw [exec_fcmp_reg64 l4b 2#5 1#5] at this
      have h2 : l4b.readVReg64 2#5 = d2_2 := by show (setD l4a 2#5 d2_2).readVReg64 2#5 = d2_2; rw [readVReg64_setD_eq]
      have h1 : l4b.readVReg64 1#5 = l2.readVReg64 1#5 := by
        show (setD l2 2#5 d2_2).readVReg64 1#5 = l2.readVReg64 1#5; rw [readVReg64_setD_ne _ (by decide)]
      simpa [l4b, l4c, l4a, l3c, l3b, l3a, ps3, f3, h2, h1, State.advancePC, State.setPState, State.orFpsr] using this
    have stR3a : HwS r3c r4a := by
      have h0 : r3c.regs.read 0#5 = obj := by simpa [r3c] using hm2.regsR 0#5 (by decide) (by decide) (by decide)
      have := hwStep_of_fetch (s := r3c) hm2.liveR (fetchMem_of_loaded hm2.loadRO hfR068 hdR068) (by intro h; cases h)
      rw [exec_ldr64_off r3c (by decide) (by decide) 64#64 (by simpa [r3c, h0] using hm2.memOkR.rd64)] at this
      simpa [r3c, r4a, v64, hv64Eq, obj, h0, State.advancePC, setR] using this
    have stR3b : HwS r4a r4b := by
      have := hwStep_of_fetch (s := r4a) hm2.liveR (fetchMem_of_loaded hm2.loadRO hfR06c hdR06c) (by intro h; cases h)
      rw [exec_ldr_d_reg_lsl3 r4a 2#5 (by decide) (by decide)
        (by simpa [r4a, r3c, r3b, r3a, v64, hv64Eq, read_write_eq, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5)] using (hm2.memOkR.rdVals (r2.regs.read 8#5)).1)] at this
      simpa [r4a, r4b, r3c, r3b, r3a, d2_2, hd2_2_eq, v64, State.advancePC, setD, vreg_write_same,
        read_write_eq, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5)] using this
    have stR3c : HwS r4b r4c := by
      have := hwStep_of_fetch (s := r4b) hm2.liveR (fetchMem_of_loaded hm2.loadRO hfR070 hdR070) (by intro h; cases h)
      rw [exec_fcmp_reg64 r4b 2#5 1#5] at this
      have h2 : r4b.readVReg64 2#5 = d2_2 := by show (setD r4a 2#5 d2_2).readVReg64 2#5 = d2_2; rw [readVReg64_setD_eq]
      have h1 : r4b.readVReg64 1#5 = l2.readVReg64 1#5 := by
        show (setD { r4a with vregs := r2.vregs } 2#5 d2_2).readVReg64 1#5 = _; rw [readVReg64_setD_ne _ (by decide)]
        simp [State.readVReg64, State.readVReg128, hm2.vregsEq]
      simpa [r4b, r4c, r4a, r3c, r3b, r3a, ps3, f3, h2, h1, State.advancePC, State.setPState, State.orFpsr] using this
    cases hc3 : ConditionHolds .NE ps3
    · -- **FAST RETURN PATH** (`0x16c573c..0x16c5758` vs `0x1f00078..0x1f00080`)!
      have hv16Eq : l2.mem.read64 (obj + 16#64) = r2.mem.read64 (obj + 16#64) := midRel_read64_eq hm2 hm2.memOkL.disj16
      let v16 := l2.mem.read64 (obj + 16#64)
      let retVal := v16 + (l2.regs.read 8#5 <<< 3)
      -- Saved register reads from `l2.mem` agree with `writePrologue sp0 rf0 r2.mem`!
      have hSlots : l2.mem.read64 (sp0 - 64#64) = rf0.read 29#5 ∧
          l2.mem.read64 (sp0 - 56#64) = rf0.read 30#5 ∧
          l2.mem.read64 (sp0 - 48#64) = rf0.read 28#5 ∧
          l2.mem.read64 (sp0 - 32#64) = rf0.read 22#5 ∧
          l2.mem.read64 (sp0 - 24#64) = rf0.read 21#5 ∧
          l2.mem.read64 (sp0 - 16#64) = rf0.read 20#5 ∧
          l2.mem.read64 (sp0 - 8#64)  = rf0.read 19#5 := by
        obtain ⟨s0, s8, s16, s32, s40, s48, s56⟩ := writePrologue_read_slots sp0 rf0 r2.mem
        have eqS : ∀ off, off + 8 ≤ 64 →
            l2.mem.read64 (sp0 - BitVec.ofNat 64 (64 - off)) =
            (writePrologue sp0 rf0 r2.mem).read64 (sp0 - BitVec.ofNat 64 (64 - off)) := fun off hoff =>
          hm2.memInv.read64 (fun k hk => by
            have hinf := off_in_frame sp0 off hoff k hk
            obtain ⟨m, hmLt, heq⟩ := hinf
            rw [heq]; exact hm2.memOkL.stack.missZ m hmLt)
        refine ⟨(eqS 0 (by omega)).trans s0, (eqS 8 (by omega)).trans s8, (eqS 16 (by omega)).trans s16,
                (eqS 32 (by omega)).trans s32, (eqS 40 (by omega)).trans s40, (eqS 48 (by omega)).trans s48,
                (eqS 56 (by omega)).trans s56⟩
      obtain ⟨hsp0, hsp8, hsp16, hsp32, hsp40, hsp48, hsp56⟩ := hSlots
      obtain ⟨_, ha1, ha2, ha3, ha4, ha5, ha6, _, ha8, ha9⟩ := sp_arith sp0
      have halSub : ((sp0 - 560#64) + (496#12).zeroExtend 64) &&& 15#64 = 0#64 := sp_aligned_sub560 hm2.memOkL.stack.aligned
      have hal64 : (sp0 - 64#64) &&& 15#64 = 0#64 := by rwa [ha8] at halSub
      let rf5b := (l2.regs.write 9#5 v64).write 9#5 v16
      let rf5c := rf5b.write 0#5 retVal
      let rf5e := (rf5c.write 20#5 (rf0.read 20#5)).write 19#5 (rf0.read 19#5)
      let rf5f := (rf5e.write 22#5 (rf0.read 22#5)).write 21#5 (rf0.read 21#5)
      let rf5g := rf5f.write 28#5 (rf0.read 28#5)
      let rf5h := (rf5g.write 29#5 (rf0.read 29#5)).write 30#5 (rf0.read 30#5)
      let vr4 := l2.vregs.write 2#5 (d2_2.zeroExtend 128)
      let l5a : State := { l2 with pc := 0x16c573c#64, regs := l2.regs.write 9#5 v64, vregs := vr4, pstate := ps3, fpsr := f3 }
      let l5b : State := { l2 with pc := 0x16c5740#64, regs := rf5b, vregs := vr4, pstate := ps3, fpsr := f3 }
      let l5c : State := { l2 with pc := 0x16c5744#64, regs := rf5c, vregs := vr4, pstate := ps3, fpsr := f3 }
      let l5d : State := { l2 with pc := 0x16c5748#64, sp := sp0 - 64#64, regs := rf5c, vregs := vr4, pstate := ps3, fpsr := f3 }
      let l5e : State := { l2 with pc := 0x16c574c#64, sp := sp0 - 64#64, regs := rf5e, vregs := vr4, pstate := ps3, fpsr := f3 }
      let l5f : State := { l2 with pc := 0x16c5750#64, sp := sp0 - 64#64, regs := rf5f, vregs := vr4, pstate := ps3, fpsr := f3 }
      let l5g : State := { l2 with pc := 0x16c5754#64, sp := sp0 - 64#64, regs := rf5g, vregs := vr4, pstate := ps3, fpsr := f3 }
      let l5h : State := { l2 with pc := 0x16c5758#64, sp := sp0, regs := rf5h, vregs := vr4, pstate := ps3, fpsr := f3 }
      let l5i : State := { l2 with pc := rf0.read 30#5, sp := sp0, regs := rf5h, vregs := vr4, pstate := ps3, fpsr := f3 }
      have stL4a : HwS l4c l5a := by
        have := hwStep_of_fetch (s := l4c) hm2.liveL (fetchMem_of_loaded hm2.loadL hfL738 hdL738) (by intro h; cases h)
        rw [exec_bCond] at this; simpa [l4c, l5a, hc3, State.advancePC] using this
      have stL4b : HwS l5a l5b := by
        have h19 : l5a.regs.read 19#5 = obj := by simp [l5a, obj, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 9#5), hm2.x19L]
        have := hwStep_of_fetch (s := l5a) hm2.liveL (fetchMem_of_loaded hm2.loadL hfL73c hdL73c) (by intro h; cases h)
        rw [exec_ldr64_off l5a (by decide) (by decide) 16#64 (by simpa [l5a, h19] using hm2.memOkL.rd16)] at this
        simpa [l5a, l5b, rf5b, v16, obj, h19, State.advancePC, setR] using this
      have stL4c : HwS l5b l5c := by
        have := hwStep_of_fetch (s := l5b) hm2.liveL (fetchMem_of_loaded hm2.loadL hfL740 hdL740) (by intro h; cases h)
        rw [exec_add_shift l5b (by decide) (by decide) (by decide) 3] at this
        simpa [l5b, l5c, rf5c, rf5b, retVal, State.advancePC, setR, read_write_eq,
          read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5)] using this
      have stL4d : HwS l5c l5d := by
        have := hwStep_of_fetch (s := l5c) hm2.liveL (fetchMem_of_loaded hm2.loadL hfL744 hdL744) (by intro h; cases h)
        rw [exec_add_sp_imm l5c 496#12] at this
        have hsp5c : l5c.sp + (496#12).zeroExtend 64 = sp0 - 64#64 := by
          show l2.sp + (496#12).zeroExtend 64 = sp0 - 64#64; rw [hm2.spL, ha8]
        rw [hsp5c] at this
        simpa [l5c, l5d, State.advancePC] using this
      have stL4e : HwS l5d l5e := by
        have := hwStep_of_fetch (s := l5d) hm2.liveL (fetchMem_of_loaded hm2.loadL hfL748 hdL748) (by intro h; cases h)
        rw [exec_ldp64_sp l5d (by decide) (by decide) 48#64 (by simp [l5d, State.spAligned, hal64])
          (by simpa only [l5d, ha5] using hm2.memOkL.stack.rd48)
          (by simpa only [l5d, ha5, ha6] using hm2.memOkL.stack.rd56)] at this
        simpa [l5d, l5e, rf5e, ha5, ha6, hsp48, hsp56, State.advancePC, setR] using this
      have stL4f : HwS l5e l5f := by
        have := hwStep_of_fetch (s := l5e) hm2.liveL (fetchMem_of_loaded hm2.loadL hfL74c hdL74c) (by intro h; cases h)
        rw [exec_ldp64_sp l5e (by decide) (by decide) 32#64 (by simp [l5e, State.spAligned, hal64])
          (by simpa only [l5e, ha3] using hm2.memOkL.stack.rd32)
          (by simpa only [l5e, ha3, ha4] using hm2.memOkL.stack.rd40)] at this
        simpa [l5e, l5f, rf5f, ha3, ha4, hsp32, hsp40, State.advancePC, setR] using this
      have stL4g : HwS l5f l5g := by
        have := hwStep_of_fetch (s := l5f) hm2.liveL (fetchMem_of_loaded hm2.loadL hfL750 hdL750) (by intro h; cases h)
        rw [exec_ldr64_sp l5f (by decide) 16#64 (by simp [l5f, State.spAligned, hal64])
          (by simpa [l5f, ha2] using hm2.memOkL.stack.rd16)] at this
        simpa [l5f, l5g, rf5g, ha2, hsp16, State.advancePC, setR] using this
      have stL4h : HwS l5g l5h := by
        have := hwStep_of_fetch (s := l5g) hm2.liveL (fetchMem_of_loaded hm2.loadL hfL754 hdL754) (by intro h; cases h)
        rw [exec_ldp64_sp_post l5g (by decide) (by decide) 64#64 (by simp [l5g, State.spAligned, hal64])
          (by simpa [l5g] using hm2.memOkL.stack.rd0)
          (by simpa [l5g, ha1] using hm2.memOkL.stack.rd8)] at this
        simpa [l5g, l5h, rf5h, ha1, ha9, hsp0, hsp8, State.advancePC, setR] using this
      have stL4i : HwS l5h l5i := by
        have := hwStep_of_fetch (s := l5h) hm2.liveL (fetchMem_of_loaded hm2.loadL hfL758 hdL758) (by intro h; cases h)
        rw [exec_ret] at this; simpa [l5h, l5i, rf5h, State.setPC] using this
      have stLall : Core.Steps HwS (InD DL) l2 l5i :=
        .step ⟨memDL_of 0x16c5720#64 hpcL2 (by decide), hm2.liveL⟩ stL2a
        (.step ⟨memDL_of 0x16c5724#64 rfl (by decide), hm2.liveL⟩ stL2b
        (.step ⟨memDL_of 0x16c5728#64 rfl (by decide), hm2.liveL⟩ stL2c
        (.step ⟨memDL_of 0x16c572c#64 rfl (by decide), hm2.liveL⟩ stL3a
        (.step ⟨memDL_of 0x16c5730#64 rfl (by decide), hm2.liveL⟩ stL3b
        (.step ⟨memDL_of 0x16c5734#64 rfl (by decide), hm2.liveL⟩ stL3c
        (.step ⟨memDL_of 0x16c5738#64 rfl (by decide), hm2.liveL⟩ stL4a
        (.step ⟨memDL_of 0x16c573c#64 rfl (by decide), hm2.liveL⟩ stL4b
        (.step ⟨memDL_of 0x16c5740#64 rfl (by decide), hm2.liveL⟩ stL4c
        (.step ⟨memDL_of 0x16c5744#64 rfl (by decide), hm2.liveL⟩ stL4d
        (.step ⟨memDL_of 0x16c5748#64 rfl (by decide), hm2.liveL⟩ stL4e
        (.step ⟨memDL_of 0x16c574c#64 rfl (by decide), hm2.liveL⟩ stL4f
        (.step ⟨memDL_of 0x16c5750#64 rfl (by decide), hm2.liveL⟩ stL4g
        (.step ⟨memDL_of 0x16c5754#64 rfl (by decide), hm2.liveL⟩ stL4h
        (.step ⟨memDL_of 0x16c5758#64 rfl (by decide), hm2.liveL⟩ stL4i (.refl _)))))))))))))))
      have hfEq : f = l5i := run_end_of_not_mem (run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) stLall runL2) (not_DL_of_not_DR hretOut)
      -- Right side: `ldr x9, [x0, #16]; add x0, x9, x8, lsl #3; ret`
      let vrR4 := r2.vregs.write 2#5 (d2_2.zeroExtend 128)
      let rfR5b := (r2.regs.write 9#5 v64).write 9#5 v16
      let r5a : State := { r2 with pc := 0x1f00078#64, regs := r2.regs.write 9#5 v64, vregs := vrR4, pstate := ps3, fpsr := f3 }
      let r5b : State := { r2 with pc := 0x1f0007c#64, regs := rfR5b, vregs := vrR4, pstate := ps3, fpsr := f3 }
      let r5c : State := { r2 with pc := 0x1f00080#64, regs := rfR5b.write 0#5 retVal, vregs := vrR4, pstate := ps3, fpsr := f3 }
      let r5d : State := { r2 with pc := rf0.read 30#5, regs := rfR5b.write 0#5 retVal, vregs := vrR4, pstate := ps3, fpsr := f3 }
      have stR4a : HwS r4c r5a := by
        have := hwStep_of_fetch (s := r4c) hm2.liveR (fetchMem_of_loaded hm2.loadRO hfR074 hdR074) (by intro h; cases h)
        rw [exec_bCond] at this; simpa [r4c, r5a, hc3, State.advancePC] using this
      have stR4b : HwS r5a r5b := by
        have h0 : r5a.regs.read 0#5 = obj := by simp [r5a, obj, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 9#5), hm2.regsR 0#5 (by decide) (by decide) (by decide)]
        have := hwStep_of_fetch (s := r5a) hm2.liveR (fetchMem_of_loaded hm2.loadRO hfR078 hdR078) (by intro h; cases h)
        rw [exec_ldr64_off r5a (by decide) (by decide) 16#64 (by simpa [r5a, h0] using hm2.memOkR.rd16)] at this
        simpa [r5a, r5b, rfR5b, v16, hv16Eq, obj, h0, State.advancePC, setR] using this
      have stR4c : HwS r5b r5c := by
        have := hwStep_of_fetch (s := r5b) hm2.liveR (fetchMem_of_loaded hm2.loadRO hfR07c hdR07c) (by intro h; cases h)
        rw [exec_add_shift r5b (by decide) (by decide) (by decide) 3] at this
        simpa [r5b, r5c, rfR5b, retVal, hm2.x8Eq, State.advancePC, setR, read_write_eq,
          read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5)] using this
      have stR4d : HwS r5c r5d := by
        have h30 : r5c.regs.read 30#5 = rf0.read 30#5 := by
          simp [r5c, rfR5b, read_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 0#5),
            read_write_ne _ (by decide : (30#5 : BitVec 5) ≠ 9#5), hm2.regsR 30#5 (by decide) (by decide) (by decide)]
        have := hwStep_of_fetch (s := r5c) hm2.liveR (fetchMem_of_loaded hm2.loadRO hfR080 hdR080) (by intro h; cases h)
        rw [exec_ret] at this; simpa [r5c, r5d, h30, State.setPC] using this
      have stRall : Core.Steps HwS (InD DR) r2 r5d :=
        .step ⟨memDR_of 0x1f0005c#64 hpcR2 (by decide), hm2.liveR⟩ stR2a
        (.step ⟨memDR_of 0x1f00060#64 rfl (by decide), hm2.liveR⟩ stR2b
        (.step ⟨memDR_of 0x1f00064#64 rfl (by decide), hm2.liveR⟩ stR2c
        (.step ⟨memDR_of 0x1f00068#64 rfl (by decide), hm2.liveR⟩ stR3a
        (.step ⟨memDR_of 0x1f0006c#64 rfl (by decide), hm2.liveR⟩ stR3b
        (.step ⟨memDR_of 0x1f00070#64 rfl (by decide), hm2.liveR⟩ stR3c
        (.step ⟨memDR_of 0x1f00074#64 rfl (by decide), hm2.liveR⟩ stR4a
        (.step ⟨memDR_of 0x1f00078#64 rfl (by decide), hm2.liveR⟩ stR4b
        (.step ⟨memDR_of 0x1f0007c#64 rfl (by decide), hm2.liveR⟩ stR4c
        (.step ⟨memDR_of 0x1f00080#64 rfl (by decide), hm2.liveR⟩ stR4d (.refl _))))))))))
      refine ⟨r5d, steps_trans_run (Core.Steps.trans stToR2 stRall) (.done (fun h => hretOut h.1)), .inl ?_⟩
      rw [hfEq]
      have hmZ : MemZ (fun a => Z a ∨ InFrame sp0 a) l2.mem r2.mem :=
        memZ_trans (memZ_weaken hm2.memInv (fun _ h => .inl h)) (memZ_writePrologue_outside Z sp0 rf0 r2.mem)
      refine ⟨rfl, rfl, hm2.liveL, hm2.liveR, rfl, hm2.spR, ?_, ?_, hmZ⟩
      · simp [l5i, rf5h, rf5g, rf5f, rf5e, rf5c, r5d,
          read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 30#5),
          read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 29#5),
          read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 28#5),
          read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 21#5),
          read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 22#5),
          read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 19#5),
          read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 20#5)]
      · intro j hj
        have hj0 : j ≠ 0#5 := by intro h; subst h; simp at hj
        have hj8 : j ≠ 8#5 := by intro h; subst h; simp at hj
        have hj9 : j ≠ 9#5 := by intro h; subst h; simp at hj
        have hj10 : j ≠ 10#5 := by intro h; subst h; simp at hj
        have hR : r5d.regs.read j = rf0.read j := by
          simp [r5d, rfR5b, read_write_ne _ hj0, read_write_ne _ hj9, hm2.regsR j hj8 hj9 hj10]
        rw [hR]
        by_cases h30 : j = 30#5; · subst h30; simp [l5i, rf5h]
        by_cases h29 : j = 29#5; · subst h29; simp [l5i, rf5h, h30]
        by_cases h28 : j = 28#5; · subst h28; simp [l5i, rf5h, rf5g, h30, h29]
        by_cases h21 : j = 21#5; · subst h21; simp [l5i, rf5h, rf5g, rf5f, h30, h29, h28]
        by_cases h22 : j = 22#5; · subst h22; simp [l5i, rf5h, rf5g, rf5f, h30, h29, h28, h21]
        by_cases h19 : j = 19#5; · subst h19; simp [l5i, rf5h, rf5g, rf5f, rf5e, h30, h29, h28, h21, h22]
        by_cases h20 : j = 20#5; · subst h20; simp [l5i, rf5h, rf5g, rf5f, rf5e, h30, h29, h28, h21, h22, h19]
        simp [l5i, rf5h, rf5g, rf5f, rf5e, rf5c, rf5b,
          read_write_ne _ h30, read_write_ne _ h29, read_write_ne _ h28,
          read_write_ne _ h21, read_write_ne _ h22, read_write_ne _ h19, read_write_ne _ h20,
          read_write_ne _ hj0, read_write_ne _ hj9, hm2.regsL j hj8 hj9 hj10 h19 h29]
    · -- **COLD EXIT 3b** (2nd fcmp failed -> both jump to `0x16c575c` with identical state & stack!)
      let l5a : State := { l4c with pc := 0x16c575c#64 }
      let r5a : State := { r4c with pc := 0x1f00084#64 }
      have stL4a : HwS l4c l5a := by
        have := hwStep_of_fetch (s := l4c) hm2.liveL (fetchMem_of_loaded hm2.loadL hfL738 hdL738) (by intro h; cases h)
        rw [exec_bCond] at this; simpa [l4c, l5a, hc3, State.setPC] using this
      have stR4a : HwS r4c r5a := by
        have := hwStep_of_fetch (s := r4c) hm2.liveR (fetchMem_of_loaded hm2.loadRO hfR074 hdR074) (by intro h; cases h)
        rw [exec_bCond] at this; simpa [r4c, r5a, hc3, State.setPC] using this
      have stLall : Core.Steps HwS (InD DL) l2 l5a :=
        .step ⟨memDL_of 0x16c5720#64 hpcL2 (by decide), hm2.liveL⟩ stL2a
        (.step ⟨memDL_of 0x16c5724#64 rfl (by decide), hm2.liveL⟩ stL2b
        (.step ⟨memDL_of 0x16c5728#64 rfl (by decide), hm2.liveL⟩ stL2c
        (.step ⟨memDL_of 0x16c572c#64 rfl (by decide), hm2.liveL⟩ stL3a
        (.step ⟨memDL_of 0x16c5730#64 rfl (by decide), hm2.liveL⟩ stL3b
        (.step ⟨memDL_of 0x16c5734#64 rfl (by decide), hm2.liveL⟩ stL3c
        (.step ⟨memDL_of 0x16c5738#64 rfl (by decide), hm2.liveL⟩ stL4a (.refl _)))))))
      have hfEq : f = l5a := run_end_of_not_mem (run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) stLall runL2)
        (by show ¬ DL.mem 0x16c575c#64; decide)
      have stCold := opt_cold_exit_75c (Z := Z) (sp0 := sp0) (rf0 := rf0) (r := r5a)
        rfl hm2.liveR hm2.loadRO hm2.spR hm2.memOkR.stack
        (fun j h8 h9 h10 => by simp [r5a, r4c, read_write_ne _ h9, hm2.regsR j h8 h9 h10])
      have stRall : Core.Steps HwS (InD DR) r2 _ :=
        .step ⟨memDR_of 0x1f0005c#64 hpcR2 (by decide), hm2.liveR⟩ stR2a
        (.step ⟨memDR_of 0x1f00060#64 rfl (by decide), hm2.liveR⟩ stR2b
        (.step ⟨memDR_of 0x1f00064#64 rfl (by decide), hm2.liveR⟩ stR2c
        (.step ⟨memDR_of 0x1f00068#64 rfl (by decide), hm2.liveR⟩ stR3a
        (.step ⟨memDR_of 0x1f0006c#64 rfl (by decide), hm2.liveR⟩ stR3b
        (.step ⟨memDR_of 0x1f00070#64 rfl (by decide), hm2.liveR⟩ stR3c
        (.step ⟨memDR_of 0x1f00074#64 rfl (by decide), hm2.liveR⟩ stR4a stCold))))))
      refine ⟨_, steps_trans_run (Core.Steps.trans stToR2 stRall) (.done (fun h => absurd h.1 (by show ¬ DR.mem 0x16c575c#64; decide))), .inr ?_⟩
      rw [hfEq]
      refine ⟨.inl rfl, rfl, hm2.liveL, hm2.liveR, hm2.spL, ?_, ?_, rfl, rfl, hm2.memInv⟩
      · apply regFile_ext; intro j
        by_cases h9 : j = 9#5
        · subst h9; simp [l5a, l4c, r5a, r4c,
            read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 19#5),
            read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 29#5)]
        · have := congrFun (congrArg RegFile.read (midRel_cold_regs_eq hm2)) j
          by_cases h19 : j = 19#5
          · subst h19; simp [l5a, l4c, r5a, r4c, read_write_ne _ h9, hm2.x19L]
          · by_cases h29 : j = 29#5
            · subst h29; simp [l5a, l4c, r5a, r4c, read_write_ne _ h9, read_write_ne _ h19, hm2.x29L]
            · simpa [l5a, l4c, r5a, r4c, read_write_ne _ h9, read_write_ne _ h19, read_write_ne _ h29] using this
      · simp [l5a, l4c, r5a, r4c, hm2.vregsEq]
  · -- **COLD EXIT 3a** (1st fcmp failed -> both jump to `0x16c575c` with identical state & stack!)
    let l3c : State := { l3b with pc := 0x16c575c#64 }
    let r3c : State := { r3b with pc := 0x1f00084#64 }
    have stL2c : HwS l3b l3c := by
      have := hwStep_of_fetch (s := l3b) hm2.liveL (fetchMem_of_loaded hm2.loadL hfL728 hdL728) (by intro h; cases h)
      rw [exec_bCond] at this; simpa [l3b, l3c, hc2, State.setPC] using this
    have stR2c : HwS r3b r3c := by
      have := hwStep_of_fetch (s := r3b) hm2.liveR (fetchMem_of_loaded hm2.loadRO hfR064 hdR064) (by intro h; cases h)
      rw [exec_bCond] at this; simpa [r3b, r3c, hc2, State.setPC] using this
    have stLall : Core.Steps HwS (InD DL) l2 l3c :=
      .step ⟨memDL_of 0x16c5720#64 hpcL2 (by decide), hm2.liveL⟩ stL2a
      (.step ⟨memDL_of 0x16c5724#64 rfl (by decide), hm2.liveL⟩ stL2b
      (.step ⟨memDL_of 0x16c5728#64 rfl (by decide), hm2.liveL⟩ stL2c (.refl _)))
    have hfEq : f = l3c := run_end_of_not_mem (run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) stLall runL2)
      (by show ¬ DL.mem 0x16c575c#64; decide)
    have stCold := opt_cold_exit_75c (Z := Z) (sp0 := sp0) (rf0 := rf0) (r := r3c)
      rfl hm2.liveR hm2.loadRO hm2.spR hm2.memOkR.stack (fun j h8 h9 h10 => hm2.regsR j h8 h9 h10)
    have stRall : Core.Steps HwS (InD DR) r2 _ :=
      .step ⟨memDR_of 0x1f0005c#64 hpcR2 (by decide), hm2.liveR⟩ stR2a
      (.step ⟨memDR_of 0x1f00060#64 rfl (by decide), hm2.liveR⟩ stR2b
      (.step ⟨memDR_of 0x1f00064#64 rfl (by decide), hm2.liveR⟩ stR2c stCold))
    refine ⟨_, steps_trans_run (Core.Steps.trans stToR2 stRall) (.done (fun h => absurd h.1 (by show ¬ DR.mem 0x16c575c#64; decide))), .inr ?_⟩
    rw [hfEq]
    exact ⟨.inl rfl, rfl, hm2.liveL, hm2.liveR, hm2.spL,
      by show l2.regs = (r2.regs.write 29#5 (sp0 - 64#64)).write 19#5 (rf0.read 0#5); exact midRel_cold_regs_eq hm2,
      by simp [l3c, l3b, r3c, r3b, hm2.vregsEq], rfl, rfl, hm2.memInv⟩

/-- Lockstep search loop matching from `(0x16c56ec, 0x1f00028)` for **arbitrary / unbounded** trip counts! -/
theorem match_loop {Z : Word → Prop} {l0 r0 : State} (hretOut : ¬ DR.mem (l0.regs.read 30#5)) :
    ∀ (steps : Nat) (l r f : State),
      MidRel Z l0.sp l0.regs l r →
      l.pc = 0x16c56ec#64 → r.pc = 0x1f00028#64 →
      RunN HwS (InD DL) steps l f →
      ∃ g, Core.Run HwS (InD DR) r g ∧ ExitObs Z l0 r0 f g := by
  intro steps
  induction steps using Nat.strongRecOn with
  | ind steps ih =>
    intro l r f hm hpcL hpcR runLN
    let sp0 := l0.sp
    let rf0 := l0.regs
    let obj := rf0.read 0#5
    have hL6ec : (cacheOrigCode.fetch 0x16c56ec#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.RegOffset (.gpr 9#5) (.gpr 8#5) .UXTX 3)) := by rfl
    have hL6f0 : (cacheOrigCode.fetch 0x16c56f0#64).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 2#5 0#5) := by rfl
    have hL6f4 : (cacheOrigCode.fetch 0x16c56f4#64).bind Arm64.decode = some (.bCond .EQ 24#64) := by rfl
    have hL6f8 : (cacheOrigCode.fetch 0x16c56f8#64).bind Arm64.decode = some (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false) := by rfl
    have hL6fc : (cacheOrigCode.fetch 0x16c56fc#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 10#5) (.gpr 8#5) .LSL 0) := by rfl
    have hL700 : (cacheOrigCode.fetch 0x16c5700#64).bind Arm64.decode = some (.str .X64 (.gpr 8#5) (.Offset (.gpr 19#5) 8#64)) := by rfl
    have hL704 : (cacheOrigCode.fetch 0x16c5704#64).bind Arm64.decode = some (.bCond .NE (-24#64)) := by rfl
    have hL708 : (cacheOrigCode.fetch 0x16c5708#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 10#5) .LSL 0) := by rfl
    have hR028 : (cacheOptCode.fetch 0x1f00028#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.RegOffset (.gpr 9#5) (.gpr 8#5) .UXTX 3)) := by rfl
    have hR02c : (cacheOptCode.fetch 0x1f0002c#64).bind Arm64.decode = some (.fpCompare 1#2 0#5 0#2 2#5 0#5) := by rfl
    have hR030 : (cacheOptCode.fetch 0x1f00030#64).bind Arm64.decode = some (.bCond .EQ 24#64) := by rfl
    have hR034 : (cacheOptCode.fetch 0x1f00034#64).bind Arm64.decode = some (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false) := by rfl
    have hR038 : (cacheOptCode.fetch 0x1f00038#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 10#5) (.gpr 8#5) .LSL 0) := by rfl
    have hR03c : (cacheOptCode.fetch 0x1f0003c#64).bind Arm64.decode = some (.str .X64 (.gpr 8#5) (.Offset (.gpr 0#5) 8#64)) := by rfl
    have hR040 : (cacheOptCode.fetch 0x1f00040#64).bind Arm64.decode = some (.bCond .NE (-24#64)) := by rfl
    have hR044 : (cacheOptCode.fetch 0x1f00044#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 10#5) .LSL 0) := by rfl
    obtain ⟨_, hfL6ec, hdL6ec⟩ := Option.bind_eq_some_iff.mp hL6ec
    obtain ⟨_, hfL6f0, hdL6f0⟩ := Option.bind_eq_some_iff.mp hL6f0
    obtain ⟨_, hfL6f4, hdL6f4⟩ := Option.bind_eq_some_iff.mp hL6f4
    obtain ⟨_, hfL6f8, hdL6f8⟩ := Option.bind_eq_some_iff.mp hL6f8
    obtain ⟨_, hfL6fc, hdL6fc⟩ := Option.bind_eq_some_iff.mp hL6fc
    obtain ⟨_, hfL700, hdL700⟩ := Option.bind_eq_some_iff.mp hL700
    obtain ⟨_, hfL704, hdL704⟩ := Option.bind_eq_some_iff.mp hL704
    obtain ⟨_, hfL708, hdL708⟩ := Option.bind_eq_some_iff.mp hL708
    obtain ⟨_, hfR028, hdR028⟩ := Option.bind_eq_some_iff.mp hR028
    obtain ⟨_, hfR02c, hdR02c⟩ := Option.bind_eq_some_iff.mp hR02c
    obtain ⟨_, hfR030, hdR030⟩ := Option.bind_eq_some_iff.mp hR030
    obtain ⟨_, hfR034, hdR034⟩ := Option.bind_eq_some_iff.mp hR034
    obtain ⟨_, hfR038, hdR038⟩ := Option.bind_eq_some_iff.mp hR038
    obtain ⟨_, hfR03c, hdR03c⟩ := Option.bind_eq_some_iff.mp hR03c
    obtain ⟨_, hfR040, hdR040⟩ := Option.bind_eq_some_iff.mp hR040
    obtain ⟨_, hfR044, hdR044⟩ := Option.bind_eq_some_iff.mp hR044
    have hd2Eq : l.mem.read64 (l.regs.read 9#5 + (l.regs.read 8#5 <<< 3)) =
        r.mem.read64 (r.regs.read 9#5 + (r.regs.read 8#5 <<< 3)) := by
      rw [← hm.x8Eq]; exact midRel_times_at_eq hm (l.regs.read 8#5)
    let d2 := l.mem.read64 (l.regs.read 9#5 + (l.regs.read 8#5 <<< 3))
    let ps1 := evalFpCmp64 false d2 (l.readVReg64 0#5)
    let f1 := l.fpsr ||| evalFpCmpFlags64 false d2 (l.readVReg64 0#5)
    let l1 : State := { l with pc := 0x16c56f0#64, vregs := l.vregs.write 2#5 (d2.zeroExtend 128) }
    let l2 : State := { l with pc := 0x16c56f4#64, vregs := l.vregs.write 2#5 (d2.zeroExtend 128), pstate := ps1, fpsr := f1 }
    let r1 : State := { r with pc := 0x1f0002c#64, vregs := r.vregs.write 2#5 (d2.zeroExtend 128) }
    let r2 : State := { r with pc := 0x1f00030#64, vregs := r.vregs.write 2#5 (d2.zeroExtend 128), pstate := ps1, fpsr := f1 }
    have hrdL : l.mem.canRead (l.regs.read 9#5 + (l.regs.read 8#5 <<< 3)) 8 = true := by
      rw [hm.x9Times]; exact (hm.memOkL.rdTimes (l.regs.read 8#5)).1
    have hrdR : r.mem.canRead (r.regs.read 9#5 + (r.regs.read 8#5 <<< 3)) 8 = true := by
      rw [← hm.x9Eq, hm.x9Times, midRel_times_eq hm]; exact (hm.memOkR.rdTimes (r.regs.read 8#5)).1
    have stL0 : HwS l l1 := by
      have := hwStep_of_fetch (s := l) hm.liveL (fetchMem_of_loaded hm.loadL (hpcL ▸ hfL6ec) hdL6ec) (by intro h; cases h)
      rw [exec_ldr_d_reg_lsl3 l 2#5 (by decide) (by decide) hrdL] at this
      simpa [l1, d2, hpcL, State.advancePC, setD] using this
    have stL1 : HwS l1 l2 := by
      have := hwStep_of_fetch (s := l1) hm.liveL (fetchMem_of_loaded hm.loadL hfL6f0 hdL6f0) (by intro h; cases h)
      rw [exec_fcmp_reg64 l1 2#5 0#5] at this
      have h2 : l1.readVReg64 2#5 = d2 := by show (setD l 2#5 d2).readVReg64 2#5 = d2; rw [readVReg64_setD_eq]
      have h0 : l1.readVReg64 0#5 = l.readVReg64 0#5 := by show (setD l 2#5 d2).readVReg64 0#5 = _; rw [readVReg64_setD_ne _ (by decide)]
      simpa [l1, l2, ps1, f1, h2, h0, State.advancePC, State.setPState, State.orFpsr] using this
    have stR0 : HwS r r1 := by
      have := hwStep_of_fetch (s := r) hm.liveR (fetchMem_of_loaded hm.loadRO (hpcR ▸ hfR028) hdR028) (by intro h; cases h)
      rw [exec_ldr_d_reg_lsl3 r 2#5 (by decide) (by decide) hrdR] at this
      simpa [r1, d2, hd2Eq, hpcR, State.advancePC, setD] using this
    have stR1 : HwS r1 r2 := by
      have := hwStep_of_fetch (s := r1) hm.liveR (fetchMem_of_loaded hm.loadRO hfR02c hdR02c) (by intro h; cases h)
      rw [exec_fcmp_reg64 r1 2#5 0#5] at this
      have h2 : r1.readVReg64 2#5 = d2 := by show (setD r 2#5 d2).readVReg64 2#5 = d2; rw [readVReg64_setD_eq]
      have h0 : r1.readVReg64 0#5 = l.readVReg64 0#5 := by
        show (setD r 2#5 d2).readVReg64 0#5 = _; rw [readVReg64_setD_ne _ (by decide)]
        simp [State.readVReg64, State.readVReg128, hm.vregsEq]
      simpa [r1, r2, ps1, f1, h2, h0, hm.fpsrEq, State.advancePC, State.setPState, State.orFpsr] using this
    cases hc1 : ConditionHolds .EQ ps1
    · -- Not found yet: increment `x8`, compare `x10` vs `x8`, store `x8` to `[obj, #8]`, branch if `ne`!
      let x8' := l.regs.read 8#5 + 1#64
      let ps2 := (AddWithCarry64 (l.regs.read 10#5) (~~~x8') true).2
      let l3 : State := { l with pc := 0x16c56f8#64, vregs := l1.vregs, pstate := ps1, fpsr := f1 }
      let l4 : State := { l with pc := 0x16c56fc#64, regs := l.regs.write 8#5 x8', vregs := l1.vregs, pstate := ps1, fpsr := f1 }
      let l5 : State := { l with pc := 0x16c5700#64, regs := l.regs.write 8#5 x8', vregs := l1.vregs, pstate := ps2, fpsr := f1 }
      let l6 : State := { l with pc := 0x16c5704#64, regs := l.regs.write 8#5 x8', vregs := l1.vregs, pstate := ps2, fpsr := f1, mem := l.mem.write64 (obj + 8#64) x8' }
      let r3 : State := { r with pc := 0x1f00034#64, vregs := r1.vregs, pstate := ps1, fpsr := f1 }
      let r4 : State := { r with pc := 0x1f00038#64, regs := r.regs.write 8#5 x8', vregs := r1.vregs, pstate := ps1, fpsr := f1 }
      let r5 : State := { r with pc := 0x1f0003c#64, regs := r.regs.write 8#5 x8', vregs := r1.vregs, pstate := ps2, fpsr := f1 }
      let r6 : State := { r with pc := 0x1f00040#64, regs := r.regs.write 8#5 x8', vregs := r1.vregs, pstate := ps2, fpsr := f1, mem := r.mem.write64 (obj + 8#64) x8' }
      have stL2 : HwS l2 l3 := by
        have := hwStep_of_fetch (s := l2) hm.liveL (fetchMem_of_loaded hm.loadL hfL6f4 hdL6f4) (by intro h; cases h)
        rw [exec_bCond] at this; simpa [l2, l3, hc1, State.advancePC] using this
      have stL3 : HwS l3 l4 := by
        have := hwStep_of_fetch (s := l3) hm.liveL (fetchMem_of_loaded hm.loadL hfL6f8 hdL6f8) (by intro h; cases h)
        rw [exec_add_imm64 l3 (by decide) (by decide) 1#12] at this
        simpa [l3, l4, l2, l1, x8', State.advancePC, setR] using this
      have stL4 : HwS l4 l5 := by
        have := hwStep_of_fetch (s := l4) hm.liveL (fetchMem_of_loaded hm.loadL hfL6fc hdL6fc) (by intro h; cases h)
        rw [exec_cmp_reg l4 (by decide) (by decide)] at this
        simpa [l4, l5, ps2, State.advancePC, State.setPState, read_write_eq,
          read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 8#5)] using this
      have stL5 : HwS l5 l6 := by
        have h19 : l5.regs.read 19#5 = obj := by simp [l5, obj, rf0, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 8#5), hm.x19L]
        have := hwStep_of_fetch (s := l5) hm.liveL (fetchMem_of_loaded hm.loadL hfL700 hdL700) (by intro h; cases h)
        rw [exec_str64_off l5 (by decide) (by decide) 8#64 (by simpa [l5, h19] using hm.memOkL.wr8)] at this
        simpa [l5, l6, h19, State.advancePC, State.setMem] using this
      have stR2 : HwS r2 r3 := by
        have := hwStep_of_fetch (s := r2) hm.liveR (fetchMem_of_loaded hm.loadRO hfR030 hdR030) (by intro h; cases h)
        rw [exec_bCond] at this; simpa [r2, r3, hc1, State.advancePC] using this
      have stR3 : HwS r3 r4 := by
        have := hwStep_of_fetch (s := r3) hm.liveR (fetchMem_of_loaded hm.loadRO hfR034 hdR034) (by intro h; cases h)
        rw [exec_add_imm64 r3 (by decide) (by decide) 1#12] at this
        simpa [r3, r4, x8', hm.x8Eq, State.advancePC, setR] using this
      have stR4 : HwS r4 r5 := by
        have := hwStep_of_fetch (s := r4) hm.liveR (fetchMem_of_loaded hm.loadRO hfR038 hdR038) (by intro h; cases h)
        rw [exec_cmp_reg r4 (by decide) (by decide)] at this
        simpa [r4, r5, ps2, hm.x10Eq, State.advancePC, State.setPState, read_write_eq,
          read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 8#5)] using this
      have stR5 : HwS r5 r6 := by
        have h0 : r5.regs.read 0#5 = obj := by
          simp [r5, obj, rf0, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 8#5), hm.regsR 0#5 (by decide) (by decide) (by decide)]
        have := hwStep_of_fetch (s := r5) hm.liveR (fetchMem_of_loaded hm.loadRO hfR03c hdR03c) (by intro h; cases h)
        rw [exec_str64_off r5 (by decide) (by decide) 8#64 (by simpa [r5, h0] using hm.memOkR.wr8)] at this
        simpa [r5, r6, h0, State.advancePC, State.setMem] using this
      have hl6L : cacheOrigCode.LoadedA l6.mem := loadedA_write64 hm.loadL hm.memOkL.wr8
      have hl6R : cacheOptCode.LoadedA r6.mem := loadedA_write64 hm.loadRO hm.memOkR.wr8
      have hmemInv6 : MemZ Z l6.mem (writePrologue sp0 rf0 r6.mem) := by
        show MemZ Z (l.mem.write64 (obj + 8#64) x8') (writePrologue sp0 rf0 (r.mem.write64 (obj + 8#64) x8'))
        rw [← writePrologue_comm_write64 sp0 rf0 r.mem (obj + 8#64) x8' (fun j hj => (hm.memOkR.disj8 j hj).2)]
        exact hm.memInv.write64 _ _
      cases hc2 : ConditionHolds .NE ps2
      · -- Exhausted loop (`x8' == x10`): `mov x8, x10` then exit to post-loop `(0x16c570c, 0x1f00048)`!
        let l7 : State := { l6 with pc := 0x16c5708#64 }
        let l8 : State := { l7 with pc := 0x16c570c#64, regs := l.regs.write 8#5 (l.regs.read 10#5) }
        let r7 : State := { r6 with pc := 0x1f00044#64 }
        let r8 : State := { r7 with pc := 0x1f00048#64, regs := r.regs.write 8#5 (r.regs.read 10#5) }
        have stL6 : HwS l6 l7 := by
          have := hwStep_of_fetch (s := l6) hm.liveL (fetchMem_of_loaded hl6L hfL704 hdL704) (by intro h; cases h)
          rw [exec_bCond] at this; simpa [l6, l7, hc2, State.advancePC] using this
        have stL7 : HwS l7 l8 := by
          have := hwStep_of_fetch (s := l7) hm.liveL (fetchMem_of_loaded hl6L hfL708 hdL708) (by intro h; cases h)
          rw [exec_mov64 l7 (by decide) (by decide)] at this
          simpa [l7, l8, l6, l5, l4, State.advancePC, setR, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 8#5), reg_write_same] using this
        have stR6 : HwS r6 r7 := by
          have := hwStep_of_fetch (s := r6) hm.liveR (fetchMem_of_loaded hl6R hfR040 hdR040) (by intro h; cases h)
          rw [exec_bCond] at this; simpa [r6, r7, hc2, State.advancePC] using this
        have stR7 : HwS r7 r8 := by
          have := hwStep_of_fetch (s := r7) hm.liveR (fetchMem_of_loaded hl6R hfR044 hdR044) (by intro h; cases h)
          rw [exec_mov64 r7 (by decide) (by decide)] at this
          simpa [r7, r8, r6, r5, r4, State.advancePC, setR, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 8#5), reg_write_same] using this
        have stLall : Core.Steps HwS (InD DL) l l8 :=
          .step ⟨memDL_of 0x16c56ec#64 hpcL (by decide), hm.liveL⟩ stL0
          (.step ⟨memDL_of 0x16c56f0#64 rfl (by decide), hm.liveL⟩ stL1
          (.step ⟨memDL_of 0x16c56f4#64 rfl (by decide), hm.liveL⟩ stL2
          (.step ⟨memDL_of 0x16c56f8#64 rfl (by decide), hm.liveL⟩ stL3
          (.step ⟨memDL_of 0x16c56fc#64 rfl (by decide), hm.liveL⟩ stL4
          (.step ⟨memDL_of 0x16c5700#64 rfl (by decide), hm.liveL⟩ stL5
          (.step ⟨memDL_of 0x16c5704#64 rfl (by decide), hm.liveL⟩ stL6
          (.step ⟨memDL_of 0x16c5708#64 rfl (by decide), hm.liveL⟩ stL7 (.refl _))))))))
        have stRall : Core.Steps HwS (InD DR) r r8 :=
          .step ⟨memDR_of 0x1f00028#64 hpcR (by decide), hm.liveR⟩ stR0
          (.step ⟨memDR_of 0x1f0002c#64 rfl (by decide), hm.liveR⟩ stR1
          (.step ⟨memDR_of 0x1f00030#64 rfl (by decide), hm.liveR⟩ stR2
          (.step ⟨memDR_of 0x1f00034#64 rfl (by decide), hm.liveR⟩ stR3
          (.step ⟨memDR_of 0x1f00038#64 rfl (by decide), hm.liveR⟩ stR4
          (.step ⟨memDR_of 0x1f0003c#64 rfl (by decide), hm.liveR⟩ stR5
          (.step ⟨memDR_of 0x1f00040#64 rfl (by decide), hm.liveR⟩ stR6
          (.step ⟨memDR_of 0x1f00044#64 rfl (by decide), hm.liveR⟩ stR7 (.refl _))))))))
        have hm8 : MidRel Z sp0 rf0 l8 r8 := {
          liveL := hm.liveL, liveR := hm.liveR, spL := hm.spL, spR := hm.spR
          x19L := by simp [l8, rf0, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 8#5), hm.x19L]
          x29L := by simp [l8, sp0, read_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 8#5), hm.x29L]
          x8Eq := by simp [l8, r8, hm.x10Eq]
          x9Eq := by simp [l8, r8, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5), hm.x9Eq]
          x10Eq := by simp [l8, r8, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 8#5), hm.x10Eq]
          regsR := fun j h8 h9 h10 => by simp [r8, rf0, read_write_ne _ h8, hm.regsR j h8 h9 h10]
          regsL := fun j h8 h9 h10 h19 h29 => by simp [l8, rf0, read_write_ne _ h8, hm.regsL j h8 h9 h10 h19 h29]
          vregsEq := by simp [l8, l7, l6, l1, r8, r7, r6, r1, hm.vregsEq]
          fpsrEq := rfl, memInv := hmemInv6, loadL := hl6L, loadRO := hl6R
          memOkL := cacheMemOk_write_idx hm.memOkL x8', memOkR := cacheMemOk_write_idx hm.memOkR x8'
          x9Times := by
            simp only [l8, l7, l6, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5)]
            rw [read64_write64_disjoint l.mem (disjoint8_symm (fun j k hj hk => hm.memOkL.noAlias40 j hj k hk)) x8']; exact hm.x9Times }
        obtain ⟨g, runR8, hobs⟩ := match_post_loop hm8 rfl rfl hretOut
          (run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) stLall (runN_to_run runLN))
        exact ⟨g, steps_trans_run stRall runR8, hobs⟩
      · -- Loop back-edge taken (`x8' ≠ x10`): strictly fewer remaining steps -> apply strong IH!
        let l7 : State := { l6 with pc := 0x16c56ec#64 }
        let r7 : State := { r6 with pc := 0x1f00028#64 }
        have stL6 : HwS l6 l7 :=
          hwStep_bCond_to (s := l6) (target := 0x16c56ec#64) hm.liveL (fetchMem_of_loaded hl6L hfL704 hdL704)
            (by simpa [l6] using hc2) (by show (0x16c5704#64 : Word) + (-24#64) = 0x16c56ec#64; decide)
        have stR6 : HwS r6 r7 :=
          hwStep_bCond_to (s := r6) (target := 0x1f00028#64) hm.liveR (fetchMem_of_loaded hl6R hfR040 hdR040)
            (by simpa [r6] using hc2) (by show (0x1f00040#64 : Word) + (-24#64) = 0x1f00028#64; decide)
        obtain ⟨m1, hlt1, rN1⟩ := runN_drop_step (hwStep_det Arm64.noSyscalls (InD DL)) stL0 runLN ⟨memDL_of 0x16c56ec#64 hpcL (by decide), hm.liveL⟩
        have stRestL : Core.Steps HwS (InD DL) l1 l7 :=
          .step ⟨memDL_of 0x16c56f0#64 rfl (by decide), hm.liveL⟩ stL1
          (.step ⟨memDL_of 0x16c56f4#64 rfl (by decide), hm.liveL⟩ stL2
          (.step ⟨memDL_of 0x16c56f8#64 rfl (by decide), hm.liveL⟩ stL3
          (.step ⟨memDL_of 0x16c56fc#64 rfl (by decide), hm.liveL⟩ stL4
          (.step ⟨memDL_of 0x16c5700#64 rfl (by decide), hm.liveL⟩ stL5
          (.step ⟨memDL_of 0x16c5704#64 rfl (by decide), hm.liveL⟩ stL6 (.refl _))))))
        obtain ⟨m2, hle2, rN7⟩ := runN_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) stRestL rN1
        have hm7 : MidRel Z sp0 rf0 l7 r7 := {
          liveL := hm.liveL, liveR := hm.liveR, spL := hm.spL, spR := hm.spR
          x19L := by simp [l7, l6, rf0, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 8#5), hm.x19L]
          x29L := by simp [l7, l6, sp0, read_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 8#5), hm.x29L]
          x8Eq := by simp [l7, l6, r7, r6]
          x9Eq := by simp [l7, l6, r7, r6, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5), hm.x9Eq]
          x10Eq := by simp [l7, l6, r7, r6, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 8#5), hm.x10Eq]
          regsR := fun j h8 h9 h10 => by simp [r7, r6, rf0, read_write_ne _ h8, hm.regsR j h8 h9 h10]
          regsL := fun j h8 h9 h10 h19 h29 => by simp [l7, l6, rf0, read_write_ne _ h8, hm.regsL j h8 h9 h10 h19 h29]
          vregsEq := by simp [l7, l6, l1, r7, r6, r1, hm.vregsEq]
          fpsrEq := rfl, memInv := hmemInv6, loadL := hl6L, loadRO := hl6R
          memOkL := cacheMemOk_write_idx hm.memOkL x8', memOkR := cacheMemOk_write_idx hm.memOkR x8'
          x9Times := by
            simp only [l7, l6, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5)]
            rw [read64_write64_disjoint l.mem (disjoint8_symm (fun j k hj hk => hm.memOkL.noAlias40 j hj k hk)) x8']; exact hm.x9Times }
        obtain ⟨g, runR7, hobs⟩ := ih m2 (by omega) l7 r7 f hm7 rfl rfl rN7
        have stRall : Core.Steps HwS (InD DR) r r7 :=
          .step ⟨memDR_of 0x1f00028#64 hpcR (by decide), hm.liveR⟩ stR0
          (.step ⟨memDR_of 0x1f0002c#64 rfl (by decide), hm.liveR⟩ stR1
          (.step ⟨memDR_of 0x1f00030#64 rfl (by decide), hm.liveR⟩ stR2
          (.step ⟨memDR_of 0x1f00034#64 rfl (by decide), hm.liveR⟩ stR3
          (.step ⟨memDR_of 0x1f00038#64 rfl (by decide), hm.liveR⟩ stR4
          (.step ⟨memDR_of 0x1f0003c#64 rfl (by decide), hm.liveR⟩ stR5
          (.step ⟨memDR_of 0x1f00040#64 rfl (by decide), hm.liveR⟩ stR6 (.refl _)))))))
        exact ⟨g, steps_trans_run stRall runR7, hobs⟩
    · -- Match found (`fcmp ==`): exit loop directly to post-loop `(0x16c570c, 0x1f00048)`!
      let l3 : State := { l2 with pc := 0x16c570c#64 }
      let r3 : State := { r2 with pc := 0x1f00048#64 }
      have stL2 : HwS l2 l3 := by
        have := hwStep_of_fetch (s := l2) hm.liveL (fetchMem_of_loaded hm.loadL hfL6f4 hdL6f4) (by intro h; cases h)
        rw [exec_bCond] at this; simpa [l2, l3, hc1, State.setPC] using this
      have stR2 : HwS r2 r3 := by
        have := hwStep_of_fetch (s := r2) hm.liveR (fetchMem_of_loaded hm.loadRO hfR030 hdR030) (by intro h; cases h)
        rw [exec_bCond] at this; simpa [r2, r3, hc1, State.setPC] using this
      have stLall : Core.Steps HwS (InD DL) l l3 :=
        .step ⟨memDL_of 0x16c56ec#64 hpcL (by decide), hm.liveL⟩ stL0
        (.step ⟨memDL_of 0x16c56f0#64 rfl (by decide), hm.liveL⟩ stL1
        (.step ⟨memDL_of 0x16c56f4#64 rfl (by decide), hm.liveL⟩ stL2 (.refl _)))
      have stRall : Core.Steps HwS (InD DR) r r3 :=
        .step ⟨memDR_of 0x1f00028#64 hpcR (by decide), hm.liveR⟩ stR0
        (.step ⟨memDR_of 0x1f0002c#64 rfl (by decide), hm.liveR⟩ stR1
        (.step ⟨memDR_of 0x1f00030#64 rfl (by decide), hm.liveR⟩ stR2 (.refl _)))
      have hm3 : MidRel Z sp0 rf0 l3 r3 := {
        liveL := hm.liveL, liveR := hm.liveR, spL := hm.spL, spR := hm.spR
        x19L := hm.x19L, x29L := hm.x29L, x8Eq := hm.x8Eq, x9Eq := hm.x9Eq, x10Eq := hm.x10Eq
        regsR := hm.regsR, regsL := hm.regsL
        vregsEq := by simp [l3, l2, r3, r2, hm.vregsEq]
        fpsrEq := rfl, memInv := hm.memInv, loadL := hm.loadL, loadRO := hm.loadRO
        memOkL := hm.memOkL, memOkR := hm.memOkR, x9Times := hm.x9Times }
      obtain ⟨g, runR3, hobs⟩ := match_post_loop hm3 rfl rfl hretOut
        (run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) stLall (runN_to_run runLN))
      exact ⟨g, steps_trans_run stRall runR3, hobs⟩

/-! ## 6. Entry Prefix Matching & Top-Level Standard NoCompiler Theorems -/

private theorem dec_Rb : (cacheHookCode.fetch 0x16c56a8#64).bind Arm64.decode = some (.b (0x1f00000#64 - 0x16c56a8#64)) := rfl
private theorem dec_L6c0 : (cacheOrigCode.fetch 0x16c56c0#64).bind Arm64.decode = some (.ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 0#5) 88#64)) := rfl
private theorem dec_L6c4 : (cacheOrigCode.fetch 0x16c56c4#64).bind Arm64.decode = some (.cbz .W32 false (.gpr 8#5) (0x16c58a8#64 - 0x16c56c4#64)) := rfl
private theorem dec_L6c8 : (cacheOrigCode.fetch 0x16c56c8#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) := rfl
private theorem dec_L6cc : (cacheOrigCode.fetch 0x16c56cc#64).bind Arm64.decode = some (.ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 0#5) 89#64)) := rfl
private theorem dec_L6d0 : (cacheOrigCode.fetch 0x16c56d0#64).bind Arm64.decode = some (.cbz .W32 true (.gpr 8#5) (0x16c58a8#64 - 0x16c56d0#64)) := rfl
private theorem dec_L6d4 : (cacheOrigCode.fetch 0x16c56d4#64).bind Arm64.decode = some (.ldp .W64 false (.gpr 9#5) (.gpr 10#5) (.Offset (.gpr 19#5) 40#64)) := rfl
private theorem dec_L6d8 : (cacheOrigCode.fetch 0x16c56d8#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 19#5) 8#64)) := rfl
private theorem dec_L6dc : (cacheOrigCode.fetch 0x16c56dc#64).bind Arm64.decode = some (.addSubShift .W64 .SUB (.gpr 10#5) (.gpr 10#5) (.gpr 9#5) .LSL 0) := rfl
private theorem dec_L6e0 : (cacheOrigCode.fetch 0x16c56e0#64).bind Arm64.decode = some (.bitfield .W64 .SBFM (.gpr 10#5) (.gpr 10#5) 3 63) := rfl
private theorem dec_L6e4 : (cacheOrigCode.fetch 0x16c56e4#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 8#5) (.gpr 10#5) .LSL 0) := rfl
private theorem dec_L6e8 : (cacheOrigCode.fetch 0x16c56e8#64).bind Arm64.decode = some (.bCond .CS 36#64) := rfl
private theorem dec_R000 : (cacheOptCode.fetch 0x1f00000#64).bind Arm64.decode = some (.ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 0#5) 88#64)) := rfl
private theorem dec_R004 : (cacheOptCode.fetch 0x1f00004#64).bind Arm64.decode = some (.cbz .W32 false (.gpr 8#5) (0x1f000c4#64 - 0x1f00004#64)) := rfl
private theorem dec_R008 : (cacheOptCode.fetch 0x1f00008#64).bind Arm64.decode = some (.ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 0#5) 89#64)) := rfl
private theorem dec_R00c : (cacheOptCode.fetch 0x1f0000c#64).bind Arm64.decode = some (.cbz .W32 true (.gpr 8#5) (0x1f000a4#64 - 0x1f0000c#64)) := rfl
private theorem dec_R010 : (cacheOptCode.fetch 0x1f00010#64).bind Arm64.decode = some (.ldp .W64 false (.gpr 9#5) (.gpr 10#5) (.Offset (.gpr 0#5) 40#64)) := rfl
private theorem dec_R014 : (cacheOptCode.fetch 0x1f00014#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 0#5) 8#64)) := rfl
private theorem dec_R018 : (cacheOptCode.fetch 0x1f00018#64).bind Arm64.decode = some (.addSubShift .W64 .SUB (.gpr 10#5) (.gpr 10#5) (.gpr 9#5) .LSL 0) := rfl
private theorem dec_R01c : (cacheOptCode.fetch 0x1f0001c#64).bind Arm64.decode = some (.bitfield .W64 .SBFM (.gpr 10#5) (.gpr 10#5) 3 63) := rfl
private theorem dec_R020 : (cacheOptCode.fetch 0x1f00020#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 8#5) (.gpr 10#5) .LSL 0) := rfl
private theorem dec_R024 : (cacheOptCode.fetch 0x1f00024#64).bind Arm64.decode = some (.bCond .CS 36#64) := rfl
private theorem dec_R0bc : (cacheOptCode.fetch 0x1f000bc#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) := rfl
private theorem dec_R0c0 : (cacheOptCode.fetch 0x1f000c0#64).bind Arm64.decode = some (.b (0x16c58a8#64 - 0x1f000c0#64)) := rfl
private theorem dec_R0dc : (cacheOptCode.fetch 0x1f000dc#64).bind Arm64.decode = some (.b (0x16c58a8#64 - 0x1f000dc#64)) := rfl

private theorem obj_add_40_8 (obj : Word) : obj + 40#64 + 8#64 = obj + 48#64 := by bv_decide

private theorem orig_entry_prologue {Z : Word → Prop} {l : State}
    (hpc : l.pc = 0x16c56a8#64) (hrun : l.status = .Running)
    (hl : cacheOrigCode.LoadedA l.mem) (hs : StackOk Z l.sp l.mem) :
    Core.Steps HwS (InD DL) l
      { l with pc := 0x16c56c0#64, sp := l.sp - 560#64,
               regs := l.regs.write 29#5 (l.sp - 64#64), mem := writePrologue l.sp l.regs l.mem } := by
  have hDL6 : ∀ k < 6, DL.mem (0x16c56a8#64 + BitVec.ofNat 64 (4 * k)) := by
    intro k hk; unfold DL Machine.Dom.mem
    simp only [List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq]
    have heq : 0x16c56a8#64 + BitVec.ofNat 64 (4 * k) - 0x16c56a8#64 = BitVec.ofNat 64 (4 * k) := by bv_decide
    rw [heq]; simp; omega
  exact steps_prologue (D := DL) (c := cacheOrigCode) (Z := Z) (s := l) (pc := 0x16c56a8#64)
    hpc hrun hl hs hDL6 rfl rfl rfl rfl rfl rfl

private theorem opt_cold_exit_8a8_1 {Z : Word → Prop} {sp0 : Word} {rf0 : RegFile} {r : State}
    (hpc : r.pc = 0x1f000a4#64) (hrun : r.status = .Running)
    (hl : cacheOptCode.LoadedA r.mem) (hsp : r.sp = sp0) (hs : StackOk Z sp0 r.mem)
    (hregs : ∀ j : BitVec 5, j ≠ 8#5 → r.regs.read j = rf0.read j) :
    Core.Steps HwS (InD DR) r
      { r with pc := 0x16c58a8#64, sp := sp0 - 560#64,
               regs := (r.regs.write 29#5 (sp0 - 64#64)).write 19#5 (rf0.read 0#5),
               mem := writePrologue sp0 rf0 r.mem } := by
  have hDa4 : ∀ k < 6, DR.mem (0x1f000a4#64 + BitVec.ofNat 64 (4 * k)) := by
    intro k hk; unfold DR Machine.Dom.mem
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
    right
    have heq : 0x1f000a4#64 + BitVec.ofNat 64 (4 * k) - 0x1f00000#64 = 0xa4#64 + BitVec.ofNat 64 (4 * k) := by bv_decide
    rw [heq, BitVec.toNat_add]; simp; omega
  have stP := steps_prologue (D := DR) (c := cacheOptCode) (Z := Z) (s := r) (pc := 0x1f000a4#64)
    hpc hrun hl (hsp ▸ hs) hDa4 rfl rfl rfl rfl rfl rfl
  have hwp : writePrologue r.sp r.regs r.mem = writePrologue sp0 rf0 r.mem := by
    unfold writePrologue
    rw [hsp, hregs 29#5 (by decide), hregs 30#5 (by decide), hregs 28#5 (by decide),
      hregs 22#5 (by decide), hregs 21#5 (by decide), hregs 20#5 (by decide), hregs 19#5 (by decide)]
  rw [hwp, hsp] at stP
  let r1 : State :=
    { r with pc := 0x1f000bc#64, sp := sp0 - 560#64,
             regs := r.regs.write 29#5 (sp0 - 64#64), mem := writePrologue sp0 rf0 r.mem }
  let r2 : State :=
    { r with pc := 0x1f000c0#64, sp := sp0 - 560#64,
             regs := (r.regs.write 29#5 (sp0 - 64#64)).write 19#5 (rf0.read 0#5),
             mem := writePrologue sp0 rf0 r.mem }
  let r3 : State :=
    { r with pc := 0x16c58a8#64, sp := sp0 - 560#64,
             regs := (r.regs.write 29#5 (sp0 - 64#64)).write 19#5 (rf0.read 0#5),
             mem := writePrologue sp0 rf0 r.mem }
  have hl1 : cacheOptCode.LoadedA r1.mem := loadedA_writePrologue hl hs
  obtain ⟨_, hfbc, hdbc⟩ := Option.bind_eq_some_iff.mp dec_R0bc
  obtain ⟨_, hfc0, hdc0⟩ := Option.bind_eq_some_iff.mp dec_R0c0
  have st1 : HwS r1 r2 := by
    have := hwStep_of_fetch (s := r1) hrun (fetchMem_of_loaded hl1 hfbc hdbc) (by intro h; cases h)
    rw [exec_mov64 r1 (by decide) (by decide)] at this
    simpa [r1, r2, State.advancePC, setR, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 29#5),
      hregs 0#5 (by decide)] using this
  have st2 : HwS r2 r3 :=
    hwStep_b_to (s := r2) (target := 0x16c58a8#64) hrun (fetchMem_of_loaded hl1 hfc0 hdc0)
  exact Core.Steps.trans stP
    (.step ⟨memDR_of 0x1f000bc#64 rfl (by decide), hrun⟩ st1
    (.step ⟨memDR_of 0x1f000c0#64 rfl (by decide), hrun⟩ st2 (.refl _)))

private theorem opt_cold_exit_8a8_0 {Z : Word → Prop} {sp0 : Word} {rf0 : RegFile} {r : State}
    (hpc : r.pc = 0x1f000c4#64) (hrun : r.status = .Running)
    (hl : cacheOptCode.LoadedA r.mem) (hsp : r.sp = sp0) (hs : StackOk Z sp0 r.mem)
    (hregs : ∀ j : BitVec 5, j ≠ 8#5 → r.regs.read j = rf0.read j) :
    Core.Steps HwS (InD DR) r
      { r with pc := 0x16c58a8#64, sp := sp0 - 560#64,
               regs := r.regs.write 29#5 (sp0 - 64#64),
               mem := writePrologue sp0 rf0 r.mem } := by
  have hDc4 : ∀ k < 6, DR.mem (0x1f000c4#64 + BitVec.ofNat 64 (4 * k)) := by
    intro k hk; unfold DR Machine.Dom.mem
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
    right
    have heq : 0x1f000c4#64 + BitVec.ofNat 64 (4 * k) - 0x1f00000#64 = 0xc4#64 + BitVec.ofNat 64 (4 * k) := by bv_decide
    rw [heq, BitVec.toNat_add]; simp; omega
  have stP := steps_prologue (D := DR) (c := cacheOptCode) (Z := Z) (s := r) (pc := 0x1f000c4#64)
    hpc hrun hl (hsp ▸ hs) hDc4 rfl rfl rfl rfl rfl rfl
  have hwp : writePrologue r.sp r.regs r.mem = writePrologue sp0 rf0 r.mem := by
    unfold writePrologue
    rw [hsp, hregs 29#5 (by decide), hregs 30#5 (by decide), hregs 28#5 (by decide),
      hregs 22#5 (by decide), hregs 21#5 (by decide), hregs 20#5 (by decide), hregs 19#5 (by decide)]
  rw [hwp, hsp] at stP
  let r1 : State :=
    { r with pc := 0x1f000dc#64, sp := sp0 - 560#64,
             regs := r.regs.write 29#5 (sp0 - 64#64), mem := writePrologue sp0 rf0 r.mem }
  let r2 : State :=
    { r with pc := 0x16c58a8#64, sp := sp0 - 560#64,
             regs := r.regs.write 29#5 (sp0 - 64#64), mem := writePrologue sp0 rf0 r.mem }
  have hl1 : cacheOptCode.LoadedA r1.mem := loadedA_writePrologue hl hs
  obtain ⟨_, hfdc, hddc⟩ := Option.bind_eq_some_iff.mp dec_R0dc
  have st1 : HwS r1 r2 :=
    hwStep_b_to (s := r1) (target := 0x16c58a8#64) hrun (fetchMem_of_loaded hl1 hfdc hddc)
  exact Core.Steps.trans stP (.step ⟨memDR_of 0x1f000dc#64 rfl (by decide), hrun⟩ st1 (.refl _))

/-- **Core Run-Matching Theorem** for `PathIndependentCache<double>::get` directly on `HwS`:
    connects entry `0x16c56a8` across ALL 4 exits (cold exit 1 `0x16c58a8`, cold exit 2 `0x16c58a8`,
    cold exit 3 `0x16c575c`, and fast `ret` to `x30`) for unbounded search lengths! -/
theorem cache_match_run {Z : Word → Prop} (l r f : State) (he : EntryRel Z l r)
    (runL : Core.Run HwS (InD DL) l f) :
    ∃ g, Core.Run HwS (InD DR) r g ∧ ExitObs Z l r f g := by
  let sp0 := l.sp
  let rf0 := l.regs
  let obj := rf0.read 0#5
  have stLP := orig_entry_prologue he.pcL he.liveL he.loadL he.memOkL.stack
  let lP : State :=
    { l with pc := 0x16c56c0#64, sp := sp0 - 560#64,
             regs := rf0.write 29#5 (sp0 - 64#64), mem := writePrologue sp0 rf0 l.mem }
  have hlP : cacheOrigCode.LoadedA lP.mem := loadedA_writePrologue he.loadL he.memOkL.stack
  have hmOkLP : CacheMemOk Z sp0 obj lP.mem := cacheMemOk_writePrologue he.memOkL
  have hmemInvP : MemZ Z lP.mem (writePrologue sp0 rf0 r.mem) := memZ_writePrologue_cong sp0 rf0 he.memZ
  have runLP := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) stLP runL
  obtain ⟨_, hfRb, hdRb⟩ := Option.bind_eq_some_iff.mp dec_Rb
  let r0 : State := { r with pc := 0x1f00000#64 }
  have stRb : HwS r r0 :=
    hwStep_b_to (s := r) (target := 0x1f00000#64) he.liveR (by rw [he.pcR]; exact fetchMem_of_loaded he.loadRH hfRb hdRb)
  obtain ⟨_, hfL6c0, hdL6c0⟩ := Option.bind_eq_some_iff.mp dec_L6c0
  obtain ⟨_, hfL6c4, hdL6c4⟩ := Option.bind_eq_some_iff.mp dec_L6c4
  obtain ⟨_, hfL6c8, hdL6c8⟩ := Option.bind_eq_some_iff.mp dec_L6c8
  obtain ⟨_, hfL6cc, hdL6cc⟩ := Option.bind_eq_some_iff.mp dec_L6cc
  obtain ⟨_, hfL6d0, hdL6d0⟩ := Option.bind_eq_some_iff.mp dec_L6d0
  obtain ⟨_, hfL6d4, hdL6d4⟩ := Option.bind_eq_some_iff.mp dec_L6d4
  obtain ⟨_, hfL6d8, hdL6d8⟩ := Option.bind_eq_some_iff.mp dec_L6d8
  obtain ⟨_, hfL6dc, hdL6dc⟩ := Option.bind_eq_some_iff.mp dec_L6dc
  obtain ⟨_, hfL6e0, hdL6e0⟩ := Option.bind_eq_some_iff.mp dec_L6e0
  obtain ⟨_, hfL6e4, hdL6e4⟩ := Option.bind_eq_some_iff.mp dec_L6e4
  obtain ⟨_, hfL6e8, hdL6e8⟩ := Option.bind_eq_some_iff.mp dec_L6e8
  obtain ⟨_, hfR000, hdR000⟩ := Option.bind_eq_some_iff.mp dec_R000
  obtain ⟨_, hfR004, hdR004⟩ := Option.bind_eq_some_iff.mp dec_R004
  obtain ⟨_, hfR008, hdR008⟩ := Option.bind_eq_some_iff.mp dec_R008
  obtain ⟨_, hfR00c, hdR00c⟩ := Option.bind_eq_some_iff.mp dec_R00c
  obtain ⟨_, hfR010, hdR010⟩ := Option.bind_eq_some_iff.mp dec_R010
  obtain ⟨_, hfR014, hdR014⟩ := Option.bind_eq_some_iff.mp dec_R014
  obtain ⟨_, hfR018, hdR018⟩ := Option.bind_eq_some_iff.mp dec_R018
  obtain ⟨_, hfR01c, hdR01c⟩ := Option.bind_eq_some_iff.mp dec_R01c
  obtain ⟨_, hfR020, hdR020⟩ := Option.bind_eq_some_iff.mp dec_R020
  obtain ⟨_, hfR024, hdR024⟩ := Option.bind_eq_some_iff.mp dec_R024
  -- Check byte 88 (`initialized_`)
  have hb88Eq : lP.mem.read8 (obj + 88#64) = r.mem.read8 (obj + 88#64) :=
    (hmemInvP (obj + 88#64) he.memOkL.disj88.1).trans
      (memZ_writePrologue_outside Z sp0 rf0 r.mem (obj + 88#64) (fun h => h.elim he.memOkL.disj88.1 he.memOkL.disj88.2))
  let b88 := (lP.mem.read8 (obj + 88#64)).zeroExtend 64
  let l1 : State := { lP with pc := 0x16c56c4#64, regs := lP.regs.write 8#5 b88 }
  let r1 : State := { r with pc := 0x1f00004#64, regs := rf0.write 8#5 b88 }
  have stL0 : HwS lP l1 := by
    have h0 : lP.regs.read 0#5 = obj := by simp [lP, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 29#5), obj]
    have := hwStep_of_fetch (s := lP) he.liveL (fetchMem_of_loaded hlP hfL6c0 hdL6c0) (by intro h; cases h)
    rw [exec_ldrb_off lP (by decide) (by decide) 88#64 (by simpa [h0] using hmOkLP.rd88)] at this
    simpa [l1, lP, b88, h0, State.advancePC, setR] using this
  have stR0 : HwS r0 r1 := by
    have h0 : r0.regs.read 0#5 = obj := by simp [r0, ← he.regsEq, obj, rf0]
    have := hwStep_of_fetch (s := r0) he.liveR (fetchMem_of_loaded he.loadRO hfR000 hdR000) (by intro h; cases h)
    rw [exec_ldrb_off r0 (by decide) (by decide) 88#64 (by simpa [r0, h0, ← he.regsEq, ← he.spEq] using he.memOkR.rd88)] at this
    simpa [r1, r0, b88, hb88Eq, h0, ← he.regsEq, rf0, State.advancePC, setR] using this
  cases hcbz : (b88.truncate 32 == 0#32)
  · -- `b88 ≠ 0`: check byte 89 (`mov x19, x0; ldrb w8, [x0, #89]; cbnz w8`)
    have hb89Eq : lP.mem.read8 (obj + 89#64) = r.mem.read8 (obj + 89#64) :=
      (hmemInvP (obj + 89#64) he.memOkL.disj89.1).trans
        (memZ_writePrologue_outside Z sp0 rf0 r.mem (obj + 89#64) (fun h => h.elim he.memOkL.disj89.1 he.memOkL.disj89.2))
    let b89 := (lP.mem.read8 (obj + 89#64)).zeroExtend 64
    let rfL3 := (lP.regs.write 8#5 b88).write 19#5 obj
    let rfL4 := rfL3.write 8#5 b89
    let l2 : State := { lP with pc := 0x16c56c8#64, regs := lP.regs.write 8#5 b88 }
    let l3 : State := { lP with pc := 0x16c56cc#64, regs := rfL3 }
    let l4 : State := { lP with pc := 0x16c56d0#64, regs := rfL4 }
    let r2 : State := { r with pc := 0x1f00008#64, regs := rf0.write 8#5 b88 }
    let r3 : State := { r with pc := 0x1f0000c#64, regs := rf0.write 8#5 b89 }
    have stL1 : HwS l1 l2 := by
      have := hwStep_of_fetch (s := l1) he.liveL (fetchMem_of_loaded hlP hfL6c4 hdL6c4) (by intro h; cases h)
      rw [exec_cbz32 l1 false (by decide)] at this; simpa [l1, l2, hcbz, State.advancePC] using this
    have stL2 : HwS l2 l3 := by
      have h0 : l2.regs.read 0#5 = obj := by
        simp [l2, lP, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 8#5),
          read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 29#5), obj]
      have := hwStep_of_fetch (s := l2) he.liveL (fetchMem_of_loaded hlP hfL6c8 hdL6c8) (by intro h; cases h)
      rw [exec_mov64 l2 (by decide) (by decide)] at this; simpa [l2, l3, rfL3, h0, State.advancePC, setR] using this
    have stL3 : HwS l3 l4 := by
      have h0 : l3.regs.read 0#5 = obj := by
        simp [l3, rfL3, lP, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 19#5),
          read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 8#5),
          read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 29#5), obj]
      have := hwStep_of_fetch (s := l3) he.liveL (fetchMem_of_loaded hlP hfL6cc hdL6cc) (by intro h; cases h)
      rw [exec_ldrb_off l3 (by decide) (by decide) 89#64 (by simpa [l3, h0] using hmOkLP.rd89)] at this
      simpa [l3, l4, rfL4, b89, h0, State.advancePC, setR] using this
    have stR1 : HwS r1 r2 := by
      have := hwStep_of_fetch (s := r1) he.liveR (fetchMem_of_loaded he.loadRO hfR004 hdR004) (by intro h; cases h)
      rw [exec_cbz32 r1 false (by decide)] at this; simpa [r1, r2, hcbz, State.advancePC] using this
    have stR2 : HwS r2 r3 := by
      have h0 : r2.regs.read 0#5 = obj := by simp [r2, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 8#5), obj]
      have := hwStep_of_fetch (s := r2) he.liveR (fetchMem_of_loaded he.loadRO hfR008 hdR008) (by intro h; cases h)
      rw [exec_ldrb_off r2 (by decide) (by decide) 89#64 (by simpa [r2, h0, ← he.regsEq, ← he.spEq] using he.memOkR.rd89)] at this
      simpa [r2, r3, b89, hb89Eq, h0, State.advancePC, setR, reg_write_same] using this
    cases hcbnz : (b89.truncate 32 != 0#32)
    · -- `b89 == 0`: load `x9, x10, x8`, compute `len = (x10 - x9) >>>s 3`, `cmp x8, x10; b.hs`
      have hv40Eq : lP.mem.read64 (obj + 40#64) = r.mem.read64 (obj + 40#64) :=
        (hmemInvP.read64 (fun k hk => (he.memOkL.disj40 k hk).1)).trans
          ((memZ_writePrologue_outside Z sp0 rf0 r.mem).read64 (fun k hk h => h.elim (he.memOkL.disj40 k hk).1 (he.memOkL.disj40 k hk).2))
      have hv48Eq : lP.mem.read64 (obj + 48#64) = r.mem.read64 (obj + 48#64) :=
        (hmemInvP.read64 (fun k hk => (he.memOkL.disj48 k hk).1)).trans
          ((memZ_writePrologue_outside Z sp0 rf0 r.mem).read64 (fun k hk h => h.elim (he.memOkL.disj48 k hk).1 (he.memOkL.disj48 k hk).2))
      have hv8Eq : lP.mem.read64 (obj + 8#64) = r.mem.read64 (obj + 8#64) :=
        (hmemInvP.read64 (fun k hk => (he.memOkL.disj8 k hk).1)).trans
          ((memZ_writePrologue_outside Z sp0 rf0 r.mem).read64 (fun k hk h => h.elim (he.memOkL.disj8 k hk).1 (he.memOkL.disj8 k hk).2))
      let v9 := lP.mem.read64 (obj + 40#64)
      let v10_0 := lP.mem.read64 (obj + 48#64)
      let v8 := lP.mem.read64 (obj + 8#64)
      let v10 := (v10_0 - v9).sshiftRight 3
      let ps0 := (AddWithCarry64 v8 (~~~v10) true).2
      have h40_8 : obj + 40#64 + 8#64 = obj + 48#64 := obj_add_40_8 obj
      let rfL6 := ((rfL4.write 9#5 v9).write 10#5 v10_0)
      let rfL7 := rfL6.write 8#5 v8
      let l5  : State := { lP with pc := 0x16c56d4#64, regs := rfL4 }
      let l6  : State := { lP with pc := 0x16c56d8#64, regs := rfL6 }
      let l7  : State := { lP with pc := 0x16c56dc#64, regs := rfL7 }
      let l8  : State := { lP with pc := 0x16c56e0#64, regs := rfL7.write 10#5 (v10_0 - v9) }
      let l9  : State := { lP with pc := 0x16c56e4#64, regs := rfL7.write 10#5 v10 }
      let l10 : State := { lP with pc := 0x16c56e8#64, regs := rfL7.write 10#5 v10, pstate := ps0 }
      let rfR5 := (((rf0.write 8#5 b89).write 9#5 v9).write 10#5 v10_0)
      let rfR6 := rfR5.write 8#5 v8
      let r4  : State := { r with pc := 0x1f00010#64, regs := rf0.write 8#5 b89 }
      let r5  : State := { r with pc := 0x1f00014#64, regs := rfR5 }
      let r6  : State := { r with pc := 0x1f00018#64, regs := rfR6 }
      let r7  : State := { r with pc := 0x1f0001c#64, regs := rfR6.write 10#5 (v10_0 - v9) }
      let r8  : State := { r with pc := 0x1f00020#64, regs := rfR6.write 10#5 v10 }
      let r9  : State := { r with pc := 0x1f00024#64, regs := rfR6.write 10#5 v10, pstate := ps0 }
      have stL4 : HwS l4 l5 := by
        have := hwStep_of_fetch (s := l4) he.liveL (fetchMem_of_loaded hlP hfL6d0 hdL6d0) (by intro h; cases h)
        rw [exec_cbz32 l4 true (by decide)] at this; simpa [l4, l5, rfL4, hcbnz, State.advancePC] using this
      have stL5 : HwS l5 l6 := by
        have h19 : l5.regs.read 19#5 = obj := by simp [l5, rfL4, rfL3, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 8#5)]
        have := hwStep_of_fetch (s := l5) he.liveL (fetchMem_of_loaded hlP hfL6d4 hdL6d4) (by intro h; cases h)
        rw [exec_ldp64_off l5 (by decide) (by decide) (by decide) 40#64
          (by simpa [l5, h19] using hmOkLP.rd40)
          (by simpa [l5, h19, h40_8] using hmOkLP.rd48)] at this
        simpa [l5, l6, rfL6, v9, v10_0, h19, h40_8, State.advancePC, setR] using this
      have stL6 : HwS l6 l7 := by
        have h19 : l6.regs.read 19#5 = obj := by
          simp [l6, rfL6, rfL4, rfL3, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 10#5),
            read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 9#5),
            read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 8#5)]
        have := hwStep_of_fetch (s := l6) he.liveL (fetchMem_of_loaded hlP hfL6d8 hdL6d8) (by intro h; cases h)
        rw [exec_ldr64_off l6 (by decide) (by decide) 8#64 (by simpa [l6, h19] using hmOkLP.rd8)] at this
        simpa [l6, l7, rfL7, v8, h19, State.advancePC, setR] using this
      have stL7 : HwS l7 l8 := by
        have := hwStep_of_fetch (s := l7) he.liveL (fetchMem_of_loaded hlP hfL6dc hdL6dc) (by intro h; cases h)
        rw [exec_sub_shift0 l7 (by decide) (by decide) (by decide)] at this
        simpa [l7, l8, rfL7, rfL6, State.advancePC, setR, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 8#5),
          read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5)] using this
      have stL8 : HwS l8 l9 := by
        have := hwStep_of_fetch (s := l8) he.liveL (fetchMem_of_loaded hlP hfL6e0 hdL6e0) (by intro h; cases h)
        rw [exec_asr3_64 l8 (by decide) (by decide)] at this
        simpa [l8, l9, v10, State.advancePC, setR, reg_write_same] using this
      have stL9 : HwS l9 l10 := by
        have := hwStep_of_fetch (s := l9) he.liveL (fetchMem_of_loaded hlP hfL6e4 hdL6e4) (by intro h; cases h)
        rw [exec_cmp_reg l9 (by decide) (by decide)] at this
        simpa [l9, l10, rfL7, ps0, State.advancePC, State.setPState, read_write_eq,
          read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5)] using this
      have stR3 : HwS r3 r4 := by
        have := hwStep_of_fetch (s := r3) he.liveR (fetchMem_of_loaded he.loadRO hfR00c hdR00c) (by intro h; cases h)
        rw [exec_cbz32 r3 true (by decide)] at this; simpa [r3, r4, hcbnz, State.advancePC] using this
      have stR4 : HwS r4 r5 := by
        have h0 : r4.regs.read 0#5 = obj := by simp [r4, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 8#5), obj]
        have := hwStep_of_fetch (s := r4) he.liveR (fetchMem_of_loaded he.loadRO hfR010 hdR010) (by intro h; cases h)
        rw [exec_ldp64_off r4 (by decide) (by decide) (by decide) 40#64
          (by simpa [r4, h0, ← he.regsEq, ← he.spEq] using he.memOkR.rd40)
          (by simpa [r4, h0, h40_8, ← he.regsEq, ← he.spEq] using he.memOkR.rd48)] at this
        simpa [r4, r5, rfR5, v9, v10_0, hv40Eq, hv48Eq, h0, h40_8, State.advancePC, setR] using this
      have stR5 : HwS r5 r6 := by
        have h0 : r5.regs.read 0#5 = obj := by
          simp [r5, rfR5, read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 10#5),
            read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 9#5),
            read_write_ne _ (by decide : (0#5 : BitVec 5) ≠ 8#5), obj]
        have := hwStep_of_fetch (s := r5) he.liveR (fetchMem_of_loaded he.loadRO hfR014 hdR014) (by intro h; cases h)
        rw [exec_ldr64_off r5 (by decide) (by decide) 8#64
          (by simpa [r5, h0, ← he.regsEq, ← he.spEq] using he.memOkR.rd8)] at this
        simpa [r5, r6, rfR6, v8, hv8Eq, h0, State.advancePC, setR] using this
      have stR6 : HwS r6 r7 := by
        have := hwStep_of_fetch (s := r6) he.liveR (fetchMem_of_loaded he.loadRO hfR018 hdR018) (by intro h; cases h)
        rw [exec_sub_shift0 r6 (by decide) (by decide) (by decide)] at this
        simpa [r6, r7, rfR6, rfR5, State.advancePC, setR, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 8#5),
          read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5)] using this
      have stR7 : HwS r7 r8 := by
        have := hwStep_of_fetch (s := r7) he.liveR (fetchMem_of_loaded he.loadRO hfR01c hdR01c) (by intro h; cases h)
        rw [exec_asr3_64 r7 (by decide) (by decide)] at this
        simpa [r7, r8, v10, State.advancePC, setR, reg_write_same] using this
      have stR8 : HwS r8 r9 := by
        have := hwStep_of_fetch (s := r8) he.liveR (fetchMem_of_loaded he.loadRO hfR020 hdR020) (by intro h; cases h)
        rw [exec_cmp_reg r8 (by decide) (by decide)] at this
        simpa [r8, r9, rfR6, ps0, State.advancePC, State.setPState, read_write_eq,
          read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5)] using this
      have hm10 : MidRel Z sp0 rf0 l10 r9 := {
        liveL := he.liveL, liveR := he.liveR, spL := rfl, spR := he.spEq.symm
        x19L := by simp [l10, rfL7, rfL6, rfL4, rfL3, obj, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 10#5),
          read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 9#5)]
        x29L := by simp [l10, rfL7, rfL6, rfL4, rfL3, lP, read_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 10#5),
          read_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 9#5),
          read_write_ne _ (by decide : (29#5 : BitVec 5) ≠ 19#5)]
        x8Eq := by simp [l10, rfL7, r9, rfR6, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5)]
        x9Eq := by simp [l10, rfL7, rfL6, r9, rfR6, rfR5, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5),
          read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5)]
        x10Eq := by simp [l10, r9]
        regsR := fun j h8 h9 h10 => by simp [r9, rfR6, rfR5, read_write_ne _ h10, read_write_ne _ h8, read_write_ne _ h9]
        regsL := fun j h8 h9 h10 h19 h29 => by simp [l10, rfL7, rfL6, rfL4, rfL3, lP,
          read_write_ne _ h10, read_write_ne _ h8, read_write_ne _ h9, read_write_ne _ h19, read_write_ne _ h29]
        vregsEq := he.vregsEq, fpsrEq := he.fpsrEq, memInv := hmemInvP
        loadL := hlP, loadRO := he.loadRO, memOkL := hmOkLP
        memOkR := by simpa [← he.regsEq, ← he.spEq] using he.memOkR
        x9Times := by simp [l10, rfL7, rfL6, v9, obj, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5),
          read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5)] }
      have stLPre : Core.Steps HwS (InD DL) lP l10 :=
        .step ⟨memDL_of 0x16c56c0#64 rfl (by decide), he.liveL⟩ stL0
        (.step ⟨memDL_of 0x16c56c4#64 rfl (by decide), he.liveL⟩ stL1
        (.step ⟨memDL_of 0x16c56c8#64 rfl (by decide), he.liveL⟩ stL2
        (.step ⟨memDL_of 0x16c56cc#64 rfl (by decide), he.liveL⟩ stL3
        (.step ⟨memDL_of 0x16c56d0#64 rfl (by decide), he.liveL⟩ stL4
        (.step ⟨memDL_of 0x16c56d4#64 rfl (by decide), he.liveL⟩ stL5
        (.step ⟨memDL_of 0x16c56d8#64 rfl (by decide), he.liveL⟩ stL6
        (.step ⟨memDL_of 0x16c56dc#64 rfl (by decide), he.liveL⟩ stL7
        (.step ⟨memDL_of 0x16c56e0#64 rfl (by decide), he.liveL⟩ stL8
        (.step ⟨memDL_of 0x16c56e4#64 rfl (by decide), he.liveL⟩ stL9 (.refl _))))))))))
      have stRPre : Core.Steps HwS (InD DR) r r9 :=
        .step ⟨memDR_of 0x16c56a8#64 he.pcR (by decide), he.liveR⟩ stRb
        (.step ⟨memDR_of 0x1f00000#64 rfl (by decide), he.liveR⟩ stR0
        (.step ⟨memDR_of 0x1f00004#64 rfl (by decide), he.liveR⟩ stR1
        (.step ⟨memDR_of 0x1f00008#64 rfl (by decide), he.liveR⟩ stR2
        (.step ⟨memDR_of 0x1f0000c#64 rfl (by decide), he.liveR⟩ stR3
        (.step ⟨memDR_of 0x1f00010#64 rfl (by decide), he.liveR⟩ stR4
        (.step ⟨memDR_of 0x1f00014#64 rfl (by decide), he.liveR⟩ stR5
        (.step ⟨memDR_of 0x1f00018#64 rfl (by decide), he.liveR⟩ stR6
        (.step ⟨memDR_of 0x1f0001c#64 rfl (by decide), he.liveR⟩ stR7
        (.step ⟨memDR_of 0x1f00020#64 rfl (by decide), he.liveR⟩ stR8 (.refl _))))))))))
      cases hhs : ConditionHolds .CS ps0
      · -- Enter loop `(0x16c56ec, 0x1f00028)`!
        let l11 : State := { l10 with pc := 0x16c56ec#64 }
        let r10 : State := { r9 with pc := 0x1f00028#64 }
        have stL10 : HwS l10 l11 := by
          have := hwStep_of_fetch (s := l10) he.liveL (fetchMem_of_loaded hlP hfL6e8 hdL6e8) (by intro h; cases h)
          rw [exec_bCond] at this; simpa [l10, l11, hhs, State.advancePC] using this
        have stR9 : HwS r9 r10 := by
          have := hwStep_of_fetch (s := r9) he.liveR (fetchMem_of_loaded he.loadRO hfR024 hdR024) (by intro h; cases h)
          rw [exec_bCond] at this; simpa [r9, r10, hhs, State.advancePC] using this
        have runL11 := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL))
          (Core.Steps.trans stLPre (.step ⟨memDL_of 0x16c56e8#64 rfl (by decide), he.liveL⟩ stL10 (.refl _))) runLP
        obtain ⟨nSteps, rN11⟩ := run_to_runN runL11
        have hm11 : MidRel Z l.sp l.regs l11 r10 :=
          { hm10 with liveL := he.liveL }
        obtain ⟨g, runR10, hobs⟩ := match_loop (Z := Z) (l0 := l) (r0 := r) he.retOut nSteps l11 r10 f hm11 rfl rfl rN11
        exact ⟨g, steps_trans_run (Core.Steps.trans stRPre (.step ⟨memDR_of 0x1f00024#64 rfl (by decide), he.liveR⟩ stR9 (.refl _))) runR10, hobs⟩
      · -- Skip loop -> straight to post-loop `(0x16c570c, 0x1f00048)`!
        let l11 : State := { l10 with pc := 0x16c570c#64 }
        let r10 : State := { r9 with pc := 0x1f00048#64 }
        have stL10 : HwS l10 l11 := by
          have := hwStep_of_fetch (s := l10) he.liveL (fetchMem_of_loaded hlP hfL6e8 hdL6e8) (by intro h; cases h)
          rw [exec_bCond] at this; simpa [l10, l11, hhs, State.setPC] using this
        have stR9 : HwS r9 r10 := by
          have := hwStep_of_fetch (s := r9) he.liveR (fetchMem_of_loaded he.loadRO hfR024 hdR024) (by intro h; cases h)
          rw [exec_bCond] at this; simpa [r9, r10, hhs, State.setPC] using this
        have runL11 := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL))
          (Core.Steps.trans stLPre (.step ⟨memDL_of 0x16c56e8#64 rfl (by decide), he.liveL⟩ stL10 (.refl _))) runLP
        have hm11 : MidRel Z l.sp l.regs l11 r10 :=
          { hm10 with liveL := he.liveL }
        obtain ⟨g, runR10, hobs⟩ := match_post_loop (Z := Z) (l0 := l) (r0 := r) (l := l11) (r := r10) hm11 rfl rfl he.retOut runL11
        exact ⟨g, steps_trans_run (Core.Steps.trans stRPre (.step ⟨memDR_of 0x1f00024#64 rfl (by decide), he.liveR⟩ stR9 (.refl _))) runR10, hobs⟩
    · -- **COLD EXIT 2** (`b89 ≠ 0` -> both reach `0x16c58a8` with identical state & stack!)
      let l5 : State := { l4 with pc := 0x16c58a8#64 }
      let r4 : State := { r3 with pc := 0x1f000a4#64 }
      have stL4 : HwS l4 l5 :=
        hwStep_cbz32_to (s := l4) (target := 0x16c58a8#64) (by decide) he.liveL (fetchMem_of_loaded hlP hfL6d0 hdL6d0) (by simpa [l4, rfL4] using hcbnz)
      have stR3 : HwS r3 r4 :=
        hwStep_cbz32_to (s := r3) (target := 0x1f000a4#64) (by decide) he.liveR (fetchMem_of_loaded he.loadRO hfR00c hdR00c) (by simpa [r3] using hcbnz)
      have stLall : Core.Steps HwS (InD DL) lP l5 :=
        .step ⟨memDL_of 0x16c56c0#64 rfl (by decide), he.liveL⟩ stL0
        (.step ⟨memDL_of 0x16c56c4#64 rfl (by decide), he.liveL⟩ stL1
        (.step ⟨memDL_of 0x16c56c8#64 rfl (by decide), he.liveL⟩ stL2
        (.step ⟨memDL_of 0x16c56cc#64 rfl (by decide), he.liveL⟩ stL3
        (.step ⟨memDL_of 0x16c56d0#64 rfl (by decide), he.liveL⟩ stL4 (.refl _)))))
      have hfEq : f = l5 := run_end_of_not_mem (run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) stLall runLP)
        (by show ¬ DL.mem 0x16c58a8#64; decide)
      have stCold := opt_cold_exit_8a8_1 (Z := Z) (sp0 := sp0) (rf0 := rf0) (r := r4)
        rfl he.liveR he.loadRO he.spEq.symm (by simpa [← he.spEq] using he.memOkR.stack)
        (fun j hj => by simp [r4, r3, read_write_ne _ hj])
      have stRall : Core.Steps HwS (InD DR) r _ :=
        .step ⟨memDR_of 0x16c56a8#64 he.pcR (by decide), he.liveR⟩ stRb
        (.step ⟨memDR_of 0x1f00000#64 rfl (by decide), he.liveR⟩ stR0
        (.step ⟨memDR_of 0x1f00004#64 rfl (by decide), he.liveR⟩ stR1
        (.step ⟨memDR_of 0x1f00008#64 rfl (by decide), he.liveR⟩ stR2
        (.step ⟨memDR_of 0x1f0000c#64 rfl (by decide), he.liveR⟩ stR3 stCold))))
      refine ⟨_, steps_trans_run stRall (.done (fun h => absurd h.1 (by show ¬ DR.mem 0x16c58a8#64; decide))), .inr ?_⟩
      rw [hfEq]
      have hregs : l5.regs = (r4.regs.write 29#5 (sp0 - 64#64)).write 19#5 obj := by
        apply regFile_ext; intro j
        by_cases h19 : j = 19#5; · subst h19; simp [l5, l4, rfL4, rfL3]
        by_cases h8 : j = 8#5; · subst h8; simp [l5, l4, rfL4, r4, r3, read_write_ne _ h19]
        by_cases h29 : j = 29#5; · subst h29; simp [l5, l4, rfL4, rfL3, lP, read_write_ne _ h19, read_write_ne _ h8]
        simp [l5, l4, rfL4, rfL3, lP, r4, r3, read_write_ne _ h19, read_write_ne _ h8, read_write_ne _ h29]
      exact ⟨.inr rfl, rfl, he.liveL, he.liveR, rfl, hregs, he.vregsEq, he.pstateEq, he.fpsrEq, by show MemZ Z lP.mem _; exact hmemInvP⟩
  · -- **COLD EXIT 1** (`b88 == 0` -> both reach `0x16c58a8` with identical state & stack!)
    let l2 : State := { l1 with pc := 0x16c58a8#64 }
    let r2 : State := { r1 with pc := 0x1f000c4#64 }
    have stL1 : HwS l1 l2 :=
      hwStep_cbz32_to (s := l1) (target := 0x16c58a8#64) (by decide) he.liveL (fetchMem_of_loaded hlP hfL6c4 hdL6c4) (by simpa [l1] using hcbz)
    have stR1 : HwS r1 r2 :=
      hwStep_cbz32_to (s := r1) (target := 0x1f000c4#64) (by decide) he.liveR (fetchMem_of_loaded he.loadRO hfR004 hdR004) (by simpa [r1] using hcbz)
    have stLall : Core.Steps HwS (InD DL) lP l2 :=
      .step ⟨memDL_of 0x16c56c0#64 rfl (by decide), he.liveL⟩ stL0
      (.step ⟨memDL_of 0x16c56c4#64 rfl (by decide), he.liveL⟩ stL1 (.refl _))
    have hfEq : f = l2 := run_end_of_not_mem (run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) stLall runLP)
      (by show ¬ DL.mem 0x16c58a8#64; decide)
    have stCold := opt_cold_exit_8a8_0 (Z := Z) (sp0 := sp0) (rf0 := rf0) (r := r2)
      rfl he.liveR he.loadRO he.spEq.symm (by simpa [← he.spEq] using he.memOkR.stack)
      (fun j hj => by simp [r2, r1, read_write_ne _ hj])
    have stRall : Core.Steps HwS (InD DR) r _ :=
      .step ⟨memDR_of 0x16c56a8#64 he.pcR (by decide), he.liveR⟩ stRb
      (.step ⟨memDR_of 0x1f00000#64 rfl (by decide), he.liveR⟩ stR0
      (.step ⟨memDR_of 0x1f00004#64 rfl (by decide), he.liveR⟩ stR1 stCold))
    refine ⟨_, steps_trans_run stRall (.done (fun h => absurd h.1 (by show ¬ DR.mem 0x16c58a8#64; decide))), .inr ?_⟩
    rw [hfEq]
    have hregs : l2.regs = r2.regs.write 29#5 (sp0 - 64#64) := by
      apply regFile_ext; intro j
      by_cases h8 : j = 8#5; · subst h8; simp [l2, l1, r2, r1, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 29#5)]
      by_cases h29 : j = 29#5; · subst h29; simp [l2, l1, lP, read_write_ne _ h8]
      simp [l2, l1, lP, r2, r1, read_write_ne _ h8, read_write_ne _ h29]
    exact ⟨.inr rfl, rfl, he.liveL, he.liveR, rfl, hregs, he.vregsEq, he.pstateEq, he.fpsrEq, by show MemZ Z lP.mem _; exact hmemInvP⟩

/-- **Standard NoCompiler Region Contract** for `PathIndependentCache<double>::get`. -/
def cacheContract (Z : Word → Prop) : Core.RegionContract State where
  Rin l r := EntryRel Z l r
  Rout l0 r0 l r := ExitObs Z l0 r0 l r

/-- **Standard NoCompiler `Core.RelSim`** for `PathIndependentCache<double>::get`. -/
theorem cache_relSim (Z : Word → Prop) (l0 r0 : State) :
    Core.RelSim HwS HwS (InD DL) (InD DR)
      (relSimInv (InD DL) (InD DR) (EntryRel Z) (ExitObs Z) l0 r0)
      (ExitObs Z l0 r0) :=
  relSim_of_run_match
    (fun _ _ h => ⟨⟨memDL_of 0x16c56a8#64 h.pcL (by decide), h.liveL⟩,
                   ⟨memDR_of 0x16c56a8#64 h.pcR (by decide), h.liveR⟩⟩)
    cache_match_run l0 r0

/-- **Standard NoCompiler `Core.RegionRefines`** for `PathIndependentCache<double>::get`. -/
theorem cache_regionRefines (Z : Word → Prop) :
    Core.RegionRefines HwS HwS (InD DL) (InD DR) (cacheContract Z) :=
  regionRefines_of_run_match (hwStep_det Arm64.noSyscalls (InD DR))
    (fun _ _ h => ⟨⟨memDL_of 0x16c56a8#64 h.pcL (by decide), h.liveL⟩,
                   ⟨memDR_of 0x16c56a8#64 h.pcR (by decide), h.liveR⟩⟩)
    cache_match_run

/-- **Standard NoCompiler `Core.PartialEquiv`** for `PathIndependentCache<double>::get`. -/
theorem cache_partialEquiv (Z : Word → Prop) (l0 r0 : State) (h0 : EntryRel Z l0 r0) :
    Core.PartialEquiv HwS (InD DL) HwS (InD DR)
      (fun _ => l0) (fun _ => r0) (fun _ => True) (fun _ => ExitObs Z l0 r0) :=
  (cache_regionRefines Z l0 r0 h0).1

/-- **Standard NoCompiler `Core.CondTotalRefine`** for `PathIndependentCache<double>::get`. -/
theorem cache_condTotalRefine (Z : Word → Prop) (l0 r0 : State) (h0 : EntryRel Z l0 r0) :
    Core.CondTotalRefine HwS HwS (InD DL) (InD DR) (ExitObs Z l0 r0) l0 r0 :=
  (cache_relSim Z l0 r0).condTotalRefine (hwStep_det Arm64.noSyscalls (InD DR)) (.inl ⟨rfl, rfl, h0⟩)

/-- On fast return (modulo empty code zone `Z = fun _ => False`), `ExitObs` implies NoCompiler's
    exact `NoCompiler.ISA.AArch64.Rel.Obs.Eq ⟨[0], 560⟩`! -/
theorem exitObs_fast_implies_obsEq {l0 r0 l r : State}
    (hNoWrap : 560 ≤ l0.sp.toNat)
    (h : ExitObs (fun _ => False) l0 r0 l r) :
    obs.Eq l0 l r := by
  rcases h with ⟨hpcL, hpcR, hstL, hstR, hspL, hspR, hx0, hreg, hmem⟩ | ⟨_, hpcEq, hstL, hstR, hspEq, hregsEq, _, _, _, hmem⟩
  · refine ⟨hpcL.trans hpcR.symm, hstL.trans hstR.symm, ?_, fun a ha => ?_⟩
    · intro rx hrx
      simp only [obs, NoCompiler.ISA.AArch64.preservedRegs, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hrx
      rcases hrx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · unfold NoCompiler.ISA.AArch64.reg; simp [hx0]
      all_goals (unfold NoCompiler.ISA.AArch64.reg; split <;> first | exact (hspL.trans hspR.symm) | (apply hreg; decide))
    · apply hmem a
      intro hbad
      rcases hbad with hf | ⟨k, hk, heq⟩
      · exact hf
      · apply ha
        subst heq
        unfold Spec.stackRegion Machine.Region.mem
        simp only [obs, NoCompiler.ISA.AArch64.reg]
        have hdiff : (l0.sp - 64#64 + BitVec.ofNat 64 k) - (l0.sp - BitVec.ofNat 64 560) =
            BitVec.ofNat 64 (496 + k) := by
          have : BitVec.ofNat 64 560 - 64#64 = BitVec.ofNat 64 496 := by decide
          have : BitVec.ofNat 64 496 + BitVec.ofNat 64 k = BitVec.ofNat 64 (496 + k) := by
            apply BitVec.eq_of_toNat_eq; simp
          bv_omega
        change ((l0.sp - 64#64 + BitVec.ofNat 64 k) - (l0.sp - BitVec.ofNat 64 560)).toNat < 560
        rw [hdiff]; simp; omega
  · refine ⟨hpcEq.symm, hstL.trans hstR.symm, ?_, fun a _ => hmem a id⟩
    intro rx _
    unfold NoCompiler.ISA.AArch64.reg; split <;> simp [hspEq, hregsEq]

#print axioms cache_regionRefines
#print axioms cache_partialEquiv
#print axioms cache_condTotalRefine

end QuantLib.CacheEquiv
