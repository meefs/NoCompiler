import QuantLib.Steps
import QuantLib.Stencils

namespace QuantLib.TbMultEquiv

open NoCompiler NoCompiler.Core NoCompiler.ISA.AArch64 Arm64
open QuantLib.Steps QuantLib.Guards QuantLib.Stencils
set_option maxHeartbeats 4000000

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

theorem memOk_write64 {Z : Word → Prop} {p : MultPtrs} {x19 : Word} {n : Nat} {m : Memory}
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

theorem memOk_write128 {Z : Word → Prop} {p : MultPtrs} {x19 : Word} {n : Nat} {m : Memory}
    (h : MemOk Z p x19 n m) (a : Word) (v : BitVec 128) : MemOk Z p x19 n (m.write128 a v) := by
  rw [write128_eq]; exact memOk_write64 (memOk_write64 h _ _) _ _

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

theorem memZ_tbMultScalarLoop {Z : Word → Prop} {p : MultPtrs} {x19 : Word} {n : Nat} :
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
end QuantLib.TbMultEquiv
