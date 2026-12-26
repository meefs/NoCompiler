import NoCompiler.ISA.AArch64.Model.Adequacy

/-! Byte agreement outside an excluded set of AArch64 addresses. -/
namespace NoCompiler.ISA.AArch64

open Arm64

theorem read8_write8_ne (m : Memory) {a b : Word} (hne : b ≠ a) (v : BitVec 8) :
    (m.write8 a v).read8 b = m.read8 b := by
  simp [Memory.read8, Memory.write8, hne]

def MemZ (Z : Word → Prop) (m1 m2 : Memory) : Prop :=
  ∀ a, ¬ Z a → m1.read8 a = m2.read8 a

theorem MemZ.refl (Z : Word → Prop) (m : Memory) : MemZ Z m m := fun _ _ => rfl

theorem MemZ.read64 {Z : Word → Prop} {m1 m2 : Memory} (h : MemZ Z m1 m2) {a : Word}
    (ha : ∀ k : Nat, k < 8 → ¬ Z (a + BitVec.ofNat 64 k)) :
    m1.read64 a = m2.read64 a := by
  unfold Memory.read64
  rw [h _ (ha 0 (by omega)), h _ (ha 1 (by omega)), h _ (ha 2 (by omega)), h _ (ha 3 (by omega)),
      h _ (ha 4 (by omega)), h _ (ha 5 (by omega)), h _ (ha 6 (by omega)), h _ (ha 7 (by omega))]

theorem MemZ.write8 {Z : Word → Prop} {m1 m2 : Memory} (h : MemZ Z m1 m2) (a : Word) (v : BitVec 8) :
    MemZ Z (m1.write8 a v) (m2.write8 a v) := by
  intro x hx
  by_cases hxa : x = a
  · subst hxa; simp [Memory.read8, Memory.write8]
  · rw [read8_write8_ne m1 hxa v, read8_write8_ne m2 hxa v]; exact h x hx

theorem MemZ.write64 {Z : Word → Prop} {m1 m2 : Memory} (h : MemZ Z m1 m2) (a v : Word) :
    MemZ Z (m1.write64 a v) (m2.write64 a v) := by
  unfold Memory.write64
  exact (((((((h.write8 _ _).write8 _ _).write8 _ _).write8 _ _).write8 _ _).write8 _ _).write8 _ _).write8 _ _

theorem MemZ.write8_in {Z : Word → Prop} {m1 m2 : Memory} (h : MemZ Z m1 m2)
    {a : Word} (ha : Z a) (v : BitVec 8) :
    MemZ Z (m1.write8 a v) m2 := by
  intro x hx
  have hne : x ≠ a := fun e => hx (e ▸ ha)
  rw [read8_write8_ne m1 hne v]
  exact h x hx

theorem MemZ.write64_in {Z : Word → Prop} {m1 m2 : Memory} (h : MemZ Z m1 m2)
    {a : Word} (ha : ∀ k : Nat, k < 8 → Z (a + BitVec.ofNat 64 k)) (v : Word) :
    MemZ Z (m1.write64 a v) m2 := by
  unfold Memory.write64
  let h0 := h.write8_in (ha 0 (by omega)) (v.extractLsb' 0 8)
  let h1 := h0.write8_in (ha 1 (by omega)) (v.extractLsb' 8 8)
  let h2 := h1.write8_in (ha 2 (by omega)) (v.extractLsb' 16 8)
  let h3 := h2.write8_in (ha 3 (by omega)) (v.extractLsb' 24 8)
  let h4 := h3.write8_in (ha 4 (by omega)) (v.extractLsb' 32 8)
  let h5 := h4.write8_in (ha 5 (by omega)) (v.extractLsb' 40 8)
  let h6 := h5.write8_in (ha 6 (by omega)) (v.extractLsb' 48 8)
  exact h6.write8_in (ha 7 (by omega)) (v.extractLsb' 56 8)

theorem canRead16_of_pair {m : Memory} {a : Word}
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

theorem canWrite16_of_pair {m : Memory} {a : Word}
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

/-- Permission equality outside code zone `Z`. -/
def PermEqZ (Z : Word → Prop) (m1 m2 : Memory) : Prop :=
  ∀ a, ¬ Z a → m1.perm a = m2.perm a ∧ m1.isLazyFree a = m2.isLazyFree a

theorem permEqZ_canRead {Z : Word → Prop} {m1 m2 : Memory} (hp : PermEqZ Z m1 m2)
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

theorem permEqZ_canWrite {Z : Word → Prop} {m1 m2 : Memory} (hp : PermEqZ Z m1 m2)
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

end NoCompiler.ISA.AArch64
