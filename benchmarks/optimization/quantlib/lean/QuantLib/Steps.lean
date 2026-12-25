import NoCompiler.ISA.AArch64.Model.Adequacy
import NoCompiler.ISA.AArch64.Rel.Spec
import NoCompiler.Core.RelComposition
import QuantLib.IEEE
import QuantLib.Guards
import Std.Tactic.BVDecide

/-!
# Reusable AArch64 Machine-Step Library on NoCompiler's Trusted `HwStep` & `Step`

Provides the exact bridge from actual decoded ELF `NoCompiler.Code` slices (loaded in
`Arm64.Memory` via `NoCompiler.Code.LoadedA`) to NoCompiler's standard equivalence and
refinement theorems:
- `NoCompiler.Core.RelSim`
- `NoCompiler.Core.RegionRefines`
- `NoCompiler.Core.PartialEquiv`
- `NoCompiler.Core.CondTotalRefine`
- `NoCompiler.ISA.AArch64.Rel.Obs.Eq`
-/
namespace QuantLib.Steps

open NoCompiler NoCompiler.Core NoCompiler.ISA.AArch64 Arm64
open QuantLib.IEEE QuantLib.Guards

/-- Standard NoCompiler hardware AArch64 step relation (with fail-closed `noSyscalls`). -/
abbrev HwS : Arm64.State → Arm64.State → Prop :=
  NoCompiler.ISA.AArch64.HwStep Arm64.noSyscalls

/-! ## 1. Determinism and Instruction Fetch from `Code.LoadedA` -/

private theorem fetchExt_none_of_fetchMem {m : Memory} {pc : Word} {i : Instr}
    (hf : NoCompiler.ISA.AArch64.fetchMem m pc = some i) : fetchExt m pc = none := by
  unfold NoCompiler.ISA.AArch64.fetchMem at hf
  unfold fetchExt
  split at hf
  · cases hf
  · split at hf
    · cases hf
    · rename_i h1 h2
      simp only [h1, h2, ↓reduceIte, decodeAll, hf]
      split <;> rfl

/-- `HwStep svc` is globally deterministic on every predicate `P`. -/
theorem hwStep_det (svc : State → State) (P : State → Prop) : Core.Det (HwStep svc) P := by
  intro s t1 t2 _ h1 h2
  cases h1 with
  | decoded hr1 hf1 =>
    cases h2 with
    | decoded _ hf2 => rw [hf1] at hf2; cases hf2; rfl
    | halt _ hf2 _ => rw [hf1] at hf2; cases hf2
    | ext _ he2 => rw [fetchExt_none_of_fetchMem hf1] at he2; cases he2
  | halt hr1 hf1 he1 =>
    cases h2 with
    | decoded _ hf2 => rw [hf1] at hf2; cases hf2
    | halt _ _ _ => rfl
    | ext _ he2 => rw [he1] at he2; cases he2
  | ext hr1 he1 =>
    cases h2 with
    | decoded _ hf2 => rw [fetchExt_none_of_fetchMem hf2] at he1; cases he1
    | halt _ _ he2 => rw [he1] at he2; cases he2
    | ext _ he2 => rw [he1] at he2; cases he2; rfl

/-- Fetching from a `Code.LoadedA` segment yields `ISA.AArch64.fetchMem m pc = some i`. -/
theorem fetchMem_of_loaded {c : Code} {m : Memory} {pc : Word} {w : BitVec 32} {i : Instr}
    (hload : c.LoadedA m) (hf : c.fetch pc = some w) (hd : Arm64.decode w = some i) :
    NoCompiler.ISA.AArch64.fetchMem m pc = some i := by
  obtain ⟨hbase, hwords⟩ := hload
  obtain ⟨hrd, hex⟩ := hwords pc w hf
  have hal : pc.toNat % 4 = 0 := by
    unfold Code.fetch at hf
    dsimp only at hf
    split at hf
    · rename_i hsub
      have hb : c.base.toNat % 4 = 0 := hbase
      have hpc := pc.isLt
      have hcb := c.base.isLt
      rw [BitVec.toNat_sub] at hsub
      omega
    · cases hf
  unfold NoCompiler.ISA.AArch64.fetchMem
  simp [hal, hex, hrd, hd]

/-- Forward step of `HwS` from a fetched non-`svc` instruction. -/
theorem hwStep_of_fetch {s : State} {i : Instr}
    (hrun : s.status = .Running) (hf : NoCompiler.ISA.AArch64.fetchMem s.mem s.pc = some i)
    (hnsvc : i ≠ .system false 0#16) :
    HwS s (NoCompiler.ISA.AArch64.exec i s) := by
  have heq : execHardware Arm64.noSyscalls i s = NoCompiler.ISA.AArch64.exec i s := by
    cases i with
    | system isSys imm =>
      cases isSys
      · by_cases him : imm = 0#16
        · subst him; exact absurd rfl hnsvc
        · simp [execHardware]
      · simp [execHardware]
    | _ => rfl
  rw [← heq]
  exact .decoded hrun hf

/-- Inversion of `HwS` at a fetched non-`svc` instruction. -/
theorem hwStep_inv_fetch {s t : State} {i : Instr}
    (hf : NoCompiler.ISA.AArch64.fetchMem s.mem s.pc = some i) (hnsvc : i ≠ .system false 0#16)
    (hst : HwS s t) : t = NoCompiler.ISA.AArch64.exec i s := by
  have hrun : s.status = .Running := by cases hst <;> assumption
  exact hwStep_det Arm64.noSyscalls (fun _ => True) s t _ trivial hst (hwStep_of_fetch hrun hf hnsvc)

/-- Unfold one `Core.Run HwS (InD D)` step at a loaded instruction. -/
theorem run_step_loaded {D : Dom} {c : Code} {s f : State} {w : BitVec 32} {i : Instr}
    (hrun : Core.Run HwS (InD D) s f) (hin : D.mem s.pc) (hs : s.status = .Running)
    (hl : c.LoadedA s.mem) (hf : c.fetch s.pc = some w) (hd : Arm64.decode w = some i)
    (hnsvc : i ≠ .system false 0#16) :
    Core.Run HwS (InD D) (NoCompiler.ISA.AArch64.exec i s) f := by
  cases hrun with
  | done hout => exact absurd ⟨hin, hs⟩ hout
  | step _ st rest =>
    have heq := hwStep_inv_fetch (fetchMem_of_loaded hl hf hd) hnsvc st
    rwa [← heq]

/-- Prepend one `HwS` step to build a `Core.Run HwS (InD D)` run. -/
theorem run_prepend_loaded {D : Dom} {c : Code} {s f : State} {w : BitVec 32} {i : Instr}
    (hin : D.mem s.pc) (hs : s.status = .Running)
    (hl : c.LoadedA s.mem) (hf : c.fetch s.pc = some w) (hd : Arm64.decode w = some i)
    (hnsvc : i ≠ .system false 0#16)
    (rest : Core.Run HwS (InD D) (NoCompiler.ISA.AArch64.exec i s) f) :
    Core.Run HwS (InD D) s f :=
  .step ⟨hin, hs⟩ (hwStep_of_fetch hs (fetchMem_of_loaded hl hf hd) hnsvc) rest

/-- Prepend one `HwS` step to build a `Core.Steps HwS (InD D)` sequence. -/
theorem steps_prepend_loaded {D : Dom} {c : Code} {s f : State} {w : BitVec 32} {i : Instr}
    (hin : D.mem s.pc) (hs : s.status = .Running)
    (hl : c.LoadedA s.mem) (hf : c.fetch s.pc = some w) (hd : Arm64.decode w = some i)
    (hnsvc : i ≠ .system false 0#16)
    (rest : Core.Steps HwS (InD D) (NoCompiler.ISA.AArch64.exec i s) f) :
    Core.Steps HwS (InD D) s f :=
  .step ⟨hin, hs⟩ (hwStep_of_fetch hs (fetchMem_of_loaded hl hf hd) hnsvc) rest

/-- Prepend `Core.Steps` to `Core.Run`. -/
theorem steps_trans_run {σ : Type} {S : σ → σ → Prop} {D : σ → Prop} {a b c : σ}
    (st : Core.Steps S D a b) (run : Core.Run S D b c) : Core.Run S D a c := by
  induction st with
  | refl => exact run
  | step hin s _ ih => exact .step hin s (ih run)

/-- Peel `Core.Steps` off the front of a deterministic `Core.Run`. -/
theorem run_drop_steps {σ : Type} {S : σ → σ → Prop} {D : σ → Prop}
    (hdet : Core.Det S D) {a b c : σ}
    (st : Core.Steps S D a b) (run : Core.Run S D a c) : Core.Run S D b c := by
  induction st with
  | refl => exact run
  | step hin s1 _ ih =>
    cases run with
    | done hout => exact absurd hin hout
    | step _ s2 rest =>
      rw [hdet _ _ _ hin s1 s2] at ih
      exact ih rest

/-- A `Core.Run` starting outside `D` terminates immediately. -/
theorem run_end_of_not_mem {D : Dom} {s f : State} (hrun : Core.Run HwS (InD D) s f)
    (hout : ¬ D.mem s.pc) : f = s := by
  cases hrun with
  | done _ => rfl
  | step hin _ _ => exact absurd hin.1 hout

/-- A `Core.Run` always ends outside `D`. -/
theorem run_not_inD {σ : Type} {S : σ → σ → Prop} {D : σ → Prop} {a b : σ}
    (run : Core.Run S D a b) : ¬ D b := by
  induction run with
  | done h => exact h
  | step _ _ _ ih => exact ih

/-! ## 2. W^X Memory Permission & `Code.LoadedA` Preservation Across Stores -/

theorem perm_write8 (m : Memory) (a : Word) (v : BitVec 8) (x : Word) :
    (m.write8 a v).perm x = m.perm x := by
  unfold Memory.perm Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hm : m.cells x with
    | none => simp
    | some p =>
      rcases p with ⟨op, b⟩
      cases op with
      | none => simp
      | some pm => simp [Arm64.Perm.rwx]
  · simp [h]

theorem isLazyFree_write8 (m : Memory) (a : Word) (v : BitVec 8) (x : Word) :
    (m.write8 a v).isLazyFree x = if x = a then false else m.isLazyFree x := by
  unfold Memory.isLazyFree Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hm : m.cells x with
    | none => simp
    | some p =>
      rcases p with ⟨op, b⟩
      cases op with
      | none => simp
      | some pm => simp
  · simp [h]

theorem allPerm_write8 (m : Memory) (a : Word) (v : BitVec 8) (p : Option Arm64.Perm → Bool)
    (b : Word) (n : Nat) :
    (m.write8 a v).allPerm p b n = m.allPerm p b n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [Memory.allPerm, perm_write8, ih]

theorem allNoLazyFree_write8 {m : Memory} {a : Word} {v : BitVec 8} {b : Word} {n : Nat}
    (h : m.allNoLazyFree b n = true) : (m.write8 a v).allNoLazyFree b n = true := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    refine ⟨?_, ih h.2⟩
    rw [isLazyFree_write8]
    split <;> simp [h.1]

theorem canRead_write8 {m : Memory} {a : Word} {v : BitVec 8} {b : Word} {n : Nat}
    (h : m.canRead b n = true) : (m.write8 a v).canRead b n = true := by
  unfold Memory.canRead at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨by rw [allPerm_write8]; exact h.1, allNoLazyFree_write8 h.2⟩

theorem canWrite_write8 {m : Memory} {a : Word} {v : BitVec 8} {b : Word} {n : Nat}
    (h : m.canWrite b n = true) : (m.write8 a v).canWrite b n = true := by
  unfold Memory.canWrite at h ⊢
  rwa [allPerm_write8]

theorem canExec_write8 (m : Memory) (a : Word) (v : BitVec 8) (b : Word) (n : Nat) :
    (m.write8 a v).canExec b n = m.canExec b n := by
  unfold Memory.canExec
  exact allPerm_write8 m a v (·.x) b n

theorem canRead_write64 {m : Memory} {a v b : Word} {n : Nat}
    (h : m.canRead b n = true) : (m.write64 a v).canRead b n = true := by
  unfold Memory.write64
  exact canRead_write8 (canRead_write8 (canRead_write8 (canRead_write8
    (canRead_write8 (canRead_write8 (canRead_write8 (canRead_write8 h)))))))

theorem canWrite_write64 {m : Memory} {a v b : Word} {n : Nat}
    (h : m.canWrite b n = true) : (m.write64 a v).canWrite b n = true := by
  unfold Memory.write64
  exact canWrite_write8 (canWrite_write8 (canWrite_write8 (canWrite_write8
    (canWrite_write8 (canWrite_write8 (canWrite_write8 (canWrite_write8 h)))))))

theorem canRead_write128 {m : Memory} {a : Word} {v : BitVec 128} {b : Word} {n : Nat}
    (h : m.canRead b n = true) : (m.write128 a v).canRead b n = true := by
  rw [write128_eq]
  exact canRead_write64 (canRead_write64 h)

theorem canWrite_write128 {m : Memory} {a : Word} {v : BitVec 128} {b : Word} {n : Nat}
    (h : m.canWrite b n = true) : (m.write128 a v).canWrite b n = true := by
  rw [write128_eq]
  exact canWrite_write64 (canWrite_write64 h)

private theorem canWrite1_ne_canExec1 {m : Memory} {a b : Word}
    (hw : m.canWrite a 1 = true) (hx : m.canExec b 1 = true) : a ≠ b := by
  intro heq
  subst heq
  unfold Memory.canWrite at hw
  unfold Memory.canExec at hx
  cases hp : m.perm a with
  | none => simp [Memory.allPerm, hp] at hw
  | some pm => simp [Memory.allPerm, hp] at hw hx; simp [hx] at hw

private theorem allPerm_split {m : Memory} {p : Option Arm64.Perm → Bool} {a : Word} {n : Nat}
    (h : m.allPerm p a n = true) {k : Nat} (hk : k < n) :
    m.allPerm p (a + BitVec.ofNat 64 k) 1 = true := by
  induction n generalizing a k with
  | zero => omega
  | succ n ih =>
    unfold Memory.allPerm at h
    simp only [Bool.and_eq_true] at h
    cases k with
    | zero => simpa [Memory.allPerm] using h.1
    | succ k =>
      have h1 := ih h.2 (k := k) (by omega)
      have ha : (a + 1#64) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rwa [ha] at h1

theorem canWrite_split {m : Memory} {a : Word} {n : Nat} (h : m.canWrite a n = true)
    {k : Nat} (hk : k < n) : m.canWrite (a + BitVec.ofNat 64 k) 1 = true :=
  allPerm_split h hk

theorem canExec_split {m : Memory} {a : Word} {n : Nat} (h : m.canExec a n = true)
    {k : Nat} (hk : k < n) : m.canExec (a + BitVec.ofNat 64 k) 1 = true :=
  allPerm_split h hk

theorem read8_write8_ne (m : Memory) {a b : Word} (hne : b ≠ a) (v : BitVec 8) :
    (m.write8 a v).read8 b = m.read8 b := by
  simp [Memory.read8, Memory.write8, hne]

/-- **W^X Code Preservation**: any writable byte store preserves `Code.LoadedA` automatically! -/
theorem loadedA_write8 {c : Code} {m : Memory} {a : Word} {v : BitVec 8}
    (hl : c.LoadedA m) (hw : m.canWrite a 1 = true) : c.LoadedA (m.write8 a v) := by
  refine ⟨hl.1, fun pc w hf => ?_⟩
  obtain ⟨hrd, hex⟩ := hl.2 pc w hf
  refine ⟨?_, by rw [canExec_write8]; exact hex⟩
  unfold Memory.read32 at hrd ⊢
  have hne : ∀ k : Nat, k < 4 → pc + BitVec.ofNat 64 k ≠ a := fun k hk =>
    (canWrite1_ne_canExec1 hw (canExec_split hex hk)).symm
  rw [read8_write8_ne m (hne 0 (by omega)),
      read8_write8_ne m (hne 1 (by omega)),
      read8_write8_ne m (hne 2 (by omega)),
      read8_write8_ne m (hne 3 (by omega))]
  exact hrd

theorem loadedA_write64 {c : Code} {m : Memory} {a v : Word}
    (hl : c.LoadedA m) (hw : m.canWrite a 8 = true) : c.LoadedA (m.write64 a v) := by
  unfold Memory.write64
  have s0 : m.canWrite (a + 0#64) 1 = true := canWrite_split hw (k := 0) (by omega)
  have s1 : m.canWrite (a + 1#64) 1 = true := canWrite_split hw (k := 1) (by omega)
  have s2 : m.canWrite (a + 2#64) 1 = true := canWrite_split hw (k := 2) (by omega)
  have s3 : m.canWrite (a + 3#64) 1 = true := canWrite_split hw (k := 3) (by omega)
  have s4 : m.canWrite (a + 4#64) 1 = true := canWrite_split hw (k := 4) (by omega)
  have s5 : m.canWrite (a + 5#64) 1 = true := canWrite_split hw (k := 5) (by omega)
  have s6 : m.canWrite (a + 6#64) 1 = true := canWrite_split hw (k := 6) (by omega)
  have s7 : m.canWrite (a + 7#64) 1 = true := canWrite_split hw (k := 7) (by omega)
  exact loadedA_write8 (loadedA_write8 (loadedA_write8 (loadedA_write8
    (loadedA_write8 (loadedA_write8 (loadedA_write8 (loadedA_write8 hl s0)
    (canWrite_write8 s1)) (canWrite_write8 (canWrite_write8 s2)))
    (canWrite_write8 (canWrite_write8 (canWrite_write8 s3))))
    (canWrite_write8 (canWrite_write8 (canWrite_write8 (canWrite_write8 s4)))))
    (canWrite_write8 (canWrite_write8 (canWrite_write8 (canWrite_write8 (canWrite_write8 s5))))))
    (canWrite_write8 (canWrite_write8 (canWrite_write8 (canWrite_write8 (canWrite_write8 (canWrite_write8 s6)))))))
    (canWrite_write8 (canWrite_write8 (canWrite_write8 (canWrite_write8 (canWrite_write8 (canWrite_write8 (canWrite_write8 s7)))))))

private theorem allPerm_prefix {m : Memory} {p : Option Arm64.Perm → Bool} {a : Word} {n k : Nat}
    (h : m.allPerm p a n = true) (hk : k ≤ n) : m.allPerm p a k = true := by
  induction k generalizing a n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      unfold Memory.allPerm at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih h.2 (by omega)⟩

private theorem allPerm_suffix {m : Memory} {p : Option Arm64.Perm → Bool} {a : Word} {k n : Nat}
    (h : m.allPerm p a (k + n) = true) : m.allPerm p (a + BitVec.ofNat 64 k) n = true := by
  induction k generalizing a with
  | zero => simpa using h
  | succ k ih =>
    rw [show k + 1 + n = (k + n) + 1 by omega] at h
    unfold Memory.allPerm at h
    simp only [Bool.and_eq_true] at h
    have h1 := ih (a := a + 1#64) h.2
    have ha : (a + 1#64) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rwa [ha] at h1

theorem canWrite_split16 {m : Memory} {a : Word} (h : m.canWrite a 16 = true) :
    m.canWrite a 8 = true ∧ m.canWrite (a + 8#64) 8 = true :=
  ⟨allPerm_prefix h (by omega), allPerm_suffix (k := 8) (n := 8) h⟩

theorem canRead_split16 {m : Memory} {a : Word} (h : m.canRead a 16 = true) :
    m.canRead a 8 = true ∧ m.canRead (a + 8#64) 8 = true := by
  unfold Memory.canRead at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  have hnlf_pre : ∀ {b : Word} {n k : Nat}, m.allNoLazyFree b n = true → k ≤ n → m.allNoLazyFree b k = true := by
    intro b n k hnl hk
    induction k generalizing b n with
    | zero => rfl
    | succ k ih =>
      cases n with
      | zero => omega
      | succ n =>
        unfold Memory.allNoLazyFree at hnl ⊢
        simp only [Bool.and_eq_true] at hnl ⊢
        exact ⟨hnl.1, ih hnl.2 (by omega)⟩
  have hnlf_suf : ∀ {b : Word} {k n : Nat}, m.allNoLazyFree b (k + n) = true →
      m.allNoLazyFree (b + BitVec.ofNat 64 k) n = true := by
    intro b k n hnl
    induction k generalizing b with
    | zero => simpa using hnl
    | succ k ih =>
      rw [show k + 1 + n = (k + n) + 1 by omega] at hnl
      unfold Memory.allNoLazyFree at hnl
      simp only [Bool.and_eq_true] at hnl
      have h1 := ih (b := b + 1#64) hnl.2
      have ha : (b + 1#64) + BitVec.ofNat 64 k = b + BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rwa [ha] at h1
  exact ⟨⟨allPerm_prefix h.1 (by omega), hnlf_pre h.2 (by omega)⟩,
         ⟨allPerm_suffix (k := 8) (n := 8) h.1, hnlf_suf (k := 8) (n := 8) h.2⟩⟩

theorem loadedA_write128 {c : Code} {m : Memory} {a : Word} {v : BitVec 128}
    (hl : c.LoadedA m) (hw : m.canWrite a 16 = true) : c.LoadedA (m.write128 a v) := by
  rw [write128_eq]
  obtain ⟨hw0, hw1⟩ := canWrite_split16 hw
  exact loadedA_write64 (loadedA_write64 hl hw0) (canWrite_write64 hw1)

/-! ## 3. Lifting Run-Matching Theorems to NoCompiler's Standard 4 Theorems -/

def relSimInv {σ : Type} (inL inR : σ → Prop) (EntryRel : σ → σ → Prop)
    (Obs : σ → σ → σ → σ → Prop) (l0 r0 l r : σ) : Prop :=
  (l = l0 ∧ r = r0 ∧ EntryRel l0 r0) ∨ (¬ inL l ∧ ¬ inR r ∧ Obs l0 r0 l r)

theorem relSim_of_run_match {σ : Type} {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop}
    {EntryRel : σ → σ → Prop} {Obs : σ → σ → σ → σ → Prop}
    (entryIn : ∀ l r, EntryRel l r → inL l ∧ inR r)
    (matchRun : ∀ l r f, EntryRel l r → Core.Run stepL inL l f →
      ∃ g, Core.Run stepR inR r g ∧ Obs l r f g)
    (l0 r0 : σ) :
    Core.RelSim stepL stepR inL inR (relSimInv inL inR EntryRel Obs l0 r0) (Obs l0 r0) where
  dom := by
    intro l r h
    rcases h with ⟨rfl, rfl, he⟩ | ⟨hL, hR, _⟩
    · exact iff_of_true (entryIn l r he).1 (entryIn l r he).2
    · exact iff_of_false hL hR
  final := by
    intro l r h hL
    rcases h with ⟨rfl, rfl, he⟩ | ⟨_, _, ho⟩
    · exact absurd (entryIn l r he).1 hL
    · exact ho
  seg := by
    intro l r h hL
    rcases h with ⟨rfl, rfl, he⟩ | ⟨hnotL, _, _⟩
    · refine ⟨inL, inR, hL, fun _ hu => hu, fun _ hu => hu, fun l' runL => ?_⟩
      obtain ⟨g, runR, ho⟩ := matchRun l r l' he runL
      exact ⟨g, runR, .inr ⟨run_not_inD runL, run_not_inD runR, ho⟩⟩
    · exact absurd hL hnotL

theorem regionRefines_of_run_match {σ : Type} {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop}
    {EntryRel : σ → σ → Prop} {Obs : σ → σ → σ → σ → Prop}
    (hdetR : Core.Det stepR inR)
    (entryIn : ∀ l r, EntryRel l r → inL l ∧ inR r)
    (matchRun : ∀ l r f, EntryRel l r → Core.Run stepL inL l f →
      ∃ g, Core.Run stepR inR r g ∧ Obs l r f g) :
    Core.RegionRefines stepL stepR inL inR ⟨EntryRel, Obs⟩ := by
  intro l0 r0 he
  have hsim := relSim_of_run_match entryIn matchRun l0 r0
  have h0 : relSimInv inL inR EntryRel Obs l0 r0 l0 r0 := .inl ⟨rfl, rfl, he⟩
  refine ⟨?_, (hsim.condTotalRefine hdetR h0).termPres⟩
  intro _ f g _ runL runR
  obtain ⟨g', runR', ho⟩ := hsim.match_finished_run h0 runL
  rwa [Core.Run.det hdetR runR runR']

/-! ## 4. Zone Memory Agreement (matching `Unzip.Zone`) -/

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

/-! ## 5. Reusable State Mutators & 1-Step `Arm64.exec` Lemmas -/

abbrev setR (s : State) (r : BitVec 5) (v : Word) : State := { s with regs := s.regs.write r v }
abbrev setV (s : State) (r : BitVec 5) (v : BitVec 128) : State := { s with vregs := s.vregs.write r v }
abbrev setD (s : State) (r : BitVec 5) (v : Word) : State := { s with vregs := s.vregs.write r (v.zeroExtend 128) }
abbrev setFl (s : State) (p : PState) : State := { s with pstate := p }

@[simp] theorem readVReg64_setD_eq (s : State) (r : BitVec 5) (v : Word) :
    (setD s r v).readVReg64 r = v := by
  simp only [State.readVReg64, State.readVReg128, VRegFile.read, VRegFile.write, ↓reduceIte]
  bv_decide

@[simp] theorem readVReg64_setD_ne (s : State) {r1 r2 : BitVec 5} (h : r2 ≠ r1) (v : Word) :
    (setD s r1 v).readVReg64 r2 = s.readVReg64 r2 := by
  simp [State.readVReg64, State.readVReg128, VRegFile.read, VRegFile.write, h]

@[simp] theorem readVReg128_setV_eq (s : State) (r : BitVec 5) (v : BitVec 128) :
    (setV s r v).readVReg128 r = v := by
  simp [State.readVReg128, VRegFile.read, VRegFile.write]

@[simp] theorem readVReg128_setV_ne (s : State) {r1 r2 : BitVec 5} (h : r2 ≠ r1) (v : BitVec 128) :
    (setV s r1 v).readVReg128 r2 = s.readVReg128 r2 := by
  simp [State.readVReg128, VRegFile.read, VRegFile.write, h]

@[simp] theorem read_write_eq (rf : RegFile) (r : BitVec 5) (v : Word) :
    (rf.write r v).read r = v := by simp [RegFile.read, RegFile.write]

@[simp] theorem read_write_ne (rf : RegFile) {r1 r2 : BitVec 5} (h : r2 ≠ r1) (v : Word) :
    (rf.write r1 v).read r2 = rf.read r2 := by simp [RegFile.read, RegFile.write, h]

theorem exec_b (s : State) (off : Word) :
    NoCompiler.ISA.AArch64.exec (.b off) s = s.setPC (s.pc + off) := rfl

theorem exec_bCond (s : State) (cond : CondCode) (off : Word) :
    NoCompiler.ISA.AArch64.exec (.bCond cond off) s =
      if ConditionHolds cond s.pstate then s.setPC (s.pc + off) else s.advancePC := rfl

theorem exec_cbz64 (s : State) (isNZ : Bool) {r : BitVec 5} (hr : r ≠ 31#5) (off : Word) :
    NoCompiler.ISA.AArch64.exec (.cbz .W64 isNZ (.gpr r) off) s =
      if (if isNZ then s.regs.read r != 0#64 else s.regs.read r == 0#64) then
        s.setPC (s.pc + off)
      else s.advancePC := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, State.readReg, State.readReg64, hr]

theorem exec_cbz32 (s : State) (isNZ : Bool) {r : BitVec 5} (hr : r ≠ 31#5) (off : Word) :
    NoCompiler.ISA.AArch64.exec (.cbz .W32 isNZ (.gpr r) off) s =
      let v := (s.regs.read r).truncate 32
      if (if isNZ then v != 0#32 else v == 0#32) then
        s.setPC (s.pc + off)
      else s.advancePC := by
  have hz : (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.read r)) = 0#64) ↔
      (BitVec.setWidth 32 (s.regs.read r) = 0#32) := by
    constructor <;> intro h <;> bv_decide
  cases isNZ <;> simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, State.readReg,
    State.readReg32, State.readReg64, hr, BitVec.zeroExtend, BitVec.truncate, hz]

theorem exec_ret (s : State) :
    NoCompiler.ISA.AArch64.exec (.ret (.gpr 30#5)) s = s.setPC (s.regs.read 30#5) := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, State.readReg64]

theorem exec_adds_shift0 (s : State) {d n m : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.addSubShift .W64 .ADDS (.gpr d) (.gpr n) (.gpr m) .LSL 0) s =
      let res := AddWithCarry64 (s.regs.read n) (s.regs.read m) false
      ((setR s d res.1).setPState res.2).advancePC := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execAddSubShift, evalAddSub,
    shiftVal, shift64, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
    State.setPState, State.advancePC, hd, hn, hm]

theorem exec_cmp_reg (s : State) {n m : BitVec 5} (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) s =
      (s.setPState (AddWithCarry64 (s.regs.read n) (~~~(s.regs.read m)) true).2).advancePC := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execAddSubShift, evalAddSub,
    shiftVal, shift64, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
    State.setPState, State.advancePC, hn, hm]

theorem exec_fmov_x_d (s : State) {d n : BitVec 5} (hd : d ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.fmovGprVec true 1#2 0#2 6#3 n d) s =
      (setR s d (s.readVReg64 n)).advancePC := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, Reg.fromZRBits, hd,
    State.writeReg64, State.advancePC]

theorem exec_ubfx_exp64 (s : State) {d n : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    NoCompiler.ISA.AArch64.exec (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 52 62) s =
      (setR s d ((s.regs.read n >>> 52) &&& 0x7ff#64)).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    execBitfield, evalBitfield, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, hd, hn]

theorem exec_cmp_imm64 (s : State) {n : BitVec 5} (hn : n ≠ 31#5) (imm : BitVec 12) :
    NoCompiler.ISA.AArch64.exec (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) s =
      (s.setPState (AddWithCarry64 (s.regs.read n) (~~~(imm.zeroExtend 64)) true).2).advancePC := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.setPState,
    State.advancePC, hn]

theorem exec_eor_imm64 (s : State) {d n : BitVec 5} (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : Word) :
    NoCompiler.ISA.AArch64.exec (.logicalImm .W64 .EOR (.gpr d) (.gpr n) imm) s =
      (setR s d (s.regs.read n ^^^ imm)).advancePC := by
  simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execLogicalImm, evalLogical,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, hd, hn]

theorem exec_fcmp_zero64 (s : State) (n : BitVec 5) :
    NoCompiler.ISA.AArch64.exec (.fpCompare 1#2 0#5 0#2 n 8#5) s =
      ((s.setPState (evalFpCmp64 false (s.readVReg64 n) 0#64)).orFpsr
        (evalFpCmpFlags64 false (s.readVReg64 n) 0#64)).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc]

theorem exec_fcmp_reg64 (s : State) (n m : BitVec 5) :
    NoCompiler.ISA.AArch64.exec (.fpCompare 1#2 m 0#2 n 0#5) s =
      ((s.setPState (evalFpCmp64 false (s.readVReg64 n) (s.readVReg64 m))).orFpsr
        (evalFpCmpFlags64 false (s.readVReg64 n) (s.readVReg64 m))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc]

theorem exec_fmul64 (s : State) (d n m : BitVec 5) :
    NoCompiler.ISA.AArch64.exec (.fpDataProc2 1#2 m 0#4 n d) s =
      ((setD s d (fpMul64 (s.readVReg64 n) (s.readVReg64 m))).orFpsr
        (evalFp2OpFlags64 0#4 (s.readVReg64 n) (s.readVReg64 m))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc, evalFp2Op64,
    fp2Op, fpMul64, State.writeVReg64, State.writeVReg128, setD]

theorem exec_fdiv64 (s : State) (d n m : BitVec 5) :
    NoCompiler.ISA.AArch64.exec (.fpDataProc2 1#2 m 1#4 n d) s =
      ((setD s d (fpDiv64 (s.readVReg64 n) (s.readVReg64 m))).orFpsr
        (evalFp2OpFlags64 1#4 (s.readVReg64 n) (s.readVReg64 m))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc, evalFp2Op64,
    fp2Op, fpDiv64, State.writeVReg64, State.writeVReg128, setD]

theorem exec_fmadd64 (s : State) (d n m a : BitVec 5) :
    NoCompiler.ISA.AArch64.exec (.fpDataProc3 1#2 false m false a n d) s =
      ((setD s d (fpFma64 (s.readVReg64 a) (s.readVReg64 n) (s.readVReg64 m))).orFpsr
        (evalFp3OpFlags64 false false (s.readVReg64 n) (s.readVReg64 m) (s.readVReg64 a))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc, evalFp3Op64,
    fpFma64, fp3Op, State.writeVReg64, State.writeVReg128, setD]

theorem exec_fmsub64 (s : State) (d n m a : BitVec 5) :
    NoCompiler.ISA.AArch64.exec (.fpDataProc3 1#2 false m true a n d) s =
      ((setD s d ((fp3Op fpFormat64 false true (s.readVReg64 n) (s.readVReg64 m) (s.readVReg64 a)).1)).orFpsr
        (evalFp3OpFlags64 false true (s.readVReg64 n) (s.readVReg64 m) (s.readVReg64 a))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc, evalFp3Op64,
    State.writeVReg64, State.writeVReg128, setD]

theorem exec_fneg64 (s : State) (d n : BitVec 5) :
    NoCompiler.ISA.AArch64.exec (.fpDataProc1 1#2 2#6 n d) s =
      (setD s d (fpNeg fpFormat64 (s.readVReg64 n))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc, evalFp1Op64,
    fp1Op, State.writeVReg64, State.writeVReg128, setD]

theorem exec_fmul_2d (s : State) (d n m : BitVec 5) :
    NoCompiler.ISA.AArch64.exec (.simdThreeSame true true 1#2 m 0b11011#5 n d) s =
      let res := simdFpThreeSame true true 1#2 0b11011#5 (s.readVReg128 d) (s.readVReg128 n) (s.readVReg128 m)
      ((setV s d res.1).orFpsr res.2).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags, State.writeVReg128, setV]

theorem exec_fmla_2d (s : State) (d n m : BitVec 5) :
    NoCompiler.ISA.AArch64.exec (.simdThreeSame true false 1#2 m 0b11001#5 n d) s =
      let res := simdFpThreeSame true false 1#2 0b11001#5 (s.readVReg128 d) (s.readVReg128 n) (s.readVReg128 m)
      ((setV s d res.1).orFpsr res.2).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags, State.writeVReg128, setV]

theorem exec_ldr_q_reg (s : State) (t : BitVec 5) {n m : BitVec 5} (hn : n ≠ 31#5) (hm : m ≠ 31#5)
    (hr : s.mem.canRead (s.regs.read n + s.regs.read m) 16 = true) :
    NoCompiler.ISA.AArch64.exec (.ldrSimd .Q128 t (.RegOffset (.gpr n) (.gpr m) .UXTX 0)) s =
      (setV s t (s.mem.read128 (s.regs.read n + s.regs.read m))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
    State.readReg64, Memory.readSimdSized, SimdMemSize.bytes, State.writeVReg128, setV, hn, hm, hr]

theorem exec_str_q_reg (s : State) (t : BitVec 5) {n m : BitVec 5} (hn : n ≠ 31#5) (hm : m ≠ 31#5)
    (hw : s.mem.canWrite (s.regs.read n + s.regs.read m) 16 = true) :
    NoCompiler.ISA.AArch64.exec (.strSimd .Q128 t (.RegOffset (.gpr n) (.gpr m) .UXTX 0)) s =
      (s.setMem (s.mem.write128 (s.regs.read n + s.regs.read m) (s.readVReg128 t))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
    State.readReg64, Memory.writeSimdSized, SimdMemSize.bytes, hn, hm, hw]

theorem exec_ldr_d_reg (s : State) (t : BitVec 5) {n m : BitVec 5} (hn : n ≠ 31#5) (hm : m ≠ 31#5)
    (hr : s.mem.canRead (s.regs.read n + s.regs.read m) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.ldrSimd .D64 t (.RegOffset (.gpr n) (.gpr m) .UXTX 0)) s =
      (setD s t (s.mem.read64 (s.regs.read n + s.regs.read m))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
    State.readReg64, Memory.readSimdSized, SimdMemSize.bytes, State.writeVReg128, setD, hn, hm, hr]

theorem exec_ldr_d_reg_lsl3 (s : State) (t : BitVec 5) {n m : BitVec 5} (hn : n ≠ 31#5) (hm : m ≠ 31#5)
    (hr : s.mem.canRead (s.regs.read n + (s.regs.read m <<< 3)) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.ldrSimd .D64 t (.RegOffset (.gpr n) (.gpr m) .UXTX 3)) s =
      (setD s t (s.mem.read64 (s.regs.read n + (s.regs.read m <<< 3)))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
    State.readReg64, Memory.readSimdSized, SimdMemSize.bytes, State.writeVReg128, setD, hn, hm, hr]

theorem exec_str_d_reg (s : State) (t : BitVec 5) {n m : BitVec 5} (hn : n ≠ 31#5) (hm : m ≠ 31#5)
    (hw : s.mem.canWrite (s.regs.read n + s.regs.read m) 8 = true) :
    NoCompiler.ISA.AArch64.exec (.strSimd .D64 t (.RegOffset (.gpr n) (.gpr m) .UXTX 0)) s =
      (s.setMem (s.mem.write64 (s.regs.read n + s.regs.read m) (s.readVReg64 t))).advancePC := by
  simp (config := { decide := true }) [NoCompiler.ISA.AArch64.exec, execInstWithSvc,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
    State.readReg64, State.readVReg64, Memory.writeSimdSized, SimdMemSize.bytes, hn, hm, hw]

/-! ## 6. Reusable Multi-Step Macro Lemmas on `Core.Steps HwS` -/

theorem steps_check_disjoint {D : Dom} {c : Code} {s : State}
    {pc failPc : Word} {a alen b blen t1 t2 : BitVec 5}
    (ha : a ≠ 31#5) (halen : alen ≠ 31#5) (hb : b ≠ 31#5) (hblen : blen ≠ 31#5)
    (ht1 : t1 ≠ 31#5) (ht2 : t2 ≠ 31#5)
    (hdisjRegs : t1 ≠ a ∧ t1 ≠ alen ∧ t1 ≠ b ∧ t1 ≠ blen ∧ t2 ≠ a ∧ t2 ≠ alen ∧ t2 ≠ b ∧ t2 ≠ blen ∧ t1 ≠ t2)
    (hpc : s.pc = pc) (hrun : s.status = .Running) (hl : c.LoadedA s.mem)
    (hD : ∀ k < 8, D.mem (pc + BitVec.ofNat 64 (4 * k)))
    (hi0 : (c.fetch pc).bind Arm64.decode = some (.addSubShift .W64 .ADDS (.gpr t1) (.gpr a) (.gpr alen) .LSL 0))
    (hi1 : (c.fetch (pc + 4#64)).bind Arm64.decode = some (.bCond .CS (failPc - (pc + 4#64))))
    (hi2 : (c.fetch (pc + 8#64)).bind Arm64.decode = some (.addSubShift .W64 .ADDS (.gpr t2) (.gpr b) (.gpr blen) .LSL 0))
    (hi3 : (c.fetch (pc + 12#64)).bind Arm64.decode = some (.bCond .CS (failPc - (pc + 12#64))))
    (hi4 : (c.fetch (pc + 16#64)).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr t1) (.gpr b) .LSL 0))
    (hi5 : (c.fetch (pc + 20#64)).bind Arm64.decode = some (.bCond .LS 12#64))
    (hi6 : (c.fetch (pc + 24#64)).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr t2) (.gpr a) .LSL 0))
    (hi7 : (c.fetch (pc + 28#64)).bind Arm64.decode = some (.bCond .HI (failPc - (pc + 28#64)))) :
    let va := s.regs.read a
    let valen := s.regs.read alen
    let vb := s.regs.read b
    let vblen := s.regs.read blen
    ∃ v1 v2 ps,
      if checkDisjointPasses va valen vb vblen then
        DisjointRanges va valen vb vblen ∧
        Core.Steps HwS (InD D) s
          { s with pc := pc + 32#64, pstate := ps, regs := (s.regs.write t1 v1).write t2 v2 }
      else
        Core.Steps HwS (InD D) s
          { s with pc := failPc, pstate := ps, regs := (s.regs.write t1 v1).write t2 v2 } := by
  obtain ⟨h1a, h1al, h1b, h1bl, h2a, h2al, h2b, h2bl, h12⟩ := hdisjRegs
  obtain ⟨w0, hf0, hd0⟩ := Option.bind_eq_some_iff.mp hi0
  obtain ⟨w1, hf1, hd1⟩ := Option.bind_eq_some_iff.mp hi1
  obtain ⟨w2, hf2, hd2⟩ := Option.bind_eq_some_iff.mp hi2
  obtain ⟨w3, hf3, hd3⟩ := Option.bind_eq_some_iff.mp hi3
  obtain ⟨w4, hf4, hd4⟩ := Option.bind_eq_some_iff.mp hi4
  obtain ⟨w5, hf5, hd5⟩ := Option.bind_eq_some_iff.mp hi5
  obtain ⟨w6, hf6, hd6⟩ := Option.bind_eq_some_iff.mp hi6
  obtain ⟨w7, hf7, hd7⟩ := Option.bind_eq_some_iff.mp hi7
  have hD0 : D.mem pc := by simpa using hD 0 (by omega)
  have hD1 : D.mem (pc + 4#64) := hD 1 (by omega)
  have hD2 : D.mem (pc + 8#64) := hD 2 (by omega)
  have hD3 : D.mem (pc + 12#64) := hD 3 (by omega)
  have hD4 : D.mem (pc + 16#64) := hD 4 (by omega)
  have hD5 : D.mem (pc + 20#64) := hD 5 (by omega)
  have hD6 : D.mem (pc + 24#64) := hD 6 (by omega)
  have hD7 : D.mem (pc + 28#64) := hD 7 (by omega)
  have hpc4 : pc + 4#64 + (failPc - (pc + 4#64)) = failPc := by bv_decide
  have hpc12 : pc + 12#64 + (failPc - (pc + 12#64)) = failPc := by bv_decide
  have hpc28 : pc + 28#64 + (failPc - (pc + 28#64)) = failPc := by bv_decide
  have hpc20 : pc + 20#64 + 12#64 = pc + 32#64 := by bv_decide
  let r1 := AddWithCarry64 (s.regs.read a) (s.regs.read alen) false
  let s1 : State := { s with pc := pc + 4#64, pstate := r1.2, regs := s.regs.write t1 r1.1 }
  have st0 : HwS s s1 := by
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hl (hpc ▸ hf0) hd0) (by intro h; cases h)
    rw [exec_adds_shift0 s ht1 ha halen] at this
    simpa [s1, State.advancePC, State.setPState, setR, hpc] using this
  by_cases hc1 : ConditionHolds .CS r1.2 = true
  · have hchk : checkDisjointPasses (s.regs.read a) (s.regs.read alen) (s.regs.read b) (s.regs.read blen) = false := by
      simp [checkDisjointPasses, r1, hc1]
    refine ⟨r1.1, s.regs.read t2, r1.2, ?_⟩
    simp only [hchk, Bool.false_eq_true, ↓reduceIte]
    have st1 : HwS s1 { s with pc := failPc, pstate := r1.2, regs := (s.regs.write t1 r1.1).write t2 (s.regs.read t2) } := by
      have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hl hf1 hd1) (by intro h; cases h)
      rw [exec_bCond] at this
      have hrw : (s.regs.write t1 r1.1).write t2 (s.regs.read t2) = s.regs.write t1 r1.1 := by
        apply RegFile.ext; funext x
        by_cases hx : x = t2
        · subst hx; simp [RegFile.write, RegFile.read, h12.symm]
        · simp [RegFile.write, hx]
      simpa [s1, State.setPC, hc1, hpc4, hrw] using this
    exact .step ⟨hpc ▸ hD0, hrun⟩ st0 (.step ⟨hD1, hrun⟩ st1 (.refl _))
  · have hc1f : ConditionHolds .CS r1.2 = false := by cases h : ConditionHolds .CS r1.2 <;> simp_all
    let s2 : State := { s with pc := pc + 8#64, pstate := r1.2, regs := s.regs.write t1 r1.1 }
    have st1 : HwS s1 s2 := by
      have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hl hf1 hd1) (by intro h; cases h)
      rw [exec_bCond] at this
      have h8 : pc + 4#64 + 4#64 = pc + 8#64 := by bv_decide
      simpa [s1, s2, State.advancePC, hc1f, h8] using this
    let r2 := AddWithCarry64 (s.regs.read b) (s.regs.read blen) false
    let s3 : State := { s with pc := pc + 12#64, pstate := r2.2, regs := (s.regs.write t1 r1.1).write t2 r2.1 }
    have st2 : HwS s2 s3 := by
      have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hl hf2 hd2) (by intro h; cases h)
      rw [exec_adds_shift0 s2 ht2 hb hblen] at this
      have h12 : pc + 8#64 + 4#64 = pc + 12#64 := by bv_decide
      simpa [s2, s3, State.advancePC, State.setPState, setR, read_write_ne _ h1b.symm,
        read_write_ne _ h1bl.symm, h12] using this
    by_cases hc2 : ConditionHolds .CS r2.2 = true
    · have hchk : checkDisjointPasses (s.regs.read a) (s.regs.read alen) (s.regs.read b) (s.regs.read blen) = false := by
        simp [checkDisjointPasses, r1, r2, hc1f, hc2]
      refine ⟨r1.1, r2.1, r2.2, ?_⟩
      simp only [hchk, Bool.false_eq_true, ↓reduceIte]
      have st3 : HwS s3 { s with pc := failPc, pstate := r2.2, regs := (s.regs.write t1 r1.1).write t2 r2.1 } := by
        have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hl hf3 hd3) (by intro h; cases h)
        rw [exec_bCond] at this
        simpa [s3, State.setPC, hc2, hpc12] using this
      exact .step ⟨hpc ▸ hD0, hrun⟩ st0
        (.step ⟨hD1, hrun⟩ st1
        (.step ⟨hD2, hrun⟩ st2
        (.step ⟨hD3, hrun⟩ st3 (.refl _))))
    · have hc2f : ConditionHolds .CS r2.2 = false := by cases h : ConditionHolds .CS r2.2 <;> simp_all
      let s4 : State := { s with pc := pc + 16#64, pstate := r2.2, regs := (s.regs.write t1 r1.1).write t2 r2.1 }
      have st3 : HwS s3 s4 := by
        have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hl hf3 hd3) (by intro h; cases h)
        rw [exec_bCond] at this
        have h16 : pc + 12#64 + 4#64 = pc + 16#64 := by bv_decide
        simpa [s3, s4, State.advancePC, hc2f, h16] using this
      let ps3 := (AddWithCarry64 r1.1 (~~~(s.regs.read b)) true).2
      let s5 : State := { s with pc := pc + 20#64, pstate := ps3, regs := (s.regs.write t1 r1.1).write t2 r2.1 }
      have st4 : HwS s4 s5 := by
        have := hwStep_of_fetch (s := s4) hrun (fetchMem_of_loaded hl hf4 hd4) (by intro h; cases h)
        rw [exec_cmp_reg s4 ht1 hb] at this
        have h20 : pc + 16#64 + 4#64 = pc + 20#64 := by bv_decide
        simpa [s4, s5, State.advancePC, State.setPState, read_write_ne _ h12,
          read_write_eq, read_write_ne _ h2b.symm, read_write_ne _ h1b.symm, h20] using this
      by_cases hc3 : ConditionHolds .LS ps3 = true
      · have hchk : checkDisjointPasses (s.regs.read a) (s.regs.read alen) (s.regs.read b) (s.regs.read blen) = true := by
          simp [checkDisjointPasses, r1, r2, ps3, hc1f, hc2f, hc3]
        refine ⟨r1.1, r2.1, ps3, ?_⟩
        simp only [hchk, ↓reduceIte]
        have st5 : HwS s5 { s with pc := pc + 32#64, pstate := ps3, regs := (s.regs.write t1 r1.1).write t2 r2.1 } := by
          have := hwStep_of_fetch (s := s5) hrun (fetchMem_of_loaded hl hf5 hd5) (by intro h; cases h)
          rw [exec_bCond] at this
          simpa [s5, State.setPC, hc3, hpc20] using this
        refine ⟨checkDisjoint_sound _ _ _ _ hchk,
          .step ⟨hpc ▸ hD0, hrun⟩ st0
          (.step ⟨hD1, hrun⟩ st1
          (.step ⟨hD2, hrun⟩ st2
          (.step ⟨hD3, hrun⟩ st3
          (.step ⟨hD4, hrun⟩ st4
          (.step ⟨hD5, hrun⟩ st5 (.refl _))))))⟩
      · have hc3f : ConditionHolds .LS ps3 = false := by cases h : ConditionHolds .LS ps3 <;> simp_all
        let s6 : State := { s with pc := pc + 24#64, pstate := ps3, regs := (s.regs.write t1 r1.1).write t2 r2.1 }
        have st5 : HwS s5 s6 := by
          have := hwStep_of_fetch (s := s5) hrun (fetchMem_of_loaded hl hf5 hd5) (by intro h; cases h)
          rw [exec_bCond] at this
          have h24 : pc + 20#64 + 4#64 = pc + 24#64 := by bv_decide
          simpa [s5, s6, State.advancePC, hc3f, h24] using this
        let ps4 := (AddWithCarry64 r2.1 (~~~(s.regs.read a)) true).2
        let s7 : State := { s with pc := pc + 28#64, pstate := ps4, regs := (s.regs.write t1 r1.1).write t2 r2.1 }
        have st6 : HwS s6 s7 := by
          have := hwStep_of_fetch (s := s6) hrun (fetchMem_of_loaded hl hf6 hd6) (by intro h; cases h)
          rw [exec_cmp_reg s6 ht2 ha] at this
          have h28 : pc + 24#64 + 4#64 = pc + 28#64 := by bv_decide
          simpa [s6, s7, State.advancePC, State.setPState, read_write_eq,
            read_write_ne _ h2a.symm, read_write_ne _ h1a.symm, h28] using this
        by_cases hc4 : ConditionHolds .HI ps4 = true
        · have hchk : checkDisjointPasses (s.regs.read a) (s.regs.read alen) (s.regs.read b) (s.regs.read blen) = false := by
            simp [checkDisjointPasses, r1, r2, ps3, ps4, hc1f, hc2f, hc3f, hc4]
          refine ⟨r1.1, r2.1, ps4, ?_⟩
          simp only [hchk, Bool.false_eq_true, ↓reduceIte]
          have st7 : HwS s7 { s with pc := failPc, pstate := ps4, regs := (s.regs.write t1 r1.1).write t2 r2.1 } := by
            have := hwStep_of_fetch (s := s7) hrun (fetchMem_of_loaded hl hf7 hd7) (by intro h; cases h)
            rw [exec_bCond] at this
            simpa [s7, State.setPC, hc4, hpc28] using this
          exact .step ⟨hpc ▸ hD0, hrun⟩ st0
            (.step ⟨hD1, hrun⟩ st1
            (.step ⟨hD2, hrun⟩ st2
            (.step ⟨hD3, hrun⟩ st3
            (.step ⟨hD4, hrun⟩ st4
            (.step ⟨hD5, hrun⟩ st5
            (.step ⟨hD6, hrun⟩ st6
            (.step ⟨hD7, hrun⟩ st7 (.refl _))))))))
        · have hc4f : ConditionHolds .HI ps4 = false := by cases h : ConditionHolds .HI ps4 <;> simp_all
          have hchk : checkDisjointPasses (s.regs.read a) (s.regs.read alen) (s.regs.read b) (s.regs.read blen) = true := by
            simp [checkDisjointPasses, r1, r2, ps3, ps4, hc1f, hc2f, hc3f, hc4f]
          refine ⟨r1.1, r2.1, ps4, ?_⟩
          simp only [hchk, ↓reduceIte]
          have st7 : HwS s7 { s with pc := pc + 32#64, pstate := ps4, regs := (s.regs.write t1 r1.1).write t2 r2.1 } := by
            have := hwStep_of_fetch (s := s7) hrun (fetchMem_of_loaded hl hf7 hd7) (by intro h; cases h)
            rw [exec_bCond] at this
            have h32 : pc + 28#64 + 4#64 = pc + 32#64 := by bv_decide
            simpa [s7, State.advancePC, hc4f, h32] using this
          exact ⟨checkDisjoint_sound _ _ _ _ hchk,
            .step ⟨hpc ▸ hD0, hrun⟩ st0
            (.step ⟨hD1, hrun⟩ st1
            (.step ⟨hD2, hrun⟩ st2
            (.step ⟨hD3, hrun⟩ st3
            (.step ⟨hD4, hrun⟩ st4
            (.step ⟨hD5, hrun⟩ st5
            (.step ⟨hD6, hrun⟩ st6
            (.step ⟨hD7, hrun⟩ st7 (.refl _))))))))⟩

private theorem finite_cmp_z (x : Word) :
    (AddWithCarry64 ((x >>> 52) &&& 0x7ff#64) (~~~(BitVec.zeroExtend 64 0x7ff#12)) true).2.z =
      !isFinite64 x := by
  unfold isFinite64 AddWithCarry64
  dsimp only
  bv_decide

theorem steps_check_finite {D : Dom} {c : Code} {s : State}
    {pc failPc : Word} {dreg tmp : BitVec 5} (ht : tmp ≠ 31#5)
    (hpc : s.pc = pc) (hrun : s.status = .Running) (hl : c.LoadedA s.mem)
    (hD : ∀ k < 4, D.mem (pc + BitVec.ofNat 64 (4 * k)))
    (hi0 : (c.fetch pc).bind Arm64.decode = some (.fmovGprVec true 1#2 0#2 6#3 dreg tmp))
    (hi1 : (c.fetch (pc + 4#64)).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr tmp) (.gpr tmp) 52 62))
    (hi2 : (c.fetch (pc + 8#64)).bind Arm64.decode = some (.addSubImm .W64 .SUBS .xzr (.gpr tmp) 0x7ff#12 false))
    (hi3 : (c.fetch (pc + 12#64)).bind Arm64.decode = some (.bCond .EQ (failPc - (pc + 12#64)))) :
    let v := s.readVReg64 dreg
    ∃ vt ps,
      if isFinite64 v then
        Core.Steps HwS (InD D) s { s with pc := pc + 16#64, pstate := ps, regs := s.regs.write tmp vt }
      else
        Core.Steps HwS (InD D) s { s with pc := failPc, pstate := ps, regs := s.regs.write tmp vt } := by
  obtain ⟨w0, hf0, hd0⟩ := Option.bind_eq_some_iff.mp hi0
  obtain ⟨w1, hf1, hd1⟩ := Option.bind_eq_some_iff.mp hi1
  obtain ⟨w2, hf2, hd2⟩ := Option.bind_eq_some_iff.mp hi2
  obtain ⟨w3, hf3, hd3⟩ := Option.bind_eq_some_iff.mp hi3
  have hD0 : D.mem pc := by simpa using hD 0 (by omega)
  let v := s.readVReg64 dreg
  let e := (v >>> 52) &&& 0x7ff#64
  let ps := (AddWithCarry64 e (~~~(BitVec.zeroExtend 64 0x7ff#12)) true).2
  let s1 : State := { s with pc := pc + 4#64, regs := s.regs.write tmp v }
  let s2 : State := { s with pc := pc + 8#64, regs := s.regs.write tmp e }
  let s3 : State := { s with pc := pc + 12#64, pstate := ps, regs := s.regs.write tmp e }
  have st0 : HwS s s1 := by
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hl (hpc ▸ hf0) hd0) (by intro h; cases h)
    rw [exec_fmov_x_d s ht] at this
    simpa [s1, State.advancePC, setR, hpc] using this
  have st1 : HwS s1 s2 := by
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hl hf1 hd1) (by intro h; cases h)
    rw [exec_ubfx_exp64 s1 ht ht] at this
    have h8 : pc + 4#64 + 4#64 = pc + 8#64 := by bv_decide
    have hw : (s.regs.write tmp v).write tmp e = s.regs.write tmp e := by
      apply RegFile.ext; funext x; by_cases h : x = tmp <;> simp [RegFile.write, h]
    simp only [s1, State.advancePC, read_write_eq, h8] at this
    change HwS s1 { s with pc := pc + 8#64, regs := (s.regs.write tmp v).write tmp e } at this
    rwa [hw] at this
  have st2 : HwS s2 s3 := by
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hl hf2 hd2) (by intro h; cases h)
    rw [exec_cmp_imm64 s2 ht 0x7ff#12] at this
    have h12 : pc + 8#64 + 4#64 = pc + 12#64 := by bv_decide
    simp only [s2, State.advancePC, State.setPState, read_write_eq, h12] at this
    exact this
  refine ⟨e, ps, ?_⟩
  have hz : ps.z = !isFinite64 v := finite_cmp_z v
  have h12f : pc + 12#64 + (failPc - (pc + 12#64)) = failPc := by bv_decide
  have h16 : pc + 12#64 + 4#64 = pc + 16#64 := by bv_decide
  cases hf : isFinite64 v
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have st3 : HwS s3 { s with pc := failPc, pstate := ps, regs := s.regs.write tmp e } := by
      have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hl hf3 hd3) (by intro h; cases h)
      rw [exec_bCond] at this
      simpa [s3, ConditionHolds, hz, hf, State.setPC, h12f] using this
    exact .step ⟨hpc ▸ hD0, hrun⟩ st0
      (.step ⟨hD 1 (by omega), hrun⟩ st1
      (.step ⟨hD 2 (by omega), hrun⟩ st2
      (.step ⟨hD 3 (by omega), hrun⟩ st3 (.refl _))))
  · simp only [↓reduceIte]
    have st3 : HwS s3 { s with pc := pc + 16#64, pstate := ps, regs := s.regs.write tmp e } := by
      have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hl hf3 hd3) (by intro h; cases h)
      rw [exec_bCond] at this
      simpa [s3, ConditionHolds, hz, hf, State.advancePC, h16] using this
    exact .step ⟨hpc ▸ hD0, hrun⟩ st0
      (.step ⟨hD 1 (by omega), hrun⟩ st1
      (.step ⟨hD 2 (by omega), hrun⟩ st2
      (.step ⟨hD 3 (by omega), hrun⟩ st3 (.refl _))))

private theorem notNegZero_xor_zero (x : Word) :
    ((x ^^^ 0x8000000000000000#64) == 0#64) = !notNegZero64 x := by
  unfold notNegZero64
  bv_decide

theorem steps_check_not_negzero {D : Dom} {c : Code} {s : State}
    {pc failPc : Word} {dreg tmp : BitVec 5} (ht : tmp ≠ 31#5)
    (hpc : s.pc = pc) (hrun : s.status = .Running) (hl : c.LoadedA s.mem)
    (hD : ∀ k < 3, D.mem (pc + BitVec.ofNat 64 (4 * k)))
    (hi0 : (c.fetch pc).bind Arm64.decode = some (.fmovGprVec true 1#2 0#2 6#3 dreg tmp))
    (hi1 : (c.fetch (pc + 4#64)).bind Arm64.decode = some (.logicalImm .W64 .EOR (.gpr tmp) (.gpr tmp) 0x8000000000000000#64))
    (hi2 : (c.fetch (pc + 8#64)).bind Arm64.decode = some (.cbz .W64 false (.gpr tmp) (failPc - (pc + 8#64)))) :
    let v := s.readVReg64 dreg
    ∃ vt,
      if notNegZero64 v then
        Core.Steps HwS (InD D) s { s with pc := pc + 12#64, regs := s.regs.write tmp vt }
      else
        Core.Steps HwS (InD D) s { s with pc := failPc, regs := s.regs.write tmp vt } := by
  obtain ⟨w0, hf0, hd0⟩ := Option.bind_eq_some_iff.mp hi0
  obtain ⟨w1, hf1, hd1⟩ := Option.bind_eq_some_iff.mp hi1
  obtain ⟨w2, hf2, hd2⟩ := Option.bind_eq_some_iff.mp hi2
  have hD0 : D.mem pc := by simpa using hD 0 (by omega)
  let v := s.readVReg64 dreg
  let e := v ^^^ 0x8000000000000000#64
  let s1 : State := { s with pc := pc + 4#64, regs := s.regs.write tmp v }
  let s2 : State := { s with pc := pc + 8#64, regs := s.regs.write tmp e }
  have st0 : HwS s s1 := by
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hl (hpc ▸ hf0) hd0) (by intro h; cases h)
    rw [exec_fmov_x_d s ht] at this
    simpa [s1, State.advancePC, setR, hpc] using this
  have st1 : HwS s1 s2 := by
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hl hf1 hd1) (by intro h; cases h)
    rw [exec_eor_imm64 s1 ht ht 0x8000000000000000#64] at this
    have h8 : pc + 4#64 + 4#64 = pc + 8#64 := by bv_decide
    have hw : (s.regs.write tmp v).write tmp e = s.regs.write tmp e := by
      apply RegFile.ext; funext x; by_cases h : x = tmp <;> simp [RegFile.write, h]
    simp only [s1, State.advancePC, read_write_eq, h8] at this
    change HwS s1 { s with pc := pc + 8#64, regs := (s.regs.write tmp v).write tmp e } at this
    rwa [hw] at this
  refine ⟨e, ?_⟩
  have hz : (e == 0#64) = !notNegZero64 v := notNegZero_xor_zero v
  have h8f : pc + 8#64 + (failPc - (pc + 8#64)) = failPc := by bv_decide
  have h12 : pc + 8#64 + 4#64 = pc + 12#64 := by bv_decide
  cases hnz : notNegZero64 v
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have st2 : HwS s2 { s with pc := failPc, regs := s.regs.write tmp e } := by
      have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hl hf2 hd2) (by intro h; cases h)
      rw [exec_cbz64 s2 false ht] at this
      simpa [s2, read_write_eq, hz, hnz, State.setPC, h8f] using this
    exact .step ⟨hpc ▸ hD0, hrun⟩ st0
      (.step ⟨hD 1 (by omega), hrun⟩ st1
      (.step ⟨hD 2 (by omega), hrun⟩ st2 (.refl _)))
  · simp only [↓reduceIte]
    have st2 : HwS s2 { s with pc := pc + 12#64, regs := s.regs.write tmp e } := by
      have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hl hf2 hd2) (by intro h; cases h)
      rw [exec_cbz64 s2 false ht] at this
      simpa [s2, read_write_eq, hz, hnz, State.advancePC, h12] using this
    exact .step ⟨hpc ▸ hD0, hrun⟩ st0
      (.step ⟨hD 1 (by omega), hrun⟩ st1
      (.step ⟨hD 2 (by omega), hrun⟩ st2 (.refl _)))

end QuantLib.Steps
