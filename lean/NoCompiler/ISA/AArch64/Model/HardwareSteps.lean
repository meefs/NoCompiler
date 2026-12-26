import NoCompiler.ISA.AArch64.Model.MemoryAgreement
import NoCompiler.Core.RunMatch

/-! Deterministic AArch64 execution and code preservation under writable stores. -/
namespace NoCompiler.ISA.AArch64
open NoCompiler NoCompiler.Core Arm64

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
  exact (Adequacy.fetchMem_eq hload hf).trans hd

/-- A decoded image instruction can be used directly with hardware execution,
without exposing its encoding in each instruction proof. -/
theorem fetchMem_of_instrAt {c : Code} {m : Memory} {pc : Word} {i : Instr}
    (hl : c.LoadedA m) (hi : instrAt c pc = some i) : fetchMem m pc = some i := by
  obtain ⟨w, hf, hd⟩ := Adequacy.instrAt_fetch hi
  exact fetchMem_of_loaded hl hf hd

theorem fetchMem_of_instrAt_pc {c : Code} {m : Memory} {pc p : Word} {i : Instr}
    (hl : c.LoadedA m) (hi : instrAt c p = some i) (hpc : pc = p) :
    fetchMem m pc = some i := hpc.symm ▸ fetchMem_of_instrAt hl hi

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
  unfold Memory.write128
  exact canRead_write64 (canRead_write64 h)

theorem canWrite_write128 {m : Memory} {a : Word} {v : BitVec 128} {b : Word} {n : Nat}
    (h : m.canWrite b n = true) : (m.write128 a v).canWrite b n = true := by
  unfold Memory.write128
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
  unfold Memory.write128
  obtain ⟨hw0, hw1⟩ := canWrite_split16 hw
  exact loadedA_write64 (loadedA_write64 hl hw0) (canWrite_write64 hw1)

end NoCompiler.ISA.AArch64
