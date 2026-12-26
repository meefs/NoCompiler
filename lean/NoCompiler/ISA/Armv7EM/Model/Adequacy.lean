import NoCompiler.ISA.Armv7EM.Model.Spec

/-
Hardware adequacy for ARMv7E-M / Thumb-2: connects the proof step relation `Step prof c P`
(which fetches mixed-width 16/32-bit instructions from `Code`) to `HwStep prof` (which fetches
little-endian halfwords directly from RAM `s.mem`).

Under `c.Loaded s.mem` (the ELF text bytes are in memory) and `Protected c P` (W^X: no byte
writable under `P` overlaps `c`), every `Step prof c P` preserves `c.Loaded`, and every `HwStep`
from a state where `Step` can step coincides with `Step`. Thus any `VerifiedImg` theorem carries
directly to `HwRun` (memory safety, return postcondition, and termination on `HwStep`).
-/
namespace NoCompiler.ISA.Armv7EM

/-- A finite hardware execution inside `D`. -/
inductive HwRun (prof : Profile) (D : Dom32) : State → State → Prop
  | refl (s : State) : HwRun prof D s s
  | step {s s₁ s' : State} : InD D s → HwStep prof s s₁ → HwRun prof D s₁ s' → HwRun prof D s s'

/-! ## Memory preservation of `Code.Loaded` across writes inside `P` -/

private theorem fetch16_mem {c : Code} {pc : Addr32} {hw : Halfword}
    (h : c.fetch16 pc = some hw) :
    c.mem pc ∧ c.mem (pc + 1#32) := by
  unfold NoCompiler.ISA.Armv7EM.Code.fetch16 at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · rename_i heven
      have hlt : (pc - c.base).toNat / 2 < c.halfwords.size := by
        cases hget : c.halfwords[(pc - c.base).toNat / 2]? with
        | none => rw [hget] at h; cases h
        | some _ => exact (Array.getElem?_eq_some_iff.1 hget).1
      have h1 : (pc - c.base).toNat < 2 * c.halfwords.size := by omega
      have h2 : (pc + 1#32 - c.base).toNat < 2 * c.halfwords.size := by
        have hsub : pc + 1#32 - c.base = (pc - c.base) + 1#32 := by bv_omega
        rw [hsub]
        have hbound : (pc - c.base).toNat + 1 < 2 ^ 32 := by
          have : (pc - c.base).toNat % 2 = 0 := heven
          have : (pc - c.base).toNat < 2 ^ 32 := BitVec.isLt _
          omega
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      exact ⟨h1, h2⟩
    · cases h

theorem Loaded.of_frame {c : Code} {P : Perm32} {m m' : Addr32 → Byte}
    (hl : c.Loaded m) (hp : Protected c P) (hf : Frame P m m') : c.Loaded m' := by
  intro pc hw hfetch
  have ⟨hm0, hm1⟩ := fetch16_mem hfetch
  have heq0 : m' pc = m pc := hf pc (fun hw0 => hp pc hw0 hm0)
  have heq1 : m' (pc + 1#32) = m (pc + 1#32) := hf (pc + 1#32) (fun hw1 => hp _ hw1 hm1)
  have hle : readLE m' pc 2 = readLE m pc 2 := by
    apply readLE_congr (a := pc) (n := 2)
    intro i hi
    match i with
    | 0 => simpa using heq0
    | 1 => simpa using heq1
    | i + 2 => omega
  unfold readHalf
  rw [hle]
  exact hl pc hw hfetch

private theorem writeLE_frame {P : Perm32} {m : Addr32 → Byte} {a : Addr32} {v n : Nat}
    (hw : P.canWrite a n) : Frame P m (writeLE m a v n) := by
  intro x hnw
  apply writeLE_other
  apply Nat.le_of_not_lt
  intro hlt'
  have hxa : a + BitVec.ofNat 32 (x - a).toNat = x := by
    rw [BitVec.ofNat_toNat]; bv_omega
  exact hnw (hxa ▸ hw (x - a).toNat hlt')

private theorem storeRegs_frame {P : Perm32} :
    ∀ (rs : List Reg4) (m : Addr32 → Byte) (base : Addr32) (s : State),
      P.canWrite base (4 * rs.length) → Frame P m (storeRegs m base s rs)
  | [], _, _, _, _ => fun _ _ => rfl
  | r :: rs, m, base, s, hw => by
    have hw0 : P.canWrite base 4 := fun i hi => hw i (by simp; omega)
    have hwRest : P.canWrite (base + 4#32) (4 * rs.length) := fun i hi => by
      have := hw (4 + i) (by simp; omega)
      have heq : base + BitVec.ofNat 32 (4 + i) = (base + 4#32) + BitVec.ofNat 32 i := by bv_omega
      rwa [heq] at this
    have f1 := writeLE_frame (m := m) (v := (s.reg r).toNat) hw0
    have f2 := storeRegs_frame rs (writeLE m base (s.reg r).toNat 4) (base + 4#32) s hwRest
    intro x hnw
    exact (f2 x hnw).trans (f1 x hnw)

private theorem regListIndices_length (mask : BitVec 16) :
    (regListIndices mask).length = popcount16 mask :=
  (popcount16_eq_length mask).symm

private theorem loadRegs_mem (s : State) (m : Addr32 → Byte) (base : Addr32) :
    ∀ rs, (loadRegs s m base rs).1.mem = s.mem
  | [] => rfl
  | r :: rs => by
    unfold loadRegs
    split
    · exact loadRegs_mem s m (base + 4#32) rs
    · exact (loadRegs_mem (s.setReg r (read32 m base)) m (base + 4#32) rs).trans (by
        simp [State.setReg]; split <;> rfl)

@[simp] private theorem mem_setReg (s : State) (r : Reg4) (v : Word32) : (s.setReg r v).mem = s.mem := by
  unfold State.setReg; split <;> rfl
@[simp] private theorem mem_setPc (s : State) (p : Addr32) : (s.setPc p).mem = s.mem := rfl
@[simp] private theorem mem_setExcl (s : State) (b : Bool) : (s.setExcl b).mem = s.mem := rfl
@[simp] private theorem mem_setPrimask (s : State) (b : Bool) : (s.setPrimask b).mem = s.mem := rfl
@[simp] private theorem mem_setMem (s : State) (m : Addr32 → Byte) : (s.setMem m).mem = m := rfl
@[simp] private theorem mem_setNZCV (s : State) (n z c v : Bool) : (s.setNZCV n z c v).mem = s.mem := rfl
@[simp] private theorem mem_setNZC (s : State) (n z c : Bool) : (s.setNZC n z c).mem = s.mem := rfl
@[simp] private theorem mem_setQ (s : State) (q : Bool) : (s.setQ q).mem = s.mem := by
  unfold NoCompiler.ISA.Armv7EM.State.setQ; split <;> rfl
@[simp] private theorem mem_advanceIT (s : State) : s.advanceIT.mem = s.mem := by
  unfold NoCompiler.ISA.Armv7EM.State.advanceIT; split <;> rfl

/-- Every `Step prof c P` leaves bytes outside `P.writable` unchanged. -/
theorem Step.frame {prof : Profile} {c : Code} {P : Perm32} {s s' : State}
    (hst : Step prof c P s s') : Frame P s.mem s'.mem := by
  cases hst with
  | @exec i _ _ hok hexec =>
    cases hprof : prof.allowsFeature i.feature with
    | false =>
      simp [NoCompiler.ISA.Armv7EM.exec, hprof] at hexec
    | true =>
      by_cases hskip : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true
      · cases hill : itIllegal i s with
        | true => simp [NoCompiler.ISA.Armv7EM.exec, hprof, hill] at hexec
        | false =>
          unfold NoCompiler.ISA.Armv7EM.exec at hexec
          simp only [hprof, hill, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hskip] at hexec
          cases hexec
          intro _ _; simp
      · have hskipF : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = false :=
          Bool.eq_false_iff.2 hskip
        cases hill : itIllegal i s with
        | true => simp [NoCompiler.ISA.Armv7EM.exec, hprof, hill] at hexec
        | false =>
          unfold NoCompiler.ISA.Armv7EM.exec at hexec
          simp only [hprof, hill, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hskipF] at hexec
          cases hsg : spWriteGuard i s
          · simp [hsg] at hexec
          simp only [hsg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hexec
          unfold InstrOk access at hok
          simp only [hprof, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hskipF] at hok
          cases i with
          | str w rt rn mode width =>
            dsimp only at hexec hok
            split at hexec
            · cases hexec
            · cases hexec
              have hf := writeLE_frame (m := s.mem) (v := (s.reg rt).toNat) hok
              intro x hnw
              cases (evalAddrMode s rn mode).2 <;> simp <;> (try split) <;> simpa using hf x hnw
          | strex w rd rt rn imm =>
            dsimp only at hexec hok
            split at hexec
            · cases hexec
            · cases hex : s.excl
              · simp only [hex, Bool.false_eq_true, ↓reduceIte] at hexec
                cases hexec
                intro x _; simp
              · simp only [hex, ↓reduceIte] at hexec hok
                cases hexec
                have hf := writeLE_frame (m := s.mem) (v := (s.reg rt).toNat) hok
                intro x hnw
                simpa using hf x hnw
          | strd rt rt2 rn mode =>
            dsimp only at hexec hok
            split at hexec
            · cases hexec
            · cases hexec
              have hw1 : P.canWrite (evalDualMode s rn mode).1 4 := fun j hj => hok j (by omega)
              have hw2 : P.canWrite ((evalDualMode s rn mode).1 + 4#32) 4 := fun j hj => by
                have := hok (4 + j) (by omega)
                have heq : (evalDualMode s rn mode).1 + BitVec.ofNat 32 (4 + j) =
                    ((evalDualMode s rn mode).1 + 4#32) + BitVec.ofNat 32 j := by bv_omega
                rwa [heq] at this
              have f1 := writeLE_frame (m := s.mem) (v := (s.reg rt).toNat) hw1
              have f2 := writeLE_frame (m := writeLE s.mem (evalDualMode s rn mode).1 (s.reg rt).toNat 4)
                (v := (s.reg rt2).toNat) hw2
              intro x hnw
              have htot := (f2 x hnw).trans (f1 x hnw)
              cases (evalDualMode s rn mode).2 <;> simp <;> (try split) <;> simpa using htot
          | push rl width =>
            dsimp only at hexec hok
            split at hexec
            · cases hexec
            · split at hexec
              · cases hexec
              · cases hexec
                have hlen := regListIndices_length rl
                have hf := storeRegs_frame (regListIndices rl) s.mem
                  (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp - BitVec.ofNat 32 (4 * popcount16 rl)) s (by rw [hlen]; exact hok)
                intro x hnw
                simpa using hf x hnw
          | stm rn rl wb width =>
            dsimp only at hexec hok
            split at hexec
            · cases hexec
            · split at hexec
              · cases hexec
              · cases hexec
                have hlen := regListIndices_length rl
                have hf := storeRegs_frame (regListIndices rl) s.mem (s.reg rn) s (hlen.symm ▸ hok)
                intro x hnw
                by_cases hwb : wb <;> simp [hwb] <;> exact hf x hnw
          | pop rl width =>
            dsimp only at hexec
            split at hexec
            · cases hexec
            · split at hexec
              · cases hexec
              · cases hpcv : (loadRegs s s.mem (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp) (regListIndices rl)).2 with
                | none =>
                  rw [hpcv] at hexec; cases hexec
                  intro x _; simp [loadRegs_mem]
                | some pcv =>
                  rw [hpcv] at hexec
                  dsimp only at hexec
                  cases hbx : bxWritePC pcv with
                  | none => rw [hbx] at hexec; cases hexec
                  | some tgt =>
                    rw [hbx] at hexec; cases hexec
                    intro x _; simp [loadRegs_mem]
          | ldm rn rl wb width =>
            dsimp only at hexec
            split at hexec
            · cases hexec
            · split at hexec
              · cases hexec
              · cases hpcv : (loadRegs s s.mem (s.reg rn) (regListIndices rl)).2 with
                | none =>
                  rw [hpcv] at hexec; cases hexec
                  intro x _
                  split <;> simp [loadRegs_mem]
                | some pcv =>
                  rw [hpcv] at hexec
                  dsimp only at hexec
                  cases hbx : bxWritePC pcv with
                  | none => rw [hbx] at hexec; cases hexec
                  | some tgt =>
                    rw [hbx] at hexec; cases hexec
                    intro x _
                    split <;> simp [loadRegs_mem]
          | ldr w signed rt rn mode width =>
            dsimp only at hexec
            split at hexec
            · cases hexec
            · split at hexec
              · split at hexec
                · cases hexec
                · cases hbx : bxWritePC (loadMemVal s.mem (evalAddrMode s rn mode).1 w signed) with
                  | none => rw [hbx] at hexec; cases hexec
                  | some tgt =>
                    rw [hbx] at hexec; cases hexec
                    intro x _; cases (evalAddrMode s rn mode).2 <;> simp <;> try (split <;> simp)
              · cases hexec
                intro x _; cases (evalAddrMode s rn mode).2 <;> simp <;> try (split <;> simp)
          | ldrLit w signed rt imm width =>
            dsimp only at hexec
            split at hexec
            · cases hexec
            · split at hexec
              · split at hexec
                · cases hexec
                · cases hbx : bxWritePC (loadMemVal s.mem (alignDown4 (s.pc + 4#32) + BitVec.ofInt 32 imm) w signed) with
                  | none => rw [hbx] at hexec; cases hexec
                  | some tgt => rw [hbx] at hexec; cases hexec; intro x _; simp
              · cases hexec; intro x _; simp
          | ldrd rt rt2 rn mode =>
            dsimp only at hexec
            split at hexec
            · cases hexec
            · cases hexec
              intro x _; cases (evalDualMode s rn mode).2 <;> simp <;> try (split <;> simp)
          | bx rm =>
            dsimp only at hexec
            cases hbx : bxWritePC (s.reg rm) with
            | none => rw [hbx] at hexec; cases hexec
            | some tgt => rw [hbx] at hexec; cases hexec; intro x _; simp
          | _ =>
            dsimp only at hexec
            intro x _
            repeat' (split at hexec)
            all_goals cases hexec
            all_goals simp

theorem Loaded.of_step {prof : Profile} {c : Code} {P : Perm32} {s s' : State}
    (hl : c.Loaded s.mem) (hp : Protected c P) (hst : Step prof c P s s') : c.Loaded s'.mem :=
  Loaded.of_frame hl hp (Step.frame hst)

/-! ## Fetch agreement between `NoCompiler.ISA.Armv7EM.Code.fetchRaw` and `fetchMemRaw` under `Code.Loaded` -/

theorem fetchMemRaw_eq {c : Code} {m : Addr32 → Byte} {pc : Addr32} {raw : RawInstr}
    (hl : c.Loaded m) (h : c.fetchRaw pc = some raw) :
    fetchMemRaw m pc = some raw := by
  unfold NoCompiler.ISA.Armv7EM.Code.fetchRaw at h
  cases hf1 : c.fetch16 pc with
  | none => rw [hf1] at h; cases h
  | some hw1 =>
    rw [hf1] at h
    dsimp only at h
    have heven : pc.getLsbD 0 = false := by
      unfold NoCompiler.ISA.Armv7EM.Code.fetch16 at hf1
      cases hbit : pc.getLsbD 0
      · rfl
      · rw [hbit] at hf1; cases hf1
    have hr1 : readHalf m pc = hw1 := hl pc hw1 hf1
    unfold fetchMemRaw
    rw [heven, hr1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hwide : isWidePrefix hw1 with
    | false =>
      rw [hwide] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact h
    | true =>
      rw [hwide] at h; simp only [↓reduceIte] at h ⊢
      cases hf2 : c.fetch16 (pc + 2#32) with
      | none => rw [hf2] at h; cases h
      | some hw2 =>
        rw [hf2] at h
        have hr2 : readHalf m (pc + 2#32) = hw2 := hl (pc + 2#32) hw2 hf2
        rw [hr2]; exact h

theorem Step.toHw {prof : Profile} {c : Code} {P : Perm32} {s s' : State}
    (hl : c.Loaded s.mem) (hst : Step prof c P s s') : HwStep prof s s' := by
  cases hst with
  | exec hrun hi _ hex =>
    unfold Code.instr at hi
    cases hraw : c.fetchRaw s.pc with
    | none => rw [hraw] at hi; cases hi
    | some raw =>
      rw [hraw] at hi
      exact .exec hrun (fetchMemRaw_eq hl hraw) hi hex

theorem HwStep.toStep {prof : Profile} {c : Code} {P : Perm32} {s s₁ s' : State}
    (hl : c.Loaded s.mem) (hs : Step prof c P s s₁) (hhw : HwStep prof s s') :
    Step prof c P s s' := by
  cases hs with
  | exec hrun hi hok hex =>
    cases hhw with
    | exec _ hfm hdec hex' =>
      unfold Code.instr at hi
      cases hraw : c.fetchRaw s.pc with
      | none => rw [hraw] at hi; cases hi
      | some raw =>
        rw [hraw] at hi
        simp only [Option.bind_some] at hi
        have hfm' := fetchMemRaw_eq hl hraw
        rw [hfm'] at hfm; cases hfm
        rw [hdec] at hi; cases hi
        rw [hex'] at hex; cases hex
        exact .exec hrun (by simp [Code.instr, hraw, hdec]) hok hex'

/-! ## Adequacy theorems: `Exec` lifts to `HwRun` -/

theorem Exec.hw_all {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {Q : State → Prop}
    {s : State} (hr : Exec prof c P D Q s) (hp : Protected c P) (hl : c.Loaded s.mem) :
    (∀ t, HwRun prof D s t → InD D t →
      (∃ t', HwStep prof t t') ∧ ∀ t', HwStep prof t t' → Step prof c P t t') ∧
    (∀ t, HwRun prof D s t → ¬ InD D t → Q t) ∧
    (¬ ∃ f : Nat → State, f 0 = s ∧ ∀ n, InD D (f n) ∧ HwStep prof (f n) (f (n + 1))) := by
  unfold Exec at hr
  induction hr with
  | @done s hq =>
    obtain ⟨hout, hqs⟩ := hq
    refine ⟨?_, ?_, ?_⟩
    · intro t hrun hdt
      cases hrun with
      | refl => exact absurd hdt hout
      | step hds _ _ => exact absurd hds hout
    · intro t hrun _
      cases hrun with
      | refl => exact hqs
      | step hds _ _ => exact absurd hds hout
    · rintro ⟨f, hf0, hstep⟩
      exact hout (hf0 ▸ (hstep 0).1)
  | @step s hd hex _ ih =>
    obtain ⟨s₁, hs₁⟩ := hex
    refine ⟨?_, ?_, ?_⟩
    · intro t hrun hdt
      cases hrun with
      | refl =>
        exact ⟨⟨s₁, Step.toHw hl hs₁⟩, fun t' hhw => HwStep.toStep hl hs₁ hhw⟩
      | @step _ s₂ _ _ hhw hrun' =>
        have hst : Step prof c P s s₂ := HwStep.toStep hl hs₁ hhw
        exact (ih s₂ hst (Loaded.of_step hl hp hst)).1 t hrun' hdt
    · intro t hrun hout
      cases hrun with
      | refl => exact absurd hd hout
      | @step _ s₂ _ _ hhw hrun' =>
        have hst : Step prof c P s s₂ := HwStep.toStep hl hs₁ hhw
        exact (ih s₂ hst (Loaded.of_step hl hp hst)).2.1 t hrun' hout
    · rintro ⟨f, hf0, hstep⟩
      have hhw : HwStep prof s (f 1) := hf0 ▸ (hstep 0).2
      have hst : Step prof c P s (f 1) := HwStep.toStep hl hs₁ hhw
      exact (ih (f 1) hst (Loaded.of_step hl hp hst)).2.2
        ⟨fun n => f (n + 1), rfl, fun n => hstep (n + 1)⟩

/-- Hardware adequacy for a verified ARMv7E-M function (`VerifiedImg`).
    From an entry state with `c.Loaded s.mem` and `Protected c P`, every hardware run
    (`HwStep`, fetching mixed-width 16/32-bit halfwords from RAM) respects `P`, satisfies
    `sp.Done` upon exiting `D`, and terminates. -/
theorem VerifiedImg.hw {α : Type} {prof : Profile} {c : Code} {D : Dom32} {entry : Addr32}
    {sp : Spec α} (hv : VerifiedImg prof c D entry sp) {a : α} {s : State}
    (he : Entry D entry s) (hpre : sp.pre a s)
    (hp : Protected c (sp.perm a s)) (hl : c.Loaded s.mem) :
    (∀ t, HwRun prof D s t → InD D t →
      (∃ t', HwStep prof t t') ∧
        ∀ t', HwStep prof t t' → Step prof c (sp.perm a s) t t') ∧
    (∀ t, HwRun prof D s t → ¬ InD D t → sp.Done a s t) ∧
    (¬ ∃ f : Nat → State, f 0 = s ∧ ∀ n, InD D (f n) ∧ HwStep prof (f n) (f (n + 1))) :=
  Exec.hw_all (hv a s he hpre hp) hp hl

end NoCompiler.ISA.Armv7EM
