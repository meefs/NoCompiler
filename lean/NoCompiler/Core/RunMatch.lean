import NoCompiler.Core.RelComposition

/-! Lift matching of completed runs into simulations and region contracts. -/
namespace NoCompiler.Core

/-- A `Core.Run` always ends outside `D`. -/
theorem run_not_inD {σ : Type} {S : σ → σ → Prop} {D : σ → Prop} {a b : σ}
    (run : Core.Run S D a b) : ¬ D b := by
  induction run with
  | done h => exact h
  | step _ _ _ ih => exact ih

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

end NoCompiler.Core
