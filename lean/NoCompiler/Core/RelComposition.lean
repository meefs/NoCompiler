import NoCompiler.Core.Composition
import NoCompiler.Core.Refine

/-!
Relational composition (docs/specification/replacement.md): `CommonReach` for two *different*
states related by an invariant.

`RelSim`: from every related running pair, the left run proceeds by a *segment* (a run inside a
smaller domain containing the current state: one shared instruction, or a whole replaced region),
and every finished left segment run is matched by a finished right segment run, back in the
invariant. Segments are where the left and right runs are compared; inside a segment nothing
relates the two states (a replaced region may take any number of steps on either side).

`RelSim.match_finished_run`: every finished left run from a related pair is matched by a finished
right run with `obs`. With a deterministic right side this is `CondTotalRefine`
(`RelSim.condTotalRefine`), and with the original total from the entry, `TotalRefine`
(`RelSim.totalRefine`).

`RelSim.ofCommonReach`: the existing exact-state composition (`CommonReach`, shared
instructions and exact-state replacements) is a `RelSim` with the invariant "equal states", so
there is one replacement framework; `RelSim` adds non-equal states at segment boundaries.

`RegionRefines`: the interface through which a checker's theorem about one region pair enters
the composition: `PartialEquiv` from the related entries and `TermPres`.
-/
namespace NoCompiler.Core

variable {σ : Type}

/-- A relational simulation by segments. `Inv l r`: the two states are related at a point where
    the runs are compared. -/
structure RelSim (stepL stepR : σ → σ → Prop) (inL inR : σ → Prop) (Inv : σ → σ → Prop)
    (obs : σ → σ → Prop) : Prop where
  /-- Related states are both running or both finished. -/
  dom : ∀ l r, Inv l r → (inL l ↔ inR r)
  /-- Finished related states are observably equal. -/
  final : ∀ l r, Inv l r → ¬ inL l → obs l r
  /-- From a related running pair: a segment on each side, inside the running domain, holding
      the left state, whose finished runs are matched.
      `DR r` is intentionally **not** required: a right segment may take zero steps (deleted
      code), since the induction is on the left run's length, which the left segment decreases
      (`DL l`). Do not symmetrize this field. -/
  seg : ∀ l r, Inv l r → inL l → ∃ DL DR : σ → Prop, DL l ∧ (∀ u, DL u → inL u) ∧
    (∀ u, DR u → inR u) ∧ ∀ l', Run stepL DL l l' → ∃ r', Run stepR DR r r' ∧ Inv l' r'

namespace RelSim
variable {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop} {Inv obs : σ → σ → Prop}

theorem match_finished_run_N (h : RelSim stepL stepR inL inR Inv obs) :
    ∀ n l f, Run.N stepL inL n l f → ∀ r, Inv l r → ∃ g, Run stepR inR r g ∧ obs f g := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro l f run r inv
    by_cases hl : inL l
    · obtain ⟨DL, DR, hin, subL, subR, mt⟩ := h.seg l r inv hl
      obtain ⟨m, k, sL, rest, _, lt⟩ := run.split subL
      obtain ⟨r', sR, inv'⟩ := mt m sL
      obtain ⟨g, rg, ho⟩ := ih k (lt hin) m f rest r' inv'
      exact ⟨g, Run.append subR sR rg, ho⟩
    · rw [run.final hl]
      exact ⟨r, .done (fun hr => hl ((h.dom l r inv).mpr hr)), h.final l r inv hl⟩

/-- **Relational composition**: every finished left run from a related pair is matched by a
    finished right run, observably equal. -/
theorem match_finished_run (h : RelSim stepL stepR inL inR Inv obs) {l r f : σ} (inv : Inv l r)
    (run : Run stepL inL l f) : ∃ g, Run stepR inR r g ∧ obs f g := by
  obtain ⟨n, hn⟩ := run.toN
  exact h.match_finished_run_N n l f hn r inv

/-- With a deterministic right side, `RelSim` gives conditional total refinement. -/
theorem condTotalRefine (h : RelSim stepL stepR inL inR Inv obs) (hdR : Det stepR inR) {l r : σ}
    (inv : Inv l r) : CondTotalRefine stepL stepR inL inR obs l r :=
  CondTotalRefine.of_runs hdR (fun _ run => h.match_finished_run inv run)

/-- **Total refinement**, from an original total at the entry (stated explicitly). -/
theorem totalRefine (h : RelSim stepL stepR inL inR Inv obs) (hdR : Det stepR inR) {l r : σ}
    (inv : Inv l r) (totL : Exec stepL inL (fun _ => True) l) :
    TotalRefine stepL stepR inL inR obs l r :=
  (h.condTotalRefine hdR inv).totalRefine totL

end RelSim

/-! ## Equal states: `CommonReach` as a special case -/

/-- The same run under another relation that agrees inside the domain. -/
theorem Run.congr {step step' : σ → σ → Prop} {inD : σ → Prop}
    (same : ∀ s, inD s → ∀ t, step s t ↔ step' s t) {s f : σ} (h : Run step inD s f) :
    Run step' inD s f := by
  induction h with
  | done hf => exact .done hf
  | step hin hs _ ih => exact .step hin ((same _ hin _).mp hs) ih

/-- Equal states, related by one shared step at a time (`CommonReach.shared` without the
    replacement case), form a `RelSim` with the invariant `Eq`: the segment is the one state. -/
theorem RelSim.ofShared {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop}
    (dom : ∀ s, inL s ↔ inR s) (same : ∀ s, inL s → ∀ t, stepL s t ↔ stepR s t) :
    RelSim stepL stepR inL inR Eq Eq where
  dom := fun l r e => e ▸ dom l
  final := fun _ _ e _ => e
  seg := by
    intro l r e hl
    subst e
    refine ⟨(· = l), (· = l), rfl, fun u hu => hu ▸ hl, fun u hu => hu ▸ (dom l).mp hl, ?_⟩
    intro l' run
    exact ⟨l', Run.congr (inD := (· = l)) (fun u (hu : u = l) t => same u (hu ▸ hl) t) run, rfl⟩

section
variable {left right : σ → σ → Prop} {inL inR Q : σ → Prop}

/-- Inside an exact-state replacement: still on the way to `t`. -/
def Before (step : σ → σ → Prop) (inD : σ → Prop) (t : σ) (u : σ) : Prop :=
  Reach step inD (· = t) u ∧ u ≠ t

theorem Before.inD {step : σ → σ → Prop} {inD : σ → Prop} {t u : σ} (h : Before step inD t u) :
    inD u := by
  obtain ⟨r, ne⟩ := h
  cases r with
  | done e => exact absurd e ne
  | step hin _ _ => exact hin

/-- A finished run before `t`, from a state reaching `t`, ends at `t`. -/
theorem Before.run_end {step : σ → σ → Prop} {inD : σ → Prop} {t : σ} :
    ∀ {u f}, Run step (Before step inD t) u f → Reach step inD (· = t) u → f = t := by
  intro u f h
  induction h with
  | done hn =>
    intro r
    exact Classical.byContradiction fun ne => hn ⟨r, ne⟩
  | step hin hs _ ih =>
    intro _
    obtain ⟨r, ne⟩ := hin
    cases r with
    | done e => exact absurd e ne
    | step _ _ all => exact ih (all _ hs)

/-- A state reaching `t` has a finished run before `t` ending at `t`. -/
theorem Before.run_exists {step : σ → σ → Prop} {inD : σ → Prop} {t : σ} :
    ∀ {u}, Reach step inD (· = t) u → Run step (Before step inD t) u t := by
  intro u r
  induction r with
  | done e => subst e; exact .done (fun h => h.2 rfl)
  | @step u hin ex all ih =>
    by_cases e : u = t
    · subst e; exact .done (fun h => h.2 rfl)
    · obtain ⟨u', hu'⟩ := ex
      exact .step ⟨.step hin ⟨u', hu'⟩ all, e⟩ hu' (ih u' hu')

theorem CommonReach.dom (exit : ∀ t, Q t → ¬ inL t ∧ ¬ inR t) {s : σ}
    (h : CommonReach left right inL inR Q s) : (inL s ↔ inR s) := by
  induction h with
  | done hq => exact ⟨fun h => absurd h (exit _ hq).1, fun h => absurd h (exit _ hq).2⟩
  | shared hL hR _ _ _ _ => exact ⟨fun _ => hR, fun _ => hL⟩
  | @replacement s t hL hR _ ih =>
    by_cases e : s = t
    · subst e; exact ih
    · exact ⟨fun _ => Before.inD ⟨hR, e⟩, fun _ => Before.inD ⟨hL, e⟩⟩

theorem CommonReach.final {s : σ} (h : CommonReach left right inL inR Q s) (hs : ¬ inL s) :
    Q s := by
  induction h with
  | done hq => exact hq
  | shared hL _ _ _ _ _ => exact absurd hL hs
  | @replacement s t hL _ _ ih =>
    by_cases e : s = t
    · subst e; exact ih hs
    · exact absurd (Before.inD ⟨hL, e⟩) hs

theorem CommonReach.seg (exit : ∀ t, Q t → ¬ inL t ∧ ¬ inR t) {s : σ} (h : CommonReach left right inL inR Q s) (hs : inL s) :
    ∃ DL DR : σ → Prop, DL s ∧ (∀ u, DL u → inL u) ∧ (∀ u, DR u → inR u) ∧
      ∀ l', Run left DL s l' → ∃ r', Run right DR s r' ∧
        (l' = r' ∧ CommonReach left right inL inR Q l') := by
  induction h with
  | done hq => exact absurd hs (exit _ hq).1
  | @shared s hL hR same _ next _ =>
    refine ⟨(· = s), (· = s), rfl, fun u e => e ▸ hL, fun u e => e ▸ hR, fun l' run => ?_⟩
    obtain ⟨hst, ne⟩ := run.single
    exact ⟨l', .step rfl ((same l').mp hst) (.done ne), rfl, next l' hst⟩
  | @replacement s t hL hR rest ih =>
    by_cases e : s = t
    · subst e; exact ih hs
    · refine ⟨Before left inL t, Before right inR t, ⟨hL, e⟩, fun u h => h.inD,
        fun u h => h.inD, fun l' run => ?_⟩
      have := Before.run_end run hL
      subst this
      exact ⟨l', Before.run_exists hR, rfl, rest⟩

/-- **The bridge from `CommonReach`.** The existing exact-state composition is a `RelSim` with
    the invariant "equal states, `CommonReach` from there", finishing with equal states in `Q`. -/
theorem RelSim.ofCommonReach (exit : ∀ t, Q t → ¬ inL t ∧ ¬ inR t) :
    RelSim left right inL inR (fun l r => l = r ∧ CommonReach left right inL inR Q l)
      (fun l r => l = r ∧ Q l) where
  dom := by rintro l r ⟨rfl, h⟩; exact h.dom exit
  final := by rintro l r ⟨rfl, h⟩ hl; exact ⟨rfl, h.final hl⟩
  seg := by
    rintro l r ⟨rfl, h⟩ hl
    exact h.seg exit hl

end

/-! ## The checker interface -/

/-- Relational contract of a region: from related entries (`Rin`), related exits (`Rout`, which
    also sees the entry pair). -/
structure RegionContract (σ : Type) where
  Rin : σ → σ → Prop
  Rout : σ → σ → σ → σ → Prop

/-- A region pair meets a relational contract: from related entries `s`, `t`, the existing
    `PartialEquiv` (with the entries fixed: any two finished runs meet `Rout`) and `TermPres` (the
    right side is total where the left is). A checker supplies it through one adapter theorem
    about its public soundness statement. -/
def RegionRefines (stepL stepR : σ → σ → Prop) (inL inR : σ → Prop) (c : RegionContract σ) :
    Prop :=
  ∀ s t, c.Rin s t →
    PartialEquiv stepL inL stepR inR (fun _ => s) (fun _ => t) (fun _ => True)
        (fun _ => c.Rout s t) ∧
      TermPres stepL stepR inL inR s t

/-- Use a cutpoint simulation as a checked region in a larger composition.
The candidate's determinism identifies every finished candidate run with
the one produced by the simulation. -/
theorem RelSim.regionRefines {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop}
    {c : RegionContract σ}
    (sim : ∀ s t, RelSim stepL stepR inL inR c.Rin (c.Rout s t))
    (detR : Det stepR inR) :
    RegionRefines stepL stepR inL inR c := by
  intro s t related
  refine ⟨?_, (sim s t).condTotalRefine detR related |>.termPres⟩
  intro _ l r _ left right
  obtain ⟨matched, run, observed⟩ := (sim s t).match_finished_run related left
  rwa [Run.det detR right run]

/-- A region theorem gives the matching required by `RelSim.seg`, for a left run that is total in
    the region (the original's typed totality). -/
theorem RegionRefines.matchRun {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop}
    {c : RegionContract σ} (h : RegionRefines stepL stepR inL inR c) {s t : σ} (hin : c.Rin s t)
    (totL : Exec stepL inL (fun _ => True) s) :
    ∀ l, Run stepL inL s l → ∃ r, Run stepR inR t r ∧ c.Rout s t l r := by
  intro l hl
  obtain ⟨part, term⟩ := h s t hin
  obtain ⟨r, hr, _⟩ := (term totL).run
  exact ⟨r, hr, part s l r trivial hl hr⟩


/-- Lift a checked region to a deterministic function. The prefix certificate
establishes the region entry relation. The continuation certificate consumes
the region postcondition and establishes the whole-function observation. The
original function's totality comes from its unary proof. -/
theorem RegionRefines.totalRefineFunction
    {stepL stepR : σ → σ → Prop}
    {wholeL wholeR prefixL prefixR regionL regionR : σ → Prop}
    {contract : RegionContract σ} {obs : σ → σ → Prop} {s t : σ}
    (region : RegionRefines stepL stepR regionL regionR contract)
    (prefixInL : ∀ u, prefixL u → wholeL u)
    (prefixInR : ∀ u, prefixR u → wholeR u)
    (regionInL : ∀ u, regionL u → wholeL u)
    (regionInR : ∀ u, regionR u → wholeR u)
    (detL : Det stepL wholeL) (detR : Det stepR wholeR)
    (original : Exec stepL wholeL (fun _ => True) s)
    (matchPrefix : ∀ a, Run stepL prefixL s a →
      ∃ b, Run stepR prefixR t b ∧ contract.Rin a b)
    (continuation : ∀ a b l r f,
      Run stepL prefixL s a → Run stepR prefixR t b →
      contract.Rout a b l r → Run stepL wholeL l f →
      ∃ g, Run stepR wholeR r g ∧ obs f g) :
    TotalRefine stepL stepR wholeL wholeR obs s t := by
  obtain ⟨f, left, _⟩ := original.run
  obtain ⟨a, frontL, tailL⟩ := left.splitAtExit prefixInL
  obtain ⟨l, regionRunL, restL⟩ := tailL.splitAtExit regionInL
  obtain ⟨b, frontR, entry⟩ := matchPrefix a frontL
  have detRegionL : Det stepL regionL :=
    fun u x y hu => detL u x y (regionInL u hu)
  obtain ⟨r, regionRunR, exit⟩ :=
    region.matchRun entry (regionRunL.exec detRegionL trivial) l regionRunL
  obtain ⟨g, restR, observed⟩ := continuation a b l r f frontL frontR exit restL
  exact TotalRefine.of_matched_runs detL detR left
    (frontR.append prefixInR (regionRunR.append regionInR restR)) observed

end NoCompiler.Core

/-! ## Prefixes of the right run, without termination -/

namespace NoCompiler.Core

/-- **Prefix refinement** (no termination needed): with a deterministic right side, and from every
    related pair whose right state runs, a non-empty right segment to a related pair, every
    running prefix of the right run from a related pair extends to a related pair. Divergent
    runs are covered: each of their prefixes is. -/
theorem prefix_of_segs {σ : Type} {stepR : σ → σ → Prop} {inR : σ → Prop} {Inv : σ → σ → Prop}
    (hdR : Det stepR inR)
    (seg : ∀ l r, Inv l r → inR r →
      ∃ l' r' r1, stepR r r1 ∧ Steps stepR inR r1 r' ∧ Inv l' r')
    {r x : σ} (hx : Steps stepR inR r x) :
    ∀ y l, Steps stepR inR r y → Inv l y → ∃ l' r', Inv l' r' ∧ Steps stepR inR x r' := by
  induction hx with
  | refl => exact fun y l hy inv => ⟨l, y, inv, hy⟩
  | @step r r1 x hin st _ ih =>
    intro y l hy inv
    cases hy with
    | refl =>
      obtain ⟨l', r', r1', st', rest', inv'⟩ := seg l r inv hin
      rw [hdR r r1' r1 hin st' st] at rest'
      exact ih r' l' rest' inv'
    | step _ st2 rest2 =>
      rw [hdR _ _ _ hin st2 st] at rest2
      exact ih _ l rest2 inv

/-- `prefix_of_segs` from a related start pair. -/
theorem prefix_of_segs' {σ : Type} {stepR : σ → σ → Prop} {inR : σ → Prop} {Inv : σ → σ → Prop}
    (hdR : Det stepR inR)
    (seg : ∀ l r, Inv l r → inR r →
      ∃ l' r' r1, stepR r r1 ∧ Steps stepR inR r1 r' ∧ Inv l' r')
    {l0 r0 : σ} (h0 : Inv l0 r0) {x : σ} (hx : Steps stepR inR r0 x) :
    ∃ l' r', Inv l' r' ∧ Steps stepR inR x r' :=
  prefix_of_segs hdR seg hx r0 l0 (.refl _) h0

end NoCompiler.Core
