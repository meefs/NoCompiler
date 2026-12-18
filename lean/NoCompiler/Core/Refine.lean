import NoCompiler.Core.Equiv

/-!
One-way behavioural relations between two machines (docs/specification/replacement.md), built from the
existing `Run`, `Steps` and `Exec`.

* `PartialRefine`: every finished candidate run is matched by a finished original run (∀∃).
* `TermPres`: if the original is total, the candidate is total.
* `TotalRefine := PartialRefine ∧ TermPres`: unconditional. A candidate that finishes where the
  original diverges violates it (`PartialRefine` fails).
* `CondTotalRefine`: the original total ⇒ the candidate total and each candidate result an
  original result. **Conditional** on the original's termination: from a diverging original it
  says nothing (the candidate may return 42 or fault). With the original total it gives
  `TotalRefine` (`CondTotalRefine.totalRefine`); every public theorem concluding `TotalRefine`
  states the original's totality as a hypothesis.
* `Det`: determinism inside the domain; under it the ∀∀ and ∀∃ forms coincide.

Relation to the existing `PartialEquiv` (the paper's functional equivalence is `PartialEquiv`
with both sides total, `equiv_of_exec`): `totalRefine_iff_funEquiv` — for a deterministic,
total original, `TotalRefine` at every entry is exactly `PartialEquiv` plus the candidate's
totality.

Part of the trusted base of a result stated with them: the definitions are read by a reviewer;
the theorems are proved.
-/
namespace NoCompiler.Core

variable {σ : Type}

section
variable (stepL stepR : σ → σ → Prop) (inL inR : σ → Prop)

/-- Partial refinement (∀∃): every finished candidate run from `r0` is matched by a finished
    original run from `l0` with `obs`. -/
def PartialRefine (obs : σ → σ → Prop) (l0 r0 : σ) : Prop :=
  ∀ r, Run stepR inR r0 r → ∃ l, Run stepL inL l0 l ∧ obs l r

/-- Termination preservation: every original run finishes ⇒ every candidate run finishes. -/
def TermPres (l0 r0 : σ) : Prop :=
  Exec stepL inL (fun _ => True) l0 → Exec stepR inR (fun _ => True) r0

/-- Total refinement (one-way, unconditional): every finished candidate run is matched by an
    original one, and the candidate is total where the original is. -/
def TotalRefine (obs : σ → σ → Prop) (l0 r0 : σ) : Prop :=
  PartialRefine stepL stepR inL inR obs l0 r0 ∧ TermPres stepL stepR inL inR l0 r0

/-- Total refinement **conditional on the original's termination**: when the original is total
    from `l0`, the candidate is total from `r0` and each of its results is an original result.
    From a diverging original it says nothing. -/
def CondTotalRefine (obs : σ → σ → Prop) (l0 r0 : σ) : Prop :=
  Exec stepL inL (fun _ => True) l0 →
    Exec stepR inR (fun r => ∃ l, Run stepL inL l0 l ∧ obs l r) r0

end

/-- Determinism inside the domain. -/
def Det (step : σ → σ → Prop) (inD : σ → Prop) : Prop :=
  ∀ s a b, inD s → step s a → step s b → a = b

/-- A concrete prefix is a total reachability proof of its exact endpoint
    when each step in the domain is deterministic. -/
theorem Steps.reach_eq {step : σ → σ → Prop} {inD : σ → Prop} {s t : σ}
    (path : Steps step inD s t) (det : Det step inD) :
    Reach step inD (· = t) s := by
  induction path with
  | refl => exact .done rfl
  | step hd hs _ ih =>
    exact .step hd ⟨_, hs⟩ (fun _ next => det _ _ _ hd hs next ▸ ih)

namespace Run
variable {step : σ → σ → Prop} {inD : σ → Prop}

/-- A run is preserved when every individual step is permitted. -/
theorem liftStep {larger : σ → σ → Prop} {s t : σ}
    (incl : ∀ {x y}, step x y → larger x y) (run : Run step inD s t) :
    Run larger inD s t := by
  induction run with
  | done h => exact .done h
  | step h st _ ih => exact .step h (incl st) ih

/-- A deterministic machine has at most one finished run. -/
theorem det (hd : Det step inD) {s a b : σ} (ha : Run step inD s a) (hb : Run step inD s b) :
    a = b := by
  induction ha with
  | done hf =>
    cases hb with
    | done _ => rfl
    | step hin _ _ => exact absurd hin hf
  | step hin hs _ ih =>
    cases hb with
    | done hf => exact absurd hin hf
    | step _ hs' hr' => exact ih (hd _ _ _ hin hs' hs ▸ hr')

/-- A finished run of a deterministic machine is all of its behaviour. -/
theorem exec (hd : Det step inD) {Q : σ → Prop} {s s' : σ} (h : Run step inD s s') (hq : Q s') :
    Exec step inD Q s := by
  unfold Exec
  induction h with
  | done hf => exact .done ⟨hf, hq⟩
  | step hin hs _ ih =>
    exact .step hin ⟨_, hs⟩ (fun u hu => hd _ _ _ hin hs hu ▸ ih hq)

/-- Run inside a smaller domain, then the rest: one run in the larger domain. -/
theorem append {inner : σ → Prop} (sub : ∀ u, inner u → inD u) {s m f : σ}
    (h1 : Run step inner s m) (h2 : Run step inD m f) : Run step inD s f := by
  induction h1 with
  | done _ => exact h2
  | step hin hs _ ih => exact .step (sub _ hin) hs (ih h2)

/-- A counted run splits at the first state outside a smaller domain; the rest is shorter when
    the start lies in the smaller domain. -/
theorem N.split {inner : σ → Prop} (sub : ∀ u, inner u → inD u) {n : Nat} {s f : σ}
    (h : N step inD n s f) :
    ∃ m k, Run step inner s m ∧ N step inD k m f ∧ k ≤ n ∧ (inner s → k < n) := by
  induction h with
  | @done s hf =>
    exact ⟨s, 0, .done (fun hi => hf (sub _ hi)), .done hf, Nat.le_refl _,
      fun hi => absurd (sub _ hi) hf⟩
  | @step n s s₁ f hin hs hr ih =>
    by_cases hi : inner s
    · obtain ⟨m, k, h1, h2, hk, _⟩ := ih
      exact ⟨m, k, .step hi hs h1, h2, by omega, fun _ => by omega⟩
    · exact ⟨s, n + 1, .done hi, .step hin hs hr, Nat.le_refl _, fun h => absurd h hi⟩

theorem single_aux {l l' : σ} : ∀ {s}, Run step (· = l) s l' → s = l → step l l' ∧ l' ≠ l := by
  intro s hs
  induction hs with
  | done hn => intro e; exact absurd e hn
  | @step s s₁ _ _ hst rest ih =>
    intro e
    subst e
    by_cases e1 : s₁ = s
    · exact ih e1
    · cases rest with
      | done hn => exact ⟨hst, hn⟩
      | step hin' _ _ => exact absurd hin' e1

/-- A finished run inside `{l}` from `l` is one step, to a different state. -/
theorem single {l l' : σ} (h : Run step (· = l) l l') : step l l' ∧ l' ≠ l :=
  single_aux h rfl

end Run

/-- `Exec` gives a finished run (`Exec.run_exists` with the same relation). -/
theorem Exec.run {step : σ → σ → Prop} {inD Q : σ → Prop} {s : σ} (h : Exec step inD Q s) :
    ∃ s', Run step inD s s' ∧ Q s' :=
  Exec.run_exists (fun _ _ h => h) h

section
variable {stepL stepR : σ → σ → Prop} {inL inR : σ → Prop}

/-- Combine total executions under the actual permissions with a relational
result about their finished runs. No determinism or particular ISA is required. -/
theorem TotalRefine.of_exec {obs : σ → σ → Prop} {l0 r0 : σ} {QL QR : σ → Prop}
    (left : Exec stepL inL QL l0) (right : Exec stepR inR QR r0)
    (agree : ∀ l r, Run stepL inL l0 l → Run stepR inR r0 r → obs l r) :
    TotalRefine stepL stepR inL inR obs l0 r0 := by
  obtain ⟨l, run, _⟩ := left.run
  exact ⟨fun r hr => ⟨l, run, agree l r run hr⟩, fun _ => right.mono (fun _ _ => trivial)⟩

/-- Reuse a pair of matching finished runs after transporting each execution.
Determinism ensures these runs describe all behaviours of the placed code. -/
theorem TotalRefine.of_matched_runs {obs : σ → σ → Prop} {l0 r0 l r : σ}
    (dl : Det stepL inL) (dr : Det stepR inR)
    (left : Run stepL inL l0 l) (right : Run stepR inR r0 r) (agree : obs l r) :
    TotalRefine stepL stepR inL inR obs l0 r0 := by
  apply TotalRefine.of_exec (left.exec dl (Q := fun _ => True) trivial)
    (right.exec dr (Q := fun _ => True) trivial)
  intro x y hx hy
  rwa [Run.det dl hx left, Run.det dr hy right]

theorem CondTotalRefine.termPres {obs : σ → σ → Prop} {l0 r0 : σ}
    (h : CondTotalRefine stepL stepR inL inR obs l0 r0) : TermPres stepL stepR inL inR l0 r0 :=
  fun hl => (h hl).mono (fun _ _ => trivial)

/-- Under determinism of the candidate, conditional total refinement is "every finished original
    run is matched by a finished candidate run". -/
theorem CondTotalRefine.of_runs (hdR : Det stepR inR) {obs : σ → σ → Prop} {l0 r0 : σ}
    (h : ∀ l, Run stepL inL l0 l → ∃ r, Run stepR inR r0 r ∧ obs l r) :
    CondTotalRefine stepL stepR inL inR obs l0 r0 := by
  intro hl
  obtain ⟨l, hl, _⟩ := hl.run
  obtain ⟨r, hr, ho⟩ := h l hl
  exact hr.exec hdR ⟨l, hl, ho⟩

/-- **From a total original**, conditional total refinement is total refinement. -/
theorem CondTotalRefine.totalRefine {obs : σ → σ → Prop} {l0 r0 : σ}
    (h : CondTotalRefine stepL stepR inL inR obs l0 r0) (hl : Exec stepL inL (fun _ => True) l0) :
    TotalRefine stepL stepR inL inR obs l0 r0 :=
  ⟨fun r hr => Exec.run_all (step' := stepR) (fun _ _ _ _ h => h) (h hl) r hr, h.termPres⟩

theorem TotalRefine.condTotalRefine {obs : σ → σ → Prop} {l0 r0 : σ}
    (h : TotalRefine stepL stepR inL inR obs l0 r0) (hdR : Det stepR inR) :
    CondTotalRefine stepL stepR inL inR obs l0 r0 := by
  intro hl
  obtain ⟨r, hr, _⟩ := (h.2 hl).run
  obtain ⟨l, hl', ho⟩ := h.1 r hr
  exact hr.exec hdR ⟨l, hl', ho⟩

/-! ### Relation to `PartialEquiv` and functional equivalence -/

section
variable {enterL enterR : σ → σ} {pre : σ → Prop} {obs : σ → σ → σ → Prop}

/-- Partial equivalence and a total original give partial refinement at each entry. -/
theorem PartialEquiv.partialRefine
    (h : PartialEquiv stepL inL stepR inR enterL enterR pre obs) {s : σ} (hs : pre s)
    (hl : Exec stepL inL (fun _ => True) (enterL s)) :
    PartialRefine stepL stepR inL inR (obs s) (enterL s) (enterR s) := by
  intro r hr
  obtain ⟨l, hl, _⟩ := hl.run
  exact ⟨l, hl, h s l r hs hl hr⟩

/-- Partial refinement at each entry and a deterministic original give partial equivalence. -/
theorem PartialEquiv.of_partialRefine (hdL : Det stepL inL)
    (h : ∀ s, pre s → PartialRefine stepL stepR inL inR (obs s) (enterL s) (enterR s)) :
    PartialEquiv stepL inL stepR inR enterL enterR pre obs := by
  intro s sL sR hs hl hr
  obtain ⟨l, hl', ho⟩ := h s hs sR hr
  exact (Run.det hdL hl hl') ▸ ho

/-- **When they coincide.** For a deterministic original total on `pre`, total refinement at
    every entry is exactly functional equivalence (`PartialEquiv`, both sides total; cf.
    `equiv_of_exec`). -/
theorem totalRefine_iff_funEquiv (hdL : Det stepL inL)
    (totL : ∀ s, pre s → Exec stepL inL (fun _ => True) (enterL s)) :
    (∀ s, pre s → TotalRefine stepL stepR inL inR (obs s) (enterL s) (enterR s)) ↔
      (PartialEquiv stepL inL stepR inR enterL enterR pre obs ∧
        ∀ s, pre s → Exec stepR inR (fun _ => True) (enterR s)) :=
  ⟨fun h => ⟨PartialEquiv.of_partialRefine hdL (fun s hs => (h s hs).1),
      fun s hs => (h s hs).2 (totL s hs)⟩,
    fun ⟨pe, totR⟩ s hs => ⟨pe.partialRefine hs (totL s hs), fun _ => totR s hs⟩⟩

end

end

end NoCompiler.Core
