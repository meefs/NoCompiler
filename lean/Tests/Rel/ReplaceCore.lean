import NoCompiler.Core.RelComposition

/-!
Tests of the abstract composition (`Core.RelSim`, docs/specification/replacement.md) on a toy machine.

A state has a pc and two registers. A program is a step function; the machine is running while
`pc < 100`. The replaced region is `pc < 2`; pc 2 is shared code.

* positive: the candidate region computes `x := 2x` in one step without the scratch register `y`,
  the original in two steps through `y` (different internal state and step count); `RelSim`
  holds with an invariant that does not mention `y`, so the composition gives `CondTotalRefine`,
  and `TotalRefine` from a total original (`toy_totalRefine`).
* semantic negatives (must never be accepted): a different result, a non-terminating candidate,
  a faulting (stuck) candidate, a candidate that clobbers a register the shared code reads later.
  Each is shown to violate `CondTotalRefine`; by `RelSim.condTotalRefine` no `RelSim` invariant
  relating the entries exists.
* truth table of the conditional form: an original that loops and a candidate that returns 42
  satisfy `CondTotalRefine` but not `TotalRefine` (`loop42_cond`, `loop42_not_total`).
-/
namespace Tests.Rel.ReplaceCore
open NoCompiler.Core

structure S where
  pc : Nat
  x : Nat
  y : Nat

def step (p : S → Option S) (s t : S) : Prop := p s = some t
abbrev run (s : S) : Prop := s.pc < 100

theorem det (p : S → Option S) : Det (step p) run := by
  intro s a b _ ha hb
  unfold step at ha hb
  rw [ha] at hb
  exact Option.some.inj hb

/-! ## Run inversion for step functions -/

theorem Run.next {p : S → Option S} {D : S → Prop} {s t f : S} (hD : D s) (hp : p s = some t)
    (h : Run (step p) D s f) : Run (step p) D t f := by
  cases h with
  | done hf => exact absurd hD hf
  | step _ hs hr =>
    unfold step at hs
    rw [hp] at hs
    cases hs
    exact hr

theorem Run.stop {p : S → Option S} {D : S → Prop} {s f : S} (hD : ¬ D s)
    (h : Run (step p) D s f) : f = s := by
  cases h with
  | done _ => rfl
  | step hin _ _ => exact absurd hin hD

/-! ## Positive -/

def progL (s : S) : Option S :=
  match s.pc with
  | 0 => some { s with pc := 1, y := s.x }
  | 1 => some { s with pc := 2, x := s.x + s.y }
  | 2 => some { s with pc := 100 }
  | _ => none

def progR (s : S) : Option S :=
  match s.pc with
  | 0 => some { s with pc := 2, x := s.x * 2 }
  | 2 => some { s with pc := 100 }
  | _ => none

/-- The pcs agree, are 0, 2 or 100, and `x` agrees; `y` may differ. -/
def Inv (l r : S) : Prop := l.pc = r.pc ∧ (l.pc = 0 ∨ l.pc = 2 ∨ l.pc = 100) ∧ l.x = r.x

def obs (l r : S) : Prop := l.x = r.x

theorem sim : RelSim (step progL) (step progR) run run Inv obs where
  dom := fun l r ⟨hp, _, _⟩ => by unfold run; rw [hp]
  final := fun _ _ ⟨_, _, hx⟩ _ => hx
  seg := by
    rintro ⟨lp, lx, ly⟩ ⟨rp, rx, ry⟩ ⟨hp, hpc, hx⟩ hl
    simp only at hp hpc hx
    subst hp hx
    rcases hpc with h0 | h2 | h100
    · -- the replaced region
      subst h0
      refine ⟨fun u => u.pc < 2, fun u => u.pc < 2, by simp, fun u h => by unfold run; omega,
        fun u h => by unfold run; omega, ?_⟩
      intro l' hl'
      have h1 := Run.next (p := progL) (by simp) rfl hl'
      have h2 := Run.next (p := progL) (by simp) rfl h1
      have e := Run.stop (p := progL) (by simp) h2
      subst e
      refine ⟨_, .step (by simp) (show progR _ = some _ from rfl) (.done (by simp)), ?_⟩
      simp [Inv]
      omega
    · -- shared code
      subst h2
      refine ⟨fun u => u.pc = 2, fun u => u.pc = 2, rfl, fun u h => by unfold run; omega,
        fun u h => by unfold run; omega, ?_⟩
      intro l' hl'
      have h1 := Run.next (p := progL) (by simp) rfl hl'
      have e := Run.stop (p := progL) (by simp) h1
      subst e
      exact ⟨_, .step rfl (show progR _ = some _ from rfl) (.done (by simp)), rfl, by simp, rfl⟩
    · subst h100
      simp [run] at hl

/-- The composition's conclusion for the toy pair, from every related entry. -/
theorem toy_refines (x y y' : Nat) :
    CondTotalRefine (step progL) (step progR) run run obs ⟨0, x, y⟩ ⟨0, x, y'⟩ :=
  sim.condTotalRefine (det progR) ⟨rfl, .inl rfl, rfl⟩

/-! ## Semantic negatives -/

def s0 : S := ⟨0, 3, 5⟩

theorem left_total : Exec (step progL) run (fun _ => True) s0 :=
  Run.exec (det progL)
    (.step (by decide) rfl (.step (by decide) rfl (.step (by decide) rfl (.done (by decide)))))
    trivial

/-- `TotalRefine` from the total original `s0` (stated explicitly). -/
theorem toy_totalRefine (y' : Nat) :
    TotalRefine (step progL) (step progR) run run obs s0 ⟨0, 3, y'⟩ :=
  sim.totalRefine (det progR) ⟨rfl, .inl rfl, rfl⟩ left_total

/-- No `RelSim` relates the entries of a pair that violates conditional total refinement. -/
theorem no_sim {pL pR : S → Option S} {Inv' obs' : S → S → Prop} {l r : S}
    (bad : ¬ CondTotalRefine (step pL) (step pR) run run obs' l r) :
    ¬ (RelSim (step pL) (step pR) run run Inv' obs' ∧ Inv' l r) :=
  fun ⟨h, inv⟩ => bad (h.condTotalRefine (det pR) inv)

/-- A different result: `x := 3x`. -/
def progWrong (s : S) : Option S :=
  match s.pc with
  | 0 => some { s with pc := 2, x := s.x * 3 }
  | 2 => some { s with pc := 100 }
  | _ => none

theorem wrong_rejected : ¬ CondTotalRefine (step progL) (step progWrong) run run obs s0 s0 := by
  intro h
  have hR := h left_total
  have rr : Run (step progWrong) run s0 ⟨100, 9, 5⟩ :=
    .step (by decide) rfl (.step (by decide) rfl (.done (by decide)))
  obtain ⟨l, hl, ho⟩ := Exec.run_all (step' := step progWrong) (fun _ _ _ _ h => h) hR _ rr
  have rl : Run (step progL) run s0 ⟨100, 6, 3⟩ :=
    .step (by decide) rfl (.step (by decide) rfl (.step (by decide) rfl (.done (by decide))))
  rw [Run.det (det progL) hl rl] at ho
  simp [obs] at ho

/-- A non-terminating candidate: the region loops. -/
def progLoop (s : S) : Option S :=
  match s.pc with
  | 0 => some s
  | 2 => some { s with pc := 100 }
  | _ => none

theorem loop_rejected : ¬ CondTotalRefine (step progL) (step progLoop) run run obs s0 s0 := by
  intro h
  have hR := h left_total
  unfold Exec at hR
  suffices ∀ (Q : S → Prop) s, Reach (step progLoop) run Q s → (∀ u, Q u → ¬ run u) →
      s.pc = 0 → False from this _ _ hR (fun _ h => h.1) rfl
  intro Q s hs hQ
  induction hs with
  | done hq => intro hp; exact hQ _ hq (by simp [run, hp])
  | step _ _ _ ih =>
    intro hp
    exact ih _ (by show progLoop _ = some _; simp [progLoop, hp]) hp

/-- A faulting candidate: no step at the region entry. -/
def progFault (s : S) : Option S :=
  match s.pc with
  | 2 => some { s with pc := 100 }
  | _ => none

theorem fault_rejected : ¬ CondTotalRefine (step progL) (step progFault) run run obs s0 s0 := by
  intro h
  have hR := h left_total
  unfold Exec at hR
  cases hR with
  | done hq => exact hq.1 (by decide)
  | step _ hex _ =>
    obtain ⟨_, ht⟩ := hex
    simp [step, progFault, s0] at ht

/-- Clobbered internal state: the shared code reads `y` after the region; the original region
    keeps `y`, the candidate overwrites it. -/
def progKeep (s : S) : Option S :=
  match s.pc with
  | 0 => some { s with pc := 2, x := s.x * 2 }
  | 2 => some { s with pc := 100, x := s.x + s.y }
  | _ => none

def progClobber (s : S) : Option S :=
  match s.pc with
  | 0 => some { s with pc := 2, x := s.x * 2, y := 0 }
  | 2 => some { s with pc := 100, x := s.x + s.y }
  | _ => none

theorem clobber_rejected : ¬ CondTotalRefine (step progKeep) (step progClobber) run run obs s0 s0 := by
  intro h
  have rl : Run (step progKeep) run s0 ⟨100, 11, 5⟩ :=
    .step (by decide) rfl (.step (by decide) rfl (.done (by decide)))
  have hR := h (Run.exec (det progKeep) rl trivial)
  have rr : Run (step progClobber) run s0 ⟨100, 6, 0⟩ :=
    .step (by decide) rfl (.step (by decide) rfl (.done (by decide)))
  obtain ⟨l, hl, ho⟩ := Exec.run_all (step' := step progClobber) (fun _ _ _ _ h => h) hR _ rr
  rw [Run.det (det progKeep) hl rl] at ho
  simp [obs] at ho

/-! ## Truth table: diverging original, candidate returning 42 -/

/-- The candidate returns 42 where the original (`progLoop`) loops. -/
def prog42 (s : S) : Option S :=
  match s.pc with
  | 0 => some { s with pc := 100, x := 42 }
  | _ => none

theorem loop_no_run : ∀ {s f : S}, Run (step progLoop) run s f → s.pc = 0 → False := by
  intro s f h
  induction h with
  | done hn => intro hp; exact hn (by simp [run, hp])
  | step _ hs _ ih =>
    intro hp
    have : progLoop _ = some _ := hs
    simp [progLoop, hp] at this
    subst this
    exact ih hp

theorem loop_not_total : ¬ Exec (step progLoop) run (fun _ => True) s0 := fun h => by
  obtain ⟨_, hr, _⟩ := h.run
  exact loop_no_run hr rfl

/-- The conditional form holds (vacuously: the original is not total). -/
theorem loop42_cond : CondTotalRefine (step progLoop) (step prog42) run run obs s0 s0 :=
  fun h => absurd h loop_not_total

/-- The unconditional form fails: the candidate finishes, no original run does. -/
theorem loop42_not_total : ¬ TotalRefine (step progLoop) (step prog42) run run obs s0 s0 := by
  intro ⟨pr, _⟩
  have rr : Run (step prog42) run s0 ⟨100, 42, 5⟩ := .step (by decide) rfl (.done (by decide))
  obtain ⟨l, hl, _⟩ := pr _ rr
  exact loop_no_run hl rfl

end Tests.Rel.ReplaceCore

namespace Tests.Rel.RegionFunction

open NoCompiler.Core

private def L (s t : Nat) : Prop := t = s + 1
private def R (s t : Nat) : Prop := t = if s = 1 then 3 else s + 1
private abbrev whole (s : Nat) : Prop := s < 4
private abbrev regL (s : Nat) : Prop := s = 1 ∨ s = 2
private abbrev regR (s : Nat) : Prop := s = 1
private def c : RegionContract Nat where
  Rin a b := a = 1 ∧ b = 1
  Rout _ _ l r := l = 3 ∧ r = 3

private theorem dl : Det L whole := fun _ _ _ _ a b => a.trans b.symm
private theorem dr : Det R whole := fun _ _ _ _ a b => a.trans b.symm

private theorem region : RegionRefines L R regL regR c := by
  rintro a b ⟨ha, hb⟩
  subst a
  subst b
  have left : Run L regL 1 3 := .step (Or.inl rfl) (show L 1 2 from rfl)
    (.step (Or.inr rfl) (show L 2 3 from rfl) (.done (by decide)))
  have right : Run R regR 1 3 := .step rfl (show R 1 3 from rfl) (.done (by decide))
  have dL : Det L regL := fun _ _ _ _ a b => a.trans b.symm
  have dR : Det R regR := fun _ _ _ _ a b => a.trans b.symm
  exact ⟨fun _ _ _ _ hL hR => ⟨hL.det dL left, hR.det dR right⟩,
    fun _ => right.exec dR trivial⟩

example : TotalRefine L R whole whole Eq 0 0 := by
  have left : Run L whole 0 4 := .step (by decide) (show L 0 1 from rfl)
    (.step (by decide) (show L 1 2 from rfl)
      (.step (by decide) (show L 2 3 from rfl)
        (.step (by decide) (show L 3 4 from rfl) (.done (by decide)))))
  apply region.totalRefineFunction (prefixL := (· = 0)) (prefixR := (· = 0))
    (fun _ h => h ▸ (by decide : whole 0))
    (fun _ h => h ▸ (by decide : whole 0))
    (fun _ h => h.elim (fun h => h ▸ (by decide : whole 1))
      (fun h => h ▸ (by decide : whole 2)))
    (fun _ h => h ▸ (by decide : whole 1)) dl dr (left.exec dl trivial)
  · intro a run
    have first : a = 1 := run.single.1
    exact ⟨1, .step rfl (show R 0 1 from rfl) (.done (by decide)), first, rfl⟩
  · rintro a b l r f _ _ ⟨ha, hb⟩ tail
    subst l
    subst r
    have last : Run L whole 3 4 := .step (by decide) (show L 3 4 from rfl) (.done (by decide))
    exact ⟨4, .step (by decide) (show R 3 4 from rfl) (.done (by decide)), tail.det dl last⟩

end Tests.Rel.RegionFunction
