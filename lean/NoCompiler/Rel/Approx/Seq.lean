import NoCompiler.Rel.Approx.Mem

/-!
# Partial sums of a per-element polynomial (loops run one side at a time)

For loops that two sides unroll differently (an `-O3` main loop by 2 against one by 4, each with
a remainder loop), the checker runs one side at a time and bounds each side's accumulators
against the exact sum of the elements done so far: `esum P el k`, the sum over the first `k`
elements of the per-element polynomial `P` (monomials over array indices), element `i`'s leaf
for array `q` being the term `el i q`. ISA-free.

* `EPoly.inst`: `P` at one element; `block`: the monomials `u` iterations add from the current
  element on; `esum_add`: the sum after `u` more elements; `polyV_block`: an iteration's
  monomials, read at elements equal to the entry-relative ones, add exactly those elements.
-/
namespace NoCompiler.Rel.Approx
open NoCompiler.Rel

/-- A per-element polynomial: monomials over array indices. -/
abbrev EPoly := List (Int × List Nat)

/-- `P` at one element: array `q`'s leaf is `el q`. -/
def EPoly.inst (P : EPoly) (el : Nat → Tm) : List Mono := P.map fun m => (m.1, m.2.map el)

/-- The exact sum of the first `k` elements (element `i`'s leaves `el i`). -/
def esum (ρ : Env) (dbl : Bool) (P : EPoly) (el : Nat → Nat → Tm) : Nat → Rat
  | 0 => 0
  | k + 1 => esum ρ dbl P el k + polyV ρ dbl (P.inst (el k))

/-- The exact sum of the `u` elements from `k` on. -/
def bsum (ρ : Env) (dbl : Bool) (P : EPoly) (el : Nat → Nat → Tm) (k : Nat) : Nat → Rat
  | 0 => 0
  | u + 1 => bsum ρ dbl P el k u + polyV ρ dbl (P.inst (el (k + u)))

/-- The monomials of `u` elements, element `j`'s leaves `el j` (relative to the current one). -/
def EPoly.block (P : EPoly) (el : Nat → Nat → Tm) : Nat → List Mono
  | 0 => []
  | u + 1 => P.block el u ++ P.inst (el u)

theorem esum_add (ρ : Env) (dbl : Bool) (P : EPoly) (el : Nat → Nat → Tm) (k : Nat) :
    ∀ u, esum ρ dbl P el (k + u) = esum ρ dbl P el k + bsum ρ dbl P el k u
  | 0 => by simp only [bsum, Nat.add_zero, Rat.add_zero]
  | u + 1 => by
    rw [← Nat.add_assoc, esum, esum_add ρ dbl P el k u, bsum, Rat.add_assoc]

theorem prodL_map_congr (ρ : Env) (dbl : Bool) {f g : Nat → Tm} (h : ∀ q, (f q).W ρ = (g q).W ρ) :
    ∀ l : List Nat, prodL ρ dbl (l.map f) = prodL ρ dbl (l.map g)
  | [] => rfl
  | q :: l => by
    simp only [List.map_cons, prodL, List.foldr_cons] at *
    have e : leafV ρ dbl (f q) = leafV ρ dbl (g q) := by unfold leafV; rw [h q]
    rw [e]
    have := prodL_map_congr ρ dbl h l
    simp only [prodL] at this
    rw [this]

theorem polyV_inst_congr (ρ : Env) (dbl : Bool) (P : EPoly) {f g : Nat → Tm}
    (h : ∀ q, (f q).W ρ = (g q).W ρ) : polyV ρ dbl (P.inst f) = polyV ρ dbl (P.inst g) := by
  induction P with
  | nil => rfl
  | cons m P ih =>
    simp only [EPoly.inst, List.map_cons, polyV, List.foldr_cons] at *
    rw [ih]
    simp only [monoV]
    rw [prodL_map_congr ρ dbl h]

/-- An iteration's monomials, read at elements whose words are the entry-relative elements
    `k + j`, add exactly those elements. -/
theorem polyV_block (ρ : Env) (dbl : Bool) (P : EPoly) {elc el : Nat → Nat → Tm} (k : Nat) :
    ∀ u, (∀ j q, j < u → (elc j q).W ρ = (el (k + j) q).W ρ) →
      polyV ρ dbl (P.block elc u) = bsum ρ dbl P el k u
  | 0, _ => rfl
  | u + 1, h => by
    rw [EPoly.block, polyV_append, bsum,
      polyV_block ρ dbl P k u (fun j q hj => h j q (Nat.lt_succ_of_lt hj)),
      polyV_inst_congr ρ dbl P (h u · (Nat.lt_succ_self u))]

/-- Two monomial lists whose canonical forms are permutations of each other have equal values. -/
def sameMonos (p q : List Mono) : Bool := (canon p).isPerm (canon q)

theorem sameMonos_sound (ρ : Env) (dbl : Bool) {p q : List Mono} (h : sameMonos p q = true) :
    polyV ρ dbl p = polyV ρ dbl q := by
  rw [← polyV_canon ρ dbl p, ← polyV_canon ρ dbl q]
  exact polyV_perm ρ dbl (List.isPerm_iff.mp h)

/-- One side's step: accumulators within `D` of the first `k` elements' exact sum, an iteration
    whose next values are the old ones plus `rs` (to within `es`, `lanesB`), `rs` the exact sum of
    elements `k … k+u-1`: the next values within `D + es` of the first `k + u`. -/
theorem seq_step {ρ : Env} {dbl : Bool} {P : EPoly} {el : Nat → Nat → Tm} {k u : Nat}
    {old new : List Tm} {rs : List Mono} {D es : Rat}
    (hI : (sumV ρ dbl old - esum ρ dbl P el k).abs ≤ D)
    (hl : (sumV ρ dbl new - (sumV ρ dbl old + polyV ρ dbl rs)).abs ≤ es)
    (hb : polyV ρ dbl rs = bsum ρ dbl P el k u) :
    (sumV ρ dbl new - esum ρ dbl P el (k + u)).abs ≤ D + es := by
  rw [esum_add, ← hb]
  have e : sumV ρ dbl new - (esum ρ dbl P el k + polyV ρ dbl rs) =
      (sumV ρ dbl new - (sumV ρ dbl old + polyV ρ dbl rs)) + (sumV ρ dbl old - esum ρ dbl P el k) := by
    grind
  rw [e]
  exact Rat.le_trans (NoCompiler.FP.abs_add_le _ _) (by grind)

end NoCompiler.Rel.Approx
