import NoCompiler.Rel.Approx.Check
import NoCompiler.Rel.Approx.Seq

/-!
# One side's step in a sequential run (ISA-free)

When two sides unroll a reduction differently (an `-O3` main loop by 2 against one by 4, each with
a remainder loop), the product program runs one side at a time and bounds that side's
accumulator lanes against the exact sum of the elements done so far (`esum`, `Seq.lean`), the
same per-element polynomial `P` for both sides. A segment that runs a side from a cut (or from
the entry, or from where it waited) to the next cut (or its return) gives that side new lane
terms (or its output's term), over the source's lanes and the next `u` elements:

* `sumStep`: the new terms' exact values (monomials) add up to the old lanes' plus the next `u`
  elements' (`P.block`); each term's value within its inferred error (`infer`), within a bound;
* `pairStep`: the same with each new lane paired with an old one (an iteration): each lane grows
  by at most `g` (so the lanes' bound can grow with the elements done).

`sumStep_sound`, `pairStep_sound`: the new terms are finite and their sum is within the errors of
the old sum plus the block.
-/
namespace NoCompiler.Rel.Approx
open NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.FP

/-- The monomial of one leaf. -/
def leafMono (a : Tm) : Mono := ((1 : Int), [a])

theorem polyV_leafMonos (ρ : Env) (dbl : Bool) :
    ∀ l : List Tm, polyV ρ dbl (l.map leafMono) = sumV ρ dbl l
  | [] => rfl
  | a :: l => by
    have ih := polyV_leafMonos ρ dbl l
    simp only [List.map_cons, polyV, List.foldr_cons, sumV] at *
    rw [ih]
    simp [monoV, prodL, leafMono]

theorem polyV_flatMap_monos (ρ : Env) (dbl : Bool) :
    ∀ l : List Tm, polyV ρ dbl (l.flatMap (monos dbl)) = (l.map (exT ρ dbl)).foldr (· + ·) 0
  | [] => rfl
  | t :: l => by
    rw [List.flatMap_cons, polyV_append, monos_sound, polyV_flatMap_monos ρ dbl l]
    rfl

/-- New terms from old lanes and `blk` (the next elements' monomials): each term's bound (its
    inferred magnitude plus error), the errors' sum. -/
def sumStep (R : List (Tm × Range)) (dbl : Bool) (old : List Tm) (blk : List Mono) (ts : List Tm) :
    Option (Rat × Rat) :=
  if sameMonos (ts.flatMap (monos dbl)) (old.map leafMono ++ blk) then
    ts.foldr (fun t acc => match acc, infer R dbl t with
      | some (B, e), some b => some (maxR B (b.1 + b.2), e + b.2)
      | _, _ => none) (some (0, 0))
  else none

theorem infers_sound {ρ : Env} {dbl : Bool} {R : List (Tm × Range)} (hr : RangesOk ρ dbl R)
    (hu : UfOk ρ.u) : ∀ (ts : List Tm) {B es : Rat},
    ts.foldr (fun t acc => match acc, infer R dbl t with
      | some (B, e), some b => some (maxR B (b.1 + b.2), e + b.2)
      | _, _ => none) (some (0, 0)) = some (B, es) →
    (∀ t ∈ ts, ∃ v, valW dbl (t.W ρ) = some v ∧ v.abs ≤ B) ∧
      (sumV ρ dbl ts - (ts.map (exT ρ dbl)).foldr (· + ·) 0).abs ≤ es ∧ 0 ≤ B ∧ 0 ≤ es
  | [], B, es, h => by
    simp only [List.foldr_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp, ?_, by decide, by decide⟩
    simp only [sumV, List.map_nil, List.foldr_nil]
    rw [Rat.sub_self]; decide
  | t :: ts, B, es, h => by
    simp only [List.foldr_cons] at h
    split at h
    · rename_i B0 e0 b h0 hb
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hB, he, hB0, he0⟩ := infers_sound hr hu ts h0
      obtain ⟨v, hv, hx, hve, hb2⟩ := infer_sound hr hu t hb
      refine ⟨fun t' ht' => ?_, ?_, Rat.le_trans hB0 (le_maxR_l _ _), by grind⟩
      · rcases List.mem_cons.1 ht' with rfl | ht'
        · refine ⟨v, hv, Rat.le_trans ?_ (le_maxR_r _ _)⟩
          have e : v = (v - exT ρ dbl t') + exT ρ dbl t' := by grind
          rw [e]
          exact Rat.le_trans (abs_add_le _ _) (by grind)
        · obtain ⟨w, hw, hwB⟩ := hB t' ht'
          exact ⟨w, hw, Rat.le_trans hwB (le_maxR_l _ _)⟩
      · simp only [sumV, List.map_cons, List.foldr_cons] at he ⊢
        rw [show leafV ρ dbl t = v from by unfold leafV; rw [hv]; rfl]
        have e : v + ts.foldr (fun a acc => leafV ρ dbl a + acc) 0 -
            (exT ρ dbl t + (ts.map (exT ρ dbl)).foldr (· + ·) 0) =
          (v - exT ρ dbl t) + (ts.foldr (fun a acc => leafV ρ dbl a + acc) 0 -
            (ts.map (exT ρ dbl)).foldr (· + ·) 0) := by grind
        rw [e]
        exact Rat.le_trans (abs_add_le _ _) (by grind)
    · cases h

theorem sumStep_sound {ρ : Env} {dbl : Bool} {R : List (Tm × Range)} (hr : RangesOk ρ dbl R)
    (hu : UfOk ρ.u) {old : List Tm} {blk : List Mono} {ts : List Tm} {B es : Rat}
    (h : sumStep R dbl old blk ts = some (B, es)) :
    (∀ t ∈ ts, ∃ v, valW dbl (t.W ρ) = some v ∧ v.abs ≤ B) ∧
      (sumV ρ dbl ts - (sumV ρ dbl old + polyV ρ dbl blk)).abs ≤ es ∧ 0 ≤ B ∧ 0 ≤ es := by
  unfold sumStep at h
  split at h
  · rename_i hs
    obtain ⟨hB, he, hB0, he0⟩ := infers_sound hr hu ts h
    refine ⟨hB, ?_, hB0, he0⟩
    have e := sameMonos_sound ρ dbl hs
    rw [polyV_flatMap_monos, polyV_append, polyV_leafMonos] at e
    rw [← e]; exact he
  · cases h

/-- An iteration: each new lane paired with an old one, the rests' sum the next elements'. -/
def pairStep (R : List (Tm × Range)) (dbl : Bool) (old : List Tm) (blk : List Mono) (ts : List Tm) :
    Option (Rat × Rat) :=
  if old.length = ts.length then
    match lanesB R dbl (old.zip ts) with
    | some (rs, g, es) => if sameMonos rs blk then some (g, es) else none
    | none => none
  else none

theorem pairStep_sound {ρ : Env} {dbl : Bool} {R : List (Tm × Range)} (hr : RangesOk ρ dbl R)
    (hu : UfOk ρ.u) {old : List Tm} {blk : List Mono} {ts : List Tm} {g es : Rat}
    (h : pairStep R dbl old blk ts = some (g, es)) :
    (∀ p ∈ old.zip ts, ∃ v, valW dbl (p.2.W ρ) = some v ∧ (v - leafV ρ dbl p.1).abs ≤ g) ∧
      (sumV ρ dbl ts - (sumV ρ dbl old + polyV ρ dbl blk)).abs ≤ es ∧ 0 ≤ g ∧
      old.length = ts.length := by
  unfold pairStep at h
  split at h
  · rename_i hlen
    split at h
    · rename_i rs g' es' hl
      split at h
      · rename_i hs
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2, h3⟩ := lanesB_sound hr hu _ hl
        have m1 : (old.zip ts).map (·.1) = old := by
          rw [← List.unzip_fst, List.unzip_zip (by omega)]
        have m2 : (old.zip ts).map (·.2) = ts := by
          rw [← List.unzip_snd, List.unzip_zip (by omega)]
        rw [m1, m2, sameMonos_sound ρ dbl hs] at h2
        exact ⟨h1, h2, h3, hlen⟩
      · cases h
    · cases h
  · cases h

/-! ## A sequential run's specification part and each side's invariant -/

/-- What the steps of a sequential run share: the precision, the arrays (bases over the entry
    registers, the elements' bounds), the trip count (over the entry registers) and its bound,
    the inputs, the per-element polynomial (a hint, the same for both sides). -/
structure SeqS where
  dbl : Bool
  arrs : List (Tm × Range)
  n : Tm
  N : Nat
  rng : List (Tm × Range) := []
  P : EPoly

def SeqS.w (S : SeqS) : Nat := if S.dbl then 8 else 4

theorem SeqS.w_ok (S : SeqS) : (S.w == 2 || S.w == 4 || S.w == 8) = true := by
  unfold SeqS.w; split <;> rfl

/-- Element `j` after `k` of array `q`, in memory `M`: the word at `base_q + w·k + w·j`. -/
def SeqS.el (S : SeqS) (M : Nat) (k : Tm) (j q : Nat) : Tm :=
  nf (.ld (ldOfWidth S.w) (.mvar M) (.rop .add (S.arrs.getD q (.lit 0, Range.sym 0)).1
    (.rop .add (.rop .mul (.lit (BitVec.ofNat 64 S.w)) k) (.lit (BitVec.ofNat 64 (S.w * j))))))

/-- Element `i` of array `q` in the entry memory. -/
def SeqS.el0 (S : SeqS) (i q : Nat) : Tm := S.el 0 (.lit 0) i q

/-- The exact sum of the first `k` elements (entry memory). -/
def SeqS.ex (S : SeqS) (ρ : Env) (k : Nat) : Rat := esum ρ S.dbl S.P S.el0 k

theorem SeqS.el_W (S : SeqS) (ρ : Env) (M : Nat) (k : Tm) (j q : Nat) :
    (S.el M k j q).W ρ = BitVec.ofNat 64 (readLE (ρ.m M) ((S.arrs.getD q (.lit 0, Range.sym 0)).1.W ρ +
      (BitVec.ofNat 64 S.w * k.W ρ + BitVec.ofNat 64 (S.w * j))) S.w) := by
  unfold SeqS.el
  rw [nf_W, ld_width_W ρ _ _ S.w_ok]
  rfl

/-- Elements read after `k` in a memory equal to the entry one are the entry's elements `k + j`. -/
theorem SeqS.el_shift (S : SeqS) {ρ : Env} {M : Nat} {k : Tm} {kk : Nat} (hm : ρ.m M = ρ.m 0)
    (hk : (k.W ρ).toNat = kk) (j q : Nat) :
    (S.el M k j q).W ρ = (S.el0 (kk + j) q).W ρ := by
  unfold SeqS.el0
  rw [S.el_W, S.el_W, hm]
  congr 3
  have e : k.W ρ = BitVec.ofNat 64 kk := by rw [← hk, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e, show (Tm.lit 0).W ρ = 0#64 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_zero, Nat.zero_mod,
    Nat.zero_add, Nat.mul_add]
  simp [Nat.add_mod, Nat.mul_mod]

/-- One side's state at a cut: its accumulator lanes (`accT` items), the elements done (a term),
    the memory its loads read, and the bounds `|Σ lanes − ex k| ≤ D0 + k·d`, `|lane| ≤ c0 + k·m`. -/
structure SeqSide where
  acc : List (Nat × Nat) := []
  k : Tm := .lit 0
  mem : Nat := 0
  D0 : Rat := 0
  d : Rat := 0
  c0 : Rat := 0
  m : Rat := 0
  deriving Repr

/-- A side that has not run (at the entry, or waiting there): no lanes, no element done. -/
def SeqSide.fresh (M : Nat) : SeqSide := { mem := M }

section
variable [Lanes]

/-- The side's invariant in a valuation. -/
def SeqSide.Inv (S : SeqS) (s : SeqSide) (ρ : Env) : Prop :=
  (s.k.W ρ).toNat ≤ (S.n.W ρ).toNat ∧ ρ.m s.mem = ρ.m 0 ∧
    (∀ a ∈ s.acc, ∃ v, valW S.dbl ((accT a).W ρ) = some v ∧ v.abs ≤ s.c0 + ((s.k.W ρ).toNat : Rat) * s.m) ∧
    (sumV ρ S.dbl (s.acc.map accT) - S.ex ρ (s.k.W ρ).toNat).abs ≤ s.D0 + ((s.k.W ρ).toNat : Rat) * s.d

theorem SeqSide.fresh_inv (S : SeqS) {ρ : Env} {M : Nat} (hm : ρ.m M = ρ.m 0) :
    (SeqSide.fresh M).Inv S ρ := by
  refine ⟨by simp [SeqSide.fresh], hm, by simp [SeqSide.fresh], ?_⟩
  simp only [SeqSide.fresh, List.map_nil, sumV, List.foldr_nil]
  show ((0:Rat) - S.ex ρ ((BitVec.ofNat 64 0).toNat)).abs ≤ 0 + _ * 0
  simp only [SeqS.ex, BitVec.toNat_ofNat, Nat.zero_mod, esum, Rat.sub_self, Rat.mul_zero, Rat.add_zero]
  decide

/-- What every valuation of the run satisfies: the trip count within its bound, each array's
    elements finite and within their bound (entry memory), the inputs in range. -/
def SeqS.Ctx (S : SeqS) (ρ : Env) : Prop :=
  (S.n.W ρ).toNat ≤ S.N ∧ RangesOk ρ S.dbl S.rng ∧ UfSpec ρ.u ∧
    ∀ q, q < S.arrs.length → ∀ i, i < (S.n.W ρ).toNat →
      ∃ v, valW S.dbl ((S.el0 i q).W ρ) = some v ∧ (S.arrs.getD q (.lit 0, Range.sym 0)).2.Mem v

/-- The ranges of a step from `s` by `u` elements: the lanes (at most `N` elements done), the
    next `u` elements of each array, the inputs. -/
def SeqS.rngFrom (S : SeqS) (s : SeqSide) (u : Nat) : List (Tm × Range) :=
  s.acc.map (fun a => (accT a, Range.sym (s.c0 + (S.N : Rat) * s.m))) ++
    (List.range S.arrs.length).flatMap (fun q => (List.range u).map fun j =>
      (S.el s.mem s.k j q, (S.arrs.getD q (.lit 0, Range.sym 0)).2)) ++ S.rng

/-- The monomials of the next `u` elements. -/
def SeqS.blk (S : SeqS) (s : SeqSide) (u : Nat) : List Mono := S.P.block (fun j q => S.el s.mem s.k j q) u

theorem SeqS.rngFrom_ok (S : SeqS) {ρ : Env} {s : SeqSide} {u : Nat} (hc : S.Ctx ρ) (hI : s.Inv S ρ)
    (hm : 0 ≤ s.m) (hku : (s.k.W ρ).toNat + u ≤ (S.n.W ρ).toNat) : RangesOk ρ S.dbl (S.rngFrom s u) := by
  obtain ⟨hN, hr, -, harr⟩ := hc
  obtain ⟨-, hmem, hacc, -⟩ := hI
  intro p hp
  simp only [SeqS.rngFrom, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hp
  rcases hp with (⟨a, ha, rfl⟩ | ⟨q, hq, j, hj, rfl⟩) | hp
  · obtain ⟨v, hv, hb⟩ := hacc a ha
    refine ⟨v, hv, Range.sym_mem (Rat.le_trans hb ?_)⟩
    have : ((s.k.W ρ).toNat : Rat) * s.m ≤ (S.N : Rat) * s.m :=
      Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : (s.k.W ρ).toNat ≤ S.N)) hm
    grind
  · rw [S.el_shift hmem rfl]
    obtain ⟨v, hv, hb⟩ := harr q hq ((s.k.W ρ).toNat + j) (by omega)
    exact ⟨v, hv, hb⟩
  · exact hr p hp

/-- The next `u` elements' monomials add the entry's elements `k … k+u-1`. -/
theorem SeqS.blk_V (S : SeqS) {ρ : Env} {s : SeqSide} (hm : ρ.m s.mem = ρ.m 0) (u : Nat) :
    polyV ρ S.dbl (S.blk s u) = bsum ρ S.dbl S.P S.el0 (s.k.W ρ).toNat u :=
  polyV_block ρ S.dbl S.P _ u (fun j q _ => S.el_shift hm rfl j q)

/-- A step by unpaired terms: finite, each within `B`, their sum within the old bound plus the
    errors of the exact sum after `u` more elements. -/
theorem SeqS.sum_sound (S : SeqS) {ρ : Env} {s : SeqSide} {u : Nat} {ts : List Tm} {B es : Rat}
    (hc : S.Ctx ρ) (hI : s.Inv S ρ) (hm : 0 ≤ s.m)
    (hku : (s.k.W ρ).toNat + u ≤ (S.n.W ρ).toNat)
    (h : sumStep (S.rngFrom s u) S.dbl (s.acc.map accT) (S.blk s u) ts = some (B, es)) :
    (∀ t ∈ ts, ∃ v, valW S.dbl (t.W ρ) = some v ∧ v.abs ≤ B) ∧
      (sumV ρ S.dbl ts - S.ex ρ ((s.k.W ρ).toNat + u)).abs ≤
        s.D0 + ((s.k.W ρ).toNat : Rat) * s.d + es := by
  obtain ⟨h1, h2, -, -⟩ := sumStep_sound (S.rngFrom_ok hc hI hm hku) hc.2.2.1.1 h
  refine ⟨h1, ?_⟩
  rw [S.blk_V hI.2.1] at h2
  have hD := hI.2.2.2
  unfold SeqS.ex at hD ⊢
  rw [esum_add]
  have e : sumV ρ S.dbl ts - (esum ρ S.dbl S.P S.el0 (s.k.W ρ).toNat + bsum ρ S.dbl S.P S.el0 (s.k.W ρ).toNat u) =
      (sumV ρ S.dbl ts - (sumV ρ S.dbl (s.acc.map accT) + bsum ρ S.dbl S.P S.el0 (s.k.W ρ).toNat u)) +
      (sumV ρ S.dbl (s.acc.map accT) - esum ρ S.dbl S.P S.el0 (s.k.W ρ).toNat) := by grind
  rw [e]
  exact Rat.le_trans (abs_add_le _ _) (by grind)

/-- A step by paired lanes: each new lane within `g` of its old one. -/
theorem SeqS.pair_sound (S : SeqS) {ρ : Env} {s : SeqSide} {u : Nat} {ts : List Tm} {g es : Rat}
    (hc : S.Ctx ρ) (hI : s.Inv S ρ) (hm : 0 ≤ s.m)
    (hku : (s.k.W ρ).toNat + u ≤ (S.n.W ρ).toNat)
    (h : pairStep (S.rngFrom s u) S.dbl (s.acc.map accT) (S.blk s u) ts = some (g, es)) :
    (∀ t ∈ ts, ∃ v, valW S.dbl (t.W ρ) = some v ∧
        v.abs ≤ s.c0 + ((s.k.W ρ).toNat : Rat) * s.m + g) ∧
      (sumV ρ S.dbl ts - S.ex ρ ((s.k.W ρ).toNat + u)).abs ≤
        s.D0 + ((s.k.W ρ).toNat : Rat) * s.d + es := by
  obtain ⟨h1, h2, -, hlen⟩ := pairStep_sound (S.rngFrom_ok hc hI hm hku) hc.2.2.1.1 h
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    have hi' : i < (s.acc.map accT).length := by rw [hlen]; exact hi
    have hp : ((s.acc.map accT)[i], ts[i]) ∈ (s.acc.map accT).zip ts :=
      List.getElem_mem (l := (s.acc.map accT).zip ts) (by rw [List.length_zip, hlen, Nat.min_self]; exact hi) |>
        fun h => by simpa [List.getElem_zip] using h
    obtain ⟨v, hv, hg⟩ := h1 _ hp
    refine ⟨v, hv, ?_⟩
    have ha : (s.acc.map accT)[i] ∈ s.acc.map accT := List.getElem_mem hi'
    obtain ⟨a, ha', hae⟩ := List.mem_map.1 ha
    obtain ⟨w, hw, hwb⟩ := hI.2.2.1 a ha'
    have hl : leafV ρ S.dbl (s.acc.map accT)[i] = w := by rw [← hae]; unfold leafV; rw [hw]; rfl
    rw [hl] at hg
    have e : v = (v - w) + w := by grind
    rw [e]
    exact Rat.le_trans (abs_add_le _ _) (by grind)
  · rw [S.blk_V hI.2.1] at h2
    have hD := hI.2.2.2
    unfold SeqS.ex at hD ⊢
    rw [esum_add]
    have e : sumV ρ S.dbl ts - (esum ρ S.dbl S.P S.el0 (s.k.W ρ).toNat + bsum ρ S.dbl S.P S.el0 (s.k.W ρ).toNat u) =
        (sumV ρ S.dbl ts - (sumV ρ S.dbl (s.acc.map accT) + bsum ρ S.dbl S.P S.el0 (s.k.W ρ).toNat u)) +
        (sumV ρ S.dbl (s.acc.map accT) - esum ρ S.dbl S.P S.el0 (s.k.W ρ).toNat) := by grind
    rw [e]
    exact Rat.le_trans (abs_add_le _ _) (by grind)

/-- Nonnegative growths and bounds. -/
def SeqSide.nonneg (s : SeqSide) : Bool := decide (0 ≤ s.D0 ∧ 0 ≤ s.d ∧ 0 ≤ s.c0 ∧ 0 ≤ s.m)

/-- A step from `src` to `tgt` (the target's lanes' new terms `ts`, its done term `k'` as a term
    of the segment): `k' = k + u` for a literal `u`, `k' ≤ n`; the new lanes paired with the old
    (an iteration: the bounds grow by `u` elements' worth) or not (`sumStep`: the bounds start
    again from the target's constants, `N` elements done at most before). -/
def SeqS.stepTo (S : SeqS) (dec : Path → Tm → Option Bool) (P : Path) (src tgt : SeqSide)
    (ts : List Tm) (k' : Tm) : Bool :=
  match nf (.rop .sub k' src.k) with
  | .lit c =>
    let u := c.toNat
    src.nonneg && tgt.nonneg && decide (S.N + 2 ^ 32 < 2 ^ 64) && decide (u < 2 ^ 32) &&
      eqUnder dec 4 P k' (.rop .add src.k (.lit c)) && proves dec P (.br .bgeu S.n k') &&
      ((match sumStep (S.rngFrom src u) S.dbl (src.acc.map accT) (S.blk src u) ts with
        | some (B, es) => decide (src.D0 + (S.N : Rat) * src.d + es ≤ tgt.D0 ∧ B ≤ tgt.c0)
        | none => false) ||
       (match pairStep (S.rngFrom src u) S.dbl (src.acc.map accT) (S.blk src u) ts with
        | some (g, es) => decide (src.D0 ≤ tgt.D0 ∧ src.d ≤ tgt.d ∧ es ≤ (u : Rat) * tgt.d ∧
            src.c0 ≤ tgt.c0 ∧ src.m ≤ tgt.m ∧ g ≤ (u : Rat) * tgt.m)
        | none => false))
  | _ => false

theorem nonneg_parts {s : SeqSide} (h : s.nonneg = true) : 0 ≤ s.D0 ∧ 0 ≤ s.d ∧ 0 ≤ s.c0 ∧ 0 ≤ s.m := by
  simpa [SeqSide.nonneg] using h

theorem kmul_le {k N : Nat} {x : Rat} (hk : k ≤ N) (hx : 0 ≤ x) : (k : Rat) * x ≤ (N : Rat) * x :=
  Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hx

/-- A step's target: its lanes' terms finite and within the target's bounds at `k'` elements, their
    sum within the target's distance of the exact sum, `k' ≤ n`. -/
theorem SeqS.stepTo_sound (S : SeqS) {dec : Path → Tm → Option Bool} (hdec : DecSound dec)
    {P : Path} {ρ : Env} (hP : P.Holds ρ) {src tgt : SeqSide} {ts : List Tm} {k' : Tm}
    (hc : S.Ctx ρ) (hI : src.Inv S ρ) (h : S.stepTo dec P src tgt ts k' = true) :
    (k'.W ρ).toNat ≤ (S.n.W ρ).toNat ∧
      (∀ t ∈ ts, ∃ v, valW S.dbl (t.W ρ) = some v ∧
        v.abs ≤ tgt.c0 + ((k'.W ρ).toNat : Rat) * tgt.m) ∧
      (sumV ρ S.dbl ts - S.ex ρ (k'.W ρ).toNat).abs ≤ tgt.D0 + ((k'.W ρ).toNat : Rat) * tgt.d := by
  unfold SeqS.stepTo at h
  split at h
  · rename_i c _
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hsn, htn⟩, hN⟩, hu⟩, heq⟩, hle⟩, hstep⟩ := h
    obtain ⟨sD, sd, sc, sm⟩ := nonneg_parts hsn
    obtain ⟨tD, td, tc, tm⟩ := nonneg_parts htn
    have hkn := hI.1
    have hnN := hc.1
    have ek := eqUnder_sound hdec 4 P _ _ heq hP
    have hb := proves_sound hdec hle hP
    simp only [Tm.B_br, evalBr, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not,
      Nat.not_lt] at hb
    have hk' : (k'.W ρ).toNat = (src.k.W ρ).toNat + c.toNat := by
      rw [ek]
      show (src.k.W ρ + c).toNat = _
      rw [BitVec.toNat_add]
      apply Nat.mod_eq_of_lt
      omega
    have hku : (src.k.W ρ).toNat + c.toNat ≤ (S.n.W ρ).toNat := by omega
    refine ⟨by omega, ?_⟩
    rw [hk']
    have hkN : (src.k.W ρ).toNat ≤ S.N := by omega
    rcases hstep with hs | hp
    · split at hs
      · rename_i B es hss
        simp only [decide_eq_true_eq] at hs
        obtain ⟨hD, hB⟩ := hs
        obtain ⟨h1, h2⟩ := S.sum_sound hc hI sm hku hss
        refine ⟨fun t ht => ?_, Rat.le_trans h2 ?_⟩
        · obtain ⟨v, hv, hvB⟩ := h1 t ht
          refine ⟨v, hv, Rat.le_trans hvB (Rat.le_trans hB ?_)⟩
          have : (0 : Rat) ≤ (((src.k.W ρ).toNat + c.toNat : Nat) : Rat) * tgt.m :=
            Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) tm
          grind
        · have := kmul_le hkN sd
          have : (0 : Rat) ≤ (((src.k.W ρ).toNat + c.toNat : Nat) : Rat) * tgt.d :=
            Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) td
          grind
      · cases hs
    · split at hp
      · rename_i g es hps
        simp only [decide_eq_true_eq] at hp
        obtain ⟨hD, hd, he, hc0, hm, hg⟩ := hp
        obtain ⟨h1, h2⟩ := S.pair_sound hc hI sm hku hps
        have ecast : (((src.k.W ρ).toNat + c.toNat : Nat) : Rat) = ((src.k.W ρ).toNat : Rat) + (c.toNat : Rat) := by
          push_cast; rfl
        refine ⟨fun t ht => ?_, Rat.le_trans h2 ?_⟩
        · obtain ⟨v, hv, hvB⟩ := h1 t ht
          refine ⟨v, hv, Rat.le_trans hvB ?_⟩
          rw [ecast]
          have : ((src.k.W ρ).toNat : Rat) * src.m ≤ ((src.k.W ρ).toNat : Rat) * tgt.m :=
            Rat.mul_le_mul_of_nonneg_left hm (by exact_mod_cast Nat.zero_le _)
          grind
        · rw [ecast]
          have : ((src.k.W ρ).toNat : Rat) * src.d ≤ ((src.k.W ρ).toNat : Rat) * tgt.d :=
            Rat.mul_le_mul_of_nonneg_left hd (by exact_mod_cast Nat.zero_le _)
          grind
      · cases hp
  · cases h

/-- A return: the output's term `t` from `src` after the rest of the elements (`n = k + u`),
    within `e` of the exact sum of all `n` (`sumStep`, the rest's monomials). -/
def SeqS.outTo (S : SeqS) (dec : Path → Tm → Option Bool) (P : Path) (src : SeqSide) (e : Rat)
    (t : Tm) : Bool :=
  match nf (.rop .sub S.n src.k) with
  | .lit c =>
    let u := c.toNat
    src.nonneg && decide (S.N + 2 ^ 32 < 2 ^ 64) && decide (u < 2 ^ 32) &&
      eqUnder dec 4 P S.n (.rop .add src.k (.lit c)) &&
      (match sumStep (S.rngFrom src u) S.dbl (src.acc.map accT) (S.blk src u) [t] with
        | some (_, es) => decide (src.D0 + (S.N : Rat) * src.d + es ≤ e)
        | none => false)
  | _ => false

theorem SeqS.outTo_sound (S : SeqS) {dec : Path → Tm → Option Bool} (hdec : DecSound dec)
    {P : Path} {ρ : Env} (hP : P.Holds ρ) {src : SeqSide} {e : Rat} {t : Tm}
    (hc : S.Ctx ρ) (hI : src.Inv S ρ) (h : S.outTo dec P src e t = true) :
    ∃ v, valW S.dbl (t.W ρ) = some v ∧ (v - S.ex ρ (S.n.W ρ).toNat).abs ≤ e := by
  unfold SeqS.outTo at h
  split at h
  · rename_i c _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hsn, hN⟩, hu⟩, heq⟩, hstep⟩ := h
    obtain ⟨sD, sd, sc, sm⟩ := nonneg_parts hsn
    have hkn := hI.1
    have hnN := hc.1
    have ek := eqUnder_sound hdec 4 P _ _ heq hP
    have hn : (S.n.W ρ).toNat = (src.k.W ρ).toNat + c.toNat := by
      rw [ek]
      show (src.k.W ρ + c).toNat = _
      rw [BitVec.toNat_add]
      apply Nat.mod_eq_of_lt
      omega
    split at hstep
    · rename_i B es hss
      simp only [decide_eq_true_eq] at hstep
      obtain ⟨h1, h2⟩ := S.sum_sound hc hI sm (by omega) hss
      obtain ⟨v, hv, -⟩ := h1 t (List.mem_singleton_self t)
      refine ⟨v, hv, ?_⟩
      have hs : sumV ρ S.dbl [t] = v := by
        simp only [sumV, List.foldr_cons, List.foldr_nil, Rat.add_zero]
        unfold leafV; rw [hv]; rfl
      rw [hs, ← hn] at h2
      have hkN : (src.k.W ρ).toNat ≤ S.N := by omega
      have := kmul_le hkN sd
      exact Rat.le_trans h2 (by grind)
    · cases hstep
  · cases h

/-! ## The cuts of a sequential run -/

/-- The hint for one cut: where it is (`Cut.pcL`, `pcR`, `retL`), the side that runs from it,
    that side's state (its done count a variable of the cut), and after the left's return the
    variable holding the left's output and one set to `1` on each arrival (a fact of the cut, so
    it guards the output's bound, which an unvisited cut need not satisfy). -/
structure SeqCut where
  pcL : Word
  pcR : Word
  retL : Bool := false
  right : Bool
  side : SeqSide
  out : Option (Nat × Nat) := none
  deriving Repr

def SeqCut.at (c : SeqCut) (C : Cut) : Bool := c.pcL == C.pcL && c.pcR == C.pcR && c.retL == C.retL

/-- The variables a cut's invariant reads. -/
def SeqCut.vars (c : SeqCut) : List Nat :=
  c.side.acc.map (·.1) ++ (match c.side.k with | .var v => [v] | _ => []) ++
    (match c.out with | some (o, z) => [o, z] | none => [])

/-- The hints of a sequential run: the shared part, each cut's, the left output's bound. -/
structure SeqH where
  S : SeqS
  cuts : List SeqCut
  eL : Rat

/-- Where a side's step may start: a side that has not run (reading the entry memory or a cut's,
    which equals it), or a cut from which that side runs. -/
def SeqH.srcs (H : SeqH) (r : Bool) : List SeqSide :=
  SeqSide.fresh 0 :: H.cuts.flatMap fun c => SeqSide.fresh c.side.mem :: (if c.right == r then [c.side] else [])

/-- One cut's invariant: its side's, and after the left's return (once visited) the left output's. -/
def SeqCut.Inv (S : SeqS) (eL : Rat) (c : SeqCut) (ρ : Env) : Prop :=
  c.side.Inv S ρ ∧ ∀ o z, c.out = some (o, z) → ρ.w z = 1 →
    ∃ v, valW S.dbl (ρ.w o) = some v ∧ (v - S.ex ρ (S.n.W ρ).toNat).abs ≤ eL

/-- The run's invariant: the shared context, every cut's invariant (each on its own variables). -/
def SeqH.Inv (H : SeqH) (ρ : Env) : Prop := H.S.Ctx ρ ∧ ∀ c ∈ H.cuts, c.Inv H.S H.eL ρ

/-- The left's output at a cut after its return: kept from an earlier such cut (its flag set on
    the path), or its return in this segment from a cut it ran from (or from where it waited). -/
def SeqH.leftOut (H : SeqH) (dec : Path → Tm → Option Bool) (P : Path) (t : Tm) : Bool :=
  (H.cuts.any fun c => match c.out with
    | some (o, z) => eqUnder dec 4 P t (.var o) && proves dec P (.br .beq (.var z) (.lit 1))
    | none => false) ||
  (H.srcs false).any fun src => H.S.outTo dec P src H.eL t

/-- A term that normalizes to a literal (a waiting side's zero lane, bound to a non-literal
    word since a vector slot's binding is not a literal): the literal; else the term. -/
def litNf (t : Tm) : Tm := match nf t with | .lit w => .lit w | _ => t

theorem litNf_W (ρ : Env) (t : Tm) : (litNf t).W ρ = t.W ρ := by
  unfold litNf
  split
  · rename_i w e; rw [← nf_W ρ t, e]
  · rfl

/-- The shared terms stay as they are at a cut binding `vs`. -/
def SeqS.fixedAt (S : SeqS) (vs : List Nat) : Bool :=
  cutFixed vs S.n && S.arrs.all (fun a => cutFixed vs a.1) && S.rng.all (fun p => cutFixed vs p.1)

/-- An arrival at the cut `C` (binding `vs`, its pins `θ`, its memory `C.mem` to `base`): each
    hinted cut there gets its invariant again (its side's step from some source, its output),
    every other keeps its variables and memory. -/
def SeqH.cutOk (H : SeqH) (dec : Path → Tm → Option Bool) (C : Cut) (θ : Nat → Option Tm)
    (base : Tm) (P : Path) : Bool :=
  C.mem != 0 && H.S.fixedAt C.vars &&
    (base == .mvar 0 || H.cuts.any (fun c => base == .mvar c.side.mem)) &&
    H.cuts.all fun c =>
      if c.at C then
        c.side.mem == C.mem &&
        (match c.side.k with
         | .var kv =>
           match lanesOf H.S.dbl (fun v => (θ v).map litNf) c.side.acc with
           | some l => (H.srcs c.right).any fun src =>
               H.S.stepTo dec P src c.side (l.map (·.2)) ((θ kv).getD (.var kv))
           | none => false
         | _ => false) &&
        (match c.out with
         | none => true
         | some (o, z) => θ z == some (.lit 1) &&
             match θ o with
             | some t => H.leftOut dec P t
             | none => false)
      else c.vars.all (· ∉ C.vars) && c.side.mem != C.mem &&
        (match c.side.k with | .var _ => true | _ => false)

theorem SeqH.srcs_inv (H : SeqH) {ρ : Env} (hI : H.Inv ρ) {r : Bool} :
    ∀ src ∈ H.srcs r, src.Inv H.S ρ := by
  intro src hs
  simp only [SeqH.srcs, List.mem_cons, List.mem_flatMap] at hs
  rcases hs with rfl | ⟨c, hc, hs⟩
  · exact SeqSide.fresh_inv H.S rfl
  · rcases hs with rfl | hs
    · exact SeqSide.fresh_inv H.S (hI.2 c hc).1.2.1
    · split at hs
      · rcases List.mem_singleton.1 hs with rfl; exact (hI.2 c hc).1
      · cases hs

/-! ### An arrival keeps the invariant -/

omit [Lanes] in
theorem prodL_env {ρ ρ' : Env} (dbl : Bool) :
    ∀ l : List Tm, (∀ t ∈ l, t.W ρ' = t.W ρ) → prodL ρ' dbl l = prodL ρ dbl l
  | [], _ => rfl
  | t :: l, h => by
    have ih := prodL_env dbl l (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
    simp only [prodL, List.foldr_cons] at ih ⊢
    rw [ih]
    unfold leafV; rw [h t (List.mem_cons_self ..)]

omit [Lanes] in
theorem polyV_env {ρ ρ' : Env} (dbl : Bool) :
    ∀ p : List Mono, (∀ m ∈ p, ∀ t ∈ m.2, t.W ρ' = t.W ρ) → polyV ρ' dbl p = polyV ρ dbl p
  | [], _ => rfl
  | m :: p, h => by
    have ih := polyV_env dbl p (fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))
    simp only [polyV, List.foldr_cons] at ih ⊢
    rw [ih]
    unfold monoV
    rw [prodL_env dbl m.2 (h m (List.mem_cons_self ..))]

omit [Lanes] in
theorem sumV_env {ρ ρ' : Env} (dbl : Bool) :
    ∀ l : List Tm, (∀ t ∈ l, t.W ρ' = t.W ρ) → sumV ρ' dbl l = sumV ρ dbl l
  | [], _ => rfl
  | t :: l, h => by
    have ih := sumV_env dbl l (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
    simp only [sumV, List.foldr_cons] at ih ⊢
    rw [ih]
    unfold leafV; rw [h t (List.mem_cons_self ..)]

omit [Lanes] in
theorem SeqS.ex_env (S : SeqS) {ρ ρ' : Env} (h : ∀ i q, (S.el0 i q).W ρ' = (S.el0 i q).W ρ) :
    ∀ k, S.ex ρ' k = S.ex ρ k
  | 0 => rfl
  | k + 1 => by
    have ih := S.ex_env h k
    unfold SeqS.ex at ih ⊢
    rw [esum, esum, ih]
    congr 1
    apply polyV_env
    intro m hm t ht
    simp only [EPoly.inst, List.mem_map] at hm
    obtain ⟨m', -, rfl⟩ := hm
    simp only [List.mem_map] at ht
    obtain ⟨q, -, rfl⟩ := ht
    exact h k q

omit [Lanes] in
theorem fixed_W {ρ ρ' : Env} {vs : List Nat} (hw : ∀ i, i ∉ vs → ρ'.w i = ρ.w i)
    (hm : ρ'.m 0 = ρ.m 0) (hu : ρ'.u = ρ.u) {t : Tm} (h : cutFixed vs t = true) : t.W ρ' = t.W ρ := by
  show (t.eval ρ').W = (t.eval ρ).W; rw [cutFixed_eval hw hm hu t h]

omit [Lanes] in
theorem SeqS.fixed_parts (S : SeqS) {ρ ρ' : Env} {vs : List Nat} (hw : ∀ i, i ∉ vs → ρ'.w i = ρ.w i)
    (hm : ρ'.m 0 = ρ.m 0) (hu : ρ'.u = ρ.u) (h : S.fixedAt vs = true) :
    S.n.W ρ' = S.n.W ρ ∧ (∀ i q, (S.el0 i q).W ρ' = (S.el0 i q).W ρ) ∧
      (RangesOk ρ S.dbl S.rng → RangesOk ρ' S.dbl S.rng) := by
  simp only [SeqS.fixedAt, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hn, ha⟩, hr⟩ := h
  refine ⟨fixed_W hw hm hu hn, fun i q => ?_, rangesOk_cut hw hm hu hr⟩
  unfold SeqS.el0
  rw [S.el_W, S.el_W, hm]
  have hb : (S.arrs.getD q (.lit 0, Range.sym 0)).1.W ρ' = (S.arrs.getD q (.lit 0, Range.sym 0)).1.W ρ := by
    rw [List.getD_eq_getElem?_getD]
    cases h' : S.arrs[q]? with
    | none => rfl
    | some a => exact fixed_W hw hm hu (ha a (List.mem_of_getElem? h'))
  rw [hb]; rfl

theorem SeqS.ctx_env (S : SeqS) {ρ ρ' : Env} {vs : List Nat} (hw : ∀ i, i ∉ vs → ρ'.w i = ρ.w i)
    (hm : ρ'.m 0 = ρ.m 0) (hu : ρ'.u = ρ.u) (h : S.fixedAt vs = true) (hc : S.Ctx ρ) : S.Ctx ρ' := by
  obtain ⟨en, eel, er⟩ := S.fixed_parts hw hm hu h
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨by rw [en]; exact h1, er h2, by rw [hu]; exact h3, fun q hq i hi => ?_⟩
  rw [eel]; exact h4 q hq i (by rw [← en]; exact hi)

/-- A side whose variables and memory an arrival keeps keeps its invariant. -/
theorem SeqSide.inv_env (S : SeqS) {s : SeqSide} {ρ ρ' : Env} {kv : Nat} (hk : s.k = .var kv)
    (hv : ∀ v ∈ s.acc.map (·.1) ++ [kv], ρ'.w v = ρ.w v) (hmem : ρ'.m s.mem = ρ.m s.mem)
    (hm0 : ρ'.m 0 = ρ.m 0) (hn : S.n.W ρ' = S.n.W ρ) (hex : ∀ k, S.ex ρ' k = S.ex ρ k)
    (hI : s.Inv S ρ) : s.Inv S ρ' := by
  have ek : s.k.W ρ' = s.k.W ρ := by
    rw [hk]; exact hv kv (List.mem_append_right _ (List.mem_singleton_self _))
  have ea : ∀ a ∈ s.acc, (accT a).W ρ' = (accT a).W ρ := fun a ha =>
    accT_dep a (hv a.1 (List.mem_append_left _ (List.mem_map_of_mem ha)))
  have es : sumV ρ' S.dbl (s.acc.map accT) = sumV ρ S.dbl (s.acc.map accT) :=
    sumV_env S.dbl _ (fun t ht => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht; exact ea a ha)
  obtain ⟨h1, h2, h3, h4⟩ := hI
  refine ⟨by rw [ek, hn]; exact h1, by rw [hmem, hm0]; exact h2, fun a ha => ?_, ?_⟩
  · rw [ea a ha, ek]; exact h3 a ha
  · rw [es, ek, hex]; exact h4

/-- The left's output: finite and within `eL` of the exact sum of all the elements. -/
theorem SeqH.leftOut_sound (H : SeqH) {dec : Path → Tm → Option Bool} (hdec : DecSound dec)
    {P : Path} {ρ : Env} {t : Tm} (hI : H.Inv ρ) (hP : P.Holds ρ) (h : H.leftOut dec P t = true) :
    ∃ v, valW H.S.dbl (t.W ρ) = some v ∧ (v - H.S.ex ρ (H.S.n.W ρ).toNat).abs ≤ H.eL := by
  unfold SeqH.leftOut at h
  simp only [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨c', hc', hc'o⟩ | ⟨src, hsrc, hok⟩
  · split at hc'o
    · rename_i o2 z2 hco2
      simp only [Bool.and_eq_true] at hc'o
      obtain ⟨he, hpz⟩ := hc'o
      have hz2 := proves_sound hdec hpz hP
      simp only [Tm.B_br, evalBr, beq_iff_eq] at hz2
      rw [eqUnder_sound hdec 4 P _ _ he hP]
      exact (hI.2 c' hc').2 o2 z2 hco2 hz2
    · cases hc'o
  · exact H.S.outTo_sound hdec hP hI.1 (H.srcs_inv hI src hsrc) hok

/-- An accepted arrival at a cut keeps the run's invariant: `ρ'` is `ρ` with the cut's
    variables pinned (`θ`, only the cut's) and its memory bound to `base`. -/
theorem SeqH.preserve (H : SeqH) {dec : Path → Tm → Option Bool} (hdec : DecSound dec)
    {C : Cut} {θ : Nat → Option Tm} {base : Tm} {P : Path} {ρ ρ' : Env}
    (hθn : ∀ v, v ∉ C.vars → θ v = none)
    (hw : ∀ v t, θ v = some t → ρ'.w v = t.W ρ) (hw0 : ∀ v, θ v = none → ρ'.w v = ρ.w v)
    (hmC : ρ'.m C.mem = base.M ρ) (hm' : ∀ j, j ≠ C.mem → ρ'.m j = ρ.m j) (hu : ρ'.u = ρ.u)
    (hI : H.Inv ρ) (hP : P.Holds ρ) (h : H.cutOk dec C θ base P = true) : H.Inv ρ' := by
  unfold SeqH.cutOk at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
    List.all_eq_true] at h
  obtain ⟨⟨⟨hm0ne, hfix⟩, hbase⟩, hall⟩ := h
  have hwo : ∀ i, i ∉ C.vars → ρ'.w i = ρ.w i := fun i hi => hw0 i (hθn i hi)
  have hm0 : ρ'.m 0 = ρ.m 0 := hm' 0 (Ne.symm hm0ne)
  have ctx' := H.S.ctx_env hwo hm0 hu hfix hI.1
  obtain ⟨en, eel, -⟩ := H.S.fixed_parts hwo hm0 hu hfix
  have hex := H.S.ex_env eel
  have hb : base.M ρ = ρ.m 0 := by
    rcases hbase with rfl | ⟨c, hc, rfl⟩
    · rfl
    · exact (hI.2 c hc).1.2.1
  refine ⟨ctx', fun c hc => ?_⟩
  have hcc := hall c hc
  split at hcc
  · -- the arrival's cut: its invariant again
    simp only [Bool.and_eq_true, beq_iff_eq] at hcc
    obtain ⟨⟨hmemeq, hside⟩, hout⟩ := hcc
    refine ⟨?_, ?_⟩
    · split at hside
      · rename_i kv hk
        split at hside
        · rename_i l hl
          simp only [List.any_eq_true] at hside
          obtain ⟨src, hsrc, hstep⟩ := hside
          have hsI := H.srcs_inv hI src hsrc
          obtain ⟨hk1, hk2, hk3⟩ := H.S.stepTo_sound hdec hP hI.1 hsI hstep
          have ekv : ρ'.w kv = ((θ kv).getD (.var kv)).W ρ := by
            cases e : θ kv with
            | some t => exact hw kv t e
            | none => exact hw0 kv e
          have hw' : ∀ v t, (θ v).map litNf = some t → ρ'.w v = t.W ρ := by
            intro v t h
            cases e : θ v with
            | none => rw [e] at h; cases h
            | some t0 =>
              rw [e] at h; cases h
              rw [litNf_W]; exact hw v t0 e
          obtain ⟨hl1, hl2, hl3⟩ := lanesOf_spec hI.1.2.2.1 hw' c.side.acc hl
          have ek : c.side.k.W ρ' = ((θ kv).getD (.var kv)).W ρ := by rw [hk]; exact ekv
          refine ⟨by rw [ek, en]; exact hk1, by rw [hmemeq, hmC, hb, hm0], fun a ha => ?_, ?_⟩
          · obtain ⟨t, hv, hmem⟩ := hl3 a ha
            obtain ⟨v, hvt, hvb⟩ := hk2 t (List.mem_map_of_mem (f := (·.2)) hmem)
            refine ⟨v, by rw [hv, hvt], by rw [ek]; exact hvb⟩
          · rw [hl2, ek, hex]; exact hk3
        · cases hside
      · cases hside
    · intro o z ho hz
      rw [ho] at hout
      simp only [Bool.and_eq_true, beq_iff_eq] at hout
      obtain ⟨hθz, hto⟩ := hout
      split at hto
      · rename_i t htθ
        rw [hw o t htθ, en, hex]
        exact H.leftOut_sound hdec hI hP hto
      · cases hto
  · -- another cut: its variables and memory kept
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcc
    obtain ⟨⟨hvars, hmne⟩, hkvar⟩ := hcc
    have hv : ∀ v ∈ c.vars, ρ'.w v = ρ.w v := fun v hv => hwo v (hvars v hv)
    split at hkvar
    · rename_i kv hk
      refine ⟨SeqSide.inv_env H.S hk (fun v hv' => hv v ?_) (hm' _ hmne) hm0 en hex (hI.2 c hc).1, ?_⟩
      · unfold SeqCut.vars; rw [hk]
        simp only [List.mem_append, List.mem_singleton] at hv' ⊢
        rcases hv' with hv' | rfl
        · exact Or.inl (Or.inl hv')
        · exact Or.inl (Or.inr rfl)
      · intro o z ho hz
        have hzv : z ∈ c.vars := by unfold SeqCut.vars; rw [ho]; simp
        have hov : o ∈ c.vars := by unfold SeqCut.vars; rw [ho]; simp
        rw [hv z hzv] at hz
        rw [hv o hov, en, hex]
        exact (hI.2 c hc).2 o z ho hz
    · cases hkvar

/-- What the hints must be for the invariant to hold at the entry: each cut's done count a
    variable, its bounds nonnegative, its variables among those the entry sets to 0. -/
def SeqH.static (H : SeqH) : Bool :=
  H.cuts.all fun c => c.side.nonneg && (match c.side.k with | .var _ => true | _ => false) &&
    c.vars.all fun v => decide (32 ≤ v ∧ v < 64)

/-- The invariant at the entry: the cuts' variables 0, every memory the entry one. -/
theorem SeqH.inv_entry (H : SeqH) {ρ : Env} (hc : H.S.Ctx ρ)
    (hz : ∀ v, 32 ≤ v → v < 64 → ρ.w v = 0) (hm : ∀ j, ρ.m j = ρ.m 0) (hs : H.static = true) :
    H.Inv ρ := by
  refine ⟨hc, fun c hc' => ?_⟩
  unfold SeqH.static at hs
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨hnn, hkv⟩, hvs⟩ := hs c hc'
  obtain ⟨sD, sd, sc, sm⟩ := nonneg_parts hnn
  have z : ∀ v ∈ c.vars, ρ.w v = 0 := fun v hv => hz v (hvs v hv).1 (hvs v hv).2
  split at hkv
  · rename_i kv hk
    have hk0 : c.side.k.W ρ = 0 := by
      rw [hk]; exact z kv (by unfold SeqCut.vars; rw [hk]; simp)
    have ha0 : ∀ a ∈ c.side.acc, ρ.w a.1 = 0 := fun a ha =>
      z a.1 (by unfold SeqCut.vars; simp only [List.mem_append, List.mem_map]; exact Or.inl (Or.inl ⟨a, ha, rfl⟩))
    refine ⟨⟨by rw [hk0]; simp, hm _, fun a ha => ⟨0, by rw [accT_zero a (ha0 a ha)]; exact valW_zero _, ?_⟩, ?_⟩, ?_⟩
    · rw [hk0]
      show (0 : Rat).abs ≤ c.side.c0 + ((0 : Nat) : Rat) * c.side.m
      rw [show ((0 : Nat) : Rat) * c.side.m = 0 by simp, Rat.add_zero]; exact sc
    · rw [sumV_zero _ _ _ ha0, hk0]
      show ((0 : Rat) - esum ρ H.S.dbl H.S.P H.S.el0 0).abs ≤ c.side.D0 + ((0 : Nat) : Rat) * c.side.d
      rw [show ((0 : Nat) : Rat) * c.side.d = 0 by simp, Rat.add_zero]
      simp only [esum, Rat.sub_self]; exact sD
    · intro o z' ho hz'
      have : ρ.w z' = 0 := z z' (by unfold SeqCut.vars; rw [ho]; simp)
      rw [this] at hz'; cases hz'
  · cases hkv

end

end NoCompiler.Rel.Approx
