import Lean
import NoCompiler.Rel.Symbolic.HandGoal
import NoCompiler.Rel.Symbolic.Arithmetic.BvTerm
open NoCompiler NoCompiler.Rel

/-! Toolkit for signed-word products: the exact product of two sign-extended words with its bounds, and
    the unfolding of a goal through `NoCompiler.Rel.Bv.evp`. -/

namespace NoCompiler.Tactic.SignedProduct

theorem ti_sext {x : BitVec 32} : (BitVec.signExtend 64 x).toInt = x.toInt :=
  BitVec.toInt_signExtend_of_le (by omega)

theorem imul_bounds (a b : Int) (h1 : -2147483648 ≤ a) (h2 : a < 2147483648)
    (h3 : -2147483648 ≤ b) (h4 : b < 2147483648) :
    -4611686016279904256 ≤ a * b ∧ a * b ≤ 4611686018427387904 ∧
      (¬(a = -2147483648 ∧ b = -2147483648) → a * b ≤ 4611686016279904256) := by
  rcases Int.le_total 0 a with ha | ha <;> rcases Int.le_total 0 b with hb | hb
  · have u := Int.mul_le_mul (show a ≤ 2147483647 by omega) (show b ≤ 2147483647 by omega) hb (by omega)
    have l := Int.mul_nonneg ha hb
    generalize a * b = p at *
    omega
  · have u := Int.mul_le_mul (show a ≤ 2147483647 by omega) (show -b ≤ 2147483648 by omega) (by omega) (by omega)
    have l := Int.mul_nonneg ha (show 0 ≤ -b by omega)
    rw [Int.mul_neg] at u l
    generalize a * b = p at *
    omega
  · have u := Int.mul_le_mul (show -a ≤ 2147483648 by omega) (show b ≤ 2147483647 by omega) hb (by omega)
    have l := Int.mul_nonneg (show 0 ≤ -a by omega) hb
    rw [Int.neg_mul] at u l
    generalize a * b = p at *
    omega
  · have l := Int.mul_nonneg (show 0 ≤ -a by omega) (show 0 ≤ -b by omega)
    have u := Int.mul_le_mul (show -a ≤ 2147483648 by omega) (show -b ≤ 2147483648 by omega) (by omega) (by omega)
    rw [Int.neg_mul_neg] at u l
    refine ⟨by omega, by omega, fun hn => ?_⟩
    rcases Int.lt_or_le (-a) 2147483648 with ha' | ha'
    · have := Int.mul_le_mul (show -a ≤ 2147483647 by omega) (show -b ≤ 2147483648 by omega) (by omega) (by omega)
      rw [Int.neg_mul_neg] at this
      omega
    · have := Int.mul_le_mul (show -a ≤ 2147483648 by omega) (show -b ≤ 2147483647 by omega) (by omega) (by omega)
      rw [Int.neg_mul_neg] at this
      omega

/-- The product of two sign-extended words, exactly, with its bounds. -/
theorem prod (m y : BitVec 32) :
    (BitVec.signExtend 64 m * BitVec.signExtend 64 y).toInt = m.toInt * y.toInt ∧
    -4611686016279904256 ≤ m.toInt * y.toInt ∧ m.toInt * y.toInt ≤ 4611686018427387904 ∧
    (¬(m.toInt = -2147483648 ∧ y.toInt = -2147483648) → m.toInt * y.toInt ≤ 4611686016279904256) := by
  have hp1 := BitVec.le_toInt m
  have hp2 := BitVec.toInt_lt (x := m)
  have hq1 := BitVec.le_toInt y
  have hq2 := BitVec.toInt_lt (x := y)
  simp only [Nat.reduceSub] at hp1 hp2 hq1 hq2
  have hb := imul_bounds m.toInt y.toInt (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, hb⟩
  rw [BitVec.toInt_mul, ti_sext, ti_sext]
  apply Int.bmod_eq_of_le <;> simp <;> omega

end NoCompiler.Tactic.SignedProduct

set_option hygiene false in
/-- `goal_unfold` for deep goals (on a hypothesis `h` over an environment `ρ`): the terms are evaluated through `NoCompiler.Rel.Bv.evp` (the primitive
    recursor, which the kernel unfolds by iota reduction), not `Tm.eval` (`brecOn`: the kernel
    check of the unfolding of a requant goal exceeds 8 GB). -/
macro "goal_unfold_at" : tactic => `(tactic| (
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  simp only [NoCompiler.Rel.Bv.B_evp] at h
  simp only [NoCompiler.Rel.Bv.evp_var, NoCompiler.Rel.Bv.evp_lit, NoCompiler.Rel.Bv.evp_rop,
    NoCompiler.Rel.Bv.evp_rwop, NoCompiler.Rel.Bv.evp_uop, NoCompiler.Rel.Bv.evp_sh,
    NoCompiler.Rel.Bv.evp_shw, NoCompiler.Rel.Bv.evp_b2w, NoCompiler.Rel.Bv.evp_blit,
    NoCompiler.Rel.Bv.evp_br, NoCompiler.Rel.Bv.evp_bnot, NoCompiler.Rel.Bv.evp_ite,
    Bool.cond_true, Bool.cond_false, Bool.cond_decide] at h
  simp only [NoCompiler.evalBr, NoCompiler.evalR,
    NoCompiler.evalRW, NoCompiler.evalU, NoCompiler.w32, NoCompiler.evalSh, NoCompiler.evalShW,
    NoCompiler.bool64, NoCompiler.sext32, NoCompiler.zext32, NoCompiler.mulhUU,
    NoCompiler.Rel.GoalBv.sll_amt, NoCompiler.Rel.GoalBv.srl_amt, NoCompiler.Rel.GoalBv.sra_amt,
    NoCompiler.Rel.GoalBv.sll32_amt, NoCompiler.Rel.GoalBv.srl32_amt,
    NoCompiler.Rel.GoalBv.sra32_amt] at h))

set_option hygiene false in
/-- `goal_unfold_at` after introducing the environment `ρ` and the literals `h`. -/
macro "goal_unfold_k" : tactic => `(tactic| (intro ρ h; goal_unfold_at))

open NoCompiler NoCompiler.Rel

namespace NoCompiler.Tactic.SignedProduct

/-- The facts on the product of a word that is a sign-extended 32-bit value and a
    sign-extended 32-bit value, as `bv_decide` takes them. -/
theorem prod_facts (a : BitVec 64) (y : BitVec 32) :
    a = BitVec.signExtend 64 (BitVec.setWidth 32 a) →
      (BitVec.sle (a * BitVec.signExtend 64 y) 0x4000000000000000#64 = true ∧
        BitVec.sle 0xc000000080000000#64 (a * BitVec.signExtend 64 y) = true ∧
        (¬(BitVec.setWidth 32 a = 0x80000000#32 ∧ y = 0x80000000#32) →
          BitVec.sle (a * BitVec.signExtend 64 y) 0x3fffffff80000000#64 = true)) := by
  intro ha
  generalize hm : BitVec.setWidth 32 a = m at ha
  subst ha
  obtain ⟨hP, hb1, hb2, hb3⟩ := prod m y
  have c1 : (0x4000000000000000#64 : BitVec 64).toInt = 4611686018427387904 := by decide
  have c2 : (0xc000000080000000#64 : BitVec 64).toInt = -4611686016279904256 := by decide
  have c3 : (0x3fffffff80000000#64 : BitVec 64).toInt = 4611686016279904256 := by decide
  have e : ∀ z : BitVec 32, z = 0x80000000#32 ↔ z.toInt = -2147483648 := by
    intro z
    constructor
    · rintro rfl; decide
    · intro h; apply BitVec.eq_of_toInt_eq; rw [h]; decide
  simp only [BitVec.sle, decide_eq_true_eq, c1, c2, c3, hP, e]
  exact ⟨hb2, hb1, hb3⟩

theorem neg_one_mul (x : BitVec 64) : 18446744073709551615#64 * x = -x := by
  rw [show (18446744073709551615#64 : BitVec 64) = -1#64 by decide, BitVec.neg_mul, BitVec.one_mul]

theorem two_mul (x : BitVec 64) : 2#64 * x = x + x := by
  rw [show (2#64 : BitVec 64) = 1#64 + 1#64 by decide, BitVec.add_mul, BitVec.one_mul]

open Lean Meta Elab Tactic

/-- The products `a * signExtend 64 y` (`y` 32 bits wide, `a` not a constant) in `e`. -/
partial def products (e : Expr) (acc : Array (Expr × Expr × Expr)) :
    MetaM (Array (Expr × Expr × Expr)) := do
  let mut acc := acc
  match e.getAppFnArgs with
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    match b.getAppFnArgs with
    | (``BitVec.signExtend, #[w, _, y]) =>
      if a.hasFVar && (← isDefEq w (mkNatLit 32)) then
        if !(acc.any fun p => p.1 == e) then acc := acc.push (e, a, y)
    | _ => pure ()
  | _ => pure ()
  for arg in e.getAppArgs do
    acc ← products arg acc
  return acc

/-- Abstract every product of sign-extended 32-bit factors in the hypotheses by a fresh word,
    with `prod_facts` about it. -/
elab "signed_product_gen" : tactic => withMainContext do
  let mut ps : Array (Expr × Expr × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    ps ← products (← instantiateMVars d.type) ps
  for (prod, a, y) in ps do
    let pf ← mkAppM ``prod_facts #[a, y]
    let ty ← inferType pf
    liftMetaTactic fun g => do
      let g ← g.assert `hP ty pf
      let (_, g) ← g.intro1P
      return [g]
    withMainContext do
      let hyps := (← getLCtx).getFVarIds
      liftMetaTactic fun g => do
        let (_, _, g) ← g.generalizeHyp #[{ expr := prod, xName? := `P }] hyps
        return [g]

end NoCompiler.Tactic.SignedProduct

set_option hygiene false in
/-- Unfold a word-level goal, split on the sign of an environment word,
abstract signed 32-bit products, and discharge the remaining bitvector
obligation. The caller selects the environment word used for the split. -/
macro "signed_product_bv " reg:term : tactic => `(tactic| (
  goal_unfold_k
  by_cases hc : BitVec.slt (ρ.w $reg) 0#64 = true <;>
    simp only [hc, Bool.cond_true, Bool.cond_false, Bool.false_eq_true, BitVec.one_mul] at h <;>
    first
      | (signed_product_gen
         simp only [NoCompiler.Tactic.SignedProduct.neg_one_mul, NoCompiler.Tactic.SignedProduct.two_mul] at *
         bv_decide)
      | bv_decide (config := { timeout := 300 })))
