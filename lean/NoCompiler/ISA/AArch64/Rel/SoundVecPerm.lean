import NoCompiler.ISA.AArch64.Rel.SoundVecSat

/-!
Permutes (`simdPermute`: `uzp1`/`uzp2`/`zip1`/`zip2`/`trn1`/`trn2`), as upstream's: each result
lane is the source lane `permSrc` names.
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.Rel Arm64

/-- Upstream's permute loop: two lanes placed per step. -/
def orPairs (e : Nat) (A B : Nat → BitVec 128) (pa pb : Nat → Nat) (h : Nat) : BitVec 128 :=
  (List.range' 0 h).foldl (fun b a => b ||| A a <<< (pa a * e) ||| B a <<< (pb a * e)) 0#128

/-- A lane-sized value shifted to lane `p`: bit `b` is the value's bit `b % e` exactly when `b` is in
    lane `p`. -/
theorem shifted_lane {e : Nat} (he : 0 < e) {X : BitVec 128} (hX : ∀ t, e ≤ t → X.getLsbD t = false)
    (p b : Nat) :
    (decide (p * e ≤ b) && X.getLsbD (b - p * e)) = (decide (p = b / e) && X.getLsbD (b % e)) := by
  by_cases hp : p = b / e
  · subst hp
    have h1 : b / e * e ≤ b := Nat.div_mul_le_self b e
    have h2 : b - b / e * e = b % e := by
      have := Nat.div_add_mod b e; rw [Nat.mul_comm] at this; omega
    simp [h1, h2]
  · simp only [hp, decide_false, Bool.false_and]
    by_cases hle : p * e ≤ b
    · have hlt : e ≤ b - p * e := by
        rcases Nat.lt_or_ge (b - p * e) e with h | h
        · exfalso; apply hp
          have hb : b = (b - p * e) + e * p := by rw [Nat.mul_comm e p]; omega
          rw [hb, Nat.add_mul_div_left _ _ he, Nat.div_eq_of_lt h]; simp
        · exact h
      simp [hle, hX _ hlt]
    · simp [hle]

theorem shl_lane_getLsbD {e : Nat} (he : 0 < e) {X : BitVec 128} (hX : ∀ t, e ≤ t → X.getLsbD t = false)
    (p b : Nat) :
    (X <<< (p * e)).getLsbD b = (decide (b < 128) && (decide (p = b / e) && X.getLsbD (b % e))) := by
  rw [BitVec.getLsbD_shiftLeft, ← shifted_lane he hX p b]
  by_cases hb : b < 128 <;> by_cases hx : b < p * e <;> simp [hb, hx] <;> omega

theorem orPairs_getLsbD {e : Nat} (he : 0 < e) {A B : Nat → BitVec 128}
    (hA : ∀ j t, e ≤ t → (A j).getLsbD t = false) (hB : ∀ j t, e ≤ t → (B j).getLsbD t = false)
    (pa pb : Nat → Nat) (h b : Nat) :
    (orPairs e A B pa pb h).getLsbD b = (decide (b < 128) && (List.range' 0 h).any (fun j =>
      (decide (pa j = b / e) && (A j).getLsbD (b % e)) || (decide (pb j = b / e) && (B j).getLsbD (b % e)))) := by
  induction h with
  | zero => simp [orPairs]
  | succ h ih =>
    unfold orPairs at ih ⊢
    rw [List.range'_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or, Nat.zero_add, Nat.one_mul]
    rw [ih, shl_lane_getLsbD he (hA h), shl_lane_getLsbD he (hB h)]
    simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    cases decide (b < 128) <;> simp [Bool.or_assoc]


/-- A lane of the pairs' result: lane `i` holds `A j` when `pa j = i` and no other `pa`/`pb` hits
    `i`; nothing when none does. -/
theorem laneN_orPairs {e : Nat} (he : okE e = true) {A B : Nat → BitVec 128}
    (hA : ∀ j t, e ≤ t → (A j).getLsbD t = false) (hB : ∀ j t, e ≤ t → (B j).getLsbD t = false)
    {pa pb : Nat → Nat} {h i : Nat} (hi : i < 128 / e) (X : BitVec 128)
    (hX : ∀ j, j < h → (pa j = i → A j = X) ∧ (pb j = i → B j = X))
    (hhit : (∃ j, j < h ∧ (pa j = i ∨ pb j = i)) ∨ X = 0#128) :
    laneN (orPairs e A B pa pb h) e i = laneN X e 0 := by
  have e0 : 0 < e := by rcases okE_cases he with rfl | rfl | rfl | rfl <;> decide
  apply laneN_ext; intro t ht
  rw [laneN_getLsbD' _ _ _ _ ht]
  by_cases hte : t < e
  · have hb := lane_fits he hi hte
    have h1 : (t + e * i) / e = i := by
      rw [Nat.add_comm, Nat.mul_add_div e0, Nat.div_eq_of_lt hte]; simp
    have h2 : (t + e * i) % e = t := by rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hte]
    rw [orPairs_getLsbD e0 hA hB, h1, h2]
    simp only [hb, hte, decide_true, Bool.true_and, Nat.mul_zero, Nat.add_zero]
    rw [Bool.eq_iff_iff, List.any_eq_true]
    constructor
    · intro hv
      rcases hhit with ⟨j, hj, hp | hp⟩ | hz
      · exact ⟨j, by simp; omega, by simp [hp, (hX j hj).1 hp, hv]⟩
      · exact ⟨j, by simp; omega, by simp [hp, (hX j hj).2 hp, hv]⟩
      · subst hz; simp at hv
    · rintro ⟨j, hjm, hv⟩
      have hj : j < h := by simp at hjm; omega
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨hp, hv⟩ | ⟨hp, hv⟩
      · rw [← (hX j hj).1 hp]; exact hv
      · rw [← (hX j hj).2 hp]; exact hv
  · simp [hte]

/-- Upstream's per-step source index and destination lanes. -/
def permIdx (opc : BitVec 3) (h a : Nat) : Nat :=
  if opc = 0b001#3 then 2 * a else if opc = 0b101#3 then 2 * a + 1
  else if opc = 0b011#3 then a else if opc = 0b111#3 then h + a
  else if opc = 0b010#3 then 2 * a else 2 * a + 1
def permPA (opc : BitVec 3) (_h a : Nat) : Nat :=
  if opc = 0b001#3 ∨ opc = 0b101#3 then a else 2 * a
def permPB (opc : BitVec 3) (h a : Nat) : Nat :=
  if opc = 0b001#3 ∨ opc = 0b101#3 then h + a else 2 * a + 1

theorem exec_permute (s : Arm64.State) (q : Bool) (size : BitVec 2) (rm rn rd : BitVec 5)
    (opc : BitVec 3) (hg : ¬ ((size = 3#2 ∧ q = false) ∨ opc = 0#3 ∨ opc = 4#3)) :
    exec (.simdPermute q size rm opc rn rd) s =
      (s.writeVReg128 rd (orPairs (8 <<< size.toNat)
        (fun a => getSimdLane (s.readVReg128 rn) (8 <<< size.toNat)
          (permIdx opc ((if q = true then 128 else 64) / 8 <<< size.toNat / 2) a))
        (fun a => getSimdLane (s.readVReg128 rm) (8 <<< size.toNat)
          (permIdx opc ((if q = true then 128 else 64) / 8 <<< size.toNat / 2) a))
        (permPA opc ((if q = true then 128 else 64) / 8 <<< size.toNat / 2))
        (permPB opc ((if q = true then 128 else 64) / 8 <<< size.toNat / 2))
        ((if q = true then 128 else 64) / 8 <<< size.toNat / 2))).advancePC := by
  have hs : ¬ size = 3#2 ∨ q = true := by cases q <;> simp_all
  simp only [not_or] at hg
  obtain ⟨-, h0, h4⟩ := hg
  have : ∀ x : BitVec 3, x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨ x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by
    decide
  rcases this opc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl h0
    | exact absurd rfl h4
    | (simp only [NoCompiler.ISA.AArch64.exec, execInstWithSvc]
       simp [hs, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, orPairs, permIdx,
         permPA, permPB])

/-- `permSrc` names the step that places lane `i`, and only that step does. -/
theorem permSrc_ok {opc : BitVec 3} (h0 : opc ≠ 0#3) (h4 : opc ≠ 4#3) {h n i : Nat} (hn : n = 2 * h)
    (hi : i < n) :
    (permSrc opc n i).2 < n ∧
    (∃ j, j < h ∧ (if (permSrc opc n i).1 then permPB opc h j = i else permPA opc h j = i)) ∧
    (∀ j, j < h → permPA opc h j = i → (permSrc opc n i).1 = false ∧ permIdx opc h j = (permSrc opc n i).2) ∧
    (∀ j, j < h → permPB opc h j = i → (permSrc opc n i).1 = true ∧ permIdx opc h j = (permSrc opc n i).2) := by
  have hh : n / 2 = h := by omega
  have : ∀ x : BitVec 3, x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨ x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by
    decide
  rcases this opc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact absurd rfl h0
  all_goals try exact absurd rfl h4
  all_goals simp (config := { decide := true }) only [permSrc, permIdx, permPA, permPB, hh,
    ↓reduceIte]
  all_goals by_cases hlo : i < h <;> by_cases hodd : i % 2 = 1
  all_goals simp [hlo, hodd]
  all_goals refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try omega
  all_goals try first
    | (refine ⟨i - h, ?_, ?_⟩ <;> (try split) <;> omega)
    | (refine ⟨i, ?_, ?_⟩ <;> (try split) <;> omega)
    | (refine ⟨i / 2, ?_, ?_⟩ <;> omega)
    | (intro j hj; first | omega | (intro hp; omega) | (intro hp; exact ⟨by omega, by omega⟩))
theorem perm_dst_lt {opc : BitVec 3} {h n j : Nat} (hn : n = 2 * h) (hj : j < h) :
    permPA opc h j < n ∧ permPB opc h j < n := by
  unfold permPA permPB; split <;> omega

section
variable {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}

theorem cov_simdPermute (C : Ctx ld ρ σ s p) (q : Bool) (size : BitVec 2) (rm : BitVec 5)
    (opc : BitVec 3) (rn rd : BitVec 5) :
    Cov ρ (exec (.simdPermute q size rm opc rn rd) s)
      (step1 ld p (.simdPermute q size rm opc rn rd) σ) := by
  simp only [step1]
  split
  · rename_i σ' hv
    unfold vPermute at hv
    split at hv
    · cases hv
    rename_i hg
    simp only [Option.some.injEq] at hv
    subst hv
    rw [exec_permute s q size rm rn rd opc hg]
    have hsz := size.isLt
    have he : okE (8 <<< size.toNat) = true := by
      rcases bv2_cases size with rfl | rfl | rfl | rfl <;> decide
    have e0 : 0 < 8 <<< size.toNat := by rcases okE_cases he with h | h | h | h <;> omega
    simp only [not_or] at hg
    obtain ⟨hq, h0, h4⟩ := hg
    have hq' : ¬ (8 <<< size.toNat = 64 ∧ q = false) := by
      rcases bv2_cases size with rfl | rfl | rfl | rfl <;> simp_all
    generalize hE : 8 <<< size.toNat = e at *
    generalize hN : (if q = true then 128 else 64) / e = n
    have hn : n = 2 * (n / 2) ∧ n ≤ 128 / e := by
      subst hN
      rcases okE_cases he with rfl | rfl | rfl | rfl <;> cases q <;> simp_all <;> omega
    apply cov_wrV C rd he
    intro i hi
    have hlane := fun (j : Nat) => getSimdLane_hi he (s.readVReg128 rn) (permIdx opc (n / 2) j)
    have hlane' := fun (j : Nat) => getSimdLane_hi he (s.readVReg128 rm) (permIdx opc (n / 2) j)
    by_cases hin : i < n
    · obtain ⟨hk, ⟨j0, hj0, hp0⟩, hA, hB⟩ := permSrc_ok h0 h4 hn.1 hin
      rw [laneN_orPairs he (fun j t ht => hlane j t ht) (fun j t ht => hlane' j t ht) hi
        (getSimdLane (s.readVReg128 (if (permSrc opc n i).1 then rm else rn)) e (permSrc opc n i).2)]
      · rw [laneN_getSimdLane0 he]
        simp only [hin, if_true]
        exact rdL_V C _ he (by omega)
      · intro j hj
        constructor
        · intro hp; obtain ⟨hb, hk'⟩ := hA j hj hp; rw [hb, hk']; rfl
        · intro hp; obtain ⟨hb, hk'⟩ := hB j hj hp; rw [hb, hk']; rfl
      · left; refine ⟨j0, hj0, ?_⟩; split at hp0 <;> simp [hp0]
    · rw [laneN_orPairs he (fun j t ht => hlane j t ht) (fun j t ht => hlane' j t ht) hi 0#128]
      · simp [hin, Tm.W_lit, laneN]
      · intro j hj
        have := perm_dst_lt (opc := opc) hn.1 hj
        exact ⟨fun hp => by omega, fun hp => by omega⟩
      · right; rfl
  · trivial

end

/-! ## `ext` -/

theorem laneN_ext128 (vn vm : BitVec 128) (idx i : Nat) (_hidx : idx < 16) (hi : i < 16) :
    laneN (((vm ++ vn) >>> (idx * 8)).truncate 128) 8 i =
      if i + idx < 16 then laneN vn 8 (i + idx) else laneN vm 8 (i + idx - 16) := by
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  have h1 := laneN_getLsbD' vn 8 (i + idx) t ht
  have h2 := laneN_getLsbD' vm 8 (i + idx - 16) t ht
  rw [laneN_getLsbD' _ _ _ _ ht]
  by_cases h8 : t < 8
  · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, h8,
      decide_true, Bool.true_and, show t + 8 * i < 128 by omega]
    by_cases hc : i + idx < 16
    · simp only [hc, show idx * 8 + (t + 8 * i) < 128 by omega, ↓reduceIte, h1, h8, decide_true,
        Bool.true_and]; congr 1; omega
    · have hge : ¬ idx * 8 + (t + 8 * i) < 128 := Nat.not_lt.mpr (by omega)
      rw [if_neg hge, if_neg hc, h2]
      simp only [h8, decide_true, Bool.true_and]
      rw [show idx * 8 + (t + 8 * i) - 128 = t + 8 * (i + idx - 16) by omega]
  · simp only [h8, decide_false, Bool.false_and]
    split <;> simp [laneN_getLsbD' _ _ _ _ ht, h8]

/-- `ext` by `k` whole lanes of size `e`: lane `i` of the result. -/
theorem laneN_ext128e (vn vm : BitVec 128) (e k i : Nat) (he : okE e = true) (hk : k * e < 128)
    (hi : i < 128 / e) :
    laneN (((vm ++ vn) >>> (k * e)).truncate 128) e i =
      if i + k < 128 / e then laneN vn e (i + k) else laneN vm e (i + k - 128 / e) := by
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  rw [laneN_getLsbD' _ _ _ _ ht]
  have h1 := laneN_getLsbD' vn e (i + k) t ht
  have h2 := laneN_getLsbD' vm e (i + k - 128 / e) t ht
  have hdiv := okE_cases he
  have hA : e * i + e ≤ 128 := by
    rcases hdiv with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceDiv] at hi <;> omega
  have hB : i + k < 128 / e → e * i + k * e + e ≤ 128 := by
    rcases hdiv with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceDiv] <;> omega
  have hB2 : ¬ i + k < 128 / e → 128 ≤ e * i + k * e := by
    rcases hdiv with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceDiv] <;> omega
  have hM : e * (i + k) = e * i + k * e := by rw [Nat.mul_add, Nat.mul_comm k e]
  have hN : i + k < 128 / e ∨ e * (i + k - 128 / e) = e * i + k * e - 128 := by
    rcases hdiv with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceDiv] <;> omega
  by_cases hte : t < e
  · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hte,
      decide_true, Bool.true_and]
    by_cases hc : i + k < 128 / e
    · have hc2 := hB hc
      rw [hM] at h1
      have x1 : t + e * i < 128 := by omega
      have x2 : k * e + (t + e * i) < 128 := by omega
      simp only [hc, ↓reduceIte, h1, hte, decide_true, Bool.true_and, x1, x2]
      exact congrArg _ (by omega)
    · have hc2 := hB2 hc
      have hN' : e * (i + k - 128 / e) = e * i + k * e - 128 := hN.resolve_left hc
      rw [hN'] at h2
      have x1 : t + e * i < 128 := by omega
      have x2 : ¬ k * e + (t + e * i) < 128 := by omega
      simp only [hc, ↓reduceIte, h2, hte, decide_true, Bool.true_and, x1, x2]
      exact congrArg _ (by omega)
  · simp only [hte, decide_false, Bool.false_and]
    split <;> simp [laneN_getLsbD' _ _ _ _ ht, hte]

theorem laneN_ext64 (vn vm : BitVec 128) (idx i : Nat) (hidx : idx < 8) (hi : i < 16) :
    laneN ((((vm.truncate 64 ++ vn.truncate 64) >>> (idx * 8)).truncate 64).zeroExtend 128) 8 i =
      if i < 8 then (if i + idx < 8 then laneN vn 8 (i + idx) else laneN vm 8 (i + idx - 8)) else 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  have h1 := laneN_getLsbD' vn 8 (i + idx) t ht
  have h2 := laneN_getLsbD' vm 8 (i + idx - 8) t ht
  rw [laneN_getLsbD' _ _ _ _ ht]
  by_cases h8 : t < 8
  · by_cases hi8 : i < 8
    · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, h8,
        decide_true, Bool.true_and, show t + 8 * i < 128 by omega, show t + 8 * i < 64 by omega,
        hi8, if_true]
      by_cases hc : i + idx < 8
      · simp only [hc, show idx * 8 + (t + 8 * i) < 64 by omega, ↓reduceIte, h1, h8, decide_true,
          Bool.true_and]; congr 1; omega
      · simp only [hc, show ¬ idx * 8 + (t + 8 * i) < 64 by omega, ↓reduceIte, h2, h8, decide_true,
          Bool.true_and, show idx * 8 + (t + 8 * i) - 64 < 64 by omega]; congr 1; omega
    · simp only [BitVec.getLsbD_setWidth, hi8, if_false, h8, decide_true, Bool.true_and,
        show ¬ t + 8 * i < 64 by omega, decide_false, Bool.false_and]
      simp
  · simp only [h8, decide_false, Bool.false_and]
    split
    · split
      · rw [h1]; simp [h8]
      · rw [h2]; simp [h8]
    · simp

section
variable {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}

theorem cov_simdExt (C : Ctx ld ρ σ s p) (q : Bool) (rm : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5) :
    Cov ρ (exec (.simdExt q rm imm4 rn rd) s) (step1 ld p (.simdExt q rm imm4 rn rd) σ) := by
  simp only [step1]
  split
  · rename_i σ' hv
    unfold vExt at hv
    split at hv
    · cases hv
    rename_i hg
    dsimp only at hv
    split at hv
    · -- whole lanes of the registers' size
      rename_i hw
      obtain ⟨hq, -, -, hmod⟩ := hw
      subst hq
      simp only [Option.some.injEq] at hv
      subst hv
      have he := esOf_ok (σ.regs (vL rn.toNat))
      generalize esOf (σ.regs (vL rn.toNat)) = e0 at he hmod ⊢
      have hidx := imm4.isLt
      have hk8 : imm4.toNat * 8 = imm4.toNat * 8 / e0 * e0 :=
        (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm
      unfold NoCompiler.ISA.AArch64.exec execInstWithSvc
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false, if_true]
      apply cov_wrV C rd (e := e0) he
      intro i hi
      have hx := laneN_ext128e (s.readVReg128 rn) (s.readVReg128 rm) e0 (imm4.toNat * 8 / e0) i he
        (by rw [← hk8]; omega) hi
      rw [← hk8] at hx
      rw [hx, if_pos hi]
      have hn : 128 / e0 * e0 = 128 := by rcases okE_cases he with rfl | rfl | rfl | rfl <;> rfl
      by_cases hc : i + imm4.toNat * 8 / e0 < 128 / e0
      · simp only [hc, ↓reduceIte]; exact rdL_V C _ he (by omega)
      · simp only [hc, ↓reduceIte]
        have : imm4.toNat * 8 / e0 < 128 / e0 := by
          rcases okE_cases he with rfl | rfl | rfl | rfl <;> omega
        exact rdL_V C _ he (by omega)
    simp only [Option.some.injEq] at hv
    subst hv
    have hidx := imm4.isLt
    unfold NoCompiler.ISA.AArch64.exec execInstWithSvc
    cases q
    · have h3 : imm4.getLsbD 3 = false := by simpa using hg
      have hlt : imm4.toNat < 8 := by
        have := BitVec.getLsbD_eq_getElem (x := imm4) (i := 3) (by decide)
        rw [BitVec.getLsbD] at h3
        have h' : imm4.toNat / 8 % 2 = 0 := by
          simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using h3
        omega
      simp only [h3, Bool.not_false, Bool.false_and, Bool.false_eq_true, if_false, State.writeVReg64]
      apply cov_wrV C rd (e := 8) (by decide)
      intro i hi
      rw [laneN_ext64 _ _ _ i hlt (by simpa using hi)]
      split
      · rename_i hi8
        by_cases hc : i + imm4.toNat < 8
        · simp only [hc, ↓reduceIte]; exact rdL_V C _ (by decide) (by omega)
        · simp only [hc, ↓reduceIte]; exact rdL_V C _ (by decide) (by omega)
      · rename_i hi8
        simp [hi8, Tm.W_lit]
    · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false, if_true]
      apply cov_wrV C rd (e := 8) (by decide)
      intro i hi
      rw [laneN_ext128 _ _ _ i hidx (by simpa using hi)]
      have hi16 : i < 16 := by simpa using hi
      simp only [hi16, ↓reduceIte]
      by_cases hc : i + imm4.toNat < 16
      · simp only [hc, ↓reduceIte]; exact rdL_V C _ (by decide) (by omega)
      · simp only [hc, ↓reduceIte]; exact rdL_V C _ (by decide) (by omega)
  · trivial

end
end NoCompiler.ISA.AArch64.Rel
