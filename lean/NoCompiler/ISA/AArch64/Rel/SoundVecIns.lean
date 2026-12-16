import NoCompiler.ISA.AArch64.Rel.SoundVecMove

/-!
Lane moves (`simdInsDup`): `dup` from a general register or a lane, `ins` from a general
register or a lane, `umov` and `smov` to a general register, as upstream's.
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.Rel Arm64

theorem insE_ok (imm5 : BitVec 5) : okE (insE imm5) = true := by
  unfold insE; split
  · decide
  split
  · decide
  split <;> decide

theorem insIdx_lt (imm5 : BitVec 5) : insIdx imm5 (insE imm5) < 128 / insE imm5 := by
  have := imm5.isLt
  have h := insE_ok imm5
  unfold insIdx
  rcases okE_cases h with h | h | h | h <;> rw [h] <;> simp [Nat.shiftRight_eq_div_pow] <;> omega

theorem insSrc_lt (imm4 : BitVec 4) {e : Nat} (he : okE e = true) : insSrc imm4 e < 128 / e := by
  have := imm4.isLt
  unfold insSrc
  rcases okE_cases he with rfl | rfl | rfl | rfl <;> simp [Nat.shiftRight_eq_div_pow] <;> omega

theorem lmask_shl_getLsbD {e : Nat} (he : e < 128) (n p : Nat) :
    (lmask e <<< n).getLsbD p = (decide (p < 128) && decide (n ≤ p) && decide (p - n < e)) := by
  rw [BitVec.getLsbD_shiftLeft, lmask_getLsbD he]
  by_cases h1 : p < 128 <;> by_cases h2 : p < n <;> simp [h1, h2] <;> omega

/-- A lane inserted: lane `k` the new one's, the others the old ones. -/
theorem laneN_ins (old elem : BitVec 128) {e k i : Nat} (he : okE e = true) (hk : k < 128 / e)
    (hi : i < 128 / e) (hel : ∀ j, e ≤ j → elem.getLsbD j = false) :
    laneN ((old &&& ~~~(lmask e <<< (k * e))) ||| (elem <<< (k * e))) e i =
      if i = k then laneN elem e 0 else laneN old e i := by
  have hlt : e < 128 := by have := okE_le he; omega
  have hm1 : i < k → e * i + e ≤ k * e := fun h => by
    have := Nat.mul_le_mul_left e (show i + 1 ≤ k by omega)
    rw [Nat.mul_succ] at this; rw [Nat.mul_comm k]; omega
  have hm2 : k < i → k * e + e ≤ e * i := fun h => by
    have := Nat.mul_le_mul_left e (show k + 1 ≤ i by omega)
    rw [Nat.mul_succ] at this; rw [Nat.mul_comm k]; omega
  apply laneN_ext; intro t ht
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, lmask_shl_getLsbD hlt,
    BitVec.getLsbD_shiftLeft]
  by_cases hte : t < e
  · have h1 : t + e * i < 128 := lane_fits he hi hte
    split
    · rename_i h; subst h
      have h2 : i * e ≤ t + e * i := by rw [Nat.mul_comm]; omega
      have h3 : t + e * i - i * e = t := by rw [Nat.mul_comm]; omega
      rw [laneN_getLsbD' _ _ _ _ ht]
      simp [hte, h1, h2, h3]
    · rename_i h
      rcases Nat.lt_or_gt_of_ne h with hik | hik
      · have := hm1 hik
        simp [hte, h1, show ¬ k * e ≤ t + e * i by omega, show t + e * i < k * e by omega, laneN_getLsbD' _ _ _ _ ht]
      · have := hm2 hik
        have hel' := hel (t + e * i - k * e) (by omega)
        simp [hte, h1, show k * e ≤ t + e * i by omega, show ¬ t + e * i - k * e < e by omega, hel',
          show ¬ t + e * i < k * e by omega, laneN_getLsbD' _ _ _ _ ht]
  · simp [hte]
    split <;> simp [laneN_getLsbD' _ _ _ _ ht, hte]

theorem getSimdLane_hi {e : Nat} (he : okE e = true) (v : BitVec 128) (k j : Nat) (hj : e ≤ j) :
    (getSimdLane v e k).getLsbD j = false := by
  unfold getSimdLane
  rw [BitVec.getLsbD_and, lmask_getLsbD (by have := okE_le he; omega)]
  simp; omega

theorem elem_hi {e : Nat} (he : okE e = true) (x : Word) (j : Nat) (hj : e ≤ j) :
    (x.zeroExtend 128 &&& lmask e).getLsbD j = false := by
  rw [BitVec.getLsbD_and, lmask_getLsbD (by have := okE_le he; omega)]
  simp; omega

theorem laneN_elem {e : Nat} (he : okE e = true) (x : Word) :
    laneN (x.zeroExtend 128 &&& lmask e) e 0 = BitVec.ofNat 64 (x.toNat % 2 ^ e) := by
  have hlt : e < 128 := by have := okE_le he; omega
  simp only [laneN, Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.toNat_and, lmask_toNat hlt,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (show x.toNat < 2 ^ 128 from Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))]

theorem laneN_getSimdLane0 {e : Nat} (he : okE e = true) (v : BitVec 128) (k : Nat) :
    laneN (getSimdLane v e k) e 0 = laneN v e k := by
  apply BitVec.eq_of_toNat_eq
  rw [← getSimdLane_laneN (okE_le he) v k]
  simp only [laneN, Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat]
  rw [getSimdLane_toNat (by have := okE_le he; omega)]
  have : v.toNat / 2 ^ (k * e) % 2 ^ e < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos e)) (Nat.pow_le_pow_right (by omega) (okE_le he))
  rw [Nat.mod_mod, Nat.mod_eq_of_lt this]

theorem laneN_mapConst {e : Nat} (he : okE e = true) (q : Bool) (c : BitVec 128) (i : Nat) :
    laneN (mapSimdLanes q e 0#128 fun _ => c) e i =
      if i < (if q then 128 else 64) / e then BitVec.ofNat 64 (c.toNat % 2 ^ e) else 0 :=
  laneN_map he q 0#128 _ i

section
variable {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}

theorem cov_lowQ_const (C : Ctx ld ρ σ s p) (rd : BitVec 5) {e : Nat} (he : okE e = true) (q : Bool)
    {t : Tm} {c : BitVec 128} (ht : t.W ρ = BitVec.ofNat 64 (c.toNat % 2 ^ e)) :
    Cov ρ ((s.writeVReg128 rd (mapSimdLanes q e 0#128 fun _ => c)).advancePC)
      (.next { wrV σ rd.toNat e (lowQ q e fun _ => t) with pc := some (p + 4) }) := by
  apply cov_wrV C rd he
  intro i hi
  rw [lowQ_W, laneN_mapConst he]
  cases q
  · by_cases h : i < 64 / e <;> simp [h, ht]
  · simp [hi, ht]

/-- Upstream's scalar `dup`: `getSimdLane` at `insE`'s size and `insIdx`'s lane. -/
theorem insE_bits : ∀ imm5 : BitVec 5, insE imm5 =
    if imm5.getLsbD 0 then 8 else if imm5.getLsbD 1 then 16 else if imm5.getLsbD 2 then 32 else 64 := by
  decide

theorem dupS_eq (imm5 : BitVec 5) (v : BitVec 128) :
    evalSimdDupScalar imm5 v = getSimdLane v (insE imm5) (insIdx imm5 (insE imm5)) := by
  unfold evalSimdDupScalar insIdx
  rw [insE_bits]
  split <;> (try split) <;> (try split) <;> simp_all

theorem laneN_getSimdLane_hi {e : Nat} (he : okE e = true) (v : BitVec 128) (k i : Nat) (hi : i ≠ 0) :
    laneN (getSimdLane v e k) e i = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  rw [laneN_getLsbD' _ _ _ _ ht]
  have : e ≤ t + e * i := by
    have := Nat.mul_le_mul_left e (show 1 ≤ i by omega); omega
  rw [getSimdLane_hi he _ _ _ this]; simp

theorem cov_simdDupScalar (C : Ctx ld ρ σ s p) (imm5 rn rd : BitVec 5) :
    Cov ρ (exec (.simdDupScalar imm5 rn rd) s) (step1 ld p (.simdDupScalar imm5 rn rd) σ) := by
  simp only [step1]
  split
  · trivial
  rename_i h0
  have h0' : (BitVec.extractLsb' 0 4 imm5 == 0#4) = false := by simpa using h0
  have he := insE_ok imm5
  have hk := insIdx_lt imm5
  rw [show exec (.simdDupScalar imm5 rn rd) s =
    (s.writeVReg128 rd (evalSimdDupScalar imm5 (s.readVReg128 rn))).advancePC by
      unfold NoCompiler.ISA.AArch64.exec execInstWithSvc; simp only [h0', Bool.false_eq_true, if_false]]
  apply cov_wrV C rd he
  intro i hi
  rw [dupS_eq]
  split
  · rename_i h; subst h
    rw [laneN_getSimdLane0 he, rdL_V C rn he hk]
  · rename_i h
    rw [laneN_getSimdLane_hi he _ _ _ h]; rfl

theorem cov_simdInsDup (C : Ctx ld ρ σ s p) (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4)
    (rn rd : BitVec 5) (hs : (exec (.simdInsDup q op imm5 imm4 rn rd) s).status = .Running) :
    Cov ρ (exec (.simdInsDup q op imm5 imm4 rn rd) s)
      (step1 ld p (.simdInsDup q op imm5 imm4 rn rd) σ) := by
  simp only [step1]
  split
  case h_2 => trivial
  rename_i σ' hv
  unfold vInsDup at hv
  split at hv
  · cases hv
  rename_i h0
  have h0' : (BitVec.extractLsb' 0 4 imm5 == 0#4) = false := by simpa using h0
  have he := insE_ok imm5
  have hk := insIdx_lt imm5
  have hx := rd64_W C.rep (Reg.fromZRBits rn)
  have hlt : insE imm5 < 128 := by have := okE_le he; omega
  unfold NoCompiler.ISA.AArch64.exec execInstWithSvc
  simp only [h0', Bool.false_eq_true, if_false]
  simp only [] at hv
  split at hv
  · -- dup from a general register
    rename_i c; obtain ⟨rfl, rfl, c⟩ := c
    simp only [Option.some.injEq] at hv; subst hv
    have c' : (!false && 1#4 == 1#4 && !(insE imm5 == 64 && !q)) = true := by
      cases q <;> simp_all
    change Cov ρ (if (!false && 1#4 == 1#4 && !(insE imm5 == 64 && !q)) = true then
      (s.writeVReg128 rd (mapSimdLanes q (insE imm5) 0#128 fun _ =>
        (s.readReg64 (Reg.fromZRBits rn)).zeroExtend 128 &&& lmask (insE imm5))).advancePC else _) _
    rw [if_pos c']
    refine cov_lowQ_const C rd he q ?_
    rw [mskT_W ρ (okE_le he), hx]
    rw [BitVec.toNat_and, lmask_toNat hlt, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod,
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show (s.readReg64 (Reg.fromZRBits rn)).toNat < 2 ^ 128 from
        Nat.lt_of_lt_of_le (s.readReg64 _).isLt (Nat.pow_le_pow_right (by omega) (by omega)))]
  split at hv
  · -- dup from a lane
    rename_i _ c; obtain ⟨rfl, rfl, c⟩ := c
    simp only [Option.some.injEq] at hv; subst hv
    have c' : (!false && 0#4 == 0#4 && !(insE imm5 == 64 && !q)) = true := by
      cases q <;> simp_all
    change Cov ρ (if (!false && 0#4 == 1#4 && !(insE imm5 == 64 && !q)) = true then _ else
      if (!false && 0#4 == 0#4 && !(insE imm5 == 64 && !q)) = true then
      (s.writeVReg128 rd (mapSimdLanes q (insE imm5) 0#128 fun _ =>
        getSimdLane (s.readVReg128 rn) (insE imm5) (insIdx imm5 (insE imm5)))).advancePC else _) _
    rw [if_neg (by simp), if_pos c']
    refine cov_lowQ_const C rd he q ?_
    rw [rdL_V C rn he hk, ← laneN_getSimdLane0 he]
    simp only [laneN, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  split at hv
  · -- ins from a general register
    rename_i _ _ c; obtain ⟨rfl, rfl, rfl⟩ := c
    simp only [Option.some.injEq] at hv; subst hv
    change Cov ρ (if (!false && 3#4 == 1#4 && !(insE imm5 == 64 && !true)) = true then _ else
      if (!false && 3#4 == 0#4 && !(insE imm5 == 64 && !true)) = true then _ else
      if (true && !false && 3#4 == 3#4) = true then
      (s.writeVReg128 rd ((s.readVReg128 rd &&& ~~~(lmask (insE imm5) <<< (insIdx imm5 (insE imm5) * insE imm5))) |||
        (((s.readReg64 (Reg.fromZRBits rn)).zeroExtend 128 &&& lmask (insE imm5)) <<<
          (insIdx imm5 (insE imm5) * insE imm5)))).advancePC else _) _
    rw [if_neg (by simp), if_neg (by simp), if_pos (by simp)]
    apply cov_wrV C rd he
    intro i hi
    rw [laneN_ins _ _ he hk hi (elem_hi he _)]
    split
    · rw [laneN_elem he, mskT_W ρ (okE_le he), hx]
    · exact rdL_V C rd he hi
  split at hv
  · -- umov
    rename_i _ _ _ c; obtain ⟨rfl, rfl, c⟩ := c
    simp only [Option.some.injEq] at hv; subst hv
    have c' : (!false && 7#4 == 7#4 && (q && insE imm5 == 64 || !q && decide (insE imm5 < 64))) = true := by
      rcases c with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [h]
    change Cov ρ (if (!false && 7#4 == 1#4 && !(insE imm5 == 64 && !q)) = true then _ else
      if (!false && 7#4 == 0#4 && !(insE imm5 == 64 && !q)) = true then _ else
      if (q && !false && 7#4 == 3#4) = true then _ else
      if (!false && 7#4 == 7#4 && (q && insE imm5 == 64 || !q && decide (insE imm5 < 64))) = true then
        (s.writeReg (if q then .W64 else .W32) (Reg.fromZRBits rd)
          ((getSimdLane (s.readVReg128 rn) (insE imm5) (insIdx imm5 (insE imm5))).truncate 64)).advancePC
      else _) _
    rw [if_neg (by simp), if_neg (by simp), if_neg (by simp), if_pos c']
    refine rep_advance (rep_wrW C.rep _ _ (WEq.of_eq ?_)) (by rw [writeReg_pc, C.pc])
    rw [rdL_V C rn he hk]
    apply BitVec.eq_of_toNat_eq
    rw [← getSimdLane_laneN (okE_le he)]
    simp [BitVec.toNat_setWidth]
    have := laneN_lt (s.readVReg128 rn) (okE_le he) (insIdx imm5 (insE imm5))
    rw [← getSimdLane_laneN (okE_le he)] at this
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) (okE_le he)
    omega
  split at hv
  · -- smov
    rename_i _ _ _ _ c; obtain ⟨rfl, rfl, c⟩ := c
    simp only [Option.some.injEq] at hv; subst hv
    have c' : (!false && 5#4 == 5#4 && (q && decide (insE imm5 < 64) || !q && decide (insE imm5 < 32))) = true := by
      rcases c with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [h]
    change Cov ρ (if (!false && 5#4 == 1#4 && !(insE imm5 == 64 && !q)) = true then _ else
      if (!false && 5#4 == 0#4 && !(insE imm5 == 64 && !q)) = true then _ else
      if (q && !false && 5#4 == 3#4) = true then _ else
      if (!false && 5#4 == 7#4 && (q && insE imm5 == 64 || !q && decide (insE imm5 < 64))) = true then _ else
      if (!false && 5#4 == 5#4 && (q && decide (insE imm5 < 64) || !q && decide (insE imm5 < 32))) = true then
        (s.writeReg (if q then .W64 else .W32) (Reg.fromZRBits rd)
          (if ((getSimdLane (s.readVReg128 rn) (insE imm5) (insIdx imm5 (insE imm5))).truncate 64).getLsbD
              (insE imm5 - 1) then
            ((getSimdLane (s.readVReg128 rn) (insE imm5) (insIdx imm5 (insE imm5))).truncate 64) |||
              ~~~((1#64 <<< insE imm5) - 1#64)
          else (getSimdLane (s.readVReg128 rn) (insE imm5) (insIdx imm5 (insE imm5))).truncate 64)).advancePC
      else _) _
    rw [if_neg (by simp), if_neg (by simp), if_neg (by simp), if_neg (by simp), if_pos c']
    refine rep_advance (rep_wrW C.rep _ _ (WEq.of_eq ?_)) (by rw [writeReg_pc, C.pc])
    rw [sxT_W ρ he, rdL_V C rn he hk]
    have hE : insE imm5 < 64 := by rcases c with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hpos := okE_pos he
    have hL : (getSimdLane (s.readVReg128 rn) (insE imm5) (insIdx imm5 (insE imm5))).truncate 64 =
        laneN (s.readVReg128 rn) (insE imm5) (insIdx imm5 (insE imm5)) := by
      apply BitVec.eq_of_toNat_eq
      rw [← getSimdLane_laneN (okE_le he)]
      simp [BitVec.toNat_setWidth]
      have := laneN_lt (s.readVReg128 rn) (okE_le he) (insIdx imm5 (insE imm5))
      rw [← getSimdLane_laneN (okE_le he)] at this
      have := Nat.pow_le_pow_right (show 0 < 2 by omega) (okE_le he)
      omega
    rw [hL]
    have hLlt := laneN_lt (s.readVReg128 rn) (okE_le he) (insIdx imm5 (insE imm5))
    generalize laneN (s.readVReg128 rn) (insE imm5) (insIdx imm5 (insE imm5)) = L at hLlt
    have hm64 : ∀ j, ((1#64 <<< insE imm5) - 1#64).getLsbD j = decide (j < insE imm5) := by
      intro j
      have h1 : (1#64 <<< insE imm5).toNat = 2 ^ insE imm5 := by
        rw [BitVec.toNat_shiftLeft]; simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.one_mod_two_pow (show 0 < 64 by decide), Nat.one_mul]
        exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (show 1 < 2 by decide) hE)
      have h2 : ((1#64 <<< insE imm5) - 1#64).toNat = 2 ^ insE imm5 - 1 := by
        rw [BitVec.toNat_sub, h1]
        have : 1 ≤ 2 ^ insE imm5 := Nat.one_le_two_pow
        have : 2 ^ insE imm5 < 2 ^ 64 := Nat.pow_lt_pow_right (show 1 < 2 by decide) hE
        simp only [BitVec.toNat_ofNat]
        omega
      rw [BitVec.getLsbD, h2, Nat.testBit_two_pow_sub_one]
    have hhi : ∀ j, insE imm5 ≤ j → L.getLsbD j = false := by
      intro j hj
      rw [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hLlt (Nat.pow_le_pow_right (show 0 < 2 by decide) hj))
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_signExtend, BitVec.msb_setWidth]
    simp only [hj, decide_true, Bool.true_and, hpos, BitVec.getLsbD_setWidth]
    by_cases hsg : L.getLsbD (insE imm5 - 1) = true
    · rw [if_pos hsg]
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_not, hm64, hj]
      by_cases hje : j < insE imm5
      · simp [hje]
      · simp [hje, hsg, hhi j (by omega)]
    · rw [if_neg hsg]
      simp only [Bool.not_eq_true] at hsg
      by_cases hje : j < insE imm5
      · simp [hje]
      · simp [hje, hsg, hhi j (by omega)]
  split at hv
  · -- ins from a lane
    rename_i _ _ _ _ _ c; obtain ⟨rfl, rfl⟩ := c
    simp only [Option.some.injEq] at hv; subst hv
    change Cov ρ (if (!true && imm4 == 1#4 && !(insE imm5 == 64 && !true)) = true then _ else
      if (!true && imm4 == 0#4 && !(insE imm5 == 64 && !true)) = true then _ else
      if (true && !true && imm4 == 3#4) = true then _ else
      if (!true && imm4 == 7#4 && (true && insE imm5 == 64 || !true && decide (insE imm5 < 64))) = true then _ else
      if (!true && imm4 == 5#4 && (true && decide (insE imm5 < 64) || !true && decide (insE imm5 < 32))) = true then _ else
      if (true && true) = true then
        (s.writeVReg128 rd ((s.readVReg128 rd &&& ~~~(lmask (insE imm5) <<< (insIdx imm5 (insE imm5) * insE imm5))) |||
          (getSimdLane (s.readVReg128 rn) (insE imm5) (insSrc imm4 (insE imm5)) <<<
            (insIdx imm5 (insE imm5) * insE imm5)))).advancePC
      else _) _
    rw [if_neg (by simp), if_neg (by simp), if_neg (by simp), if_neg (by simp), if_neg (by simp), if_pos rfl]
    apply cov_wrV C rd he
    intro i hi
    rw [laneN_ins _ _ he hk hi (getSimdLane_hi he _ _)]
    split
    · rw [laneN_getSimdLane0 he]; exact rdL_V C rn he (insSrc_lt imm4 he)
    · exact rdL_V C rd he hi
  · cases hv

end

end NoCompiler.ISA.AArch64.Rel
