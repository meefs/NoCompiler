import NoCompiler.ISA.AArch64.Rel.SoundFp
import NoCompiler.ISA.AArch64.Rel.SoundVecSat

/-!
Vector floating point (`vFp3`, Exec.lean): upstream's `simdFpThreeSame` lane by lane, each lane
the scalar operation (`fpU`'s `fp2Op` / `fp3Op` cases) of the lanes' bits.
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.Rel Arm64

theorem gen_eq_pack (q : Bool) (e : Nat) (g : Nat → BitVec 128) :
    genSimdLanes q e g = pack e g ((if q then 128 else 64) / e) := by
  unfold genSimdLanes pack packStep
  simp [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]

theorem laneN_gen {e : Nat} (he : okE e = true) (q : Bool) (g : Nat → BitVec 128) (i : Nat) :
    laneN (genSimdLanes q e g) e i =
      if i < (if q then 128 else 64) / e then BitVec.ofNat 64 ((g i).toNat % 2 ^ e) else 0 := by
  rw [gen_eq_pack, laneN_pack (okE_pos he) (okE_le he) _ (nlanes_le he q)]

theorem getSimdLane_trunc64 {e : Nat} (he : e ≤ 64) (v : BitVec 128) (i : Nat) :
    (getSimdLane v e i).truncate 64 = laneN v e i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, getSimdLane_laneN he]
  exact Nat.mod_eq_of_lt (laneN v e i).isLt

theorem getSimdLane_trunc32 (v : BitVec 128) (i : Nat) :
    (getSimdLane v 32 i).truncate 32 = (laneN v 32 i).truncate 32 := by
  rw [← getSimdLane_trunc64 (by decide)]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

theorem ofNat_zext64 (x : BitVec 64) : BitVec.ofNat 64 ((x.zeroExtend 128).toNat % 2 ^ 64) = x := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt x.isLt]

theorem ofNat_zext32 (x : BitVec 32) :
    BitVec.ofNat 64 ((x.zeroExtend 128).toNat % 2 ^ 32) = x.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt x.isLt,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 64))]

/-- Upstream's step of a modeled vector floating-point operation. -/
theorem exec_vfp (q u : Bool) (size : BitVec 2) (rm opc rn rd : BitVec 5) (s : Arm64.State)
    (h : simdFpThreeSameOk q u size opc = true) :
    exec (.simdThreeSame q u size rm opc rn rd) s =
      ((s.writeVReg128 rd (simdFpThreeSame q u size opc (s.readVReg128 rd) (s.readVReg128 rn)
          (s.readVReg128 rm)).1).orFpsr
        (simdFpThreeSame q u size opc (s.readVReg128 rd) (s.readVReg128 rn)
          (s.readVReg128 rm)).2).advancePC := by
  have ho : opc = 0b11010#5 ∨ opc = 0b11011#5 ∨ opc = 0b11001#5 := by
    unfold simdFpThreeSameOk at h
    by_cases h1 : opc = 0b11010#5
    · exact .inl h1
    by_cases h2 : opc = 0b11011#5
    · exact .inr (.inl h2)
    by_cases h3 : opc = 0b11001#5
    · exact .inr (.inr h3)
    simp [h1, h2, h3] at h
  rcases ho with rfl | rfl | rfl <;> rcases bv2_cases size with rfl | rfl | rfl | rfl <;>
    cases q <;> cases u <;> first | rfl | (exfalso; revert h; decide)

section
variable {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}

/-- A two-operand lane: the symbolic term's value is the lane upstream computes. -/
theorem fp2_lane (C : Ctx ld ρ σ s p) (dbl : Bool) (f : Nat) (opc : BitVec 4) (hf : f < 16)
    (ho : BitVec.ofNat 4 f = opc) (e : Nat) (hE : e = if dbl then 64 else 32) {A B : Tm}
    {va vb : BitVec 128} {ia ib : Nat}
    (ha : A.W ρ = laneN va e ia) (hb : B.W ρ = laneN vb e ib) :
    (Tm.uf (fpK 1 dbl f) A B (.lit 0)).W ρ =
      BitVec.ofNat 64 ((simdFp2Lane dbl opc (getSimdLane va e ia)
        (getSimdLane vb e ib)).1.toNat % 2 ^ e) := by
  subst ho hE
  rw [uf_W C]
  cases dbl
  · simp only [Bool.false_eq_true, ite_false] at ha hb ⊢
    simp only [fpU, fpK_tag (show 1 < 16 by decide), fpK_dbl 1 (by decide), fpK_f 1 (by decide),
      Bool.false_eq_true, ite_false, simdFp2Lane, ha, hb, getSimdLane_trunc32, ofNat_zext32]
  · simp only [ite_true] at ha hb ⊢
    simp only [fpU, fpK_tag (show 1 < 16 by decide), fpK_dbl 1 (by decide), fpK_f 1 (by decide),
      ite_true, simdFp2Lane, ha, hb, getSimdLane_trunc64 (e := 64) (by decide), ofNat_zext64]

/-- A fused multiply-add lane (`f` the `fpK` field, `o1 = 0`, `o0` = sub). -/
theorem fp3_lane (C : Ctx ld ρ σ s p) (dbl : Bool) (f : Nat) (sub : Bool)
    (hf : (f % 2 == 1) = false ∧ (f / 2 % 2 == 1) = sub) (e : Nat) (hE : e = if dbl then 64 else 32)
    {N M D : Tm}
    {vn vm vd : BitVec 128} {i im : Nat}
    (hn : N.W ρ = laneN vn e i) (hm : M.W ρ = laneN vm e im)
    (hd : D.W ρ = laneN vd e i) :
    (Tm.uf (fpK 2 dbl f) N M D).W ρ =
      BitVec.ofNat 64 ((simdFp3Lane dbl sub (getSimdLane vd e i)
        (getSimdLane vn e i) (getSimdLane vm e im)).1.toNat
          % 2 ^ e) := by
  subst hE
  rw [uf_W C]
  cases dbl
  · simp only [Bool.false_eq_true, ite_false] at hn hm hd ⊢
    simp only [fpU, fpK_tag (show 2 < 16 by decide), fpK_dbl 2 (by decide), fpK_f 2 (by decide), hf.1, hf.2,
      Bool.false_eq_true, ite_false, simdFp3Lane, hn, hm, hd, getSimdLane_trunc32, ofNat_zext32]
  · simp only [ite_true] at hn hm hd ⊢
    simp only [fpU, fpK_tag (show 2 < 16 by decide), fpK_dbl 2 (by decide), fpK_f 2 (by decide), hf.1, hf.2,
      ite_true, simdFp3Lane, hn, hm, hd, getSimdLane_trunc64 (e := 64) (by decide), ofNat_zext64]

theorem okE_fp (dbl : Bool) : okE (if dbl then 64 else 32) = true := by cases dbl <;> rfl

theorem cov_vFp3 (C : Ctx ld ρ σ s p) (q u : Bool) (size : BitVec 2) (rm opc rn rd : BitVec 5)
    (h : simdFpThreeSameOk q u size opc = true) :
    Cov ρ (exec (.simdThreeSame q u size rm opc rn rd) s)
      (.next { vFp3 σ q u size rm opc rn rd with pc := some (p + 4) }) := by
  rw [exec_vfp q u size rm opc rn rd s h]
  unfold vFp3
  have he := okE_fp (size.getLsbD 0)
  have hq : size.getLsbD 0 = true → q = true := by
    intro hd; cases q <;> simp_all [simdFpThreeSameOk]
  have ho : opc = 0b11010#5 ∨ opc = 0b11011#5 ∨ opc = 0b11001#5 := by
    unfold simdFpThreeSameOk at h
    by_cases h1 : opc = 0b11010#5
    · exact .inl h1
    by_cases h2 : opc = 0b11011#5
    · exact .inr (.inl h2)
    by_cases h3 : opc = 0b11001#5
    · exact .inr (.inr h3)
    simp [h1, h2, h3] at h
  refine cov_wrV C rd he (V := (simdFpThreeSame q u size opc (s.readVReg128 rd) (s.readVReg128 rn)
    (s.readVReg128 rm)).1) ?_
  intro i hi
  rw [lowQ_W]
  unfold simdFpThreeSame
  simp only []
  rw [laneN_gen he]
  have hL := fun (r : BitVec 5) j (hj : j < 128 / (if size.getLsbD 0 then 64 else 32)) => rdL_V C r he hj
  revert hL hi he hq
  cases size.getLsbD 0 <;> cases size.getLsbD 1 <;> cases q <;> intro he hq hi hL <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, Bool.true_or, Bool.false_or] at hi hL ⊢
  case true.false.false => exact absurd (hq rfl) (by decide)
  case true.true.false => exact absurd (hq rfl) (by decide)
  all_goals
    simp only [Nat.reduceDiv, decide_eq_true_eq] at hi hL ⊢
    first
      | rw [if_pos hi]
      | (refine ite_congr ?_ (fun hin => ?_) (fun _ => rfl); · simp)
    rcases ho with rfl | rfl | rfl
    · cases u
      · simp (config := { decide := true }) only [ite_true, ite_false, Bool.not_false]
        refine fp2_lane C _ _ _ ?_ ?_ _ ?_ (hL _ _ ?_) (hL _ _ ?_) <;> first | decide | omega
      · simp (config := { decide := true }) only [ite_true, ite_false, Bool.not_true]
        split <;> rename_i hh <;> (try simp only [hh, ite_true, ite_false]) <;>
          refine fp2_lane C _ _ _ ?_ ?_ _ ?_ (hL _ _ ?_) (hL _ _ ?_) <;> first | decide | omega
    · simp (config := { decide := true }) only [ite_true, ite_false]
      refine fp2_lane C _ _ _ ?_ ?_ _ ?_ (hL _ _ ?_) (hL _ _ ?_) <;> first | decide | omega
    · simp (config := { decide := true }) only [ite_true, ite_false]
      refine fp3_lane C _ _ _ ?_ _ ?_ (hL _ _ ?_) (hL _ _ ?_) (hL _ _ ?_) <;> first | decide | omega

theorem exec_vfpElem (q sz : Bool) (idx op : BitVec 2) (rm rn rd : BitVec 5) (s : Arm64.State)
    (h : simdFpElemOk q sz idx op = true) :
    exec (.simdFpElem q sz idx op rm rn rd) s =
      ((s.writeVReg128 rd (simdFpElem q sz idx op (s.readVReg128 rd) (s.readVReg128 rn)
          (s.readVReg128 rm)).1).orFpsr
        (simdFpElem q sz idx op (s.readVReg128 rd) (s.readVReg128 rn)
          (s.readVReg128 rm)).2).advancePC := by
  simp only [NoCompiler.ISA.AArch64.exec, execInstWithSvc, h, if_true]

theorem cov_simdFpElem (C : Ctx ld ρ σ s p) (q sz : Bool) (idx op : BitVec 2) (rm rn rd : BitVec 5) :
    Cov ρ (exec (.simdFpElem q sz idx op rm rn rd) s)
      (step1 ld p (.simdFpElem q sz idx op rm rn rd) σ) := by
  simp only [step1]
  split
  · rename_i h
    rw [exec_vfpElem q sz idx op rm rn rd s h]
    unfold vFpElem
    have he := okE_fp sz
    have hidx : idx.toNat < 128 / (if sz then 64 else 32) := by
      have := idx.isLt
      cases sz
      · simp only [Bool.false_eq_true, ite_false]; omega
      · simp only [simdFpElemOk, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
          Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not] at h
        have h2 : idx.toNat < 2 := by
          have := h.2.2; rw [BitVec.le_def] at this; simpa using this
        simp only [ite_true]; omega
    have hop : op = 2#2 ∨ op = 1#2 ∨ op = 0#2 := by
      have hne : op ≠ 3#2 := by
        intro e; subst e; simp [simdFpElemOk] at h
      rcases bv2_cases op with rfl | rfl | rfl | rfl <;> simp_all
    have hq : sz = true → q = true := by
      intro hs; subst hs; cases q <;> simp_all [simdFpElemOk]
    refine cov_wrV C rd he (V := (simdFpElem q sz idx op (s.readVReg128 rd) (s.readVReg128 rn)
      (s.readVReg128 rm)).1) ?_
    intro i hi
    rw [lowQ_W]
    unfold simdFpElem
    simp only []
    rw [laneN_gen he]
    have hL := fun (r : BitVec 5) j (hj : j < 128 / (if sz then 64 else 32)) => rdL_V C r he hj
    revert hL hi he hq hidx
    cases sz <;> cases q <;> intro hidx he hq hi hL <;>
      simp only [Bool.false_eq_true, ite_false, Bool.true_or, Bool.false_or, ↓reduceIte, eq_self_iff_true] at hi hL hidx ⊢
    case true.false => exact absurd (hq rfl) (by decide)
    all_goals
      simp only [Nat.reduceDiv, decide_eq_true_eq] at hi hL hidx ⊢
      first
        | rw [if_pos hi]
        | (refine ite_congr ?_ (fun hin => ?_) (fun _ => rfl); · simp)
      rcases hop with rfl | rfl | rfl
      · simp (config := { decide := true }) only [ite_true, ite_false]
        refine fp2_lane C _ _ _ ?_ ?_ _ ?_ (hL _ _ ?_) (hL _ _ ?_) <;> first | decide | omega | (simp at *; omega)
      all_goals
        simp (config := { decide := true }) only [ite_true, ite_false]
        refine fp3_lane C _ _ _ ?_ _ ?_ (hL _ _ ?_) (hL _ _ ?_) (hL _ _ ?_) <;> first | decide | omega | (simp at *; omega)
  · trivial

theorem cov_simdThreeSame (C : Ctx ld ρ σ s p) (q u : Bool) (size : BitVec 2) (rm : BitVec 5)
    (opc : BitVec 5) (rn rd : BitVec 5) :
    Cov ρ (exec (.simdThreeSame q u size rm opc rn rd) s)
      (step1 ld p (.simdThreeSame q u size rm opc rn rd) σ) := by
  simp only [step1]
  split
  · rename_i h; exact cov_vFp3 C q u size rm opc rn rd h
  · exact cov_vThreeSameAll C q u size rm opc rn rd

/-! ## Vector `fabs`/`fneg` (`vFp1`): upstream's sign-bit operations lane by lane -/

theorem fp1_mask (j : Nat) : ((1#128 <<< 31) - 1#128).getLsbD j = decide (j < 31) := by
  rw [show (1#128 <<< 31) - 1#128 = BitVec.ofNat 128 (2 ^ 31 - 1) from by decide,
    BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h : j < 31 <;> simp [h] <;> omega

theorem fp1_sign (j : Nat) : (1#128 <<< 31).getLsbD j = decide (j = 31) := by
  rw [show (1#128 <<< 31) = BitVec.ofNat 128 (2 ^ 31) from by decide,
    BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  by_cases h : j = 31 <;> simp [h]; omega

theorem fp1_mask32 (j : Nat) : (BitVec.ofNat 32 (2 ^ 31 - 1)).getLsbD j = decide (j < 31) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h : j < 31 <;> simp [h] <;> omega

theorem fp1_sign32 (j : Nat) : (BitVec.ofNat 32 (2 ^ 31)).getLsbD j = decide (j = 31) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  by_cases h : j = 31 <;> simp [h]; omega

/-- The scalar `fabs` of a single (`fpAbs`) is the vector lane's: the sign bit cleared. -/
theorem fabs_lane (x : Word) :
    (evalFp1Op32 (BitVec.ofNat 6 1) (x.truncate 32)).zeroExtend 64 =
      BitVec.ofNat 64 (((x.zeroExtend 128) &&& ((1#128 <<< 31) - 1#128)).toNat % 2 ^ 32) := by
  have e : evalFp1Op32 (BitVec.ofNat 6 1) (x.truncate 32) =
      x.truncate 32 &&& BitVec.ofNat 32 (2 ^ 31 - 1) := rfl
  rw [e]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, fp1_mask32]
  simp only [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, BitVec.testBit_toNat, BitVec.getLsbD_and,
    BitVec.getLsbD_setWidth, fp1_mask]
  by_cases h1 : j < 31 <;> by_cases h2 : j < 32 <;> simp [h1, h2, hj] <;> omega

/-- The scalar `fneg` of a single (`fpNeg`) is the vector lane's: the sign bit flipped. -/
theorem fneg_lane (x : Word) :
    (evalFp1Op32 (BitVec.ofNat 6 2) (x.truncate 32)).zeroExtend 64 =
      BitVec.ofNat 64 (((x.zeroExtend 128) ^^^ (1#128 <<< 31)).toNat % 2 ^ 32) := by
  have e : evalFp1Op32 (BitVec.ofNat 6 2) (x.truncate 32) =
      x.truncate 32 ^^^ BitVec.ofNat 32 (2 ^ 31) := rfl
  rw [e]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, fp1_sign32]
  simp only [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, BitVec.testBit_toNat, BitVec.getLsbD_xor,
    BitVec.getLsbD_setWidth, fp1_sign]
  by_cases h1 : j = 31 <;> by_cases h2 : j < 32 <;> simp [h1, h2, hj] <;> omega

theorem exec_vfp1 (q u : Bool) (rn rd : BitVec 5) (s : Arm64.State) :
    exec (.simdTwoRegMisc q u 2#2 0b01111#5 rn rd) s =
      (s.writeVReg128 rd (mapSimdLanes q 32 (s.readVReg128 rn) fun a =>
        if u then a ^^^ (1#128 <<< 31) else a &&& ((1#128 <<< 31) - 1#128))).advancePC := by
  cases q <;> cases u <;> rfl

theorem cov_vFp1 (C : Ctx ld ρ σ s p) (q u : Bool) (rn rd : BitVec 5) :
    Cov ρ (exec (.simdTwoRegMisc q u 2#2 0b01111#5 rn rd) s)
      (.next { vFp1 σ q u rn rd with pc := some (p + 4) }) := by
  rw [exec_vfp1]
  unfold vFp1
  have he : okE 32 = true := rfl
  refine cov_wrV C rd he ?_
  intro i hi
  rw [lowQ_W, laneN_map he]
  have hL := rdL_V C rn he hi
  have hg : getSimdLane (s.readVReg128 rn) 32 i = (laneN (s.readVReg128 rn) 32 i).zeroExtend 128 := by
    apply BitVec.eq_of_toNat_eq
    rw [getSimdLane_laneN (by decide), BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans (laneN _ _ _).isLt (by decide))]
  have key : (Tm.uf (fpK 3 false (if u then 2 else 1)) (rdL σ rn.toNat 32 i) (.lit 0) (.lit 0)).W ρ =
      BitVec.ofNat 64 ((if u then getSimdLane (s.readVReg128 rn) 32 i ^^^ (1#128 <<< 31)
        else getSimdLane (s.readVReg128 rn) 32 i &&& ((1#128 <<< 31) - 1#128)).toNat % 2 ^ 32) := by
    rw [uf_W C, hL, hg]
    cases u
    · simp only [fpU, fpK_tag (show 3 < 16 by decide), fpK_dbl 3 (by decide), fpK_f 3 (by decide),
        Bool.false_eq_true, ite_false]
      exact fabs_lane _
    · simp only [fpU, fpK_tag (show 3 < 16 by decide), fpK_dbl 3 (by decide), fpK_f 3 (by decide),
        Bool.false_eq_true, ite_false, ite_true]
      exact fneg_lane _
  rw [key]
  have hi4 : i < 4 := hi
  cases q
  · by_cases h2 : i < 2 <;> simp [h2]
  · simp [hi4]

theorem cov_vFpCvt64 (C : Ctx ld ρ σ s p) (q u : Bool) (size : BitVec 2)
    (opc rn rd : BitVec 5) (h : simdFpCvt64Ok u size opc = true) :
    Cov ρ (exec (.simdTwoRegMisc q u size opc rn rd) s)
      (.next { vFpCvt64 σ q (opc == 0b10110#5) rn rd with pc := some (p + 4) }) := by
  have hex : exec (.simdTwoRegMisc q u size opc rn rd) s =
      ((s.writeVReg128 rd (simdFpCvt64 q (opc == 0b10110#5)
          (s.readVReg128 rd) (s.readVReg128 rn)).1).orFpsr
        (simdFpCvt64 q (opc == 0b10110#5) (s.readVReg128 rd) (s.readVReg128 rn)).2).advancePC := by
    simp only [NoCompiler.ISA.AArch64.exec, execInstWithSvc, h, ite_true]
  rw [hex]
  simp only [vFpCvt64]
  by_cases hn : (opc == 0b10110#5) = true
  · simp only [hn, ite_true, simdFpCvt64]
    refine cov_wrV C rd (e := 32) (by decide) ?_
    intro i hi
    rw [laneN_gen (by decide)]
    cases q
    · by_cases h2 : i < 2
      · have h64 := rdL_V C rn (e := 64) (by decide) h2
        simp [h2, show ¬ i ≥ 2 by omega, uf_W C, fpU, fpK, h64,
          getSimdLane_trunc64 (e := 64) (by decide)]
        rw [Nat.mod_eq_of_lt (BitVec.isLt _)]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
      · simp [h2, show i ≥ 2 by omega, Tm.W_lit]
    · by_cases h2 : i < 2
      · have h32 := rdL_V C rd (e := 32) (by decide) hi
        simp only [Bool.true_and, Bool.false_eq_true, Bool.false_and, ite_false,
          decide_eq_true h2, ite_true, h32]
        have hi' : i < 4 := hi
        rw [ite_eq_left hi', getSimdLane_laneN (e := 32) (by decide)]
        simp [laneN]
      · have h64 := rdL_V C rn (e := 64) (by decide) (i := i - 2) (by omega)
        simp [h2, hi, uf_W C, fpU, fpK, h64,
          getSimdLane_trunc64 (e := 64) (by decide)]
        rw [Nat.mod_eq_of_lt (BitVec.isLt _)]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
  · have hn' : (opc == 0b10110#5) = false := Bool.eq_false_iff.mpr hn
    simp only [hn', Bool.false_eq_true, ite_false, simdFpCvt64]
    refine cov_wrV C rd (e := 64) (by decide) ?_
    intro i hi
    have h32 := rdL_V C rn (e := 32) (by decide) (i := (if q then 2 else 0) + i)
      (by cases q <;> simp_all <;> omega)
    rw [laneN_gen (by decide)]
    simp [hi, uf_W C, fpU, fpK, h32, getSimdLane_trunc32]
    rw [Nat.mod_eq_of_lt (BitVec.isLt _)]
    simp

theorem cov_simdTwoRegMisc (C : Ctx ld ρ σ s p) (q u : Bool) (size : BitVec 2) (opc rn rd : BitVec 5) :
    Cov ρ (exec (.simdTwoRegMisc q u size opc rn rd) s)
      (step1 ld p (.simdTwoRegMisc q u size opc rn rd) σ) := by
  simp only [step1]
  split
  · rename_i h
    exact cov_vFpCvt64 C q u size opc rn rd h
  split
  · rename_i h
    have hs : size = 2#2 := by simp [vFp1Ok] at h; exact h.1
    have ho : opc = 0b01111#5 := by simp [vFp1Ok] at h; exact h.2
    subst hs ho
    exact cov_vFp1 C q u rn rd
  · exact cov_vTwoMiscAll C q u size opc rn rd

end

end NoCompiler.ISA.AArch64.Rel
