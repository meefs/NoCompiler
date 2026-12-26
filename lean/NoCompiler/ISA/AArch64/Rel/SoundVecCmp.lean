import NoCompiler.ISA.AArch64.Rel.SoundVecDiff
import NoCompiler.ISA.AArch64.Rel.SoundVecInterp

/-!
Vector `neg`, `cmle #0`, `not` (two-register miscellaneous) and `cmhi`, `cmhs` (three-same) on 8-,
16- or 32-bit lanes are upstream's.
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.Rel Arm64

section
variable {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}

theorem cov_sat_ok' {V : BitVec 128} {r : Res} (rd : BitVec 5)
    (h : Cov ρ ((s.writeVReg128 rd V).advancePC) r) (F : Option (BitVec 32)) :
    Cov ρ (applySimdSatResult s rd (.ok V) F) r := by
  cases F
  · exact h
  · exact h

/-- A one-lane loop's result written. -/
theorem cov_map (C : Ctx ld ρ σ s p) (rd : BitVec 5) {e : Nat} (he : okE e = true) (q : Bool)
    {f : Nat → Tm} {v : BitVec 128} {F : BitVec 128 → BitVec 128}
    (hf : ∀ i, i < 128 / e → (f i).W ρ = BitVec.ofNat 64 ((F (getSimdLane v e i)).toNat % 2 ^ e)) :
    Cov ρ ((s.writeVReg128 rd (mapSimdLanes q e v F)).advancePC)
      (.next { wrV σ rd.toNat e (lowQ q e f) with pc := some (p + 4) }) := by
  apply cov_wrV C rd he
  intro i hi
  rw [lowQ_W, laneN_map he]
  cases q
  · by_cases h : i < 64 / e
    · simp [h, hf i hi]
    · simp [h]
  · simp [hi, hf i hi]

theorem size_e3 {size : BitVec 2} (hs : size ≠ 3#2) :
    8 <<< size.toNat = 8 ∨ 8 <<< size.toNat = 16 ∨ 8 <<< size.toNat = 32 := by
  rcases bv2_cases size with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact absurd rfl hs

/-- A lane read: the word's number is the 128-bit lane's, below `2^e`. -/
theorem lane_nat (C : Ctx ld ρ σ s p) (r : BitVec 5) {e i : Nat} (he : okE e = true) (hi : i < 128 / e) :
    ((rdL σ r.toNat e i).W ρ).toNat = (getSimdLane (s.readVReg128 r) e i).toNat ∧
      (getSimdLane (s.readVReg128 r) e i).toNat < 2 ^ e := by
  rw [rdL_V C r he hi, getSimdLane_laneN (okE_le he)]
  exact ⟨rfl, laneN_lt _ (okE_le he) i⟩

/-- The compare result lane. -/
theorem cmp_lane {e : Nat} (he : e ≤ 64) (c : Bool) :
    BitVec.ofNat 64 ((if c then (1#128 <<< e) - 1#128 else 0#128).toNat % 2 ^ e) =
      if c then BitVec.ofNat 64 (2 ^ e - 1) else 0#64 := by
  cases c
  · simp
  · simp only [if_true]
    rw [show (1#128 <<< e) - 1#128 = lmask e from rfl, lmask_toNat (by omega),
      Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos e) (by decide))]

theorem cmpT_W (e : Nat) (c : Tm) :
    (cmpT e c).W ρ = if c.B ρ then BitVec.ofNat 64 (2 ^ e - 1) else 0#64 := by
  unfold cmpT; rw [tm_W_ite, Tm.W_lit, Tm.W_lit]; rfl

theorem iarg_of_sx {ρ : Env} {e : Nat} (he : okE e = true) {t : Tm} {V : Int}
    (h : IArg ρ e (sxT e t) V) : IArg ρ e t V := by
  unfold IArg at *
  rw [sxT_W ρ he] at h
  rw [← h]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj64 : j < 64 := by have := okE_le he; omega
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, hj, hj64, decide_true, Bool.true_and,
    if_true]

/-! ## Two-register miscellaneous -/

theorem exec_neg (q : Bool) (size : BitVec 2) (hs : size ≠ 3#2) (rn rd : BitVec 5) (s : Arm64.State) :
    exec (.simdTwoRegMisc q true size 0b01011#5 rn rd) s =
      applySimdSatResult s rd (evalSimdTwoRegMiscExt q true size 0b01011#5 (s.readVReg128 rd) (s.readVReg128 rn))
        (evalSimdTwoRegMiscExtSatFlags q true size 0b01011#5 (s.readVReg128 rd) (s.readVReg128 rn)) := by
  rcases bv2_cases size with rfl | rfl | rfl | rfl <;> cases q <;> first | rfl | exact absurd rfl hs

theorem eval_neg (q : Bool) (size : BitVec 2) (hs : size ≠ 3#2) (vd vn : BitVec 128) :
    evalSimdTwoRegMiscExt q true size 0b01011#5 vd vn =
      .ok (mapSimdLanes q (8 <<< size.toNat) vn fun a =>
        intToSimdLane (8 <<< size.toNat) (-(simdLaneSInt (8 <<< size.toNat) a))) := by
  rcases bv2_cases size with rfl | rfl | rfl | rfl <;> cases q <;> first | rfl | exact absurd rfl hs

theorem exec_cmle0 (q : Bool) (size : BitVec 2) (hs : size ≠ 3#2) (rn rd : BitVec 5) (s : Arm64.State) :
    exec (.simdTwoRegMisc q true size 0b01001#5 rn rd) s =
      (s.writeVReg128 rd (mapSimdLanes q (8 <<< size.toNat) (s.readVReg128 rn) fun a =>
        if a.getLsbD (8 <<< size.toNat - 1) || a == 0#128 then (1#128 <<< (8 <<< size.toNat)) - 1#128
        else 0#128)).advancePC := by
  rcases bv2_cases size with rfl | rfl | rfl | rfl <;> cases q <;> first | rfl | exact absurd rfl hs

theorem exec_not (q : Bool) (rn rd : BitVec 5) (s : Arm64.State) :
    exec (.simdTwoRegMisc q true 0#2 0b00101#5 rn rd) s =
      (s.writeVReg128 rd (tq q (~~~(s.readVReg128 rn)))).advancePC := by
  cases q <;> rfl

theorem ite_not_swap (b : Bool) (x y : Word) :
    (if b = true then x else y) = if (!b) = true then y else x := by
  cases b <;> rfl

/-- `cmle #0`'s lane: an `e`-bit lane `n` is signed `≤ 0` exactly when not `n - 1 <u 2^(e-1) - 1`. -/
theorem le0_cond {e : Nat} (he3 : e = 8 ∨ e = 16 ∨ e = 32) (W : Word) (A : BitVec 128)
    (hW : W.toNat = A.toNat) (hA : A.toNat < 2 ^ e) :
    (A.getLsbD (e - 1) || A == 0#128) = !((W - 1).ult (BitVec.ofNat 64 (2 ^ (e - 1) - 1))) := by
  have hz : (A == 0#128) = decide (A.toNat = 0) := by
    by_cases h : A.toNat = 0
    · have : A = 0#128 := BitVec.eq_of_toNat_eq (by simp [h])
      simp [this]
    · have : A ≠ 0#128 := fun h' => h (by simp [h'])
      simp [this, h]
  have hb : A.getLsbD (e - 1) = decide (A.toNat / 2 ^ (e - 1) % 2 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  rw [hz, hb, BitVec.ult]
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hW, h1]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  rcases he3 with rfl | rfl | rfl <;> simp only [Nat.reduceSub, Nat.reducePow] at hA ⊢ <;> omega

theorem cov_vTwoMiscCmp (C : Ctx ld ρ σ s p) (q u : Bool) (size : BitVec 2) (opc rn rd : BitVec 5)
    {σ' : Side} (hv : vTwoMiscCmp σ q u size opc rn rd = some σ') :
    Cov ρ (exec (.simdTwoRegMisc q u size opc rn rd) s) (.next { σ' with pc := some (p + 4) }) := by
  unfold vTwoMiscCmp at hv
  split at hv
  · cases hv
  rename_i hc
  have hs : size ≠ 3#2 := fun h => hc (.inl h)
  have hu : u = true := by cases u; exact absurd (.inr rfl) hc; rfl
  subst hu
  have he := okE_size size
  have he3 := size_e3 hs
  simp only [] at hv
  split at hv
  · rename_i ho; subst ho
    simp only [Option.some.injEq] at hv; subst hv
    rw [exec_neg q size hs, eval_neg q size hs]
    apply cov_sat_ok'
    apply cov_map C rd he q
    intro i hi
    have hA := iarg_lane C rn false he (okE_le he) hi (w := 8 <<< size.toNat) (v := s.readVReg128 rn)
      (k := i) rfl
    simp only [Bool.false_eq_true, if_false] at hA
    have hA' := iarg_of_sx he hA
    have h0 : IArg ρ (8 <<< size.toNat) (.lit 0) 0 := by
      unfold IArg; simp [Tm.W_lit]
    have hS := (iarg_rop (okE_le he) h0 hA').2.1
    rw [iarg_mskT (okE_le he) hS]
    simp [nV]
  split at hv
  · rename_i ho0 ho; subst ho
    simp only [Option.some.injEq] at hv; subst hv
    rw [exec_cmle0 q size hs]
    apply cov_map C rd he q
    intro i hi
    obtain ⟨hn, hlt⟩ := lane_nat C rn he hi
    rw [cmp_lane (okE_le he), le0_cond he3 _ _ hn hlt]
    unfold le0T
    rw [tm_W_ite, Tm.B_br]
    simp only [evalBr, Tm.W_rop, evalR, Tm.W_lit]
    exact ite_not_swap _ _ _
  split at hv
  · rename_i ho0 ho1 ho; obtain ⟨rfl, rfl⟩ := ho
    simp only [Option.some.injEq] at hv; subst hv
    rw [exec_not q rn rd s]
    exact cov_tq C rd (by decide) q fun i hi => laneN_not_W ρ (by decide) hi (rdL_V C rn (by decide) hi)
  · cases hv

/-! ## Three-same unsigned compares -/

theorem exec_cmpu (q : Bool) (size : BitVec 2) (hs : size ≠ 3#2) (opc rm rn rd : BitVec 5)
    (ho : opc = 0b00110#5 ∨ opc = 0b00111#5) (s : Arm64.State) :
    exec (.simdThreeSame q true size rm opc rn rd) s =
      (s.writeVReg128 rd (zipSimdLanes q (8 <<< size.toNat) (s.readVReg128 rn) (s.readVReg128 rm)
        fun a b => if (if opc = 0b00110#5 then BitVec.ult b a else BitVec.ule b a)
          then (1#128 <<< (8 <<< size.toNat)) - 1#128 else 0#128)).advancePC := by
  rcases ho with rfl | rfl <;>
  rcases bv2_cases size with rfl | rfl | rfl | rfl <;> cases q <;> first | rfl | exact absurd rfl hs

theorem cov_vCmpReg (C : Ctx ld ρ σ s p) (q u : Bool) (size : BitVec 2) (rm opc rn rd : BitVec 5)
    {σ' : Side} (hv : vCmpReg σ q u size rm opc rn rd = some σ') :
    Cov ρ (exec (.simdThreeSame q u size rm opc rn rd) s) (.next { σ' with pc := some (p + 4) }) := by
  unfold vCmpReg at hv
  split at hv
  · rename_i hc
    obtain ⟨rfl, hs, ho⟩ := hc
    simp only [Option.some.injEq] at hv; subst hv
    have he := okE_size size
    rw [exec_cmpu q size hs opc rm rn rd ho]
    apply cov_zip C rd he q
    intro i hi _
    obtain ⟨hn, hnl⟩ := lane_nat C rn he hi
    obtain ⟨hm, hml⟩ := lane_nat C rm he hi
    rw [cmp_lane (okE_le he), cmpT_W]
    by_cases h6 : opc = 0b00110#5
    · simp only [h6, if_true, Tm.B_br, evalBr, BitVec.ult, hn, hm]
    · simp only [h6, if_false, Tm.B_br, evalBr, BitVec.ult, BitVec.ule, hn, hm]
      cases h : decide ((getSimdLane (s.readVReg128 rn) (8 <<< size.toNat) i).toNat <
        (getSimdLane (s.readVReg128 rm) (8 <<< size.toNat) i).toNat) <;> simp_all <;> omega
  · cases hv

end

end NoCompiler.ISA.AArch64.Rel
