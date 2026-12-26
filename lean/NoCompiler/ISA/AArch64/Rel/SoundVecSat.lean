import NoCompiler.ISA.AArch64.Rel.SoundVecDot
import NoCompiler.ISA.AArch64.Rel.SoundFp
import NoCompiler.ISA.AArch64.Rel.SoundVecInterp
import NoCompiler.ISA.AArch64.Rel.SoundVecAcross
import NoCompiler.ISA.AArch64.Rel.SoundVecShl
import NoCompiler.ISA.AArch64.Rel.SoundVecCmp

/-!
Saturating and narrowing vector lanes (VecExec.lean, "Saturating and narrowing lanes"): each lane
is the interpreted function `vlaneU` of the operand lanes, upstream's lane function itself, so a
lane's soundness is reading it off upstream's lane loop. The narrowing loop (`narrowSimdLanes`)
read lane by lane (`laneN_narrow`), the instructions' evaluations (`exec_*`), and the classes'
coverage, with `vImmShift` and `vThreeSame` first (`cov_simdImmShift`, `cov_simdThreeSame`,
`cov_simdTwoRegMisc`).
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.Rel Arm64

/-! ## Lanes as 128-bit values -/

theorem getSimdLane_zext {e : Nat} (he : e ≤ 64) (v : BitVec 128) (i : Nat) :
    getSimdLane v e i = (laneN v e i).zeroExtend 128 := by
  apply BitVec.eq_of_toNat_eq
  rw [getSimdLane_laneN he, BitVec.toNat_setWidth]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (laneN v e i).isLt (by decide))).symm

theorem ofNat_mod_getLsbD (X : BitVec 128) (e j : Nat) :
    (BitVec.ofNat 64 (X.toNat % 2 ^ e)).getLsbD j = (decide (j < 64) && decide (j < e) && X.getLsbD j) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow]
  simp [BitVec.getLsbD, Bool.and_assoc]

/-! ## The narrowing loop -/

/-- Upstream's narrowing loop over `n` lanes of the 64-bit result. -/
def nfold (e : Nat) (g : Nat → BitVec 128) (n : Nat) : BitVec 64 :=
  (List.range' 0 n).foldl
    (fun acc k => acc ||| ((((g k).truncate 64) &&& ((1#64 <<< e) - 1#64)) <<< (k * e))) 0#64

theorem narrow_eq (q : Bool) (e : Nat) (vd vn : BitVec 128) (g : BitVec 128 → BitVec 128) :
    narrowSimdLanes q e vd vn g =
      if q then nfold e (fun k => g (getSimdLane vn (2 * e) k)) (64 / e) ++ vd.truncate 64
      else (nfold e (fun k => g (getSimdLane vn (2 * e) k)) (64 / e)).zeroExtend 128 := by
  unfold narrowSimdLanes nfold
  simp [List.range_eq_range']

theorem m64_getLsbD {e : Nat} (he : e < 64) (j : Nat) :
    ((1#64 <<< e) - 1#64).getLsbD j = decide (j < e) := by
  have h1 : (1#64 <<< e).toNat = 2 ^ e := by
    rw [BitVec.toNat_shiftLeft]
    simp only [BitVec.toNat_ofNat, Nat.one_mod_two_pow (show 0 < 64 by omega), Nat.shiftLeft_eq,
      Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) he)
  have hp : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have h2 : ((1#64 <<< e) - 1#64).toNat = 2 ^ e - 1 := by
    rw [BitVec.toNat_sub, h1]
    simp only [BitVec.toNat_ofNat]
    have : 2 ^ e < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) he
    rw [show (2 ^ 64 - 1 % 2 ^ 64 + 2 ^ e) = 2 ^ 64 + (2 ^ e - 1) by
      rw [Nat.one_mod_two_pow (by omega)]; omega]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.getLsbD, h2, Nat.testBit_two_pow_sub_one]

theorem nfold_getLsbD {e : Nat} (he : 0 < e) (he' : e < 64) (g : Nat → BitVec 128) (n b : Nat) :
    (nfold e g n).getLsbD b = (decide (b < 64) && decide (b < n * e) && (g (b / e)).getLsbD (b % e)) := by
  induction n with
  | zero => simp [nfold]
  | succ n ih =>
    unfold nfold at ih ⊢
    rw [List.range'_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or, ih,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, m64_getLsbD he', BitVec.getLsbD_setWidth]
    have hs : (n + 1) * e = n * e + e := by rw [Nat.add_mul, Nat.one_mul]
    by_cases h1 : b < n * e
    · have : b < (n + 1) * e := by omega
      simp [h1, this]
    · by_cases h2 : b < (n + 1) * e
      · have hd : b / e = n := Nat.div_eq_of_lt_le (by omega) h2
        have hm : b % e = b - n * e := by
          rw [Nat.mod_eq_sub_mul_div, hd, Nat.mul_comm]
        have : b - n * e < e := by omega
        have : b - n * e < 64 := by omega
        have : b < n * e + e := by omega
        simp [hd, hm, *]
      · have : ¬ b - n * e < e := by omega
        simp [h1, h2, this]

theorem narrowE_cases {e : Nat} (he : e = 8 ∨ e = 16 ∨ e = 32) :
    okE e = true ∧ okE (2 * e) = true ∧ 64 / e * e = 64 ∧ 0 < e ∧ e < 64 := by
  rcases he with rfl | rfl | rfl <;> decide

/-- Lane `i` of a narrowing result. -/
theorem laneN_narrow {e : Nat} (he : e = 8 ∨ e = 16 ∨ e = 32) (q : Bool) (vd vn : BitVec 128)
    (g : BitVec 128 → BitVec 128) {i : Nat} (hi : i < 128 / e) :
    laneN (narrowSimdLanes q e vd vn g) e i =
      if q then (if i < 64 / e then laneN vd e i
        else BitVec.ofNat 64 ((g (getSimdLane vn (2 * e) (i - 64 / e))).toNat % 2 ^ e))
      else (if i < 64 / e then BitVec.ofNat 64 ((g (getSimdLane vn (2 * e) i)).toNat % 2 ^ e) else 0) := by
  obtain ⟨_, _, h64, hpos, hlt⟩ := narrowE_cases he
  have hdiv : ∀ j, j < e → ∀ k, (j + e * k) / e = k := fun j hj k => by
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hmod : ∀ j, j < e → ∀ k, (j + e * k) % e = j := fun j hj k => by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  rw [narrow_eq]
  apply laneN_ext
  intro j hj
  by_cases hje : j < e
  · cases q
    · simp only [Bool.false_eq_true, ite_false]
      split
      · rename_i hi'
        have hk : j + e * i < 64 / e * e := by
          have : (i + 1) * e ≤ 64 / e * e := Nat.mul_le_mul_right e hi'
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm i] at this; omega
        rw [ofNat_mod_getLsbD, BitVec.getLsbD_setWidth, nfold_getLsbD hpos hlt, hdiv j hje, hmod j hje]
        simp [hj, hje, hk, show j + e * i < 64 by omega, show j + e * i < 128 by omega]
      · rename_i hi'
        have hk : ¬ j + e * i < 64 := by
          have : 64 / e * e ≤ i * e := Nat.mul_le_mul_right e (by omega)
          rw [Nat.mul_comm i] at this; omega
        rw [BitVec.getLsbD_setWidth, nfold_getLsbD hpos hlt]
        simp [hk]
    · simp only [ite_true]
      have hk128 : j + e * i < 128 := by
        have : (i + 1) * e ≤ 128 / e * e := Nat.mul_le_mul_right e hi
        have h128 : 128 / e * e = 128 := by rcases he with rfl | rfl | rfl <;> rfl
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm i] at this; omega
      rw [BitVec.getLsbD_append]
      split
      · rename_i hi'
        have hk : j + e * i < 64 := by
          have : (i + 1) * e ≤ 64 / e * e := Nat.mul_le_mul_right e hi'
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm i] at this; omega
        rw [laneN_getLsbD' _ _ _ _ hj]
        simp [hk, hje]
      · rename_i hi'
        have hk : ¬ j + e * i < 64 := by
          have : 64 / e * e ≤ i * e := Nat.mul_le_mul_right e (by omega)
          rw [Nat.mul_comm i] at this; omega
        have hsub : j + e * i - 64 = j + e * (i - 64 / e) := by
          rw [Nat.mul_sub, Nat.mul_comm e (64 / e), h64]
          have : 64 ≤ e * i := by
            have : 64 / e * e ≤ i * e := Nat.mul_le_mul_right e (by omega)
            rw [Nat.mul_comm i] at this; omega
          omega
        have hk2 : j + e * (i - 64 / e) < 64 / e * e := by omega
        rw [ofNat_mod_getLsbD, if_neg hk, hsub, nfold_getLsbD hpos hlt, hdiv j hje, hmod j hje]
        simp [hj, hje, hk2, show j + e * (i - 64 / e) < 64 by omega]
  · rw [show (decide (j < e) && _) = false by simp [hje]]
    cases q
    · simp only [Bool.false_eq_true, ite_false]
      split
      · rw [ofNat_mod_getLsbD]; simp [hje]
      · simp
    · simp only [ite_true]
      split
      · rw [laneN_getLsbD' _ _ _ _ hj]; simp [hje]
      · rw [ofNat_mod_getLsbD]; simp [hje]

/-! ## Narrowing shifts by an immediate -/

theorem shE_narrow (immh : BitVec 4) (immb : BitVec 3) (h0 : immh ≠ 0#4) (h3 : immh.getLsbD 3 = false) :
    shE immh immb = 8 ∨ shE immh immb = 16 ∨ shE immh immb = 32 := by
  have hne : immh.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
  have h8 : immh.toNat < 8 :=
    (show ∀ x : BitVec 4, x.getLsbD 3 = false → x.toNat < 8 by decide) immh h3
  have := immb.isLt
  have happ := toNat_app immh immb
  simp only [Nat.reducePow] at happ
  unfold shE
  rw [happ]
  split <;> (try split) <;> (try split) <;> omega

/-- Upstream's narrowing-shift lane function (`opc` `1000r` / `1001r`). -/
def shG (op : Bool) (opc : BitVec 5) (e sh : Nat) : BitVec 128 → BitVec 128 :=
  if opc = 0b10000#5 ∨ opc = 0b10001#5 then fun wide =>
    if !op then intToSimdLane e (aslRShr (simdLaneUInt (2 * e) wide) sh (opc.getLsbD 0))
    else aslUnsignedSat e (aslRShr (simdLaneSInt (2 * e) wide) sh (opc.getLsbD 0))
  else fun wide =>
    aslSat e (aslRShr (if op then simdLaneUInt (2 * e) wide else simdLaneSInt (2 * e) wide) sh
      (opc.getLsbD 0)) op

theorem exec_narrowShift0 (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc rn rd : BitVec 5)
    (s : Arm64.State) (h0 : immh ≠ 0#4)
    (ho : opc = 0b10000#5 ∨ opc = 0b10001#5 ∨ opc = 0b10010#5 ∨ opc = 0b10011#5) :
    exec (.simdImmShift q op immh immb opc rn rd) s =
      applySimdSatResult s rd (evalSimdImmShiftNonZeroExt q op immh immb opc (s.readVReg128 rd) (s.readVReg128 rn))
        (evalSimdImmShiftNonZeroExtSatFlags q op immh immb opc (s.readVReg128 rn)) := by
  have h0' : (immh == 0#4) = false := by simpa using h0
  unfold NoCompiler.ISA.AArch64.exec execInstWithSvc
  rcases ho with rfl | rfl | rfl | rfl <;> cases op <;> simp [h0']

theorem eval_narrowShift (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc : BitVec 5)
    (vd vn : BitVec 128) (h3 : immh.getLsbD 3 = false)
    (ho : opc = 0b10000#5 ∨ opc = 0b10001#5 ∨ opc = 0b10010#5 ∨ opc = 0b10011#5) :
    evalSimdImmShiftNonZeroExt q op immh immb opc vd vn =
      .ok (narrowSimdLanes q (shE immh immb) vd vn
        (shG op opc (shE immh immb) (2 * shE immh immb - (immh ++ immb).toNat))) := by
  have h3' : immh[3] = false := by simpa using h3
  unfold evalSimdImmShiftNonZeroExt
  rcases ho with rfl | rfl | rfl | rfl <;> cases op <;> simp [h3', shG, shE]

/-! ## Three-same saturating arithmetic and min/max -/

/-- Upstream's lane function of `sqadd`/`uqadd` (`00001`), `sqsub`/`uqsub` (`00101`), `smax`/`umax`
    (`01100`), `smin`/`umin` (`01101`). -/
def satF (u : Bool) (opc : BitVec 5) (e : Nat) : BitVec 128 → BitVec 128 → BitVec 128 :=
  if opc = 0b00001#5 ∨ opc = 0b00101#5 then fun a b =>
    let v1 := if u then simdLaneUInt e a else simdLaneSInt e a
    let v2 := if u then simdLaneUInt e b else simdLaneSInt e b
    aslSat e (if opc = 0b00101#5 then v1 - v2 else v1 + v2) u
  else fun a b =>
    let v1 := if u then simdLaneUInt e a else simdLaneSInt e a
    let v2 := if u then simdLaneUInt e b else simdLaneSInt e b
    intToSimdLane e (if opc = 0b01100#5 then max v1 v2 else min v1 v2)

theorem exec_sat0 (q u : Bool) (size : BitVec 2) (opc rm rn rd : BitVec 5) (s : Arm64.State)
    (ho : opc = 0b00001#5 ∨ opc = 0b00101#5 ∨ opc = 0b01100#5 ∨ opc = 0b01101#5) :
    exec (.simdThreeSame q u size rm opc rn rd) s =
      applySimdSatResult s rd (evalSimdThreeSameExt q u size opc (s.readVReg128 rd) (s.readVReg128 rn)
        (s.readVReg128 rm))
        (evalSimdThreeSameExtSatFlags q u size opc (s.readVReg128 rd) (s.readVReg128 rn)
          (s.readVReg128 rm)) := by
  rcases bv2_cases size with rfl | rfl | rfl | rfl <;>
    rcases ho with rfl | rfl | rfl | rfl <;> cases q <;> cases u <;> rfl

theorem eval_sat (q u : Bool) (size : BitVec 2) (opc : BitVec 5) (vd vn vm : BitVec 128)
    (ho : ((opc = 0b00001#5 ∨ opc = 0b00101#5) ∧ ¬ (size = 3#2 ∧ q = false)) ∨
      ((opc = 0b01100#5 ∨ opc = 0b01101#5) ∧ size ≠ 3#2)) :
    evalSimdThreeSameExt q u size opc vd vn vm =
      .ok (zipSimdLanes q (8 <<< size.toNat) vn vm (satF u opc (8 <<< size.toNat))) := by
  rcases bv2_cases size with rfl | rfl | rfl | rfl <;> cases q <;> cases u <;>
    rcases ho with ⟨rfl | rfl, h⟩ | ⟨rfl | rfl, h⟩ <;> first | rfl | (exfalso; simp_all)

/-! ## Across-lanes minimum and maximum -/

/-- Upstream's `smaxv`/`umaxv`/`sminv`/`uminv` loop over the lanes `k`, …, `n - 1` from `start`. -/
def accB (isMin u : Bool) (e : Nat) (vn start : BitVec 128) (k n : Nat) : BitVec 128 :=
  (List.range' k (n - k)).foldl (fun cur i => bestStep isMin u e cur (getSimdLane vn e i)) start

theorem forIn_ite_foldl (l : List Nat) (init : BitVec 128) (c : Nat → BitVec 128 → Bool)
    (g : Nat → BitVec 128) :
    (forIn (m := Id) l init fun i x => if c i x = true then pure (ForInStep.yield (g i))
      else pure (ForInStep.yield x)).run = l.foldl (fun x i => if c i x = true then g i else x) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forIn_cons, List.foldl_cons]
    split <;> exact ih _

theorem exec_minmaxv (s : Arm64.State) (q u : Bool) (size : BitVec 2) (opc rn rd : BitVec 5)
    (hs : ¬ (size = 3#2 ∨ (size = 2#2 ∧ q = false))) (ho : opc = 0b01010#5 ∨ opc = 0b11010#5) :
    exec (.simdAcrossLanes q u size opc rn rd) s =
      (s.writeVReg128 rd (if u ∧ decide (opc = 0b11010#5) = false then
        accB false true (8 <<< size.toNat) (s.readVReg128 rn) 0#128 0 ((if q then 128 else 64) / (8 <<< size.toNat))
      else accB (decide (opc = 0b11010#5)) u (8 <<< size.toNat) (s.readVReg128 rn)
        (getSimdLane (s.readVReg128 rn) (8 <<< size.toNat) 0) 1
        ((if q then 128 else 64) / (8 <<< size.toNat)))).advancePC := by
  rcases bv2_cases size with rfl | rfl | rfl | rfl <;> cases q <;> simp at hs <;>
    rcases ho with rfl | rfl <;> cases u <;>
    simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.size, accB, bestStep, getSimdLane, lmask] <;>
    rw [forIn_ite_foldl]

theorem and_lmask_of_lt {e : Nat} (he : e < 128) {R : BitVec 128} (h : R.toNat < 2 ^ e) :
    R &&& lmask e = R := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, lmask_toNat he, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

theorem bestStep_lt {e : Nat} (isMin u : Bool) {A B : BitVec 128} (hA : A.toNat < 2 ^ e)
    (hB : B.toNat < 2 ^ e) : (bestStep isMin u e A B).toNat < 2 ^ e := by
  have : bestStep isMin u e A B = A ∨ bestStep isMin u e A B = B := by
    unfold bestStep; dsimp only; repeat' split
    all_goals simp
  rcases this with h | h <;> rw [h] <;> assumption

section
variable {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}

/-- A narrowing result written (with or without saturation flags). -/
theorem cov_narrow (C : Ctx ld ρ σ s p) (q : Bool) {e : Nat} (he : e = 8 ∨ e = 16 ∨ e = 32)
    (rn rd : BitVec 5) (g : Tm → Tm) (G : BitVec 128 → BitVec 128)
    (hg : ∀ (t : Tm) (W : Word), t.W ρ = W →
      (g t).W ρ = BitVec.ofNat 64 ((G (W.zeroExtend 128)).toNat % 2 ^ e))
    (F : Option (BitVec 32)) :
    Cov ρ (applySimdSatResult s rd (.ok (narrowSimdLanes q e (s.readVReg128 rd) (s.readVReg128 rn) G)) F)
      (.next { narrowV σ q e rn.toNat rd.toNat g with pc := some (p + 4) }) := by
  obtain ⟨hok, hok2, h64, hpos, hlt⟩ := narrowE_cases he
  have h2e : 2 * e ≤ 64 := by omega
  have hc : Cov ρ ((s.writeVReg128 rd (narrowSimdLanes q e (s.readVReg128 rd) (s.readVReg128 rn) G)).advancePC)
      (.next { narrowV σ q e rn.toNat rd.toNat g with pc := some (p + 4) }) := by
    apply cov_wrV C rd hok
    intro i hi
    rw [laneN_narrow he q _ _ G hi]
    cases q
    · simp only [Bool.false_eq_true, ite_false]
      split
      · rename_i hi'
        have hw : i < 128 / (2 * e) := by rcases he with rfl | rfl | rfl <;> omega
        rw [hg _ _ (rdL_V C rn hok2 hw), getSimdLane_zext h2e]
      · exact Tm.W_lit _ _
    · simp only [ite_true]
      split
      · exact rdL_V C rd hok hi
      · rename_i hi'
        have hw : i - 64 / e < 128 / (2 * e) := by rcases he with rfl | rfl | rfl <;> omega
        rw [hg _ _ (rdL_V C rn hok2 hw), getSimdLane_zext h2e]
  cases F
  · exact hc
  · exact hc

theorem vlaneT_W (C : Ctx ld ρ σ s p) {op size : Nat} (sh : Nat) (ho : op < 32) (hs : size < 4)
    (a b : Tm) :
    (vlaneT op size sh a b).W ρ = BitVec.ofNat 64 ((vlaneR op (8 <<< size) sh ((a.W ρ).zeroExtend 128)
      ((b.W ρ).zeroExtend 128)).toNat % 2 ^ (8 <<< size)) := by
  unfold vlaneT
  cases hM : vlaneMM op size a b with
  | some t => exact vlaneMM_W ρ sh hs hM
  | none =>
  simp only
  cases hI : vlaneI op size sh a with
  | some t =>
    simp only [Option.getD_some]
    unfold vlaneI at hI
    split at hI
    · rename_i hc
      have h0 : aslRShr (simdLaneUInt (2 * (8 <<< size)) ((a.W ρ).zeroExtend 128)) 0 false =
          simdLaneUInt (2 * (8 <<< size)) ((a.W ρ).zeroExtend 128) := by simp [aslRShr]
      split at hI
      · rename_i h1; subst h1; cases hI
        rw [satNarrowT_W ρ hc.1 (by omega), h0]; rfl
      split at hI
      · rename_i _ h9; subst h9; cases hI
        rw [satNarrowT_W ρ hc.1 hc.2]; rfl
      split at hI
      · rename_i _ _ h10; subst h10; cases hI
        rw [satNarrowT_W ρ hc.1 hc.2]; rfl
      · cases hI
    · cases hI
  | none =>
    simp only [Option.getD_none]
    unfold vlaneK
    rw [uf_W C]
    simp only [fpU, show (9 + 32 * (op + 32 * size + 128 * sh)) % 16 = 9 by omega,
      show (9 + 32 * (op + 32 * size + 128 * sh)) / 32 = op + 32 * size + 128 * sh by omega, vlaneU,
      show (op + 32 * size + 128 * sh) / 32 % 4 = size by omega,
      show (op + 32 * size + 128 * sh) % 32 = op by omega,
      show (op + 32 * size + 128 * sh) / 128 = sh by omega]

/-! ## Two registers, miscellaneous: `xtn`, `sqxtun`, `sqxtn`, `uqxtn` -/

/-- Upstream's narrowing lane function of `opc` `10010` / `10100`. -/
def miscG (u : Bool) (e : Nat) (opc : BitVec 5) : BitVec 128 → BitVec 128 :=
  if opc = 0b10010#5 then fun wide => if !u then wide else aslUnsignedSat e (simdLaneSInt (2 * e) wide)
  else fun wide => if !u then aslSignedSat e (simdLaneSInt (2 * e) wide)
    else aslUnsignedSat e (simdLaneUInt (2 * e) wide)

theorem exec_twoMisc0 (q u : Bool) (size : BitVec 2) (opc rn rd : BitVec 5) (s : Arm64.State)
    (ho : opc = 0b10010#5 ∨ opc = 0b10100#5) :
    exec (.simdTwoRegMisc q u size opc rn rd) s =
      applySimdSatResult s rd (evalSimdTwoRegMiscExt q u size opc (s.readVReg128 rd) (s.readVReg128 rn))
        (evalSimdTwoRegMiscExtSatFlags q u size opc (s.readVReg128 rd) (s.readVReg128 rn)) := by
  rcases ho with rfl | rfl <;> cases u <;> rfl

theorem eval_twoMisc (q u : Bool) (size : BitVec 2) (opc : BitVec 5) (vd vn : BitVec 128)
    (hs : size ≠ 3#2) (ho : opc = 0b10010#5 ∨ opc = 0b10100#5) :
    evalSimdTwoRegMiscExt q u size opc vd vn =
      .ok (narrowSimdLanes q (8 <<< size.toNat) vd vn (miscG u (8 <<< size.toNat) opc)) := by
  rcases bv2_cases size with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hs
    | (rcases ho with rfl | rfl <;> cases q <;> cases u <;> rfl)

theorem narrowE_size {size : BitVec 2} (hs : size ≠ 3#2) :
    8 <<< size.toNat = 8 ∨ 8 <<< size.toNat = 16 ∨ 8 <<< size.toNat = 32 := by
  rcases bv2_cases size with rfl | rfl | rfl | rfl
  all_goals first | exact absurd rfl hs | decide

theorem zext_toNat_mod (W : Word) (e : Nat) :
    BitVec.ofNat 64 ((W.zeroExtend 128).toNat % 2 ^ e) = BitVec.ofNat 64 (W.toNat % 2 ^ e) := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le W.isLt (by decide))]

/-- A lane function term against upstream's lane function. -/
theorem vlane_hg (C : Ctx ld ρ σ s p) {op size : Nat} (sh : Nat) (ho : op < 32) (hs : size < 4)
    (G : BitVec 128 → BitVec 128) (hG : ∀ A, vlaneR op (8 <<< size) sh A 0 = G A) :
    ∀ (t : Tm) (W : Word), t.W ρ = W →
      (vlaneT op size sh t (.lit 0)).W ρ = BitVec.ofNat 64 ((G (W.zeroExtend 128)).toNat % 2 ^ (8 <<< size)) := by
  intro t W ht
  rw [vlaneT_W C sh ho hs, ht, Tm.W_lit, ← hG]
  rfl

theorem cov_vTwoMisc (C : Ctx ld ρ σ s p) (q u : Bool) (size : BitVec 2) (opc rn rd : BitVec 5)
    {σ' : Side} (hv : vTwoMisc σ q u size opc rn rd = some σ') :
    Cov ρ (exec (.simdTwoRegMisc q u size opc rn rd) s) (.next { σ' with pc := some (p + 4) }) := by
  unfold vTwoMisc at hv
  split at hv
  · cases hv
  rename_i hs
  have he := narrowE_size hs
  have hsz : size.toNat < 4 := size.isLt
  by_cases ho : opc = 0b10010#5 ∨ opc = 0b10100#5
  · rw [exec_twoMisc0 q u size opc rn rd s ho, eval_twoMisc q u size opc _ _ hs ho]
    rcases ho with rfl | rfl
    · cases u
      · simp only [if_true, Bool.false_eq_true, ite_false, Option.some.injEq] at hv
        subst hv
        apply cov_narrow C q he rn rd _ _ ?_ _
        intro t W ht
        rw [mskT_W ρ (by rcases he with h | h | h <;> omega) t, ht]
        simp only [miscG, if_true, Bool.not_false, ite_true]
        rw [zext_toNat_mod]
      · simp only [if_true, ite_true, Option.some.injEq] at hv
        subst hv
        exact cov_narrow C q he rn rd _ _ (vlane_hg C 0 (by decide) hsz _ fun A => by simp [vlaneR, miscG]) _
    · simp (config := { decide := true }) only [if_true, if_false, Option.some.injEq] at hv
      subst hv
      cases u
      · exact cov_narrow C q he rn rd _ _ (vlane_hg C 0 (by decide) hsz _ fun A => by simp [vlaneR, miscG]) _
      · exact cov_narrow C q he rn rd _ _ (vlane_hg C 0 (by decide) hsz _ fun A => by simp [vlaneR, miscG]) _
  · simp only [not_or] at ho
    simp only [ho.1, ho.2, if_false] at hv
    cases hv

theorem cov_sat_ok {V : BitVec 128} {r : Res} (rd : BitVec 5)
    (h : Cov ρ ((s.writeVReg128 rd V).advancePC) r) (F : Option (BitVec 32)) :
    Cov ρ (applySimdSatResult s rd (.ok V) F) r := by
  cases F
  · exact h
  · exact h

/-! ## Pairwise long adds: `saddlp`, `uaddlp`, `sadalp`, `uadalp` -/

/-- Upstream's result lane `i`: `vn`'s lanes `2i` and `2i+1` summed, plus `vd`'s lane when `acc`. -/
def pairV (acc u : Bool) (e : Nat) (vd vn : BitVec 128) (i : Nat) : Int :=
  if acc then nV true (2 * e) vd i + (nV u e vn (2 * i) + nV u e vn (2 * i + 1))
  else nV u e vn (2 * i) + nV u e vn (2 * i + 1)

theorem eval_pairLong (q u : Bool) (size : BitVec 2) (opc : BitVec 5) (vd vn : BitVec 128)
    (hs : size ≠ 3#2) (ho : opc = 0b00010#5 ∨ opc = 0b00110#5) :
    evalSimdTwoRegMiscExt q u size opc vd vn =
      .ok ((List.range ((if q then 128 else 64) / (2 * (8 <<< size.toNat)))).foldl (fun acc i => acc |||
        (intToSimdLane (2 * (8 <<< size.toNat)) (pairV (decide (opc = 0b00110#5)) u (8 <<< size.toNat) vd vn i)
          <<< (i * (2 * (8 <<< size.toNat))))) 0#128) := by
  have hw : 2 * (8 <<< size.toNat) < 128 := by
    rcases bv2_cases size with rfl | rfl | rfl | rfl <;> simp_all
  have h1 : (!u && opc == 0b00001#5 && size == 0b00#2) = false := by rcases ho with rfl | rfl <;> simp
  have h2 : ((opc == 0b00010#5 || opc == 0b00110#5) && size != 0b11#2) = true := by
    rcases ho with rfl | rfl <;> simp [hs]
  simp only [evalSimdTwoRegMiscExt, h1, h2, Bool.false_eq_true, if_false, if_true]
  congr 1
  congr 1
  funext acc i
  congr 1
  congr 1
  rcases ho with rfl | rfl
  · cases u <;> simp (config := { decide := true }) only [pairV, nV, ite_true, ite_false]
  · cases u <;> simp (config := { decide := true }) only [pairV, nV, ite_true, ite_false] <;>
      exact acc_lane hw _ _

theorem cov_vPairLong (C : Ctx ld ρ σ s p) (q u : Bool) (size : BitVec 2) (opc rn rd : BitVec 5)
    {σ' : Side} (hv : vPairLong σ q u size opc rn rd = some σ') :
    Cov ρ (exec (.simdTwoRegMisc q u size opc rn rd) s) (.next { σ' with pc := some (p + 4) }) := by
  unfold vPairLong at hv
  split at hv
  · cases hv
  rename_i hc
  have hs : size ≠ 3#2 := fun h => hc (.inl h)
  have ho : opc = 0b00010#5 ∨ opc = 0b00110#5 := Classical.byContradiction fun h => hc (.inr h)
  simp only [Option.some.injEq] at hv
  subst hv
  have hex : exec (.simdTwoRegMisc q u size opc rn rd) s =
      applySimdSatResult s rd (evalSimdTwoRegMiscExt q u size opc (s.readVReg128 rd) (s.readVReg128 rn))
        (evalSimdTwoRegMiscExtSatFlags q u size opc (s.readVReg128 rd) (s.readVReg128 rn)) := by
    rcases ho with rfl | rfl <;> cases u <;> rfl
  rw [hex, eval_pairLong q u size opc _ _ hs ho]
  apply cov_sat_ok
  have he := okE_size size
  have he3 : 8 <<< size.toNat ≤ 32 := by
    rcases bv2_cases size with rfl | rfl | rfl | rfl <;> simp_all
  generalize hE : 8 <<< size.toNat = e at he he3
  rw [fold_pack]
  have hw : okE (2 * e) = true := by
    rcases okE_cases he with rfl | rfl | rfl | rfl <;> first | decide | omega
  refine cov_wrV C rd hw ?_
  intro i hi
  have hn := nlanes_le hw q
  rw [lowQ_W, laneN_pack (okE_pos hw) (okE_le hw) _ hn]
  have h0 : 2 * i < 128 / e := by rcases okE_cases he with rfl | rfl | rfl | rfl <;> simp at hi ⊢ <;> omega
  have h1 : 2 * i + 1 < 128 / e := by
    rcases okE_cases he with rfl | rfl | rfl | rfl <;> simp at hi ⊢ <;> omega
  by_cases hl : i < (if q then 128 else 64) / (2 * e)
  · have hq : (q || decide (i < 64 / (2 * e))) = true := by cases q <;> simp_all
    rw [if_pos hl, if_pos hq]
    apply iarg_mskT (okE_le hw)
    have hA := iarg_lane C rn u he (okE_le hw) h0 (v := s.readVReg128 rn) rfl
    have hB := iarg_lane C rn u he (okE_le hw) h1 (v := s.readVReg128 rn) rfl
    have hS := (iarg_rop (okE_le hw) hA hB).1
    by_cases hacc : opc = 0b00110#5
    · have hD := iarg_lane C rd true hw (okE_le hw) hi (v := s.readVReg128 rd) rfl
      rw [if_pos rfl] at hD
      simp only [hacc, if_true, decide_true, pairV]
      exact (iarg_rop (okE_le hw) hD hS).1
    · simp only [hacc, if_false, decide_false, pairV, Bool.false_eq_true]
      exact hS
  · have hq : (q || decide (i < 64 / (2 * e))) = false := by cases q <;> simp_all
    rw [if_neg hl, if_neg (by simp [hq])]

theorem cntFold_W (ρ : Env) (t : Tm) (bits : List Nat) (acc : Tm) :
    (bits.foldl (fun a i => .rop .add a (.rop .and (.sh .srli t i) (.lit 1))) acc).W ρ =
      acc.W ρ + BitVec.ofNat 64 (bits.countP ((t.W ρ).getLsbD ·)) := by
  induction bits generalizing acc with
  | nil => simp
  | cons i bits ih =>
    rw [List.foldl_cons, ih]
    simp only [Tm.W_rop, Tm.W_sh, Tm.W_lit, evalR, evalSh, List.countP_cons]
    rw [show (1 : Word) = 1#64 by rfl, BitVec.and_one_eq_setWidth_ofBool_getLsbD]
    simp only [BitVec.getLsbD_ushiftRight]
    cases (t.W ρ).getLsbD i <;> simp [BitVec.ofBool, BitVec.ofNat_add]
    rw [BitVec.add_assoc, BitVec.add_comm (1#64)]

theorem cov_vCnt (C : Ctx ld ρ σ s p) (q : Bool) (rn rd : BitVec 5) :
    Cov ρ (exec (.simdTwoRegMisc q false 0#2 0b00101#5 rn rd) s)
      (.next { vCnt σ q rn rd with pc := some (p + 4) }) := by
  have exec_eq : exec (.simdTwoRegMisc q false 0#2 0b00101#5 rn rd) s =
      (s.writeVReg128 rd (mapSimdLanes q 8 (s.readVReg128 rn) fun a =>
        BitVec.ofNat 128 ((List.range 8).countP (fun i => a.getLsbD i)))).advancePC := by
    cases q <;> rfl
  rw [exec_eq]
  unfold vCnt
  have he : okE 8 = true := rfl
  refine cov_wrV C rd he ?_
  intro i hi
  rw [lowQ_W, laneN_map he]
  have hL := rdL_V C rn he hi
  have hg : getSimdLane (s.readVReg128 rn) 8 i = (laneN (s.readVReg128 rn) 8 i).zeroExtend 128 := by
    apply BitVec.eq_of_toNat_eq
    rw [getSimdLane_laneN (by decide), BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans (laneN _ _ _).isLt (by decide))]
  have hc : (List.range 8).countP ((laneN (s.readVReg128 rn) 8 i).getLsbD ·) < 256 :=
    Nat.lt_of_le_of_lt List.countP_le_length (by decide)
  have hcount : (List.range 8).countP (fun j => decide (j < 128) &&
      (laneN (s.readVReg128 rn) 8 i).getLsbD j) =
      (List.range 8).countP ((laneN (s.readVReg128 rn) 8 i).getLsbD ·) := by
    apply List.countP_congr
    intro j hj
    have h128 : j < 128 := by have := List.mem_range.1 hj; omega
    simp [h128]
  simp only [cntByteT, cntFold_W, Tm.W_lit, hL, hg, BitVec.getLsbD_setWidth,
    hcount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hc (show 256 < 2 ^ 128 by decide)),
    Nat.mod_eq_of_lt hc]
  cases q <;> simp [hi]

/-- The integer two-register miscellaneous operations (`step1`'s case after the vector floating
    point ones, `cov_simdTwoRegMisc` in SoundVecFp.lean). -/
theorem cov_vTwoMiscAll (C : Ctx ld ρ σ s p) (q u : Bool) (size : BitVec 2) (opc rn rd : BitVec 5) :
    Cov ρ (exec (.simdTwoRegMisc q u size opc rn rd) s)
      (match vTwoMiscAll σ q u size opc rn rd with
        | some σ' => Res.next { σ' with pc := some (p + 4) } | none => .stuck) := by
  split
  · rename_i σ' hv
    unfold vTwoMiscAll at hv
    split at hv
    · rename_i h
      simp at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      cases hv
      exact cov_vCnt C q rn rd
    · split at hv
      · rename_i x hx
        cases hv
        exact cov_vTwoMisc C q u size opc rn rd hx
      · split at hv
        · rename_i x hx
          cases hv
          exact cov_vPairLong C q u size opc rn rd hx
        · exact cov_vTwoMiscCmp C q u size opc rn rd hv
  · trivial

theorem narrowShOp_lt (op : Bool) (opc : BitVec 5) : narrowShOp op opc < 32 := by
  unfold narrowShOp; simp only []; split <;> split <;> split <;> omega

theorem cov_vNarrowShift (C : Ctx ld ρ σ s p) (q op : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (opc rn rd : BitVec 5) {σ' : Side} (hv : vNarrowShift σ q op immh immb opc rn rd = some σ') :
    Cov ρ (exec (.simdImmShift q op immh immb opc rn rd) s) (.next { σ' with pc := some (p + 4) }) := by
  unfold vNarrowShift at hv
  split at hv
  · cases hv
  rename_i hc
  have h0 : immh ≠ 0#4 := fun h => hc (.inl h)
  have h3 : immh.getLsbD 3 = false := by
    cases h : immh.getLsbD 3
    · rfl
    · exact absurd (.inr h) hc
  split at hv
  · cases hv
  rename_i ho
  have ho : opc = 0b10000#5 ∨ opc = 0b10001#5 ∨ opc = 0b10010#5 ∨ opc = 0b10011#5 := by
    revert ho; exact fun h => Classical.byContradiction fun h' => h h'
  simp only [Option.some.injEq] at hv
  subst hv
  have he := shE_narrow immh immb h0 h3
  rw [exec_narrowShift0 q op immh immb opc rn rd s h0 ho, eval_narrowShift q op immh immb opc _ _ h3 ho]
  have hsz : 8 <<< (if shE immh immb = 8 then 0 else if shE immh immb = 16 then 1 else 2) = shE immh immb := by
    rcases he with h | h | h <;> simp [h]
  apply cov_narrow C q he rn rd _ _ ?_ _
  intro t W ht
  have := vlane_hg C (op := narrowShOp op opc)
    (size := if shE immh immb = 8 then 0 else if shE immh immb = 16 then 1 else 2)
    (2 * shE immh immb - (immh ++ immb).toNat) (narrowShOp_lt op opc) (by split <;> (try split) <;> omega)
    (shG op opc (shE immh immb) (2 * shE immh immb - (immh ++ immb).toNat)) (fun A => by
      rw [hsz]
      rcases ho with rfl | rfl | rfl | rfl <;> cases op <;> simp [vlaneR, narrowShOp, shG, aslSat]) t W ht
  rw [hsz] at this
  exact this

theorem cov_simdImmShift (C : Ctx ld ρ σ s p) (q op : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (opc rn rd : BitVec 5) :
    Cov ρ (exec (.simdImmShift q op immh immb opc rn rd) s)
      (step1 ld p (.simdImmShift q op immh immb opc rn rd) σ) := by
  simp only [step1]
  split
  · rename_i σ' hv
    unfold vImmShiftAll at hv
    split at hv
    · rename_i x hx
      cases hv
      exact cov_vImmShift C q op immh immb opc rn rd hx
    · exact cov_vNarrowShift C q op immh immb opc rn rd hv
  · trivial

theorem cov_vSatSame (C : Ctx ld ρ σ s p) (q u : Bool) (size : BitVec 2) (rm opc rn rd : BitVec 5)
    {σ' : Side} (hv : vSatSame σ q u size rm opc rn rd = some σ') :
    Cov ρ (exec (.simdThreeSame q u size rm opc rn rd) s) (.next { σ' with pc := some (p + 4) }) := by
  unfold vSatSame at hv
  simp only [Option.map_eq_some_iff] at hv
  obtain ⟨o, ho, rfl⟩ := hv
  have hsz : size.toNat < 4 := size.isLt
  have he := okE_size size
  have hg : ∀ (F : BitVec 128 → BitVec 128 → BitVec 128),
      (∀ A B, vlaneR o (8 <<< size.toNat) 0 A B = F A B) → o < 32 →
      Cov ρ ((s.writeVReg128 rd (zipSimdLanes q (8 <<< size.toNat) (s.readVReg128 rn) (s.readVReg128 rm) F)).advancePC)
        (.next { wrV σ rd.toNat (8 <<< size.toNat) (lowQ q (8 <<< size.toNat) fun i =>
          vlaneT o size.toNat 0 (rdL σ rn.toNat (8 <<< size.toNat) i) (rdL σ rm.toNat (8 <<< size.toNat) i))
          with pc := some (p + 4) }) := by
    intro F hF hlt
    apply cov_zip C rd he q
    intro i hi _
    rw [vlaneT_W C 0 hlt hsz, rdL_V C rn he hi, rdL_V C rm he hi, hF,
      ← getSimdLane_zext (okE_le he), ← getSimdLane_zext (okE_le he)]
  have hex := fun (h : opc = 0b00001#5 ∨ opc = 0b00101#5 ∨ opc = 0b01100#5 ∨ opc = 0b01101#5) =>
    exec_sat0 q u size opc rm rn rd s h
  split at ho
  · rename_i h
    rw [hex (.inl h.1), eval_sat q u size opc _ _ _ (.inl ⟨.inl h.1, h.2⟩)]
    simp only [Option.some.injEq] at ho; subst ho
    obtain ⟨rfl, _⟩ := h
    cases u <;> exact cov_sat_ok rd (hg _ (fun A B => by simp [vlaneR, satF, aslSat]) (by decide)) _
  split at ho
  · rename_i _ h
    rw [hex (.inr (.inl h.1)), eval_sat q u size opc _ _ _ (.inl ⟨.inr h.1, h.2⟩)]
    simp only [Option.some.injEq] at ho; subst ho
    obtain ⟨rfl, _⟩ := h
    cases u <;> exact cov_sat_ok rd (hg _ (fun A B => by simp [vlaneR, satF, aslSat]) (by decide)) _
  split at ho
  · rename_i _ _ h
    rw [hex (.inr (.inr (.inl h.1))), eval_sat q u size opc _ _ _ (.inr ⟨.inl h.1, h.2⟩)]
    simp only [Option.some.injEq] at ho; subst ho
    obtain ⟨rfl, _⟩ := h
    cases u <;> exact cov_sat_ok rd (hg _ (fun A B => by simp [vlaneR, satF]) (by decide)) _
  split at ho
  · rename_i _ _ _ h
    rw [hex (.inr (.inr (.inr h.1))), eval_sat q u size opc _ _ _ (.inr ⟨.inr h.1, h.2⟩)]
    simp only [Option.some.injEq] at ho; subst ho
    obtain ⟨rfl, _⟩ := h
    cases u <;> exact cov_sat_ok rd (hg _ (fun A B => by simp [vlaneR, satF]) (by decide)) _
  · cases ho

theorem exec_halve (q : Bool) (size : BitVec 2) (opc rm rn rd : BitVec 5) (s : Arm64.State)
    (hs : size ≠ 3#2) (ho : opc = 0b00000#5 ∨ opc = 0b00010#5) :
    exec (.simdThreeSame q true size rm opc rn rd) s =
      (s.writeVReg128 rd (zipSimdLanes q (8 <<< size.toNat) (s.readVReg128 rn) (s.readVReg128 rm)
        (fun a b => intToSimdLane (8 <<< size.toNat) (aslRShr (simdLaneUInt (8 <<< size.toNat) a +
          simdLaneUInt (8 <<< size.toNat) b) 1 (decide (opc = 0b00010#5)))))).advancePC := by
  rcases bv2_cases size with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hs
    | (rcases ho with rfl | rfl <;> cases q <;> rfl)

theorem cov_vHalve (C : Ctx ld ρ σ s p) (q u : Bool) (size : BitVec 2) (rm opc rn rd : BitVec 5)
    {σ' : Side} (hv : vHalve σ q u size rm opc rn rd = some σ') :
    Cov ρ (exec (.simdThreeSame q u size rm opc rn rd) s) (.next { σ' with pc := some (p + 4) }) := by
  unfold vHalve at hv
  split at hv
  · rename_i h
    obtain ⟨rfl, hs, ho⟩ := h
    cases hv
    have he := okE_size size
    have he32 : 8 <<< size.toNat ≤ 32 := by
      rcases bv2_cases size with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hs | decide
    rw [exec_halve q size opc rm rn rd s hs ho]
    apply cov_zip C rd he q
    intro i hi _
    rw [halveT_W ρ he32, rdL_V C rn he hi, rdL_V C rm he hi,
      ← getSimdLane_zext (okE_le he), ← getSimdLane_zext (okE_le he)]
  · cases hv

theorem cov_vShlReg (C : Ctx ld ρ σ s p) (q u : Bool) (size : BitVec 2) (rm opc rn rd : BitVec 5)
    {σ' : Side} (hv : vShlReg σ q u size rm opc rn rd = some σ') :
    Cov ρ (exec (.simdThreeSame q u size rm opc rn rd) s) (.next { σ' with pc := some (p + 4) }) := by
  unfold vShlReg at hv
  split at hv
  · rename_i h
    obtain ⟨rfl, hs⟩ := h
    cases hv
    have he := okE_size size
    have he3 : 8 <<< size.toNat = 8 ∨ 8 <<< size.toNat = 16 ∨ 8 <<< size.toNat = 32 := by
      rcases bv2_cases size with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hs | decide
    rw [exec_shl q u size rm rn rd s hs]
    apply cov_zip C rd he q
    intro i hi _
    rw [shlRegT_W, rdL_V C rn he hi, rdL_V C rm he hi, getSimdLane_zext (okE_le he),
      getSimdLane_zext (okE_le he)]
    exact shl_lane u he3 _ _ (laneN_lt _ (okE_le he) i) (laneN_lt _ (okE_le he) i)
  · cases hv


/-- The integer three-same operations (`vThreeSameAll`; the floating-point ones first,
    `cov_simdThreeSame`, SoundVecFp.lean). -/
theorem cov_vThreeSameAll (C : Ctx ld ρ σ s p) (q u : Bool) (size : BitVec 2) (rm : BitVec 5)
    (opc : BitVec 5) (rn rd : BitVec 5) :
    Cov ρ (exec (.simdThreeSame q u size rm opc rn rd) s)
      (match vThreeSameAll σ q u size rm opc rn rd with
        | some σ' => .next { σ' with pc := some (p + 4) } | none => .stuck) := by
  split
  · rename_i σ' hv
    unfold vThreeSameAll at hv
    split at hv
    · rename_i x hx
      cases hv
      exact cov_vThreeSame C q u size rm opc rn rd hx
    · split at hv
      · rename_i x hx
        cases hv
        exact cov_vSatSame C q u size rm opc rn rd hx
      · split at hv
        · rename_i x hx
          cases hv
          exact cov_vHalve C q u size rm opc rn rd hx
        · split at hv
          · rename_i x hx
            cases hv
            exact cov_vShlReg C q u size rm opc rn rd hx
          · exact cov_vCmpReg C q u size rm opc rn rd hv
  · trivial

theorem bestT_fold (C : Ctx ld ρ σ s p) {op size : Nat} (ho : op < 32) (hs : size < 4) (isMin u : Bool)
    (hop : ∀ A B, vlaneR op (8 <<< size) 0 A B = bestStep isMin u (8 <<< size) A B)
    {v : BitVec 128} {L : Nat → Tm} {n : Nat}
    (hL : ∀ i, i < n → (L i).W ρ = laneN v (8 <<< size) i) :
    ∀ (l : List Nat), (∀ i ∈ l, i < n) → ∀ (acc : Tm) (X : BitVec 128), X.toNat < 2 ^ (8 <<< size) →
      acc.W ρ = BitVec.ofNat 64 X.toNat →
      (l.foldl (fun cur i => bestStep isMin u (8 <<< size) cur (getSimdLane v (8 <<< size) i)) X).toNat
        < 2 ^ (8 <<< size) ∧
      (l.foldl (fun t i => vlaneT op size 0 t (L i)) acc).W ρ = BitVec.ofNat 64
        (l.foldl (fun cur i => bestStep isMin u (8 <<< size) cur (getSimdLane v (8 <<< size) i)) X).toNat
  | [], _, acc, X, hX, hacc => ⟨hX, hacc⟩
  | i :: l, hl, acc, X, hX, hacc => by
    have he : 8 <<< size ≤ 64 := by
      have : size = 0 ∨ size = 1 ∨ size = 2 ∨ size = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    have hi := hl i (List.mem_cons_self ..)
    have hlane : (getSimdLane v (8 <<< size) i).toNat < 2 ^ (8 <<< size) := by
      rw [getSimdLane_laneN he]; exact laneN_lt v he i
    have hX' := bestStep_lt isMin u hX hlane
    apply bestT_fold C ho hs isMin u hop hL l (fun j hj => hl j (List.mem_cons_of_mem _ hj)) _ _ hX'
    rw [vlaneT_W C 0 ho hs, hacc, hL i hi, ← getSimdLane_zext he, hop]
    have hz : (BitVec.ofNat 64 X.toNat).zeroExtend 128 = X := by
      apply BitVec.eq_of_toNat_eq
      have : X.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by omega) he)
      simp [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (show X.toNat < 2 ^ 128 by omega)]
    rw [hz, Nat.mod_eq_of_lt hX']

theorem cov_vMinMaxV (C : Ctx ld ρ σ s p) (q u : Bool) (size : BitVec 2) (opc rn rd : BitVec 5)
    {σ' : Side} (hv : vMinMaxV σ q u size opc rn rd = some σ') :
    Cov ρ (exec (.simdAcrossLanes q u size opc rn rd) s) (.next { σ' with pc := some (p + 4) }) := by
  unfold vMinMaxV at hv
  split at hv
  · cases hv
  rename_i hs
  split at hv
  · cases hv
  rename_i ho
  have ho : opc = 0b01010#5 ∨ opc = 0b11010#5 := Classical.byContradiction ho
  simp only [Option.some.injEq] at hv
  subst hv
  rw [exec_minmaxv s q u size opc rn rd hs ho]
  have he := okE_size size
  have hsz : size.toNat < 4 := size.isLt
  have hle := okE_le he
  generalize hn : (if q then 128 else 64) / (8 <<< size.toNat) = n
  have hn128 : n ≤ 128 / (8 <<< size.toNat) := by
    subst hn; split
    · exact Nat.le_refl _
    · exact Nat.div_le_div_right (by omega)
  have hL : ∀ i, i < n → (rdL σ rn.toNat (8 <<< size.toNat) i).W ρ =
      laneN (s.readVReg128 rn) (8 <<< size.toNat) i :=
    fun i hi => rdL_V C rn he (by omega)
  have hpos : 0 < 8 <<< size.toNat := okE_pos he
  have hall : ∀ k, ∀ i ∈ List.range' k (n - k), i < n := by
    intro k i hi; rw [List.mem_range'_1] at hi; omega
  -- the best lane `R` and its term `B`
  suffices H : ∀ (B : Tm) (R : BitVec 128), R.toNat < 2 ^ (8 <<< size.toNat) →
      B.W ρ = BitVec.ofNat 64 R.toNat →
      Cov ρ ((s.writeVReg128 rd R).advancePC)
        (.next { wrV σ rd.toNat (8 <<< size.toNat) (fun i => if i = 0 then B else .lit 0)
          with pc := some (p + 4) }) by
    have hop : ∀ (isMin u' : Bool), (∀ A B, vlaneR (19 + (if isMin then 2 else 0) + (if u' then 1 else 0))
        (8 <<< size.toNat) 0 A B = bestStep isMin u' (8 <<< size.toNat) A B) := by
      intro isMin u' A B; cases isMin <;> cases u' <;> rfl
    have hopl : ∀ (isMin u' : Bool), 19 + (if isMin then 2 else 0) + (if u' then 1 else 0) < 32 := by
      intro isMin u'; cases isMin <;> cases u' <;> decide
    split
    · rename_i hu
      obtain ⟨rfl, hm⟩ := hu
      simp only [hm] at *
      obtain ⟨h1, h2⟩ := bestT_fold C (hopl false true) hsz false true (hop false true) hL _ (hall 0)
        (.lit 0) 0#128 (by simp; exact Nat.two_pow_pos _) (by simp [Tm.W_lit])
      exact H _ _ h1 h2
    · have hlane0 : (getSimdLane (s.readVReg128 rn) (8 <<< size.toNat) 0).toNat < 2 ^ (8 <<< size.toNat) := by
        rw [getSimdLane_laneN hle]; exact laneN_lt _ hle 0
      have hn0 : 0 < n := by subst hn; split <;> rcases okE_cases he with h | h | h | h <;> rw [h] <;> decide
      obtain ⟨h1, h2⟩ := bestT_fold C (hopl _ u) hsz _ u (hop _ u) hL _ (hall 1)
        (rdL σ rn.toNat (8 <<< size.toNat) 0) _ hlane0
        (by rw [hL 0 hn0, ← BitVec.toNat_inj, BitVec.toNat_ofNat, getSimdLane_laneN hle,
          Nat.mod_eq_of_lt (by have := (laneN (s.readVReg128 rn) (8 <<< size.toNat) 0).isLt; omega)])
      exact H _ _ h1 h2
  intro B R hR hB
  apply cov_wrV C rd he
  intro i hi
  conv => rhs; rw [← and_lmask_of_lt (by omega) hR]
  rw [laneN_and_lmask he, Nat.mod_eq_of_lt hR]
  split
  · exact hB
  · rfl

theorem cov_simdAcrossLanes (C : Ctx ld ρ σ s p) (q u : Bool) (size : BitVec 2) (opc : BitVec 5)
    (rn rd : BitVec 5) :
    Cov ρ (exec (.simdAcrossLanes q u size opc rn rd) s)
      (step1 ld p (.simdAcrossLanes q u size opc rn rd) σ) := by
  simp only [step1]
  split
  · rename_i σ' hv
    unfold vAcrossAll at hv
    split at hv
    · rename_i x hx
      cases hv
      exact cov_vAcross C q u size opc rn rd hx
    · exact cov_vMinMaxV C q u size opc rn rd hv
  · trivial

end

end NoCompiler.ISA.AArch64.Rel
