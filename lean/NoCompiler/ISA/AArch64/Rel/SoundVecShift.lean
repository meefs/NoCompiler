import NoCompiler.ISA.AArch64.Rel.SoundVecIns

/-!
Shifts by an immediate (`simdImmShift`, `immh ≠ 0`): `shl`, `ushr`, `sshr`, and the widening
`ushll`/`sshll` (`uxtl`/`sxtl`), as upstream's.
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.Rel Arm64

theorem shE_ok (immh : BitVec 4) (immb : BitVec 3) : okE (shE immh immb) = true := by
  unfold shE; split
  · decide
  split
  · decide
  split <;> decide

theorem shE_shl (immh : BitVec 4) (immb : BitVec 3) (h0 : immh ≠ 0#4) :
    (immh ++ immb).toNat - shE immh immb < shE immh immb ∧
      2 * shE immh immb - (immh ++ immb).toNat ≤ shE immh immb ∧
      0 < 2 * shE immh immb - (immh ++ immb).toNat ∧ shE immh immb ≤ (immh ++ immb).toNat := by
  have hne : immh.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
  have := immh.isLt
  have := immb.isLt
  have happ := toNat_app immh immb
  simp only [Nat.reducePow] at happ
  unfold shE
  rw [happ]
  split <;> (try split) <;> (try split) <;> omega

theorem laneArg_pow {ρ : Env} {e : Nat} (he : e ≤ 64) (k : Nat) :
    LaneArg ρ e (.lit (BitVec.ofNat 64 (2 ^ k))) (BitVec.twoPow 128 k) := by
  unfold LaneArg
  apply BitVec.eq_of_toNat_eq
  simp only [Tm.W_lit, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_twoPow]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 he), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]

theorem iarg_pow {ρ : Env} {w : Nat} {k : Nat} (hk : k < 64) :
    IArg ρ w (.lit (BitVec.ofNat 64 (2 ^ k))) (Int.ofNat (1 <<< k)) := by
  rw [Int.ofNat_eq_natCast]
  apply iarg_zx
  simp only [Tm.W_lit, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)

theorem iarg_srai {ρ : Env} {w : Nat} (hw : w ≤ 64) (t : Tm) (n : Nat) :
    IArg ρ w (nfSh .srai t n) ((t.W ρ).toInt / ((2 ^ n : Nat) : Int)) := by
  unfold IArg
  rw [W_nfSh, evalSh, setWidth_ofInt_toInt _ hw, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]

/-- A lane loop whose lanes already fit is `pack`. -/
theorem fold_pack' (w : Nat) (g : Nat → BitVec 128) (hg : ∀ i, g i &&& lmask w = g i) (n : Nat) :
    (List.range' 0 n).foldl (fun acc i => acc ||| (g i <<< (i * w))) 0#128 = pack w g n := by
  unfold pack packStep
  congr 1
  funext acc i
  rw [hg]

/-- A lane of the low or high half of a register, cut by upstream's 64-bit mask. -/
theorem half_lane {e : Nat} (he : okE e = true) (he32 : e ≤ 32) (q : Bool) (v : BitVec 128) {i : Nat}
    (hi : i < 64 / e) :
    (((if q then v.extractLsb' 64 64 else v.truncate 64) >>> (i * e)) &&& ((1#64 <<< e) - 1#64)) =
      laneN v e (i + if q then 64 / e else 0) := by
  have hm : ∀ j, ((1#64 <<< e) - 1#64).getLsbD j = decide (j < e) := by
    intro j
    have h1 : (1#64 <<< e).toNat = 2 ^ e := by
      rw [BitVec.toNat_shiftLeft]
      simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.one_mod_two_pow (show 0 < 64 by decide), Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (show 1 < 2 by decide) (by omega))
    have h2 : ((1#64 <<< e) - 1#64).toNat = 2 ^ e - 1 := by
      rw [BitVec.toNat_sub, h1]
      have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      have : 2 ^ e < 2 ^ 64 := Nat.pow_lt_pow_right (show 1 < 2 by decide) (by omega)
      simp only [BitVec.toNat_ofNat]
      omega
    rw [BitVec.getLsbD, h2, Nat.testBit_two_pow_sub_one]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_and, hm, BitVec.getLsbD_ushiftRight, laneN_getLsbD' _ _ _ _ hj]
  by_cases hje : j < e
  · have hk : i * e + j < 64 := by rcases okE_cases he with rfl | rfl | rfl | rfl <;> omega
    cases q
    · simp only [Bool.false_eq_true, if_false, Nat.add_zero, hje, decide_true, Bool.and_true,
        BitVec.getLsbD_setWidth, hk, Bool.true_and]
      rw [show i * e + j = j + e * i by rw [Nat.mul_comm]; omega]
    · simp only [if_true, hje, decide_true, Bool.and_true, Bool.true_and, BitVec.getLsbD_extractLsb', hk]
      rw [show 64 + (i * e + j) = j + e * (i + 64 / e) by
        rcases okE_cases he with rfl | rfl | rfl | rfl <;> omega]
  · simp [hje]

/-- Upstream's `ushll`, as its evaluator writes it. -/
def ushllRes (q : Bool) (esize shl : Nat) (vn : BitVec 128) : BitVec 128 :=
  let half : BitVec 64 := if q then vn.extractLsb' 64 64 else vn.truncate 64
  let dstEsize := 2 * esize
  let numLanes := 64 / esize
  let srcMask : BitVec 64 := (1#64 <<< esize) - 1#64
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for i in [0:numLanes] do
      let lane64 := (half >>> (i * esize)) &&& srcMask
      let wide128 := (lane64.zeroExtend 128) <<< shl
      acc := acc ||| (wide128 <<< (i * dstEsize))
    return acc

theorem ushllRes_eq (q : Bool) (e shl : Nat) (vn : BitVec 128) : ushllRes q e shl vn =
    (List.range' 0 (64 / e)).foldl (fun b a => b ||| (((((if q then vn.extractLsb' 64 64 else vn.truncate 64) >>> (a * e)) &&&
      ((1#64 <<< e) - 1#64)).zeroExtend 128 <<< shl) <<< (a * (2 * e)))) 0#128 := by
  unfold ushllRes
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, bind_pure, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rfl

theorem mask64_toNat {e : Nat} (he : e < 64) : ((1#64 <<< e) - 1#64).toNat = 2 ^ e - 1 := by
  have h1 : (1#64 <<< e).toNat = 2 ^ e := by
    rw [BitVec.toNat_shiftLeft]
    simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.one_mod_two_pow (show 0 < 64 by decide), Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (show 1 < 2 by decide) he)
  rw [BitVec.toNat_sub, h1]
  have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have : 2 ^ e < 2 ^ 64 := Nat.pow_lt_pow_right (show 1 < 2 by decide) he
  simp only [BitVec.toNat_ofNat]
  omega

theorem laneN_ushll {e shl : Nat} (he : okE e = true) (he32 : e ≤ 32) (hsh : shl < e) (q : Bool)
    (vn : BitVec 128) {i : Nat} (hi : i < 128 / (2 * e)) :
    laneN (ushllRes q e shl vn) (2 * e) i =
      BitVec.ofNat 64 ((laneN vn e (i + if q then 64 / e else 0)).toNat * 2 ^ shl) := by
  have hpos := okE_pos he
  let H : Nat → BitVec 64 := fun a =>
    ((if q then vn.extractLsb' 64 64 else vn.truncate 64) >>> (a * e)) &&& ((1#64 <<< e) - 1#64)
  have hH : ∀ a, (H a).toNat < 2 ^ e := by
    intro a
    simp only [H, BitVec.toNat_and, mask64_toNat (show e < 64 by omega), Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos e)
  have hprod : ∀ a, (H a).toNat * 2 ^ shl < 2 ^ (2 * e) := by
    intro a
    have : 2 ^ shl < 2 ^ e := Nat.pow_lt_pow_right (show 1 < 2 by decide) hsh
    calc (H a).toNat * 2 ^ shl < 2 ^ e * 2 ^ e := Nat.mul_lt_mul'' (hH a) this
      _ = 2 ^ (2 * e) := by rw [← Nat.pow_add]; congr 1; omega
  have hg : ∀ a, (((H a).zeroExtend 128 <<< shl).toNat = (H a).toNat * 2 ^ shl) := by
    intro a
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (H a).isLt (Nat.pow_le_pow_right (by omega) (by omega)))]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (hprod a) (Nat.pow_le_pow_right (by omega) (by omega)))
  have h2e : 2 * e < 128 := by omega
  rw [ushllRes_eq, fold_pack' (2 * e) (fun a => (H a).zeroExtend 128 <<< shl) (fun a => by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, lmask_toNat h2e, Nat.and_two_pow_sub_one_eq_mod, hg, Nat.mod_eq_of_lt (hprod a)])]
  have hn : 64 / e * (2 * e) ≤ 128 := by rcases okE_cases he with rfl | rfl | rfl | rfl <;> omega
  have hi' : i < 64 / e := by rcases okE_cases he with rfl | rfl | rfl | rfl <;> simp at hi ⊢ <;> omega
  rw [laneN_pack (by omega) (by omega) _ hn, if_pos hi', hg, Nat.mod_eq_of_lt (hprod i)]
  simp only [H]
  rw [half_lane he he32 q vn hi']

theorem add_lmask_left {w : Nat} (hw : w < 128) (x y : BitVec 128) :
    ((x &&& lmask w) + y) &&& lmask w = (x + y) &&& lmask w := by
  apply BitVec.eq_of_toNat_eq
  have hd : 2 ^ w ∣ 2 ^ 128 := Nat.pow_dvd_pow 2 (by omega)
  simp only [BitVec.toNat_and, lmask_toNat hw, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add]
  rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd, Nat.mod_add_mod]

theorem add_lmask_right {w : Nat} (hw : w < 128) (x y : BitVec 128) :
    (x + (y &&& lmask w)) &&& lmask w = (x + y) &&& lmask w := by
  apply BitVec.eq_of_toNat_eq
  have hd : 2 ^ w ∣ 2 ^ 128 := Nat.pow_dvd_pow 2 (by omega)
  simp only [BitVec.toNat_and, lmask_toNat hw, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add]
  rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd, Nat.add_mod_mod]

/-- An accumulated lane: the sum masked is the integer sum's lane. -/
theorem acc_lane {w : Nat} (hw : w < 128) (A : BitVec 128) (S : Int) :
    (A + intToSimdLane w S) &&& ((1#128 <<< w) - 1#128) = intToSimdLane w (simdLaneUInt w A + S) := by
  show (A + (BitVec.ofInt 128 S &&& lmask w)) &&& lmask w =
    BitVec.ofInt 128 (Int.ofNat (A &&& lmask w).toNat + S) &&& lmask w
  rw [add_lmask_right hw, BitVec.ofInt_add, Int.ofNat_eq_natCast, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, add_lmask_left hw]

theorem acc_mod {w : Nat} (hw : w < 128) (A : BitVec 128) (S : Int) :
    (A + intToSimdLane w S).toNat % 2 ^ w = (intToSimdLane w (simdLaneUInt w A + S)).toNat % 2 ^ w := by
  rw [← acc_lane hw]
  show _ = ((A + intToSimdLane w S) &&& lmask w).toNat % 2 ^ w
  rw [BitVec.toNat_and, lmask_toNat hw, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

section
variable {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}

theorem cov_vImmShift (C : Ctx ld ρ σ s p) (q op : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (opc rn rd : BitVec 5) {σ' : Side} (hv : vImmShift σ q op immh immb opc rn rd = some σ') :
    Cov ρ (exec (.simdImmShift q op immh immb opc rn rd) s) (.next { σ' with pc := some (p + 4) }) := by
  unfold vImmShift at hv
  split at hv
  · -- movi
    rename_i h0
    split at hv
    · rename_i hc
      simp only [Option.some.injEq] at hv; subst hv
      have h0' : (immh == 0#4) = true := by simp [h0]
      unfold NoCompiler.ISA.AArch64.exec execInstWithSvc
      simp only [h0', if_true, hc.1, Bool.false_eq_true, if_false]
      simp only [hc.2]
      have hD : ∀ (d : BitVec 64), Cov ρ ((s.writeVReg128 rd (if q then d ++ d else d.zeroExtend 128)).advancePC)
          (.next { wrV σ rd.toNat 64 (fun i => if i = 0 then .lit d else if i = 1 ∧ q = true then .lit d
            else .lit 0) with pc := some (p + 4) }) := by
        intro d
        apply cov_wrV C rd (by decide)
        intro i hi
        have hi2 : i < 2 := hi
        cases q
        · simp only [Bool.false_eq_true, if_false, laneN_zext64]
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [Tm.W_lit]
        · simp only [if_true, laneN_app64 _ _ i hi2]
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [Tm.W_lit]
      cases op
      · exact hD _
      · exact hD _
    · cases hv
  rename_i h0
  have h0' : (immh == 0#4) = false := by simpa using h0
  have he := shE_ok immh immb
  obtain ⟨hsl, hsr, hsr0, hle⟩ := shE_shl immh immb h0
  have hlt : shE immh immb < 128 := by have := okE_le he; omega
  unfold NoCompiler.ISA.AArch64.exec execInstWithSvc
  simp only [h0', Bool.false_eq_true, if_false]
  simp only [] at hv
  split at hv
  · -- shl
    rename_i c; obtain ⟨rfl, rfl, c⟩ := c
    simp only [Option.some.injEq] at hv; subst hv
    have c' : (!false && 0b01010#5 == 0b01010#5 && !(immh.getLsbD 3 && !q)) = true := by
      cases q <;> simp_all
    change Cov ρ (if (!false && 0b01010#5 == 0b01010#5 && !(immh.getLsbD 3 && !q)) = true then
      (s.writeVReg128 rd (mapSimdLanes q (shE immh immb) (s.readVReg128 rn) fun lane =>
        lane <<< ((immh ++ immb).toNat - shE immh immb))).advancePC else _) _
    rw [if_pos c']
    apply cov_wrV C rd he
    intro i hi
    rw [lowQ_W, laneN_map he]
    have hl := laneArg_mskT (okE_le he) (laneArg_rop (okE_le he) (lane_arg C rn he hi)
      (laneArg_pow (okE_le he) ((immh ++ immb).toNat - shE immh immb)) .mul (by simp))
    simp only [reduceCtorEq, if_false] at hl
    rw [hl, ← BitVec.shiftLeft_eq_mul_twoPow]
    cases q
    · by_cases h : i < 64 / shE immh immb <;> simp [h]
    · simp [hi]
  split at hv
  · -- ushll
    rename_i _ c; obtain ⟨rfl, rfl, c⟩ := c
    simp only [Option.some.injEq] at hv; subst hv
    have c2 : (true && 0b10100#5 == 0b10100#5 && !immh.getLsbD 3) = true := by rw [c]; decide
    change Cov ρ (if (!true && 0b10100#5 == 0b01010#5 && !(immh.getLsbD 3 && !q)) = true then _ else
      if (true && 0b10100#5 == 0b10100#5 && !immh.getLsbD 3) = true then
        (s.writeVReg128 rd (ushllRes q (shE immh immb) ((immh ++ immb).toNat - shE immh immb)
          (s.readVReg128 rn))).advancePC else _) _
    rw [if_neg (by simp), if_pos c2]
    have he32 : shE immh immb ≤ 32 := by
      have := toNat_app immh immb; have := immb.isLt; have := immh.isLt
      have h3 : immh.toNat < 8 := by
        have hb := c
        rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq] at hb
        simp at hb; omega
      unfold shE; simp only [Nat.reducePow] at *; split <;> (try split) <;> (try split) <;> omega
    have hd : okE (2 * shE immh immb) = true := by
      rcases okE_cases he with h | h | h | h <;> rw [h] <;> first | decide | (rw [h] at he32; omega)
    apply cov_wrV C rd hd
    intro i hi
    rw [laneN_ushll he he32 hsl q _ hi]
    have hio : i + (if q then 64 / shE immh immb else 0) < 128 / shE immh immb := by
      cases q <;> rcases okE_cases he with h | h | h | h <;> rw [h] at hi ⊢ <;> simp at hi ⊢ <;> omega
    have hL := rdL_V C rn he hio
    split
    · rename_i h0s; rw [hL, h0s]; simp
    rw [mskT_W ρ (okE_le hd), nf_W]
    simp only [Tm.W_rop, evalR, Tm.W_lit, hL, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have hlt := laneN_lt (s.readVReg128 rn) (okE_le he) (i + if q then 64 / shE immh immb else 0)
    have h2 : 2 ^ ((immh ++ immb).toNat - shE immh immb) < 2 ^ shE immh immb :=
      Nat.pow_lt_pow_right (show 1 < 2 by decide) hsl
    have hp : (laneN (s.readVReg128 rn) (shE immh immb) (i + if q then 64 / shE immh immb else 0)).toNat *
        2 ^ ((immh ++ immb).toNat - shE immh immb) < 2 ^ (2 * shE immh immb) := by
      calc _ < 2 ^ shE immh immb * 2 ^ shE immh immb := Nat.mul_lt_mul'' hlt h2
        _ = 2 ^ (2 * shE immh immb) := by rw [← Nat.pow_add]; congr 1; omega
    have h64 : 2 ^ (2 * shE immh immb) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (okE_le hd)
    have h2' : 2 ^ ((immh ++ immb).toNat - shE immh immb) < 2 ^ 64 :=
      Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.mod_eq_of_lt h2', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hp h64)]
  split at hv
  · -- ushr
    rename_i _ _ c; obtain ⟨rfl, rfl, c⟩ := c
    simp only [Option.some.injEq] at hv; subst hv
    have c3 : (true && 0#5 == 0#5 && !(immh.getLsbD 3 && !q)) = true := by
      cases q <;> simp_all
    change Cov ρ (if (!true && 0#5 == 0b01010#5 && !(immh.getLsbD 3 && !q)) = true then _ else
      if (true && 0#5 == 0b10100#5 && !immh.getLsbD 3) = true then _ else
      if (true && 0#5 == 0#5 && !(immh.getLsbD 3 && !q)) = true then
        (s.writeVReg128 rd (mapSimdLanes q (shE immh immb) (s.readVReg128 rn) fun lane =>
          lane >>> (2 * shE immh immb - (immh ++ immb).toNat))).advancePC else _) _
    rw [if_neg (by simp), if_neg (by simp), if_pos c3]
    apply cov_wrV C rd he
    intro i hi
    have hl := rdL_V C rn he hi
    have hv : ((rdL σ rn.toNat (shE immh immb) i).W ρ >>> (2 * shE immh immb - (immh ++ immb).toNat)) =
        BitVec.ofNat 64 ((getSimdLane (s.readVReg128 rn) (shE immh immb) i >>>
          (2 * shE immh immb - (immh ++ immb).toNat)).toNat % 2 ^ shE immh immb) := by
      apply BitVec.eq_of_toNat_eq
      rw [hl, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, getSimdLane_laneN (okE_le he)]
      simp only [Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
      have := laneN_lt (s.readVReg128 rn) (okE_le he) i
      have h1 : (laneN (s.readVReg128 rn) (shE immh immb) i).toNat /
          2 ^ (2 * shE immh immb - (immh ++ immb).toNat) < 2 ^ shE immh immb :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) this
      have h2 : 2 ^ shE immh immb ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (okE_le he)
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
    rw [lowQ_W, laneN_map he, W_nfSh, evalSh, hv]
    cases q
    · by_cases h : i < 64 / shE immh immb <;> simp [h]
    · simp [hi]
  split at hv
  · -- sshr
    rename_i _ _ _ c; obtain ⟨rfl, rfl, c⟩ := c
    simp only [Option.some.injEq] at hv; subst hv
    have cc : (!(immh.getLsbD 3 && !q)) = true := by cases q <;> simp_all
    change Cov ρ (if (!false && 0#5 == 0b01010#5 && !(immh.getLsbD 3 && !q)) = true then _ else
      if (false && 0#5 == 0b10100#5 && !immh.getLsbD 3) = true then _ else
      if (false && 0#5 == 0#5 && !(immh.getLsbD 3 && !q)) = true then _ else
      if (false && (0#5 == 0b01000#5 || 0#5 == 0b01010#5) && !(immh.getLsbD 3 && !q)) = true then _ else
      applySimdSatResult s rd (evalSimdImmShiftNonZeroExt q false immh immb 0#5 (s.readVReg128 rd)
        (s.readVReg128 rn)) (evalSimdImmShiftNonZeroExtSatFlags q false immh immb 0#5 (s.readVReg128 rn))) _
    rw [if_neg (by simp), if_neg (by simp), if_neg (by simp), if_neg (by simp)]
    have hext : evalSimdImmShiftNonZeroExt q false immh immb 0#5 (s.readVReg128 rd) (s.readVReg128 rn) =
        .ok (zipSimdLanes q (shE immh immb) (s.readVReg128 rn) (s.readVReg128 rd) fun lane _ =>
          intToSimdLane (shE immh immb) (aslRShr (simdLaneSInt (shE immh immb) lane)
            (2 * shE immh immb - (immh ++ immb).toNat) false)) := by
      unfold evalSimdImmShiftNonZeroExt
      rw [if_pos (by simp only [cc, beq_self_eq_true, Bool.true_or, Bool.true_and, Bool.and_true])]
      rfl
    have hfl : evalSimdImmShiftNonZeroExtSatFlags q false immh immb 0#5 (s.readVReg128 rn) = none := by
      unfold evalSimdImmShiftNonZeroExtSatFlags; simp
    simp only [applySimdSatResult, hext, hfl]
    apply cov_zip C rd he q
    intro i hi _
    apply iarg_mskT (okE_le he)
    have h1 := iarg_srai (ρ := ρ) (okE_le he) (sxT (shE immh immb) (rdL σ rn.toNat (shE immh immb) i))
      (2 * shE immh immb - (immh ++ immb).toNat)
    rw [sxT_W ρ he, BitVec.toInt_signExtend_of_le (okE_le he), rdL_V C rn he hi] at h1
    rw [simdLaneSInt_lane he]
    unfold aslRShr
    rw [if_neg (by simp; omega)]
    simpa [Nat.shiftLeft_eq] using h1
  split at hv
  · -- sshll
    rename_i _ _ _ _ c; obtain ⟨rfl, rfl, c⟩ := c
    simp only [Option.some.injEq] at hv; subst hv
    have he32 : shE immh immb ≤ 32 := by
      have := toNat_app immh immb; have := immb.isLt; have := immh.isLt
      have h3 : immh.toNat < 8 := by
        have hb := c
        rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq] at hb
        simp at hb; omega
      unfold shE; simp only [Nat.reducePow] at *; split <;> (try split) <;> (try split) <;> omega
    have hd : okE (2 * shE immh immb) = true := by
      rcases okE_cases he with h | h | h | h <;> rw [h] <;> first | decide | (rw [h] at he32; omega)
    change Cov ρ (if (!false && 0b10100#5 == 0b01010#5 && !(immh.getLsbD 3 && !q)) = true then _ else
      if (false && 0b10100#5 == 0b10100#5 && !immh.getLsbD 3) = true then _ else
      if (false && 0b10100#5 == 0#5 && !(immh.getLsbD 3 && !q)) = true then _ else
      if (false && (0b10100#5 == 0b01000#5 || 0b10100#5 == 0b01010#5) && !(immh.getLsbD 3 && !q)) = true then _ else
      applySimdSatResult s rd (evalSimdImmShiftNonZeroExt q false immh immb 0b10100#5 (s.readVReg128 rd)
        (s.readVReg128 rn)) (evalSimdImmShiftNonZeroExtSatFlags q false immh immb 0b10100#5 (s.readVReg128 rn))) _
    rw [if_neg (by simp), if_neg (by simp), if_neg (by simp), if_neg (by simp)]
    let half : BitVec 128 := if q then s.readVReg128 rn >>> 64 else ((s.readVReg128 rn).truncate 64).zeroExtend 128
    have hext : evalSimdImmShiftNonZeroExt q false immh immb 0b10100#5 (s.readVReg128 rd) (s.readVReg128 rn) =
        .ok ((List.range (64 / shE immh immb)).foldl (fun acc i => acc |||
          (intToSimdLane (2 * shE immh immb) (simdLaneSInt (shE immh immb) (getSimdLane half (shE immh immb) i) *
            Int.ofNat (1 <<< ((immh ++ immb).toNat - shE immh immb))) <<< (i * (2 * shE immh immb)))) 0#128) := by
      unfold evalSimdImmShiftNonZeroExt
      rw [if_neg (by simp), if_neg (by simp), if_neg (by simp), if_neg (by simp), if_neg (by simp),
        if_pos (by rw [c]; decide)]
      rfl
    have hfl : evalSimdImmShiftNonZeroExtSatFlags q false immh immb 0b10100#5 (s.readVReg128 rn) = none := by
      unfold evalSimdImmShiftNonZeroExtSatFlags; simp
    simp only [applySimdSatResult, hext, hfl]
    rw [fold_pack]
    apply cov_wrV C rd hd
    intro i hi
    have hn : 64 / shE immh immb * (2 * shE immh immb) ≤ 128 := by
      rcases okE_cases he with h | h | h | h <;> rw [h] <;> omega
    have hi' : i < 64 / shE immh immb := by
      rcases okE_cases he with h | h | h | h <;> rw [h] at hi ⊢ <;> simp at hi ⊢ <;> omega
    rw [laneN_pack (okE_pos hd) (okE_le hd) _ hn, if_pos hi']
    apply iarg_mskT (okE_le hd)
    have hio : i + (if q then 64 / shE immh immb else 0) < 128 / shE immh immb := by
      cases q <;> rcases okE_cases he with h | h | h | h <;> rw [h] at hi' ⊢ <;> simp at hi' ⊢ <;> omega
    have hhalf : laneN half (shE immh immb) i = laneN (s.readVReg128 rn) (shE immh immb)
        (i + if q then 64 / shE immh immb else 0) := by
      simp only [half]; cases q
      · simp only [Bool.false_eq_true, if_false, Nat.add_zero]
        rw [laneN_truncQ he (by rcases okE_cases he with h | h | h | h <;> rw [h] at hi' ⊢ <;> omega), if_pos hi']
      · simp only [if_true]; rw [laneN_shr64 he]
    refine (iarg_rop (okE_le hd) ?_ (iarg_pow (by omega))).2.2
    have h1 := iarg_sx (ρ := ρ) (w := 2 * shE immh immb) (okE_le hd) he
      (rdL σ rn.toNat (shE immh immb) (i + if q then 64 / shE immh immb else 0))
    rw [rdL_V C rn he hio, ← hhalf, ← simdLaneSInt_lane he] at h1
    exact h1
  split at hv
  · -- usra / ssra
    rename_i _ _ _ _ _ c; obtain ⟨rfl, c⟩ := c
    simp only [Option.some.injEq] at hv; subst hv
    have cc : (!(immh.getLsbD 3 && !q)) = true := by cases q <;> simp_all
    change Cov ρ (if (!op && 0b00010#5 == 0b01010#5 && !(immh.getLsbD 3 && !q)) = true then _ else
      if (op && 0b00010#5 == 0b10100#5 && !immh.getLsbD 3) = true then _ else
      if (op && 0b00010#5 == 0#5 && !(immh.getLsbD 3 && !q)) = true then _ else
      if (op && (0b00010#5 == 0b01000#5 || 0b00010#5 == 0b01010#5) && !(immh.getLsbD 3 && !q)) = true then _ else
      applySimdSatResult s rd (evalSimdImmShiftNonZeroExt q op immh immb 0b00010#5 (s.readVReg128 rd)
        (s.readVReg128 rn)) (evalSimdImmShiftNonZeroExtSatFlags q op immh immb 0b00010#5 (s.readVReg128 rn))) _
    rw [if_neg (by simp), if_neg (by simp), if_neg (by simp), if_neg (by simp)]
    have hext : evalSimdImmShiftNonZeroExt q op immh immb 0b00010#5 (s.readVReg128 rd) (s.readVReg128 rn) =
        .ok (zipSimdLanes q (shE immh immb) (s.readVReg128 rn) (s.readVReg128 rd) fun lane acc =>
          acc + intToSimdLane (shE immh immb) (aslRShr
            (if op then simdLaneUInt (shE immh immb) lane else simdLaneSInt (shE immh immb) lane)
            (2 * shE immh immb - (immh ++ immb).toNat) false)) := by
      unfold evalSimdImmShiftNonZeroExt
      rw [if_pos (by simp only [cc, beq_self_eq_true, Bool.or_true, Bool.true_or, Bool.true_and,
        Bool.and_true])]
      rfl
    have hfl : evalSimdImmShiftNonZeroExtSatFlags q op immh immb 0b00010#5 (s.readVReg128 rn) = none := by
      unfold evalSimdImmShiftNonZeroExtSatFlags; simp
    simp only [applySimdSatResult, hext, hfl]
    apply cov_zip C rd he q
    intro i hi _
    have hlt128 : shE immh immb < 128 := by have := okE_le he; omega
    rw [acc_mod hlt128]
    apply iarg_mskT (okE_le he)
    refine (iarg_rop (okE_le he) ?_ ?_).1
    · rw [simdLaneUInt_lane he]
      exact iarg_zx (by rw [rdL_V C rd he hi])
    · unfold aslRShr
      cases op
      · simp only [Bool.false_eq_true, if_false]
        rw [if_neg (by simp; omega)]
        have h1 := iarg_srai (ρ := ρ) (okE_le he) (sxT (shE immh immb) (rdL σ rn.toNat (shE immh immb) i))
          (2 * shE immh immb - (immh ++ immb).toNat)
        rw [sxT_W ρ he, BitVec.toInt_signExtend_of_le (okE_le he), rdL_V C rn he hi] at h1
        rw [simdLaneSInt_lane he]
        simpa [Nat.shiftLeft_eq] using h1
      · simp only [if_true]
        rw [if_neg (by simp; omega)]
        rw [simdLaneUInt_lane he]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul,
          Int.ofNat_eq_natCast, ← Int.natCast_ediv]
        have hlt := laneN_lt (s.readVReg128 rn) (okE_le he) i
        exact iarg_zx (by rw [W_nfSh, evalSh, BitVec.toNat_ushiftRight, rdL_V C rn he hi,
          Nat.shiftRight_eq_div_pow])
  · cases hv

end

end NoCompiler.ISA.AArch64.Rel
