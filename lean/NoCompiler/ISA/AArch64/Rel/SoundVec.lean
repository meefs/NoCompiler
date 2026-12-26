import NoCompiler.ISA.AArch64.Rel.SoundCarry
import NoCompiler.ISA.AArch64.Rel.VecLanes
import NoCompiler.ISA.AArch64.Rel.VecExec
import NoCompiler.ISA.AArch64.Rel.VecMem

/-!
The vector registers of the symbolic state: a written register says its lanes
(`rep_wrV`), and a lane read through a change of layout is the register's lane (`rdL_W`).
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.Rel Arm64

theorem okE_cases {e : Nat} (he : okE e = true) : e = 8 ∨ e = 16 ∨ e = 32 ∨ e = 64 := by
  simp only [okE, Bool.or_eq_true, beq_iff_eq] at he; omega

theorem okE_pos {e : Nat} (he : okE e = true) : 0 < e := by
  rcases okE_cases he with rfl | rfl | rfl | rfl <;> decide

theorem okE_le {e : Nat} (he : okE e = true) : e ≤ 64 := by
  rcases okE_cases he with rfl | rfl | rfl | rfl <;> decide

theorem esOf_lit {e : Nat} (he : okE e = true) : esOf (.lit (BitVec.ofNat 64 e)) = e := by
  rcases okE_cases he with rfl | rfl | rfl | rfl <;> decide

theorem esOf_ok (t : Tm) : okE (esOf t) = true := by
  unfold esOf; split
  · repeat' split
    all_goals decide
  · decide

theorem vreg_write (s : Arm64.State) {j j' : Nat} (hj : j < 32) (hj' : j' < 32) (V : BitVec 128) :
    vreg (s.writeVReg128 (BitVec.ofNat 5 j) V) j' = if j' = j then V else vreg s j' := by
  simp only [vreg, State.writeVReg128, VRegFile.read, VRegFile.write]
  by_cases e : j' = j
  · subst e; simp
  · rw [if_neg, if_neg e]
    intro h
    apply e
    have := congrArg BitVec.toNat h
    simp [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at this
    exact this

/-- Writing `vj` with lanes that are the new value's. -/
theorem vrep_wrV {ρ : Env} {σ : Side} {s : Arm64.State} (h : VRep ρ σ.regs s) {j e : Nat}
    (hj : j < 32) (he : okE e = true) {f : Nat → Tm} {V : BitVec 128}
    (hf : ∀ i, i < 128 / e → (f i).W ρ = laneN V e i) :
    VRep ρ (wrV σ j e f).regs (s.writeVReg128 (BitVec.ofNat 5 j) V) := by
  intro j' hj' i hi
  have hpos := okE_pos he
  rw [vreg_write s hj hj']
  by_cases e' : j' = j
  · subst e'
    simp only [wrV, if_true, esOf_lit he] at hi ⊢
    have hi16 : i < 16 := by rcases okE_cases he with rfl | rfl | rfl | rfl <;> omega
    rw [if_neg (by unfold vS vL; omega), if_pos (by unfold vS; omega),
      show vS j' i - vS j' 0 = i by unfold vS; omega]
    exact hf i hi
  · have h1 : vL j' ≠ vL j := by unfold vL; omega
    have h2 : ¬ (vS j 0 ≤ vL j' ∧ vL j' < vS j 16) := by unfold vS vL; omega
    simp only [wrV, if_neg h1, if_neg h2, if_neg e'] at hi ⊢
    have hi16 : i < 16 := by
      have := esOf_ok (σ.regs (vL j'))
      rcases okE_cases this with h | h | h | h <;> rw [h] at hi <;> omega
    rw [if_neg (by unfold vS vL; omega), if_neg (by unfold vS; omega)]
    exact h j' hj' i hi

theorem wrV_lo (σ : Side) (j e : Nat) (f : Nat → Tm) {x : Nat} (hx : x < 64) :
    (wrV σ j e f).regs x = σ.regs x := by
  simp only [wrV]
  rw [if_neg (by unfold vL; omega), if_neg (by unfold vS; omega)]

theorem rep_wrV {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) {j e : Nat}
    (hj : j < 32) (he : okE e = true) {f : Nat → Tm} {V : BitVec 128}
    (hf : ∀ i, i < 128 / e → (f i).W ρ = laneN V e i) :
    Rep ρ (wrV σ j e f) (s.writeVReg128 (BitVec.ofNat 5 j) V) := by
  obtain ⟨hp, hl, hr, hfl, hm, hv⟩ := h
  refine ⟨hp, hl, ?_, ?_, hm, vrep_wrV hv hj he hf⟩
  · intro r hr'
    have := hr r hr'
    simp only [NoCompiler.Rel.Gen.get, wrV_lo σ j e f (show r < 64 by omega)]
    exact this
  · intro k hk hb
    have hk' : 32 + k < 64 := by have : k < 7 := hk; omega
    simp only [NoCompiler.Rel.Gen.get, wrV_lo σ j e f hk'] at hb ⊢
    exact hfl k hk hb

/-! ## Reading a lane -/

theorem lmaskW_getLsbD {e : Nat} (he : e < 64) (t : Nat) : (lmaskW e).getLsbD t = (decide (t < 64) && decide (t < e)) := by
  simp only [lmaskW, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]

theorem mskT_getLsbD (ρ : Env) {e : Nat} (he : e ≤ 64) (t : Tm) (b : Nat) (hb : b < 64) :
    ((mskT e t).W ρ).getLsbD b = (decide (b < e) && (t.W ρ).getLsbD b) := by
  unfold mskT
  split
  · rename_i h32; subst h32
    rw [nf_W]
    simp only [Tm.W_rop, evalR, LinW.W_toTm, Tm.W_lit, BitVec.getLsbD_and,
      lmaskW_getLsbD (show 32 < 64 by decide), hb]
    have h := strip32M_eval ρ (lin t)
    rw [lin_eval] at h
    by_cases hb32 : b < 32
    · have := congrArg (fun x => x.getLsbD b) h
      simp only [BitVec.getLsbD_setWidth, hb32, decide_true, Bool.true_and] at this
      simp [hb32, this]
    · simp [hb32]
  split
  · rename_i _ h
    rw [nf_W]; simp only [Tm.W_rop, evalR, Tm.W_lit, BitVec.getLsbD_and, lmaskW_getLsbD h, hb]
    cases (t.W ρ).getLsbD b <;> simp
  · have : b < e := by omega
    simp [this]
theorem laneN_getLsbD' (v : BitVec 128) (e i j : Nat) (hj : j < 64) :
    (laneN v e i).getLsbD j = (decide (j < e) && v.getLsbD (j + e * i)) := by
  rw [laneN_getLsbD]; simp [hj]

theorem joinT_getLsbD {ρ : Env} {σ : Side} {s : Arm64.State} {j e0 b K : Nat}
    (hl : ∀ m, m < K → (σ.regs (vS j (b + m))).W ρ = laneN (vreg s j) e0 (b + m)) :
    ∀ k, k ≤ K → ∀ t, t < 64 → ((joinT σ j e0 b k).W ρ).getLsbD t =
      (decide (t < e0 * k) && (vreg s j).getLsbD (t + e0 * b)) := by
  intro k
  induction k with
  | zero => intro _ t _; simp [joinT, Tm.W_lit]
  | succ k ih =>
    intro hk t ht
    simp only [joinT, nf_W, Tm.W_rop, evalR, W_nfSh, evalSh, BitVec.getLsbD_or, ih (by omega) t ht,
      BitVec.getLsbD_shiftLeft, hl k (by omega), ht]
    by_cases h1 : t < e0 * k
    · have : t < e0 * (k + 1) := by rw [Nat.mul_succ]; omega
      simp [h1, this]
    · have hk : t - e0 * k < 64 := by omega
      rw [laneN_getLsbD' _ _ _ _ hk]
      have e2 : t - e0 * k + e0 * (b + k) = t + e0 * b := by
        rw [Nat.mul_add]; omega
      rw [e2]
      by_cases h2 : t < e0 * (k + 1)
      · have : t - e0 * k < e0 := by rw [Nat.mul_succ] at h2; omega
        simp [h1, h2, this]
      · have : ¬ t - e0 * k < e0 := by rw [Nat.mul_succ] at h2; omega
        simp [h1, h2, this]

theorem mskT_W (ρ : Env) {e : Nat} (he : e ≤ 64) (t : Tm) :
    (mskT e t).W ρ = BitVec.ofNat 64 ((t.W ρ).toNat % 2 ^ e) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [mskT_getLsbD ρ he _ j hj, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow]
  simp [hj, BitVec.getLsbD, Bool.and_comm]

theorem loadVal_zx {op : LdOp} (h : zxLd op = true) (f : Word → Byte) (a : Word) :
    loadVal op f a = BitVec.ofNat 64 (readLE f a op.width) := by
  cases op <;> simp_all [zxLd] <;> rfl

theorem readLE_toNat_ofNat (f : Word → Byte) (a : Word) {n : Nat} (hn : n ≤ 8) :
    (BitVec.ofNat 64 (readLE f a n)).toNat = readLE f a n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Machine.readLE_lt f a n)
    (Nat.pow_le_pow_right (by omega) hn : 256 ^ n ≤ 256 ^ 8))]

theorem width_le (op : LdOp) : op.width ≤ 8 := by cases op <;> decide

/-- The bytes of an unsigned load: the load of the bytes a lane cut takes, or `dflt` when it is
    the cut itself. -/
theorem cutLd_W (ρ : Env) {e : Nat} (he : okE e = true) (op : LdOp) (M a : Tm) (k : Nat) {dflt : Tm}
    (hd : dflt.W ρ = (mskT e (nfSh .srli (.ld op M a) (e * k))).W ρ) :
    (cutLd e op M a k dflt).W ρ = (mskT e (nfSh .srli (.ld op M a) (e * k))).W ρ := by
  unfold cutLd
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hz, hw⟩ := hc
    obtain ⟨he8, hb⟩ := okE_bytes he
    rw [mskT_W ρ (okE_le he), W_nfSh, evalSh, Tm.W_ld, Tm.W_ld, loadVal_zx hz,
      loadVal_ldOfWidth _ _ hb, nf_W]
    simp only [Tm.W_rop, evalR, Tm.W_lit]
    congr 1
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      readLE_toNat_ofNat _ _ (width_le op)]
    generalize e / 8 = b at he8 hb hw
    subst he8
    rw [show 2 ^ (8 * b * k) = 256 ^ (k * b) by
        rw [show 8 * b * k = 8 * (k * b) by rw [Nat.mul_assoc, Nat.mul_comm b k], Nat.pow_mul],
      show 2 ^ (8 * b) = 256 ^ b by rw [Nat.pow_mul],
      readLE_digits _ _ (by
        rw [show 8 * b * (k + 1) = 8 * (k * b + b) by
          rw [Nat.mul_succ, Nat.mul_assoc, Nat.mul_comm b k, Nat.mul_add]] at hw
        omega)]
  · exact hd

/-- A mask that keeps the bits a lane cut takes does not change the cut. -/
theorem mskT_srli_keeps (ρ : Env) {e : Nat} (he : okE e = true) {m : Word} {k : Nat}
    (hm : keepsT m e k = true) {x y : Tm} (hxy : x.W ρ = m &&& y.W ρ) :
    (mskT e (nfSh .srli x (e * k))).W ρ = (mskT e (nfSh .srli y (e * k))).W ρ := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [mskT_getLsbD ρ (okE_le he) _ j hj, mskT_getLsbD ρ (okE_le he) _ j hj, W_nfSh, W_nfSh]
  simp only [evalSh, hxy]
  by_cases hje : j < e
  · have hb : (m >>> (e * k)).getLsbD j = true := by
      unfold keepsT at hm
      have h := congrArg (fun v : Word => v.getLsbD j) (beq_iff_eq.mp hm)
      simp only [BitVec.getLsbD_and, lmaskW, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
        hj, hje, decide_true, Bool.and_true] at h
      exact h
    simp only [BitVec.getLsbD_ushiftRight] at hb ⊢
    simp [BitVec.getLsbD_and, hb]
  · simp [hje]

/-- Cutting a lane out of a word: a load of its bytes for an unsigned load, masked or not. -/
theorem cutT_W (ρ : Env) {e : Nat} (he : okE e = true) (t : Tm) (k : Nat) :
    (cutT e t k).W ρ = (mskT e (nfSh .srli t (e * k))).W ρ := by
  unfold cutT
  split
  · exact cutLd_W ρ he _ _ _ _ rfl
  · rename_i m op M a
    split
    · rename_i hm
      rw [cutLd_W ρ he _ _ _ _ (mskT_srli_keeps ρ he hm (by simp [Tm.W_rop, evalR, Tm.W_lit]))]
      exact (mskT_srli_keeps ρ he hm (by simp [Tm.W_rop, evalR, Tm.W_lit])).symm
    · rfl
  · rename_i op M a m
    split
    · rename_i hm
      have hx : (Tm.rop .and (.ld op M a) (.lit m)).W ρ = m &&& (Tm.ld op M a).W ρ := by
        simp [Tm.W_rop, evalR, Tm.W_lit, BitVec.and_comm]
      rw [cutLd_W ρ he _ _ _ _ (mskT_srli_keeps ρ he hm hx)]
      exact (mskT_srli_keeps ρ he hm hx).symm
    · rfl
  · rfl

/-- A lane read at any lane size is the register's lane. -/
theorem rdL_W {ρ : Env} {σ : Side} {s : Arm64.State} (h : VRep ρ σ.regs s) {j e i : Nat}
    (hj : j < 32) (he : okE e = true) (hi : i < 128 / e) :
    (rdL σ j e i).W ρ = laneN (vreg s j) e i := by
  have he0 := esOf_ok (σ.regs (vL j))
  generalize hE : esOf (σ.regs (vL j)) = e0 at he0
  have hlane : ∀ m, m < 128 / e0 → (σ.regs (vS j m)).W ρ = laneN (vreg s j) e0 m := by
    intro m hm; have := h j hj m (by rw [hE]; exact hm); rw [hE] at this; exact this
  unfold rdL
  simp only [hE]
  split
  · rename_i h0; subst h0; exact hlane i hi
  split
  · -- smaller lanes put together
    rename_i h0 h1
    have hd : e0 * (e / e0) = e := by
      rcases okE_cases he with rfl | rfl | rfl | rfl <;>
        rcases okE_cases he0 with rfl | rfl | rfl | rfl <;> simp_all
    have hb : e0 * (i * (e / e0)) = e * i := by rw [Nat.mul_left_comm, hd, Nat.mul_comm]
    apply (laneN_ext _).symm
    intro t ht
    rw [joinT_getLsbD (K := e / e0) (fun m hm => hlane (i * (e / e0) + m) ?_) _ (Nat.le_refl _) t ht,
      hd, hb]
    rcases okE_cases he with rfl | rfl | rfl | rfl <;>
      rcases okE_cases he0 with rfl | rfl | rfl | rfl <;> simp_all <;> omega
  · -- a larger lane cut
    rename_i h0 h1
    rw [cutT_W ρ he]
    apply (laneN_ext _).symm
    intro t ht
    have hl := hlane (i / (e0 / e)) (by
      rcases okE_cases he with rfl | rfl | rfl | rfl <;>
        rcases okE_cases he0 with rfl | rfl | rfl | rfl <;> simp_all <;> omega)
    have hd : e * (e0 / e) = e0 := by
      rcases okE_cases he with rfl | rfl | rfl | rfl <;>
        rcases okE_cases he0 with rfl | rfl | rfl | rfl <;> simp_all
    have hr : 0 < e0 / e := by
      rcases okE_cases he with rfl | rfl | rfl | rfl <;>
        rcases okE_cases he0 with rfl | rfl | rfl | rfl <;> simp_all
    generalize e0 / e = r at hd hr hl ⊢
    subst hd
    have hidx : e * (i % r) + t + e * r * (i / r) = t + e * i := by
      rw [Nat.mul_assoc, Nat.add_right_comm, ← Nat.mul_add, Nat.mod_add_div]; omega
    have hmod : e * (i % r) + e ≤ e * r := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left e (Nat.mod_lt _ hr)
    rw [mskT_getLsbD ρ (okE_le he) _ t ht, W_nfSh, evalSh, BitVec.getLsbD_ushiftRight, hl,
      laneN_getLsbD, hidx]
    have := okE_le he0
    by_cases ht' : t < e
    · simp [ht', show e * (i % r) + t < 64 by omega, show e * (i % r) + t < e * r by omega]
    · simp [ht']

end NoCompiler.ISA.AArch64.Rel
