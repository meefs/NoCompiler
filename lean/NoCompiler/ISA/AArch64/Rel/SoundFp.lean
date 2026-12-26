import NoCompiler.ISA.AArch64.Rel.SoundVecMove
import NoCompiler.FP.Sqrt

/-!
Floating point as uninterpreted functions (`fpStep`, Exec.lean): each covered operation's result
is `fpU`'s value of its operands (SoundStep.lean), upstream's operation; FPSR, which the
operations update, is not part of the symbolic state (nothing observed reads it).
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.Rel Arm64

section
variable {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}

theorem fpRd_W (C : Ctx ld ρ σ s p) (r : BitVec 5) : (fpRd σ r).W ρ = (s.readVReg128 r).truncate 64 := by
  unfold fpRd; rw [rdL_V C r (by decide) (by decide), laneN_64_0]

theorem trunc32_of_64 (V : BitVec 128) : ((V.truncate 64).truncate 32) = V.truncate 32 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

/-- A scalar result written: lane 0 the value, lane 1 zero. -/
theorem cov_fpWr (C : Ctx ld ρ σ s p) (rd : BitVec 5) {t : Tm} {x : Word} (ht : t.W ρ = x) (F : BitVec 32) :
    Cov ρ (((s.writeVReg128 rd (x.zeroExtend 128)).orFpsr F).advancePC)
      (.next { fpWr σ rd t with pc := some (p + 4) }) := by
  have := cov_wrV C rd (e := 64) (by decide) (f := fun i => if i = 0 then t else .lit 0)
    (V := x.zeroExtend 128) (fun i hi => by
      rw [laneN_zext64]
      by_cases h : i = 0 <;> simp [h, ht, Tm.W_lit])
  exact this

theorem cov_w32 (C : Ctx ld ρ σ s p) (rd : BitVec 5) {t : Tm} {v : BitVec 32}
    (ht : t.W ρ = v.zeroExtend 64) (F : BitVec 32) :
    Cov ρ (((s.writeVReg32 rd v).orFpsr F).advancePC) (.next { fpWr σ rd t with pc := some (p + 4) }) := by
  have e : s.writeVReg32 rd v = s.writeVReg128 rd ((v.zeroExtend 64).zeroExtend 128) := by
    simp only [State.writeVReg32]; congr 1
  rw [e]; exact cov_fpWr C rd ht F

theorem cov_w64 (C : Ctx ld ρ σ s p) (rd : BitVec 5) {t : Tm} {v : Word} (ht : t.W ρ = v) (F : BitVec 32) :
    Cov ρ (((s.writeVReg64 rd v).orFpsr F).advancePC) (.next { fpWr σ rd t with pc := some (p + 4) }) :=
  cov_fpWr C rd ht F

theorem cov_w32' (C : Ctx ld ρ σ s p) (rd : BitVec 5) {t : Tm} {v : BitVec 32}
    (ht : t.W ρ = v.zeroExtend 64) :
    Cov ρ ((s.writeVReg32 rd v).advancePC) (.next { fpWr σ rd t with pc := some (p + 4) }) :=
  cov_w32 C rd ht 0

theorem cov_w64' (C : Ctx ld ρ σ s p) (rd : BitVec 5) {t : Tm} {v : Word} (ht : t.W ρ = v) :
    Cov ρ ((s.writeVReg64 rd v).advancePC) (.next { fpWr σ rd t with pc := some (p + 4) }) :=
  cov_fpWr C rd ht 0

theorem fpK_tag {t : Nat} (ht : t < 16) (d : Bool) (f : Nat) : fpK t d f % 16 = t := by
  unfold fpK; omega
theorem fpK_dbl (t : Nat) (ht : t < 16) (d : Bool) (f : Nat) :
    (fpK t d f / 16 % 2 == 1) = d := by
  unfold fpK; cases d <;> simp <;> omega
theorem fpK_f (t : Nat) (ht : t < 16) (d : Bool) (f : Nat) : fpK t d f / 32 = f := by
  unfold fpK; cases d <;> simp <;> omega

theorem bv_ofNat_toNat {n : Nat} (x : BitVec n) : BitVec.ofNat n x.toNat = x := by simp

theorem fpDbl_cases {ftype : BitVec 2} {dbl : Bool} (h : fpDbl ftype = some dbl) :
    (ftype = 0#2 ∧ dbl = false) ∨ (ftype = 1#2 ∧ dbl = true) := by
  unfold fpDbl at h; split at h
  · cases h; exact .inl ⟨by assumption, rfl⟩
  · split at h
    · cases h; exact .inr ⟨by assumption, rfl⟩
    · cases h

theorem uf_W (C : Ctx ld ρ σ s p) (k : Nat) (a b c : Tm) :
    (Tm.uf k a b c).W ρ = fpU k (a.W ρ) (b.W ρ) (c.W ρ) := by
  show ρ.u k (a.eval ρ).W (b.eval ρ).W (c.eval ρ).W = _
  rw [C.uf]; rfl

theorem fpRd32 (C : Ctx ld ρ σ s p) (r : BitVec 5) : ((fpRd σ r).W ρ).truncate 32 = s.readVReg32 r := by
  rw [fpRd_W C, trunc32_of_64]; rfl

theorem mskT32_fpRd (C : Ctx ld ρ σ s p) (r : BitVec 5) :
    (mskT 32 (fpRd σ r)).W ρ = (s.readVReg32 r).zeroExtend 64 := by
  rw [mskT_W ρ (by decide), fpRd_W C]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, State.readVReg32]

theorem cov_fp3 (C : Ctx ld ρ σ s p) (ftype : BitVec 2) (o1 : Bool) (rm : BitVec 5) (o0 : Bool) (ra rn rd : BitVec 5)
    {σ' : Side} (hv : fpStep σ (.fpDataProc3 ftype o1 rm o0 ra rn rd) = some σ') :
    Cov ρ (exec (.fpDataProc3 ftype o1 rm o0 ra rn rd) s) (.next { σ' with pc := some (p + 4) }) := by
  simp only [fpStep] at hv
  split at hv
  · rename_i dbl hd
    simp only [Option.some.injEq] at hv; subst hv
    have hf : (((if o1 then 1 else 0) + 2 * (if o0 then 1 else 0)) % 2 == 1) = o1 ∧
        (((if o1 then 1 else 0) + 2 * (if o0 then 1 else 0)) / 2 % 2 == 1) = o0 := by
      cases o1 <;> cases o0 <;> decide
    rcases fpDbl_cases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [NoCompiler.ISA.AArch64.exec, execInstWithSvc, if_true]
      refine cov_w32 C rd ?_ _
      rw [uf_W C]
      simp only [fpU, fpK_tag (show 2 < 16 by decide), fpK_dbl 2 (by decide), fpK_f 2 (by decide), hf.1, hf.2,
        Bool.false_eq_true, if_false]
      rw [fpRd32 C, fpRd32 C, fpRd32 C]
    · simp only [NoCompiler.ISA.AArch64.exec, execInstWithSvc, if_true, Bool.false_eq_true, if_false]
      refine cov_w64 C rd ?_ _
      rw [uf_W C, fpRd_W C, fpRd_W C, fpRd_W C]
      simp only [fpU, fpK_tag (show 2 < 16 by decide), fpK_dbl 2 (by decide), fpK_f 2 (by decide), hf.1, hf.2,
        if_true]
      rfl
  · cases hv

theorem cov_fp2 (C : Ctx ld ρ σ s p) (ftype : BitVec 2) (rm : BitVec 5) (opc : BitVec 4) (rn rd : BitVec 5)
    {σ' : Side} (hv : fpStep σ (.fpDataProc2 ftype rm opc rn rd) = some σ') :
    Cov ρ (exec (.fpDataProc2 ftype rm opc rn rd) s) (.next { σ' with pc := some (p + 4) }) := by
  simp only [fpStep] at hv
  split at hv
  · rename_i dbl hd
    split at hv
    · rename_i h8
      simp only [Option.some.injEq] at hv; subst hv
      have h' : (opc <= 8#4) = true := by simp [BitVec.le_def, h8]
      rcases fpDbl_cases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [NoCompiler.ISA.AArch64.exec, execInstWithSvc, h', if_true]
        refine cov_w32 C rd ?_ _
        rw [uf_W C]
        simp only [fpU, fpK_tag (show 1 < 16 by decide), fpK_dbl 1 (by decide), fpK_f 1 (by decide),
          bv_ofNat_toNat, Bool.false_eq_true, if_false]
        rw [fpRd32 C, fpRd32 C]
      · simp only [NoCompiler.ISA.AArch64.exec, execInstWithSvc, h', if_true]
        refine cov_w64 C rd ?_ _
        rw [uf_W C, fpRd_W C, fpRd_W C]
        simp only [fpU, fpK_tag (show 1 < 16 by decide), fpK_dbl 1 (by decide), fpK_f 1 (by decide),
          bv_ofNat_toNat, if_true]
        rfl
    · cases hv
  · cases hv

theorem laneN_32_1 (V : BitVec 128) : laneN V 32 1 = (V.extractLsb' 32 32).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [laneN, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth]

theorem cov_faddp (C : Ctx ld ρ σ s p) (sz : Bool) (rn rd : BitVec 5)
    {σ' : Side} (hv : fpStep σ (.simdFaddpScalar sz rn rd) = some σ') :
    Cov ρ (exec (.simdFaddpScalar sz rn rd) s) (.next { σ' with pc := some (p + 4) }) := by
  simp only [fpStep, Option.some.injEq] at hv; subst hv
  cases sz
  · simp only [NoCompiler.ISA.AArch64.exec, execInstWithSvc, Bool.false_eq_true, if_false]
    refine cov_w32 C rd ?_ _
    rw [uf_W C, rdL_V C rn (by decide) (by decide), rdL_V C rn (by decide) (by decide), laneN_32_0,
      laneN_32_1]
    simp only [fpU, fpK_tag (show 1 < 16 by decide), fpK_dbl 1 (by decide), fpK_f 1 (by decide),
      Bool.false_eq_true, if_false]
    congr 2 <;> apply BitVec.eq_of_toNat_eq <;> simp [BitVec.toNat_setWidth]
  · simp only [NoCompiler.ISA.AArch64.exec, execInstWithSvc, if_true]
    refine cov_w64 C rd ?_ _
    rw [uf_W C, rdL_V C rn (by decide) (by decide), rdL_V C rn (by decide) (by decide), laneN_64_0,
      laneN_64_1]
    simp only [fpU, fpK_tag (show 1 < 16 by decide), fpK_dbl 1 (by decide), fpK_f 1 (by decide), if_true]
    rfl

theorem bv6_of {x : BitVec 6} {n : Nat} (h : x.toNat = n) (hn : n < 64) : x = BitVec.ofNat 6 n := by
  apply BitVec.eq_of_toNat_eq; simp [h, Nat.mod_eq_of_lt hn]

theorem cov_fp1 (C : Ctx ld ρ σ s p) (ftype : BitVec 2) (opc : BitVec 6) (rn rd : BitVec 5)
    {σ' : Side} (hv : fpStep σ (.fpDataProc1 ftype opc rn rd) = some σ') :
    Cov ρ (exec (.fpDataProc1 ftype opc rn rd) s) (.next { σ' with pc := some (p + 4) }) := by
  simp only [fpStep] at hv
  split at hv
  · rename_i dbl hd
    rcases fpDbl_cases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · split at hv
      · rename_i h0; subst h0; simp only [Option.some.injEq] at hv; subst hv
        exact cov_w32' C rd (by simp only [Bool.false_eq_true, if_false]; exact mskT32_fpRd C rn)
      split at hv
      · rename_i _ h5; obtain ⟨-, rfl⟩ := h5; simp only [Option.some.injEq] at hv; subst hv
        refine cov_w64 C rd ?_ _
        rw [uf_W C]; simp only [fpU, fpK_tag (show 4 < 16 by decide)]; rw [fpRd32 C]
      split at hv
      · rename_i _ _ h4; cases h4.1
      split at hv
      · rename_i _ _ _ h1; simp only [Option.some.injEq] at hv; subst hv
        have h123 : opc.toNat = 1 ∨ opc.toNat = 2 ∨ opc.toNat = 3 := by simp [fp1Op] at h1; omega
        have hval : ∀ o : BitVec 6, o.toNat = opc.toNat →
            (Tm.uf (fpK 3 false opc.toNat) (fpRd σ rn) (.lit 0) (.lit 0)).W ρ =
              (evalFp1Op32 o (s.readVReg32 rn)).zeroExtend 64 := by
          intro o ho
          rw [uf_W C]
          simp only [fpU, fpK_tag (show 3 < 16 by decide), fpK_dbl 3 (by decide), fpK_f 3 (by decide),
            Bool.false_eq_true, if_false]
          rw [fpRd32 C, ← ho, bv_ofNat_toNat]
        rcases h123 with h | h | h <;> rw [bv6_of h (by decide)] at hval ⊢
        · exact cov_w32' C rd (hval _ rfl)
        · exact cov_w32' C rd (hval _ rfl)
        · exact cov_w32 C rd (hval _ rfl) _
      · cases hv
    · split at hv
      · rename_i h0; subst h0; simp only [Option.some.injEq] at hv; subst hv
        exact cov_w64' C rd (by simp only [if_true]; rw [fpRd_W C]; rfl)
      split at hv
      · rename_i _ h5; cases h5.1
      split at hv
      · rename_i _ _ h4; obtain ⟨-, rfl⟩ := h4; simp only [Option.some.injEq] at hv; subst hv
        refine cov_w32 C rd ?_ _
        rw [uf_W C, fpRd_W C]; simp only [fpU, fpK_tag (show 5 < 16 by decide)]; rfl
      split at hv
      · rename_i _ _ _ h1; simp only [Option.some.injEq] at hv; subst hv
        have h123 : opc.toNat = 1 ∨ opc.toNat = 2 ∨ opc.toNat = 3 := by simp [fp1Op] at h1; omega
        have hval : ∀ o : BitVec 6, o.toNat = opc.toNat →
            (Tm.uf (fpK 3 true opc.toNat) (fpRd σ rn) (.lit 0) (.lit 0)).W ρ = evalFp1Op64 o (s.readVReg64 rn) := by
          intro o ho
          rw [uf_W C, fpRd_W C]
          simp only [fpU, fpK_tag (show 3 < 16 by decide), fpK_dbl 3 (by decide), fpK_f 3 (by decide), if_true]
          rw [← ho, bv_ofNat_toNat]; rfl
        rcases h123 with h | h | h <;> rw [bv6_of h (by decide)] at hval ⊢
        · exact cov_w64' C rd (hval _ rfl)
        · exact cov_w64' C rd (hval _ rfl)
        · exact cov_w64 C rd (hval _ rfl) _
      · cases hv
  · cases hv

theorem cov_fpImm (C : Ctx ld ρ σ s p) (ftype : BitVec 2) (imm8 : BitVec 8) (rd : BitVec 5)
    {σ' : Side} (hv : fpStep σ (.fpImm ftype imm8 rd) = some σ') :
    Cov ρ (exec (.fpImm ftype imm8 rd) s) (.next { σ' with pc := some (p + 4) }) := by
  simp only [fpStep] at hv
  split at hv
  · rename_i hd; simp only [Option.some.injEq] at hv; subst hv
    rcases fpDbl_cases hd with ⟨rfl, -⟩ | ⟨_, h⟩
    · exact cov_w32' C rd (by simp [Tm.W_lit])
    · cases h
  · rename_i hd; simp only [Option.some.injEq] at hv; subst hv
    rcases fpDbl_cases hd with ⟨_, h⟩ | ⟨rfl, -⟩
    · cases h
    · exact cov_w64' C rd (by simp [Tm.W_lit])
  · cases hv

theorem flOk_uf (C : Ctx ld ρ σ s p) (k : Nat) (a b : Tm) (x : Bool)
    (h : fpU k (a.W ρ) (b.W ρ) 0 = bool64 x) :
    FlOk ρ (Tm.br .bne (Tm.uf k a b (.lit 0)) (.lit 0)) x := by
  intro _
  simp only [Tm.B, Tm.eval, evalBr]
  show (ρ.u k (a.eval ρ).W (b.eval ρ).W ((Tm.lit 0).eval ρ).W != 0) = x
  rw [C.uf]; simp only [Tm.eval_W, Tm.W_lit]; rw [h]; cases x <;> decide

theorem fpCmp_v_self (fmt : FpFormat) (s : Bool) (r : BitVec fmt.width) :
    (fpCmp fmt s r r).1.v = fpIsNaN fmt r := by
  unfold fpCmp
  cases h : fpIsNaN fmt r
  · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split <;> rfl
  · simp

/-- `sqrtArg`'s flag: V of comparing `√m` with itself is `m`'s `lt` against `0`. -/
theorem fpU_sqrtV (dbl : Bool) (sg : Nat) (hs : sg < 2) (w : Word) :
    fpU (fpK 6 dbl (sg + 2 * 4)) w 0 0 =
      fpU (fpK 6 dbl (sg + 2 * 3)) (fpU (fpK 3 dbl 3) w 0 0) (fpU (fpK 3 dbl 3) w 0 0) 0 := by
  simp only [fpU, fpK_tag (show 6 < 16 by decide), fpK_tag (show 3 < 16 by decide),
    fpK_dbl 6 (by decide), fpK_dbl 3 (by decide), fpK_f 6 (by decide), fpK_f 3 (by decide)]
  have h4 : (sg + 2 * 4) / 2 = 4 := by omega
  have h3 : (sg + 2 * 3) / 2 = 3 := by omega
  have hm : ((sg + 2 * 4) % 2 == 1) = ((sg + 2 * 3) % 2 == 1) := by
    congr 1; omega
  rw [h4, h3, hm]
  generalize ((sg + 2 * 3) % 2 == 1) = b
  cases dbl
  · simp only [Bool.false_eq_true, ↓reduceIte, flagOf]
    have e : ∀ x : BitVec 32, (BitVec.truncate 32 (BitVec.zeroExtend 64 x)) = x := by
      intro x; apply BitVec.eq_of_toNat_eq; simp
    rw [e]
    have h1 := fpCmp_v_self fpFormat32 b (evalFp1Op32 3#6 (w.truncate 32))
    have h2 := FP.fpSqrt32_nan b (w.truncate 32)
    congr 1
    exact (h1.trans h2).symm
  · simp only [↓reduceIte, flagOf]
    have h1 := fpCmp_v_self fpFormat64 b (evalFp1Op64 3#6 w)
    have h2 := FP.fpSqrt64_nan b w
    congr 1
    exact (h1.trans h2).symm

theorem flOk_sqrtV (C : Ctx ld ρ σ s p) {dbl : Bool} {sg : Nat} (hs : sg < 2) {a b : Tm} {x : Bool}
    (h3 : fpU (fpK 6 dbl (sg + 2 * 3)) (a.W ρ) (b.W ρ) 0 = bool64 x) :
    FlOk ρ (match sqrtArg dbl a b with
      | some m => Tm.br .bne (.uf (fpK 6 dbl (sg + 2 * 4)) m (.lit 0) (.lit 0)) (.lit 0)
      | none => Tm.br .bne (.uf (fpK 6 dbl (sg + 2 * 3)) a b (.lit 0)) (.lit 0)) x := by
  split
  · rename_i m hm
    unfold sqrtArg at hm
    split at hm
    · rename_i hab
      have hab : a = b := by simpa using hab
      subst hab
      split at hm
      · rename_i k m'
        split at hm
        · rename_i hk
          cases hm; subst hk
          apply flOk_uf C
          rw [Tm.W_lit, fpU_sqrtV dbl sg hs, ← h3]
          have hW : (Tm.uf (fpK 3 dbl 3) m (.lit 0#64) (.lit 0#64)).W ρ = fpU (fpK 3 dbl 3) (m.W ρ) 0 0 := by
            show (ρ.u _ (m.eval ρ).W ((Tm.lit 0).eval ρ).W ((Tm.lit 0).eval ρ).W) = _
            rw [C.uf]; simp only [Tm.eval_W, Tm.W_lit]
          rw [hW]
        · cases hm
      · cases hm
    · cases hm
  · exact flOk_uf C _ _ _ _ h3

theorem cov_fpCompare (C : Ctx ld ρ σ s p) (ftype : BitVec 2) (rm : BitVec 5) (op : BitVec 2) (rn : BitVec 5)
    (opc2 : BitVec 5) {σ' : Side} (hv : fpStep σ (.fpCompare ftype rm op rn opc2) = some σ') :
    Cov ρ (exec (.fpCompare ftype rm op rn opc2) s) (.next { σ' with pc := some (p + 4) }) := by
  simp only [fpStep] at hv
  split at hv
  · rename_i dbl hd
    split at hv
    · rename_i hc
      simp only [Option.some.injEq] at hv; subst hv
      obtain ⟨rfl, ho⟩ := hc
      have key : ∀ (sig : Bool) (b : Tm) (rhs : Word), b.W ρ = rhs →
          (∀ j, fpU (fpK 6 dbl ((if sig then 1 else 0) + 2 * j)) ((fpRd σ rn).W ρ) (b.W ρ) 0 =
            bool64 (flagOf (if dbl then evalFpCmp64 sig ((s.readVReg128 rn).truncate 64) rhs
              else evalFpCmp32 sig (s.readVReg32 rn) (rhs.truncate 32)) j)) := by
        intro sig b rhs hb j
        simp only [fpU, fpK_tag (show 6 < 16 by decide), fpK_dbl 6 (by decide), fpK_f 6 (by decide), hb,
          fpRd_W C]
        have h1 : (((if sig then 1 else 0) + 2 * j) % 2 == 1) = sig := by cases sig <;> simp <;> omega
        have h2 : ((if sig then 1 else 0) + 2 * j) / 2 = j := by cases sig <;> simp <;> omega
        rw [h1, h2]
        cases dbl
        · simp only [Bool.false_eq_true, if_false, trunc32_of_64]; rfl
        · rfl
      have hx : ∃ F, exec (.fpCompare ftype rm 0#2 rn opc2) s = ((s.setPState (if dbl then
          evalFpCmp64 (opc2.getLsbD 4) (s.readVReg64 rn) (if opc2.getLsbD 3 then 0#64 else s.readVReg64 rm)
          else evalFpCmp32 (opc2.getLsbD 4) (s.readVReg32 rn)
            (if opc2.getLsbD 3 then 0#32 else s.readVReg32 rm))).orFpsr F).advancePC := by
        rcases fpDbl_cases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ho with rfl | rfl | rfl | rfl <;>
          exact ⟨_, rfl⟩
      obtain ⟨F, hx⟩ := hx
      rw [hx]
      have hb : (if opc2.getLsbD 3 then Tm.lit 0 else fpRd σ rm).W ρ =
          if opc2.getLsbD 3 then 0#64 else s.readVReg64 rm := by
        split <;> simp [Tm.W_lit, fpRd_W C]; rfl
      have k2 := key (opc2.getLsbD 4) _ _ hb
      have e32 : ((if opc2.getLsbD 3 then 0#64 else s.readVReg64 rm).truncate 32) =
          (if opc2.getLsbD 3 then 0#32 else s.readVReg32 rm) := by
        split
        · rfl
        · exact trunc32_of_64 _
      rw [e32] at k2
      have hsig : (if opc2.getLsbD 4 = true then 1 else 0) = (if opc2.getLsbD 4 then 1 else 0) := rfl
      refine rep_advance (rep_setFl C.rep _ (flOk_uf C _ _ _ _ (k2 0)) (flOk_uf C _ _ _ _ (k2 1))
        (flOk_uf C _ _ _ _ (k2 2)) (flOk_sqrtV C (by split <;> decide) (k2 3)) (flOk_uf C _ _ _ _ (k2 4))
        (flOk_uf C _ _ _ _ (k2 5)) (flOk_uf C _ _ _ _ (k2 6))) ?_
      exact C.pc
    · cases hv
  · cases hv

theorem cov_fpCondSelect (C : Ctx ld ρ σ s p) (ftype : BitVec 2) (rm : BitVec 5) (cond : BitVec 4)
    (rn rd : BitVec 5) {σ' : Side} (hv : fpStep σ (.fpCondSelect ftype rm cond rn rd) = some σ') :
    Cov ρ (exec (.fpCondSelect ftype rm cond rn rd) s) (.next { σ' with pc := some (p + 4) }) := by
  simp only [fpStep] at hv
  split at hv
  · rename_i dbl c hd hc
    simp only [Option.some.injEq] at hv; subst hv
    have hcB := condT_sound C.rep hc
    rcases fpDbl_cases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show exec (.fpCondSelect 0#2 rm cond rn rd) s = (s.writeVReg32 rd
          (if ConditionHolds (CondCode.ofBits cond) s.pstate then s.readVReg32 rn else s.readVReg32 rm)).advancePC
          from rfl]
      refine cov_w32' C rd ?_
      simp only [Bool.false_eq_true, if_false, W_nfIte, hcB, mskT32_fpRd C]
      split <;> rfl
    · rw [show exec (.fpCondSelect 1#2 rm cond rn rd) s = (s.writeVReg64 rd
          (if ConditionHolds (CondCode.ofBits cond) s.pstate then s.readVReg64 rn else s.readVReg64 rm)).advancePC
          from rfl]
      refine cov_w64' C rd ?_
      simp only [if_true, W_nfIte, hcB, fpRd_W C]
      split <;> rfl
  · cases hv

theorem cov_fpConv (C : Ctx ld ρ σ s p) (sf : Bool) (ftype rmode : BitVec 2) (opc : BitVec 3) (rn rd : BitVec 5)
    {σ' : Side} (hv : fpStep σ (.fmovGprVec sf ftype rmode opc rn rd) = some σ') :
    Cov ρ (exec (.fmovGprVec sf ftype rmode opc rn rd) s) (.next { σ' with pc := some (p + 4) }) := by
  simp only [fpStep] at hv
  split at hv
  · rename_i dbl hd
    split at hv
    · -- to a general register
      rename_i ho
      simp only [Option.some.injEq] at hv; subst hv
      have ho' : opc = 0#3 ∨ opc = 1#3 := ho
      rcases fpDbl_cases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases sf <;> rcases ho' with rfl | rfl <;>
        rcases bv2_cases rmode with rfl | rfl | rfl | rfl <;>
      · show Cov ρ (((s.writeReg64 (Reg.fromZRBits rd) _).orFpsr _).advancePC) _
        refine rep_advance (rep_wr64 C.rep _ ?_) (by rw [writeReg64_pc, C.pc])
        rw [uf_W C]
        first | (rw [← fpRd32 C]; rfl) | (rw [fpRd_W C]; rfl)
    · split at hv
      · rename_i _ ho
        simp only [Option.some.injEq] at hv; subst hv
        obtain ⟨rfl, ho'⟩ := ho
        have hx := rd64_W C.rep (Reg.fromZRBits rn)
        rcases fpDbl_cases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases sf <;> rcases ho' with rfl | rfl <;>
          · show Cov ρ (((s.writeVReg32 rd _).orFpsr _).advancePC) _
            refine cov_w32 C rd ?_ _
            rw [uf_W C, hx]; rfl
        · cases sf <;> rcases ho' with rfl | rfl <;>
          · show Cov ρ (((s.writeVReg64 rd _).orFpsr _).advancePC) _
            refine cov_w64 C rd ?_ _
            rw [uf_W C, hx]; rfl
      · cases hv
  · cases hv

/-- A floating-point step: `fpStep`'s state represents upstream's successor. -/
theorem cov_fpMatch (C : Ctx ld ρ σ s p) (i : Arm64.Instr)
    (H : ∀ σ', fpStep σ i = some σ' → Cov ρ (exec i s) (.next { σ' with pc := some (p + 4) })) :
    Cov ρ (exec i s) (match fpStep σ i with
      | some σ' => Res.next { σ' with pc := some (p + 4) }
      | none => .stuck) := by
  split
  · rename_i σ' h; exact H σ' h
  · trivial

theorem cov_fmovGprVec (C : Ctx ld ρ σ s p) (sf : Bool) (ftype rmode : BitVec 2) (opc : BitVec 3)
    (rn rd : BitVec 5) :
    Cov ρ (exec (.fmovGprVec sf ftype rmode opc rn rd) s)
      (step1 ld p (.fmovGprVec sf ftype rmode opc rn rd) σ) := by
  have hv := C.rep.vrep
  simp only [step1]
  split
  · rename_i ho; subst ho
    split
    · rename_i h; obtain ⟨rfl, rfl, rfl⟩ := h
      rw [show exec (.fmovGprVec false 0#2 0#2 6#3 rn rd) s =
        (s.writeReg64 (Reg.fromZRBits rd) ((s.readVReg32 rn).zeroExtend 64)).advancePC from rfl]
      refine rep_advance (rep_wr64 C.rep _ ?_) (by rw [writeReg64_pc, C.pc])
      rw [rdL_V C rn (by decide) (by decide), laneN_32_0]; rfl
    split
    · rename_i h; obtain ⟨rfl, rfl, rfl⟩ := h
      rw [show exec (.fmovGprVec true 1#2 0#2 6#3 rn rd) s =
        (s.writeReg64 (Reg.fromZRBits rd) (s.readVReg64 rn)).advancePC from rfl]
      refine rep_advance (rep_wr64 C.rep _ ?_) (by rw [writeReg64_pc, C.pc])
      rw [rdL_V C rn (by decide) (by decide), laneN_64_0]; rfl
    split
    · rename_i h; obtain ⟨rfl, rfl, rfl⟩ := h
      rw [show exec (.fmovGprVec true 2#2 1#2 6#3 rn rd) s =
        (s.writeReg64 (Reg.fromZRBits rd) ((s.readVReg128 rn).extractLsb' 64 64)).advancePC from rfl]
      refine rep_advance (rep_wr64 C.rep _ ?_) (by rw [writeReg64_pc, C.pc])
      rw [rdL_V C rn (by decide) (by decide), laneN_64_1]
    · trivial
  split
  · rename_i _ ho; subst ho
    split
    · rename_i h; obtain ⟨rfl, rfl, rfl⟩ := h
      rw [show exec (.fmovGprVec false 0#2 0#2 7#3 rn rd) s =
        (s.writeVReg128 rd (((s.readReg64 (Reg.fromZRBits rn)).truncate 32).zeroExtend 128)).advancePC from rfl]
      apply cov_wrV C rd (by decide)
      intro i _
      rw [laneN_zext32]
      split
      · rw [mskT_W ρ (by decide), rd64_W C.rep]
      · rfl
    split
    · rename_i h; obtain ⟨rfl, rfl, rfl⟩ := h
      rw [show exec (.fmovGprVec true 1#2 0#2 7#3 rn rd) s =
        (s.writeVReg128 rd ((s.readReg64 (Reg.fromZRBits rn)).zeroExtend 128)).advancePC from rfl]
      apply cov_wrV C rd (by decide)
      intro i _
      rw [laneN_zext64]
      split
      · rw [rd64_W C.rep]
      · rfl
    split
    · rename_i h; obtain ⟨rfl, rfl, rfl⟩ := h
      rw [show exec (.fmovGprVec true 2#2 1#2 7#3 rn rd) s =
        (s.writeVReg128 rd (s.readReg64 (Reg.fromZRBits rn) ++ (s.readVReg128 rd).truncate 64)).advancePC from rfl]
      apply cov_wrV C rd (by decide)
      intro i hi
      have hi2 : i < 2 := hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · rw [laneN_app64 _ _ 0 (by decide)]; simp only [if_true]
        rw [rdL_V C rd (by decide) (by decide), laneN_64_0]
      · rw [laneN_app64 _ _ 1 (by decide)]; simp only [Nat.one_ne_zero, if_false, if_true]
        rw [rd64_W C.rep]
    · trivial
  · exact cov_fpMatch C _ (fun _ h => cov_fpConv C _ _ _ _ _ _ h)


end

end NoCompiler.ISA.AArch64.Rel
