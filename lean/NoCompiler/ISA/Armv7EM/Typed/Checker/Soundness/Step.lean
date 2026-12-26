import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness.Core
import NoCompiler.ISA.Armv7EM.Rel.CallProof
import NoCompiler.Typed.Point.Store

/-!
Single-instruction and call soundness helpers for the ARMv7E-M typed checker (`Check.lean`).
-/

namespace NoCompiler.ISA.Armv7EM.Typed
open NoCompiler.Typed NoCompiler.Logic

/-! ## Offset parity, `pcOf` bounds, and `popcount16` -/

theorem offsetsOk_even : ∀ (l : List Nat) (a : Nat),
    NoCompiler.ISA.Armv7EM.Typed.Fn.offsetsOk l = true → l.head? = some a → a % 2 = 0 →
    ∀ k, (l.getD k 0) % 2 = 0
  | [], _, h, _, _, _ => by cases h
  | [x], a, _, hh, ha, k => by
    simp at hh; subst hh
    cases k <;> simp [ha]
  | x :: y :: rest, a, h, hh, ha, k => by
    simp at hh; subst hh
    unfold NoCompiler.ISA.Armv7EM.Typed.Fn.offsetsOk at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    have hy : y % 2 = 0 := by rcases h.1 with rfl | rfl <;> omega
    cases k with
    | zero => simpa using ha
    | succ k' =>
      simpa using offsetsOk_even (y :: rest) y h.2 rfl hy k'

theorem offsetsOk_le_last : ∀ (l : List Nat) (k : Nat),
    NoCompiler.ISA.Armv7EM.Typed.Fn.offsetsOk l = true → k ≤ l.length - 1 → l.getD k 0 ≤ l.getD (l.length - 1) 0
  | [], _, h, _ => by cases h
  | [_], k, _, hk => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simp
  | a :: b :: rest, 0, h, _ => by
    have := offsetsOk_mono (a :: b :: rest) 0 h (by simp)
    omega
  | a :: b :: rest, k + 1, h, hk => by
    unfold NoCompiler.ISA.Armv7EM.Typed.Fn.offsetsOk at h
    simp only [Bool.and_eq_true] at h
    have ih := offsetsOk_le_last (b :: rest) k h.2 (by simp at hk ⊢; omega)
    simpa [List.getD_eq_getElem?_getD] using ih

theorem pcOf_even {f : Fn} (sf : StructFacts f) (k : Nat) :
    (f.pcOf k).getLsbD 0 = false := by
  have hev : (f.offOf k) % 2 = 0 :=
    offsetsOk_even f.offsets 0 sf.offsetsOk sf.offsetsHead (by decide) k
  have hfe : f.entry.toNat % 2 = 0 := by
    have := sf.entryEven
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero] at this
    have : f.entry.toNat % 2 ≠ 1 := by simpa using this
    omega
  unfold Fn.pcOf
  rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [decide_eq_false_iff_not]
  omega

theorem pcOf_lt_exc {f : Fn} (sf : StructFacts f) {k : Nat} (hk : k ≤ f.size) :
    (f.pcOf k).toNat < 0xF0000000 := by
  have hle : f.offOf k ≤ f.byteSize := offsetsOk_le_last f.offsets k sf.offsetsOk hk
  have hnw := sf.noWrap
  unfold Fn.pcOf
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : f.offOf k % 2 ^ 32 = f.offOf k := Nat.mod_eq_of_lt (by omega)
  rw [h1, Nat.mod_eq_of_lt (by omega)]
  omega

theorem pcOf_step {f : Fn} {k : Nat} {w : Nat}
    (hstep : f.offOf (k + 1) = f.offOf k + w) :
    f.pcOf k + BitVec.ofNat 32 w = f.pcOf (k + 1) := by
  unfold Fn.pcOf
  rw [hstep]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem even_or_one_toNat {x : Word32} (hx : x.getLsbD 0 = false) :
    (x ||| 1#32).toNat = x.toNat + 1 := by
  have hmod2 : x.toNat % 2 = 0 := by
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero] at hx
    have : x.toNat % 2 ≠ 1 := by simpa using hx
    omega
  have hnat : ∀ q : Nat, (2 * q) ||| 1 = 2 * q + 1 := fun q => by
    apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_or]
    cases j with
    | zero => simp [Nat.testBit_zero]
    | succ m =>
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
        show (1 : Nat) / 2 = 0 from rfl, Nat.zero_testBit, Bool.or_false]
      congr 1; omega
  have hq : x.toNat = 2 * (x.toNat / 2) := by omega
  rw [BitVec.toNat_or, show (1#32 : Word32).toNat = 1 from rfl, hq, hnat, ← hq]

theorem even_or_one_and_mask {x : Word32} (hx : x.getLsbD 0 = false) :
    (x ||| 1#32) &&& 0xFFFFFFFE#32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases j with
  | zero => simpa using hx.symm
  | succ m =>
    have h1 : (1#32 : Word32).getLsbD (m + 1) = false := by
      rw [BitVec.getLsbD_eq_getElem hj, BitVec.getElem_eq_testBit_toNat]; simp [Nat.testBit_succ]
    have h2 : (0xFFFFFFFE#32 : Word32).getLsbD (m + 1) = true :=
      (by decide : ∀ n : Fin 31, (0xFFFFFFFE#32 : Word32).getLsbD (n.val + 1) = true) ⟨m, by omega⟩
    simp [h1, h2]

private theorem bytesCap_fp_bounds {ι : Val} {F : TokFp32} {cap : NoCompiler.Typed.Cap} {bc : NoCompiler.Typed.BytesCap}
    {x : Addr32} (hkind : cap.kind = .bytes bc) (hgrd : cap.guard = .tt)
    (hb0 : 0 ≤ bc.base.eval ι) (hsum : bc.base.eval ι + bc.len.eval ι ≤ 2 ^ 32)
    (hfp : NoCompiler.Typed.CapW.fp ι F cap x) :
    bc.base.eval ι ≤ (x.toNat : Int) ∧ (x.toNat : Int) < bc.base.eval ι + bc.len.eval ι := by
  unfold NoCompiler.Typed.CapW.fp NoCompiler.Typed.CapW.regions at hfp
  rw [hkind] at hfp
  simp only [hgrd, Constr.eval, ↓reduceIte, List.mem_singleton,
    exists_eq_left, Machine.Region.mem, NoCompiler.Typed.CapW.bytesRegion, Machine.Region.ofInt] at hfp
  have hbn : (BitVec.ofInt 32 (bc.base.eval ι)).toNat = (bc.base.eval ι).toNat := by
    rw [BitVec.toNat_ofInt]
    by_cases htop : bc.base.eval ι = 2 ^ 32
    · exfalso; omega
    · rw [Int.emod_eq_of_lt hb0 (by omega)]
  have hxt := x.isLt
  rw [BitVec.toNat_sub, hbn] at hfp
  omega

private theorem bytesCap_fp_sub {ι1 ι2 : Val} {F : TokFp32} {cap1 cap2 : NoCompiler.Typed.Cap}
    {bc1 bc2 : NoCompiler.Typed.BytesCap} {x : Addr32}
    (hk1 : cap1.kind = .bytes bc1) (hg1 : cap1.guard = .tt)
    (hb1 : 0 ≤ bc1.base.eval ι1) (hs1 : bc1.base.eval ι1 + bc1.len.eval ι1 ≤ 2 ^ 32)
    (hk2 : cap2.kind = .bytes bc2) (hg2 : cap2.guard.eval ι2 = true)
    (hb2 : 0 ≤ bc2.base.eval ι2) (hs2 : bc2.base.eval ι2 + bc2.len.eval ι2 ≤ 2 ^ 32)
    (hle1 : bc2.base.eval ι2 ≤ bc1.base.eval ι1)
    (hle2 : bc1.base.eval ι1 + bc1.len.eval ι1 ≤ bc2.base.eval ι2 + bc2.len.eval ι2)
    (hfp : NoCompiler.Typed.CapW.fp ι1 F cap1 x) : NoCompiler.Typed.CapW.fp ι2 F cap2 x := by
  have ⟨hxlo, hxhi⟩ := bytesCap_fp_bounds hk1 hg1 hb1 hs1 hfp
  unfold NoCompiler.Typed.CapW.fp NoCompiler.Typed.CapW.regions
  rw [hk2]
  simp only [hg2, Constr.eval, ↓reduceIte, List.mem_singleton,
    exists_eq_left, Machine.Region.mem, NoCompiler.Typed.CapW.bytesRegion, Machine.Region.ofInt]
  have hbn2 : (BitVec.ofInt 32 (bc2.base.eval ι2)).toNat = (bc2.base.eval ι2).toNat := by
    rw [BitVec.toNat_ofInt]
    by_cases htop : bc2.base.eval ι2 = 2 ^ 32
    · exfalso; omega
    · rw [Int.emod_eq_of_lt hb2 (by omega)]
  have hxt := x.isLt
  rw [BitVec.toNat_sub, hbn2]
  omega

private theorem stackRegion_sub {s0 s1 : State} {n0 n1 : Nat} {x : Addr32}
    (hsp0 : n0 ≤ (s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat)
    (hlo : ((s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat : Int) - n0 ≤ ((s1.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat : Int) - n1)
    (hhi : (s1.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat ≤ (s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat)
    (hst : (Spec.stackRegion s1 n1).mem x) :
    (Spec.stackRegion s0 n0).mem x := by
  unfold Spec.stackRegion Machine.Region.mem at hst ⊢
  dsimp only at hst ⊢
  have hxt := x.isLt
  have hsp0Lt := (s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp).isLt
  have hsp1Lt := (s1.reg NoCompiler.ISA.Armv7EM.Reg4.sp).isLt
  have hn1Lt : n1 < 2 ^ 32 := by omega
  have hn0Lt : n0 < 2 ^ 32 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn1Lt] at hst
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn0Lt]
  omega

/-! ## `Holds` update helpers -/

theorem Holds.setPc_it {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (hnoPc : ∀ p ∈ S.regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc)
    (h : Holds f E S s ι) (pc' : Addr32) (it' : BitVec 8) :
    Holds f E { S with it := it' } { s with pc := pc', itState := it' } ι where
  fld := h.fld
  live := h.live
  it := rfl
  prot := h.prot
  regs := fun p hp => by
    have hne : p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc := hnoPc p hp
    have hreq : ({ s with pc := pc', itState := it' } : State).reg p.1 = s.reg p.1 := by
      simp [State.reg, hne]
    rw [hreq]; exact h.regs p hp
  facts := h.facts
  flags := fun fl hfl => by
    obtain ⟨va, vb, hva, hvb, hN, hZ, hC, hV⟩ := h.flags fl hfl
    exact ⟨va, vb, hva, hvb, hN, hZ, hC, hV⟩
  slots4 := h.slots4
  frame := h.frame

theorem Holds.withFacts {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (h : Holds f E S s ι) {ps : List Constr} (hps : ∀ p ∈ ps, p.holds ι) :
    Holds f E (S.addFacts ps) s ι where
  fld := h.fld
  live := h.live
  it := h.it
  prot := h.prot
  regs := h.regs
  facts := fun p hp => by
    simp only [Ty.addFacts, List.mem_append] at hp
    rcases hp with h1 | h2
    · exact hps p h1
    · exact h.facts p h2
  flags := h.flags
  slots4 := h.slots4
  frame := h.frame

theorem Holds.setReg_expr {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    {rd : Reg4} {v : Word32} {e : IExpr}
    (hrd : rd ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) (h : Holds f E S s ι) (hv : HasInt32 ι v e) :
    Holds f E (S.setReg rd e) (s.setReg rd v) ι where
  fld := by unfold State.setReg; split <;> exact h.fld
  live := by simp [State.setReg, hrd, h.live]
  it := by simp [State.setReg, Ty.setReg, hrd, h.it]
  prot := h.prot
  regs := NoCompiler.Typed.RegsHold.set h.regs
    (fun x hx => by
      simp only [State.reg, State.setReg, hrd, ↓reduceIte]
      by_cases hpc : x = NoCompiler.ISA.Armv7EM.Reg4.pc <;> simp [hpc, hx])
    (by simp only [State.reg, State.setReg, hrd, ↓reduceIte]; exact hv)
  facts := h.facts
  flags := fun fl hfl => by
    obtain ⟨va, vb, hva, hvb, hN, hZ, hC, hV⟩ := h.flags fl hfl
    exact ⟨va, vb, hva, hvb, by simpa [State.setReg, hrd] using hN,
      by simpa [State.setReg, hrd] using hZ,
      by simpa [State.setReg, hrd] using hC,
      by simpa [State.setReg, hrd] using hV⟩
  slots4 := fun p hp => by simpa [State.setReg, hrd] using h.slots4 p hp
  frame := by simpa [State.setReg, hrd] using h.frame

/-! ### `maxVar` bounds and fresh variable update (`writeFresh`) -/

private theorem foldr_max_ge {α : Type} (g : α → Nat) (l : List α) :
    ∀ x ∈ l, g x ≤ l.foldr (fun p m => max (g p) m) 0 := by
  induction l with
  | nil => intro _ hx; cases hx
  | cons a t ih =>
    intro x hx
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | ht
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih x ht) (Nat.le_max_right ..)

theorem IExpr.var_le_maxVar (e : IExpr) {v : Var} (hv : v ∈ e.vars) : v ≤ e.maxVar := by
  unfold IExpr.vars at hv
  unfold IExpr.maxVar
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
  exact foldr_max_ge (fun p : Int × Var => p.2) e.terms t ht

theorem Constr.var_le_maxVar (p : Constr) {v : Var} (hv : v ∈ p.vars) : v ≤ p.maxVar := by
  induction p with
  | tt | ff => cases hv
  | le a b | eq a b =>
    simp only [Constr.vars, List.mem_append] at hv
    simp only [Constr.maxVar]
    rcases hv with h1 | h2
    · exact Nat.le_trans (IExpr.var_le_maxVar a h1) (Nat.le_max_left ..)
    · exact Nat.le_trans (IExpr.var_le_maxVar b h2) (Nat.le_max_right ..)
  | dvd _ e => exact IExpr.var_le_maxVar e hv
  | mul z x y =>
    simp only [Constr.vars, List.mem_append] at hv
    simp only [Constr.maxVar]
    rcases hv with (h | h) | h
    · exact Nat.le_trans (IExpr.var_le_maxVar z h) (Nat.le_max_left ..)
    · exact Nat.le_trans (IExpr.var_le_maxVar x h)
        (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
    · exact Nat.le_trans (IExpr.var_le_maxVar y h)
        (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  | and a b iha ihb | or a b iha ihb =>
    simp only [Constr.vars, List.mem_append] at hv
    simp only [Constr.maxVar]
    rcases hv with h1 | h2
    · exact Nat.le_trans (iha h1) (Nat.le_max_left ..)
    · exact Nat.le_trans (ihb h2) (Nat.le_max_right ..)
  | not a iha => exact iha hv

private theorem le_max_l' {a b c : Nat} (h : a ≤ b) : a ≤ max b c := Nat.le_trans h (Nat.le_max_left ..)
private theorem le_max_r' {a b c : Nat} (h : a ≤ c) : a ≤ max b c := Nat.le_trans h (Nat.le_max_right ..)

theorem Ty.maxVar_bound (S : Ty) :
    (∀ p ∈ S.regs, ∀ v ∈ p.2.vars, v ≤ S.maxVar) ∧
    (∀ p ∈ S.facts, ∀ v ∈ p.vars, v ≤ S.maxVar) ∧
    (∀ fl, S.flags = some fl → (∀ v ∈ fl.a.vars, v ≤ S.maxVar) ∧ (∀ v ∈ fl.b.vars, v ≤ S.maxVar)) ∧
    (∀ p ∈ S.slots4, ∀ v ∈ p.2.vars, v ≤ S.maxVar) ∧
    (∀ g ∈ S.fld, ∀ v ∈ g.val.vars, v ≤ S.maxVar) := by
  unfold Ty.maxVar
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp v hv
    exact le_max_l' (Nat.le_trans (IExpr.var_le_maxVar p.2 hv)
      (foldr_max_ge (fun q : Reg4 × IExpr => q.2.maxVar) S.regs p hp))
  · intro p hp v hv
    exact le_max_r' (le_max_l' (Nat.le_trans (Constr.var_le_maxVar p hv)
      (foldr_max_ge Constr.maxVar S.facts p hp)))
  · intro fl hfl
    simp only [hfl, Ty.flagsMaxVar]
    exact ⟨fun v hv => le_max_r' (le_max_r' (le_max_l' (le_max_l' (IExpr.var_le_maxVar fl.a hv)))),
      fun v hv => le_max_r' (le_max_r' (le_max_l' (le_max_r' (IExpr.var_le_maxVar fl.b hv))))⟩
  · intro p hp v hv
    exact le_max_r' (le_max_r' (le_max_r' (le_max_l' (Nat.le_trans (IExpr.var_le_maxVar p.2 hv)
      (foldr_max_ge (fun q : Int × IExpr => q.2.maxVar) S.slots4 p hp)))))
  · intro g hg v hv
    exact le_max_r' (le_max_r' (le_max_r' (le_max_r' (Nat.le_trans (IExpr.var_le_maxVar g.val hv)
      (foldr_max_ge (fun q : FieldFact => q.val.maxVar) S.fld g hg)))))

theorem Holds.reval {f : Fn} {E : Env32} {S : Ty} {s : State} {ι ι' : Val}
    (sf : StructFacts f) (h : Holds f E S s ι)
    (hlow : ∀ x, x < max f.fresh (S.maxVar + 1) → ι' x = ι x) :
    Holds f E S s ι' := by
  have hmv := S.maxVar_bound
  have hge1 : ∀ x, x ≤ S.maxVar → ι' x = ι x := fun x hx =>
    hlow x (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hx) (Nat.le_max_right ..))
  have hgeF : ∀ x, x < f.fresh → ι' x = ι x := fun x hx =>
    hlow x (Nat.lt_of_lt_of_le hx (Nat.le_max_left ..))
  refine ⟨h.live, h.it, ?_, ?_, ?_, ?_, ?_, h.frame, ?_⟩
  · intro x hx
    have hlt : x < f.fresh := by
      unfold Fn.protectedVars at hx
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with h1 | ⟨p, hp, rfl⟩
      · exact sf.paramsFresh x h1
      · exact (sf.regVarDisj p.2 (List.mem_map.2 ⟨p, hp, rfl⟩)).2
    rw [hgeF x hlt]; exact h.prot x hx
  · intro p hp
    have heq := IExpr.eval_congr_vars p.2 (fun v hv => hge1 v (hmv.1 p hp v hv))
    have := h.regs p hp; simp only [HasInt32, Logic.HasIntW] at this ⊢; rwa [heq]
  · intro p hp
    have heq := Constr.eval_congr_vars p (fun v hv => hge1 v (hmv.2.1 p hp v hv))
    have := h.facts p hp; unfold Constr.holds at this ⊢; rwa [heq]
  · intro fl hfl
    obtain ⟨va, vb, hva, hvb, hN, hZ, hC, hV⟩ := h.flags fl hfl
    have ea := IExpr.eval_congr_vars fl.a (fun v hv => hge1 v ((hmv.2.2.1 fl hfl).1 v hv))
    have eb := IExpr.eval_congr_vars fl.b (fun v hv => hge1 v ((hmv.2.2.1 fl hfl).2 v hv))
    exact ⟨va, vb, by unfold HasInt32 at hva ⊢; rwa [ea],
      by unfold HasInt32 at hvb ⊢; rwa [eb], hN, hZ, hC, hV⟩
  · exact h.slots4.congr fun p hp =>
      IExpr.eval_congr_vars p.2 (fun v hv => hge1 v (hmv.2.2.2.1 p hp v hv))
  · intro g hg
    refine FieldOk.transfer (g := g) (fun b hb x hx => hgeF x (sf.paramsFresh x (sf.sigF.borrowVars b hb x hx)))
      rfl rfl rfl ?_ (h.fld g hg)
    have heq := IExpr.eval_congr_vars g.val (fun v hv => hge1 v (hmv.2.2.2.2 g hg v hv))
    split <;> rw [heq]

theorem Holds.writeFresh_sound {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (sf : StructFacts f) {rd : Reg4} {v : Word32} {x b : Nat}
    (hrd : rd ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) (hx : max f.fresh (S.maxVar + 1) ≤ x) (hb : v.toNat < b)
    (h : Holds f E S s ι) :
    let ι' := fun y => if y == x then Int.ofNat v.toNat else ι y
    Holds f E (NoCompiler.ISA.Armv7EM.Typed.Fn.writeFresh S rd x b) (s.setReg rd v) ι' ∧ (∀ y < x, ι' y = ι y) := by
  intro ι'
  have hlow : ∀ y < x, ι' y = ι y := fun y hy => by
    have hne : (y == x) = false := beq_false_of_ne (by omega)
    dsimp only [ι']; rw [hne]; rfl
  have hre : Holds f E S s ι' :=
    h.reval sf (fun y hy => hlow y (Nat.lt_of_lt_of_le hy hx))
  have hvx : ι' x = Int.ofNat v.toNat := by simp [ι']
  have hhas : HasInt32 ι' v (.var x) := by
    unfold HasInt32; simp [IExpr.eval, IExpr.var, hvx]
  have h1 := hre.setReg_expr hrd hhas
  have h2 := h1.withFacts (ps := [.le (.lit 0) (.var x), .lt (.var x) (.lit (Int.ofNat b))]) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp [Constr.holds, Constr.eval, IExpr.eval, IExpr.lit, IExpr.var, hvx]
    · simp [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_add, IExpr.eval_lit, IExpr.eval_var, hvx]; omega)
  exact ⟨h2, hlow⟩

theorem Ty.setReg_noPc {S : Ty} {rd : Reg4} {e : IExpr}
    (h : ∀ p ∈ S.regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) (hrd : rd ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) :
    ∀ p ∈ (S.setReg rd e).regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc := by
  intro p hp
  simp only [Ty.setReg, NoCompiler.Typed.setBinding, List.mem_cons, List.mem_filter] at hp
  rcases hp with rfl | ⟨hm, _⟩
  · exact hrd
  · exact h p hm

theorem Ty.writeFresh_noPc {S : Ty} {rd : Reg4} {x b : Nat}
    (h : ∀ p ∈ S.regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) (hrd : rd ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) :
    ∀ p ∈ (NoCompiler.ISA.Armv7EM.Typed.Fn.writeFresh S rd x b).regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc :=
  Ty.setReg_noPc h hrd

/-! ### Memory write & stack-slot preservation helpers -/

theorem writeLE_other_of_ne (m : Addr32 → Byte) (a : Addr32) (v w : Nat) (x : Addr32)
    (hne : ∀ j < w, a + BitVec.ofNat 32 j ≠ x) : writeLE m a v w x = m x := by
  apply writeLE_other
  exact Nat.le_of_not_lt fun hlt' => hne (x - a).toNat hlt' (by
    have := (x - a).isLt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
    have hx := x.isLt; have ha := a.isLt
    omega)

/-! ## Field facts across memory writes -/

theorem Holds.params_eq {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (sf : StructFacts f) (h : Holds f E S s ι) : ∀ x ∈ f.sig.params, ι x = E.ιp x := fun x hx => by
  rw [h.prot x (List.mem_append_left _ hx)]
  exact entryVal_param (fun v hv => (sf.regVarDisj v hv).1) E.ιp E.s0 hx

/-- An entry borrow's range at the current valuation, and its footprint by numbers. -/
theorem borrow_range {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (sf : StructFacts f) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0) (h : Holds f E S s ι)
    {b : Borrow} {bc : BytesCap} (hbm : b ∈ f.sig.borrow) (hk : b.cap.kind = .bytes bc)
    (hbg : b.cap.guard = .tt) :
    b.cap.guard = .tt ∧ 0 ≤ bc.base.eval ι ∧ 0 ≤ bc.len.eval ι ∧
    bc.base.eval ι + bc.len.eval ι ≤ 2 ^ 32 ∧
    ∀ x : Addr32, NoCompiler.Typed.CapW.fp E.ιp E.F b.cap x ↔
      bc.base.eval ι ≤ x.toNat ∧ (x.toNat : Int) < bc.base.eval ι + bc.len.eval ι := by
  have hιp := h.params_eq sf
  have hvars := sf.sigF.borrowVars b hbm
  have hbe : bc.base.eval ι = bc.base.eval E.ιp :=
    IExpr.eval_congr_vars bc.base fun x hx => hιp x (hvars x (by simp [capVars, hk, hx]))
  have hle : bc.len.eval ι = bc.len.eval E.ιp :=
    IExpr.eval_congr_vars bc.len fun x hx => hιp x (hvars x (by simp [capVars, hk, hx]))
  have hvalid := hpre.2.2.1 b.cap (List.mem_append_left _ (List.mem_map.2 ⟨b, hbm, rfl⟩))
  unfold capValid32 at hvalid; rw [hk, hbg] at hvalid
  obtain ⟨hb0, hl0, hsum, _, _⟩ := hvalid rfl
  rw [hbe, hle]
  refine ⟨hbg, hb0, hl0, hsum, fun x => ?_⟩
  rw [← Machine.Region.ofInt_mem_iff hb0 hl0 hsum x]
  simp [NoCompiler.Typed.CapW.fp, NoCompiler.Typed.CapW.regions, NoCompiler.Typed.CapW.bytesRegion, hk, hbg, Constr.eval]

/-- Byte `k` of a field fact inside the byte capability `bc`. -/
def fieldByte (bc : BytesCap) (ι : Val) (g : FieldFact) (k : Nat) : Addr32 :=
  BitVec.ofInt 32 (bc.base.eval ι + g.off) + BitVec.ofNat 32 k

theorem toNat_ofInt_add {z : Int} {k : Nat} (h0 : 0 ≤ z) (h1 : z + k < 2 ^ 32) :
    ((BitVec.ofInt 32 z + BitVec.ofNat 32 k).toNat : Int) = z + k := by
  have hk : k < 2 ^ 32 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat, Int.emod_eq_of_lt h0 (by omega),
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega)]
  push_cast [Int.toNat_of_nonneg h0]; rfl

/-- The bytes of a tracked field lie in its borrow's footprint. -/
theorem FieldOk.bytes {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val} {m : Addr32 → Byte}
    (sf : StructFacts f) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0) (h : Holds f E S s ι)
    {g : FieldFact} (hg : FieldOk f.sig ι m g) :
    ∃ b bc, f.sig.borrow[g.cap]? = some b ∧ b.cap.kind = .bytes bc ∧ 0 ≤ g.off ∧
      g.off + g.width ≤ bc.len.eval ι ∧
      ∀ k < g.width, NoCompiler.Typed.CapW.fp E.ιp E.F b.cap (fieldByte bc ι g k) ∧
        ((fieldByte bc ι g k).toNat : Int) = bc.base.eval ι + g.off + k := by
  obtain ⟨b, bc, hb, hk, hgd, ho, hf⟩ := hg
  have hbm : b ∈ f.sig.borrow := List.mem_of_getElem? hb
  obtain ⟨_, hb0, hl0, hsum, hfp⟩ := borrow_range sf hpre h hbm hk hgd
  have hoff : ((g.off.toNat : Nat) : Int) = g.off := Int.toNat_of_nonneg ho
  have hw : g.off + g.width ≤ bc.len.eval ι := by
    unfold NoCompiler.Typed.CapW.fieldHolds at hf
    unfold FieldFact.width
    cases hgb : g.byte
    · simp only [hgb, Bool.false_eq_true, ↓reduceIte, hoff] at hf ⊢; push_cast; omega
    · simp only [hgb, ↓reduceIte, hoff] at hf ⊢; push_cast; omega
  refine ⟨b, bc, hb, hk, ho, hw, fun k hk' => ?_⟩
  have hn := toNat_ofInt_add (z := bc.base.eval ι + g.off) (k := k) (by omega) (by omega)
  refine ⟨(hfp _).2 ?_, hn⟩
  unfold fieldByte; rw [hn]; omega

/-- A field fact survives a memory change that keeps its bytes. -/
theorem FieldOk.mem_congr {σ : NoCompiler.Typed.Sig} {ι : Val} {m m' : Addr32 → Byte} {g : FieldFact}
    (h : FieldOk σ ι m g)
    (hag : ∀ b bc, σ.borrow[g.cap]? = some b → b.cap.kind = .bytes bc →
      ∀ k < g.width, m' (fieldByte bc ι g k) = m (fieldByte bc ι g k)) :
    FieldOk σ ι m' g := by
  obtain ⟨b, bc, hb, hk, hgd, ho, hf⟩ := h
  have hoff : ((g.off.toNat : Nat) : Int) = g.off := Int.toNat_of_nonneg ho
  refine ⟨b, bc, hb, hk, hgd, ho, NoCompiler.Typed.fieldHolds_of_agree hf fun j hj => ?_⟩
  have hj' : j < g.width := by
    cases hgb : g.byte <;> simp_all [NoCompiler.Typed.fieldWidth, FieldFact.width]
  have := hag b bc hb hk j hj'
  unfold fieldByte at this
  rw [hoff]; exact this.symm

/-- A stack byte at `sp₀ + c + i` (below `sp₀`) is in the frame region. -/
theorem stack_byte_mem {f : Fn} {E : Env32} {c : Int} {i : Nat}
    (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (hc1 : -(Int.ofNat f.sig.stack) ≤ c) (hci : c + i < 0) :
    (Spec.stackRegion E.s0 f.sig.stack).mem ((E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp + BitVec.ofInt 32 c) + BitVec.ofNat 32 i) :=
  NoCompiler.Typed.frame_byte_mem hpre.2.2.2.2.2 hc1 hci

/-- A frame store keeps every field fact. -/
theorem Holds.fld_stackWrite {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (sf : StructFacts f) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0) (h : Holds f E S s ι)
    {c : Int} {val w : Nat} (hc1 : -(Int.ofNat f.sig.stack) ≤ c) (hc2 : c + Int.ofNat w ≤ 0) :
    ∀ g ∈ S.fld, FieldOk f.sig ι (writeLE s.mem (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp + BitVec.ofInt 32 c) val w) g := by
  intro g hg
  have hok := h.fld g hg
  obtain ⟨b, bc, hb, hk, _, _, hby⟩ := FieldOk.bytes sf hpre h hok
  refine hok.mem_congr fun b' bc' hb' hk' k hkw => ?_
  rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'
  apply writeLE_other_of_ne
  intro j hj heq
  have hmem := stack_byte_mem (i := j) hpre hc1 (by simp only [Int.ofNat_eq_natCast] at hc2; omega)
  have hbm : b ∈ f.sig.borrow := List.mem_of_getElem? hb
  have hdisj := hpre.2.2.2.2.1 b.cap (List.mem_append_left _ (List.mem_map.2 ⟨b, hbm, rfl⟩))
    _ (hby k hkw).1
  exact hdisj (heq ▸ hmem)

theorem constOf_eval {e : IExpr} {c : Int} (h : NoCompiler.ISA.Armv7EM.Typed.Fn.constOf e = some c) (ι : Val) : e.eval ι = c := by
  unfold NoCompiler.ISA.Armv7EM.Typed.Fn.constOf at h
  dsimp only at h
  split at h
  · rename_i ht
    cases h
    rw [← IExpr.eval_toLin]
    simp only [List.isEmpty_iff] at ht
    simp [Lin.eval, ht, Lin.evalT]
  · cases h

theorem fieldAddr?_spec {f : Fn} {H : List Constr} {ea : IExpr} {i : Nat} {c : Int}
    (h : f.fieldAddr? H ea = some (i, c)) :
    ∃ b bc, f.sig.borrow[i]? = some b ∧ b.cap.kind = .bytes bc ∧ b.cap.guard = .tt ∧
      ∀ ι, (∀ p ∈ H, p.holds ι) → ea.eval ι = bc.base.eval ι + c := by
  unfold NoCompiler.ISA.Armv7EM.Typed.Fn.fieldAddr? at h
  obtain ⟨⟨b, j⟩, hm, hf⟩ := List.exists_of_findSome?_eq_some h
  have hbj : f.sig.borrow[j]? = some b := List.mem_zipIdx_iff_getElem?.1 hm
  dsimp only at hf
  cases hk : b.cap.kind with
  | token _ => rw [hk] at hf; cases hf
  | bytes bc =>
    rw [hk] at hf
    dsimp only at hf
    split at hf
    · rename_i hg
      split at hf
      · rename_i ht
        cases hf
        refine ⟨b, bc, hbj, hk, by simpa using hg, fun ι _ => ?_⟩
        simp only [Bool.and_eq_true] at ht
        have := constOf_eval (e := ea.sub bc.base) (c := (ea.sub bc.base).toLin.c)
          (by unfold NoCompiler.ISA.Armv7EM.Typed.Fn.constOf; simp [ht.1.1]) ι
        simp only [IExpr.eval_sub] at this
        omega
      · -- through the `in sp` alias: the offset is checked under `H`
        cases hal : f.spAlias with
        | none => rw [hal] at hf; cases hf
        | some xe =>
          obtain ⟨x, e⟩ := xe
          rw [hal] at hf
          simp only [Option.bind_some] at hf
          split at hf
          · rename_i hc
            cases hf
            simp only [Bool.and_eq_true] at hc
            refine ⟨b, bc, hbj, hk, by simpa using hg, fun ι hH => ?_⟩
            have := ent_sound hc.2 ι hH
            simp only [Constr.holds, Constr.eval, IExpr.eval_sub, IExpr.eval_lit,
              decide_eq_true_eq] at this
            omega
          · cases hf
    · cases hf

/-- A checked store into a writable borrow keeps the field facts `fieldsAfterStore` lists. -/
theorem Holds.fld_capWrite {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val} {D : Dom32}
    {a : Addr32} {ea : IExpr} {word : Word32} {value : Option IExpr} {width : Nat}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S s ι) (ha : HasInt32 ι a ea)
    (hv : ∀ v, value = some v → HasInt32 ι word v) (hwidth : 1 ≤ width) :
    ∀ g ∈ f.fieldsAfterStore S ea width value,
      FieldOk f.sig ι (writeLE s.mem a word.toNat width) g := by
  have hH := baseFacts_hold sf he rfl hpre h
  intro g hg
  unfold NoCompiler.ISA.Armv7EM.Typed.Fn.fieldsAfterStore at hg
  dsimp only at hg
  cases hfa : f.fieldAddr? (f.hypsOf S) ea with
  | none => rw [hfa] at hg; cases hg
  | some ic =>
  obtain ⟨i, c⟩ := ic
  rw [hfa] at hg
  obtain ⟨b, bc, hb, hk, hgd, hea⟩ := fieldAddr?_spec hfa
  dsimp only at hg
  rw [hb] at hg
  dsimp only at hg
  rw [hk] at hg
  dsimp only at hg
  split at hg
  case isFalse => cases hg
  rename_i hcond
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  obtain ⟨hrw, hacc⟩ := hcond
  obtain ⟨⟨_, hlo⟩, hhi⟩ := NoCompiler.Typed.byteAccessCheck_spec.mp hacc
  have hlo' := ent_sound hlo ι hH
  have hhi' := ent_sound hhi ι hH
  simp only [Constr.holds, Constr.eval, IExpr.eval_add, IExpr.eval_lit, decide_eq_true_eq,
    Int.ofNat_eq_natCast] at hlo' hhi'
  have hbm : b ∈ f.sig.borrow := List.mem_of_getElem? hb
  obtain ⟨_, hb0, hl0, hsum, hfp⟩ := borrow_range sf hpre h hbm hk hgd
  have he' := hea ι hH
  have hatn : (a.toNat : Int) = ea.eval ι := hasInt32_toNat_eq ha (by omega) (by omega)
  -- written bytes, by numbers
  have hwb : ∀ j < width, ((a + BitVec.ofNat 32 j).toNat : Int) = bc.base.eval ι + c + j := by
    intro j hj
    have hj32 : j < 2 ^ 32 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj32, Nat.mod_eq_of_lt (by omega)]
    push_cast; omega
  have hwfp : ∀ j < width, NoCompiler.Typed.CapW.fp E.ιp E.F b.cap (a + BitVec.ofNat 32 j) := fun j hj =>
    (hfp _).2 (by rw [hwb j hj]; omega)
  have haddr : a = BitVec.ofInt 32 (bc.base.eval ι + c) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  unfold NoCompiler.ISA.Armv7EM.Typed.Fn.fieldsAfter at hg
  dsimp only at hg
  rcases List.mem_append.1 hg with hnew | hkept
  · -- the new fact
    split at hnew
    · -- word store
      rename_i e
      split at hnew
      case isFalse => cases hnew
      rename_i hal
      simp only [List.mem_singleton] at hnew; subst hnew
      have hal' := ent_sound hal ι hH
      simp only [Constr.holds, Constr.eval, decide_eq_true_eq] at hal'
      refine ⟨b, bc, hb, hk, hgd, show 0 ≤ c by omega, ?_⟩
      have hoff : ((c.toNat : Nat) : Int) = c := Int.toNat_of_nonneg (by omega)
      have hw := NoCompiler.Typed.fieldHolds_write (w := 32) (k := 4) (by decide)
        (f := ⟨c.toNat, e, false, false⟩) (m := s.mem) (V := word) hb0 hsum rfl
        (by simp [NoCompiler.Typed.fieldWidth]; omega) (fun _ => by simp only [hoff]; omega)
        (fun _ => hv e rfl) (by simp)
      simp only [NoCompiler.Typed.fieldWidth, Bool.false_eq_true, ↓reduceIte, hoff] at hw
      rwa [← haddr] at hw
    · -- byte store of a constant
      rename_i e
      split at hnew
      · rename_i bv hbv
        simp only [List.mem_singleton] at hnew; subst hnew
        refine ⟨b, bc, hb, hk, hgd, show 0 ≤ c by omega, ?_⟩
        have hoff : ((c.toNat : Nat) : Int) = c := Int.toNat_of_nonneg (by omega)
        have hw := NoCompiler.Typed.fieldHolds_write (w := 32) (k := 4) (by decide)
          (f := ⟨c.toNat, .lit (bv % 256), true, false⟩) (m := s.mem) (V := word) hb0 hsum rfl
          (by simp [NoCompiler.Typed.fieldWidth]; omega) (by simp) (by simp) (fun _ => by
            rw [NoCompiler.Typed.lowByte_of_hasInt (by decide) (hv e rfl), constOf_eval hbv ι]; simp)
        simp only [NoCompiler.Typed.fieldWidth, ↓reduceIte, hoff] at hw
        rwa [← haddr] at hw
      · cases hnew
    · cases hnew
  · -- kept facts
    obtain ⟨hgm, hap⟩ := List.mem_filter.1 hkept
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hap
    have hok := h.fld g hgm
    obtain ⟨b', bc', hb', hk', _, _, hby⟩ := FieldOk.bytes sf hpre h hok
    refine hok.mem_congr fun b'' bc'' hb'' hk'' k hkw => ?_
    rw [hb'] at hb''; cases hb''; rw [hk'] at hk''; cases hk''
    apply writeLE_other_of_ne
    intro j hj heq
    by_cases hci : g.cap = i
    · -- same borrow: the offsets are apart
      rw [hci, hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'
      have h1 := hwb j hj
      have h2 := (hby k hkw).2
      rw [heq] at h1
      simp only [Int.ofNat_eq_natCast] at hap
      have hkw' : (k : Int) < g.width := by exact_mod_cast hkw
      have hj' : (j : Int) < width := by exact_mod_cast hj
      rcases hap with (hne | hlt) | hlt
      · exact hne hci
      · omega
      · omega
    · -- another borrow: separated from the writable one
      exact NoCompiler.Typed.borrow_sep hpre.2.2.2.1 hb hb' (Ne.symm hci)
        (by simp [Cap.exclusive, hk, hrw]) (hwfp j hj) (heq ▸ (hby k hkw).1)

theorem Holds.writeMem_cap {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S s ι) {a : Addr32} {val w : Nat}
    (hperm : ∀ j < w, ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).writable (a + BitVec.ofNat 32 j))
    (hdisj : ∃ b ∈ f.sig.borrow, ∀ j < w, NoCompiler.Typed.CapW.fp E.ιp E.F b.cap (a + BitVec.ofNat 32 j))
    {F : List FieldFact} (hF : ∀ g ∈ F, FieldOk f.sig ι (writeLE s.mem a val w) g) :
    Holds f E { S with fld := F } (s.setMem (writeLE s.mem a val w)) ι where
  fld := hF
  live := h.live
  it := h.it
  prot := h.prot
  regs := h.regs
  facts := h.facts
  flags := h.flags
  slots4 := by
    obtain ⟨b, hbm, hfp⟩ := hdisj
    exact h.slots4.write_far hpre.2.2.2.2.2 fun j hj => hpre.2.2.2.2.1 b.cap
      (List.mem_append_left _ (List.mem_map.2 ⟨b, hbm, rfl⟩)) _ (hfp j hj)
  frame := fun x hnw => by
    simp only [State.setMem]
    rw [writeLE_other_of_ne s.mem a val w x (fun j hj heq => hnw (heq ▸ hperm j hj))]
    exact h.frame x hnw

theorem Holds.writeMem_clearSlots {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (h : Holds f E S s ι) {a : Addr32} {val w : Nat}
    (hperm : ∀ j < w, ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).writable (a + BitVec.ofNat 32 j)) :
    Holds f E { S.clearSlots with fld := [] } (s.setMem (writeLE s.mem a val w)) ι where
  fld := fun _ hp => by cases hp
  live := h.live
  it := h.it
  prot := h.prot
  regs := h.regs
  facts := h.facts
  flags := h.flags
  slots4 := fun _ hp => by cases hp
  frame := fun x hnw => by
    simp only [State.setMem]
    rw [writeLE_other_of_ne s.mem a val w x (fun j hj heq => hnw (heq ▸ hperm j hj))]
    exact h.frame x hnw

theorem Holds.writeMem_killSlots {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (sf : StructFacts f) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S s ι) {c : Int} {val w : Nat}
    (hc1 : -(Int.ofNat f.sig.stack) ≤ c) (hc2 : c + Int.ofNat w ≤ 0)
    (hperm : ∀ j < w, ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).writable
      ((E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp + BitVec.ofInt 32 c) + BitVec.ofNat 32 j)) :
    Holds f E (S.killSlots c (c + Int.ofNat w))
      (s.setMem (writeLE s.mem (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp + BitVec.ofInt 32 c) val w)) ι where
  fld := fun g hg => by
    simp only [State.setMem]
    exact h.fld_stackWrite sf hpre hc1 hc2 g hg
  live := h.live
  it := h.it
  prot := h.prot
  regs := h.regs
  facts := h.facts
  flags := h.flags
  slots4 := h.slots4.keep_write hpre.2.2.2.2.2 hc1 hc2
  frame := fun x hnw => by
    simp only [State.setMem]
    rw [writeLE_other_of_ne s.mem _ val w x (fun j hj heq => hnw (heq ▸ hperm j hj))]
    exact h.frame x hnw

theorem Holds.writeMem_setSlot4 {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (sf : StructFacts f) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S s ι) {c : Int} {v : Word32} {e : IExpr}
    (hc1 : -(Int.ofNat f.sig.stack) ≤ c) (hc2 : c + 4 ≤ 0) (hc4 : c % 4 = 0)
    (hv : HasInt32 ι v e)
    (hperm : ∀ j < 4, ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).writable
      ((E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp + BitVec.ofInt 32 c) + BitVec.ofNat 32 j)) :
    Holds f E (S.setSlot4 c e)
      (s.setMem (writeLE s.mem (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp + BitVec.ofInt 32 c) v.toNat 4)) ι where
  fld := fun g hg => by
    simp only [State.setMem]
    exact h.fld_stackWrite sf hpre hc1 (by simp only [Int.ofNat_eq_natCast]; push_cast; omega) g hg
  live := h.live
  it := h.it
  prot := h.prot
  regs := h.regs
  facts := h.facts
  flags := h.flags
  slots4 := h.slots4.set_write (by decide) hpre.2.2.2.2.2 hc1 hc2 hc4 hv
  frame := fun x hnw => by
    simp only [State.setMem]
    rw [writeLE_other_of_ne s.mem _ v.toNat 4 x (fun j hj heq => hnw (heq ▸ hperm j hj))]
    exact h.frame x hnw

/-! ### Store update and address helpers -/

theorem bv_add_ofInt_ofNat (b : Addr32) (c : Int) (n : Nat) :
    (b + BitVec.ofInt 32 c) + BitVec.ofNat 32 n = b + BitVec.ofInt 32 (c + Int.ofNat n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat, Int.ofNat_eq_natCast]
  have h1 : ((c % (2 ^ 32 : Int)).toNat : Int) = c % (2 ^ 32 : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have h2 : (((c + (n : Int)) % (2 ^ 32 : Int)).toNat : Int) = (c + (n : Int)) % (2 ^ 32 : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  omega

/-- A checked byte store updates the slots indicated by its abstract address and value. -/
theorem storeUpdate_sound {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val} {D : Dom32}
    {a : Addr32} {ea : IExpr} {word : Word32} {value : Option IExpr} {width align : Nat}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S s ι) (ha : HasInt32 ι a ea)
    (hv : ∀ v, value = some v → HasInt32 ι word v)
    (hwidth : 1 ≤ width) (halign : 1 ≤ align)
    (hc : f.memAccessOk S ea width align true = true) :
    let S' := f.storeUpdate S ea width align value
    Holds f E S' (s.setMem (writeLE s.mem a word.toNat width)) ι ∧
      S'.regs = S.regs ∧ S'.it = S.it := by
  have ⟨_, hperm⟩ := memAccessOk_sound sf he hpre h ha hwidth halign hc
  dsimp only [NoCompiler.ISA.Armv7EM.Typed.Fn.storeUpdate]
  by_cases hcap : f.capCovers S ea width align true = true
  · simp only [hcap, ↓reduceIte]
    obtain ⟨_, ⟨b, hbm, hfp, _⟩, _⟩ := capCovers_sound sf he hpre h ha hwidth halign hcap
    exact ⟨h.writeMem_cap hpre hperm ⟨b, hbm, hfp⟩ (h.fld_capWrite sf he hpre ha hv hwidth), trivial, trivial⟩
  · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
    cases hstack : f.stackOffset? S ea width align with
    | none =>
      exact ⟨h.writeMem_clearSlots hperm, trivial, trivial⟩
    | some c =>
      obtain ⟨rfl, hc1, hc2, _⟩ := stackOffset_sound sf h ha hstack
      simp only [Option.bind_some, NoCompiler.Typed.Slots.after]
      by_cases hc4 : c % 4 = 0
      · simp only [hc4, beq_self_eq_true, ↓reduceIte]
        cases hvalue : value with
        | none => exact ⟨h.writeMem_killSlots sf hpre hc1 hc2 hperm, trivial, trivial⟩
        | some v =>
          by_cases hw4 : width = 4
          · subst hw4
            exact ⟨h.writeMem_setSlot4 sf hpre hc1 hc2 hc4 (hv v hvalue) hperm, trivial, trivial⟩
          · simp only [hw4, ↓reduceIte]
            exact ⟨h.writeMem_killSlots sf hpre hc1 hc2 hperm, trivial, trivial⟩
      · have hne4 : (c % 4 == 0) = false := beq_false_of_ne hc4
        simp only [hne4, Bool.false_eq_true, ↓reduceIte]
        exact ⟨h.writeMem_killSlots sf hpre hc1 hc2 hperm, trivial, trivial⟩

/-! ## Callee environment & `applyCall_sound` -/

/-- Every callee of `f` has a verified `MeetsFA` proof (total, or `partial`) on a disjoint
    sub-domain inside `D`, together with a resolution witness `resolved`. -/
def Fn.CalleesWith (prof : Profile) (c : Code) (D : Dom32) (T : TokEnv32)
    (resolved : Addr32 → NoCompiler.Typed.Sig → Dom32 → Prop) (f : Fn) : Prop :=
  ∀ p ∈ f.callees, ∃ Dg : Dom32,
    Dg.sub D ∧
    (∀ a, Machine.Dom.mem [(f.entry, f.byteSize)] a → ¬ Dg.mem a) ∧
    MeetsFA prof c Dg p.1 T p.2 ∧
    resolved p.1 p.2 Dg

/-- Every callee of `f` has a verified `MeetsF` proof on a disjoint sub-domain inside `D`. -/
def Fn.CalleesOk (prof : Profile) (c : Code) (D : Dom32) (T : TokEnv32) (f : Fn) : Prop :=
  ∀ p ∈ f.callees, ∃ Dg : Dom32,
    Dg.sub D ∧
    (∀ a, Machine.Dom.mem [(f.entry, f.byteSize)] a → ¬ Dg.mem a) ∧
    MeetsF prof c Dg p.1 T p.2

/-- Every callee of `f` has a verified `MeetsFA` proof on a disjoint sub-domain inside `D`. -/
def Fn.CalleesOkA (prof : Profile) (c : Code) (D : Dom32) (T : TokEnv32) (f : Fn) : Prop :=
  ∀ p ∈ f.callees, ∃ Dg : Dom32,
    Dg.sub D ∧
    (∀ a, Machine.Dom.mem [(f.entry, f.byteSize)] a → ¬ Dg.mem a) ∧
    MeetsFA prof c Dg p.1 T p.2

theorem Fn.CalleesOkA.withTrivial {prof : Profile} {c : Code} {D : Dom32} {T : TokEnv32} {f : Fn}
    (h : f.CalleesOkA prof c D T) : f.CalleesWith prof c D T (fun _ _ _ => True) :=
  fun p hp => let ⟨Dg, h1, h2, h3⟩ := h p hp; ⟨Dg, h1, h2, h3, trivial⟩

theorem Fn.CalleesOk.toA {prof : Profile} {c : Code} {D : Dom32} {T : TokEnv32} {f : Fn}
    (h : f.CalleesOk prof c D T) : f.CalleesOkA prof c D T :=
  fun p hp => let ⟨Dg, h1, h2, h3⟩ := h p hp; ⟨Dg, h1, h2, h3.toA⟩

theorem Fn.CalleesOk.withTrivial {prof : Profile} {c : Code} {D : Dom32} {T : TokEnv32} {f : Fn}
    (h : f.CalleesOk prof c D T) : f.CalleesWith prof c D T (fun _ _ _ => True) :=
  h.toA.withTrivial

/-- Runtime position `(k, ι)` inside `f`. -/
def At (f : Fn) (E : Env32) (a : Nat × Val) (s : State) : Prop :=
  a.1 < f.size ∧ s.pc = f.pcOf a.1 ∧ ∃ S, f.tyAt a.1 = some S ∧ Holds f E S s a.2

/-- Target postcondition of a single point inside `f`: either exit `D` cleanly meeting `f.sig`
    and `Frame`, or land at another point of `f` with strictly smaller `Core.Rank` (no rank
    for a `partial` function). -/
def PointPost (f : Fn) (E : Env32) (D : Dom32) (a : Nat × Val) (s' : State) : Prop :=
  (¬ InD D s' ∧ (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).Done (E.ιp, E.F) E.s0 s' ∧
    Frame ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) E.s0.mem s'.mem) ∨
  ∃ a', At f E a' s' ∧ (f.sig.isPartial = true ∨ Core.RankLt (f.rk a') (f.rk a))

theorem spans_meas {f : Fn} (sf : StructFacts f) {ι ι' : Val}
    (h : ∀ x < f.fresh, ι' x = ι x) :
    ∀ K ∈ f.spans, K.meas ι' = K.meas ι := by
  intro K hK
  obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hK
  exact IExpr.eval_congr_vars L.meas (fun x hx => h x ((sf.loopsOk L hL).2.2.2 x hx))

theorem rank_congr {f : Fn} (sf : StructFacts f) {k : Nat} {ι ι' : Val}
    (h : ∀ x < f.fresh, ι' x = ι x) :
    f.rk (k, ι') = f.rk (k, ι) := by
  unfold Fn.rk Core.rank
  congr 1
  have go : ∀ (ls : List (Core.Span Val)), (∀ K ∈ ls, K.meas ι' = K.meas ι) →
      ls.flatMap (fun K => K.entry k ι') = ls.flatMap (fun K => K.entry k ι) := by
    intro ls hls
    induction ls with
    | nil => rfl
    | cons K Ks ih =>
      simp only [List.flatMap_cons]
      rw [ih (fun K' hK' => hls K' (List.mem_cons_of_mem _ hK'))]
      unfold Core.Span.entry
      rw [hls K (List.mem_cons_self ..)]
  exact go f.spans (spans_meas sf h)

/-- Evidence produced by a checked `bl`/`blx` step to target `(tgt, sig, Dg)` at state `t`. -/
structure CallTransitionAt (prof : Profile) (c : Code) (f : Fn) (E : Env32) (D : Dom32)
    (resolved : Addr32 → NoCompiler.Typed.Sig → Dom32 → Prop) (a : Nat × Val) (s t : State)
    (tgt : Addr32) (sig : NoCompiler.Typed.Sig) (Dg : Dom32) (ιg : Val) : Prop where
  hasCallee : f.callees ≠ []
  inside : InD D s
  step : Step prof c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) s t
  dgSub : Dg.sub D
  dgApart : ∀ x, Machine.Dom.mem [(f.entry, f.byteSize)] x → ¬ Dg.mem x
  meets : MeetsFA prof c Dg tgt E.T sig
  calleeOk : (!sig.isPartial || f.sig.isPartial) = true
  resolvedOk : resolved tgt sig Dg
  entryG : Entry Dg tgt t
  preG : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre sig E.T ιg E.F t
  permLe : ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec sig E.T).perm (ιg, E.F) t).le
    ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0)
  protG : Protected c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec sig E.T).perm (ιg, E.F) t)
  retPc : returnPc (t.reg NoCompiler.ISA.Armv7EM.Reg4.lr) = f.pcOf (a.1 + 1)
  resume : ∀ s2,
    (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec sig E.T).Done (ιg, E.F) t s2 →
    Frame ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec sig E.T).perm (ιg, E.F) t) t.mem s2.mem →
    ∃ a', At f E a' s2 ∧ (f.sig.isPartial = true ∨ Core.RankLt (f.rk a') (f.rk a))

/-- Existential wrapper for a checked `bl`/`blx` step. -/
def CallTransition (prof : Profile) (c : Code) (f : Fn) (E : Env32) (D : Dom32)
    (resolved : Addr32 → NoCompiler.Typed.Sig → Dom32 → Prop) (a : Nat × Val) (s : State) : Prop :=
  ∃ t tgt sig Dg ιg, CallTransitionAt prof c f E D resolved a s t tgt sig Dg ιg

/-- Turn a checked single-step call transition into summarized `Reach` via `Core.CallTarget`. -/
theorem CallTransition.toReach {prof : Profile} {c : Code} {f : Fn} {E : Env32} {D : Dom32}
    {resolved : Addr32 → NoCompiler.Typed.Sig → Dom32 → Prop} {a : Nat × Val} {s : State}
    (h : CallTransition prof c f E D resolved a s) (hf : f.sig.isPartial = false) :
    Reach prof c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) D (PointPost f E D a) s := by
  obtain ⟨t, tgt, sig, Dg, ιg, tr⟩ := h
  have hmeets : MeetsF prof c Dg tgt E.T sig := tr.meets.total (by
    have h := tr.calleeOk; rw [hf] at h; simpa using h)
  let contract : Core.CallContract (thumbTarget prof) := {
    target := tgt
    returnAddr := some (f.pcOf (a.1 + 1))
    callee := Dg
    arguments := sig.inRegs.map fun (r, e) => (regOfTyped r, BitVec.ofInt 32 (e.eval ιg))
    stackBytes := sig.stack
    loans := (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec sig E.T).perm (ιg, E.F) t }
  have hcontract :
      contract.Holds ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) t := by
    refine ⟨tr.entryG.pc, tr.entryG.live, ?_, ?_, ?_, tr.permLe⟩
    · intro ret hret
      cases hret
      exact tr.retPc
    · intro r v hm
      obtain ⟨p, hp, heq⟩ := List.mem_map.mp hm
      cases heq
      have hreg : Logic.HasIntW 32 ιg (t.reg (regOfTyped p.1)) p.2 := tr.preG.1 p hp
      exact hreg.word_eq ((Logic.HasIntW.ofInt (n := 32) (ι := ιg) (p.2.eval ιg)).of_eq
        (IExpr.eval_lit _ _))
    · exact tr.entryG.abiThumbHolds
        (List.mem_append_right _ (List.mem_singleton_self _)) tr.permLe
  refine (thumbTarget prof).callReturnOfHolds (c := contract) (extra := fun u => u = t)
    (returned := fun u v => (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec sig E.T).Done (ιg, E.F) u v ∧
      Frame ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec sig E.T).perm (ιg, E.F) u) u.mem v.mem)
    rfl (Core.Reach.one tr.inside ⟨t, tr.step⟩ (fun u hu => by
      have eq := Step.det tr.step hu
      exact eq ▸ ⟨hcontract, rfl⟩)) tr.dgSub ?_ ?_
  · intro u _ hu
    subst u
    have run := hmeets (ιg, E.F) t tr.entryG tr.preG tr.protG
    exact Core.Exec.mono (fun _ hv => ⟨hv.1.2.1.trans tr.retPc, hv⟩) run
  · intro u s2 _ hu _ _ ⟨hDone, hFrame⟩
    subst u
    exact Core.Reach.done (.inr (tr.resume s2 hDone hFrame))

/-- A checked return is taken only when its IT predicate passes. -/
def returnOp : Instr → Bool
  | .bx .. => true
  | .pop rl _ | .ldm _ rl _ _ => rl.getLsbD 15
  | _ => false

def exitsAt (c : Code) (s : State) : Bool :=
  !(s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) &&
    (c.instr s.pc).any returnOp

def CheckedFlow (c : Code) (D : Dom32) (entry s t : State) : Prop :=
  if exitsAt c s then t.pc = returnPc (entry.reg Reg4.lr) else InD D t

/-- A local checked transition or a resolved single-step call transition.
    A leaf can only take the first case. -/
inductive PointProgressWith (prof : Profile) (c : Code) (f : Fn) (E : Env32) (D : Dom32)
    (resolved : Addr32 → NoCompiler.Typed.Sig → Dom32 → Prop) (a : Nat × Val) (s : State) : Prop where
  | one (inside : InD D s) {t : State}
      (step : Step prof c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) s t)
      (post : PointPost f E D a t)
      (flow : CheckedFlow c D E.s0 s t)
  | call (tr : CallTransition prof c f E D resolved a s)

abbrev PointProgress (prof : Profile) (c : Code) (f : Fn) (E : Env32) (D : Dom32)
    (a : Nat × Val) (s : State) : Prop :=
  PointProgressWith prof c f E D (fun _ _ _ => True) a s

theorem PointProgressWith.toReach {prof c f E D resolved a s}
    (h : PointProgressWith prof c f E D resolved a s) (hf : f.sig.isPartial = false) :
    Reach prof c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) D (PointPost f E D a) s := by
  cases h with
  | one hd hs hp _ => exact Core.Reach.one hd ⟨_, hs⟩ (fun _ ht => Step.det hs ht ▸ hp)
  | call tr => exact tr.toReach hf

/-- Lift a single non-call instruction step landing at `k'` with checked edge `f.edgeOk k k' S'`
    into a local checked transition. -/
theorem step_to_edge {prof : Profile} {c : Code} {f : Fn} {E : Env32} {D : Dom32}
    {resolved : Addr32 → NoCompiler.Typed.Sig → Dom32 → Prop}
    {S' : Ty} {s s' : State} {ι ι' : Val} {k k' : Nat}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (hk : k < f.size) (hd : InD D s)
    (hstep : Step prof c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) s s')
    (hD : Machine.Dom.sub [(f.entry,f.byteSize)] D) (localPc : exitsAt c s = false)
    (hpc' : s'.pc = f.pcOf k') (hholds' : Holds f E S' s' ι')
    (hlow : ∀ x < f.fresh, ι' x = ι x)
    (hedge : f.edgeOk k k' S' = true) :
    PointProgressWith prof c f E D resolved (k, ι) s := by
  obtain ⟨hk', S'', ι'', hS'', hholds'', hrk⟩ := edgeOk_sound sf he hpre hk hholds' hedge
  rw [rank_congr sf hlow] at hrk
  refine .one hd hstep (.inr ⟨(k', ι''), ⟨hk', hpc', S'', hS'', hholds''⟩, hrk⟩) ?_
  simp only [CheckedFlow, localPc, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by rw [hpc']; exact hD _ (pcOf_mem sf hk'), hholds'.live⟩

/-- Lift a single return instruction step (`bx lr` or `pop {..., pc}`) into a local checked transition. -/
theorem step_to_ret {prof : Profile} {c : Code} {f : Fn} {E : Env32} {D : Dom32}
    {resolved : Addr32 → NoCompiler.Typed.Sig → Dom32 → Prop}
    {S : Ty} {s s' : State} {ι : Val} {ι' : Val} {k : Nat}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (hd : InD D s)
    (hstep : Step prof c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) s s')
    (returning : exitsAt c s = true)
    (hpc' : s'.pc = returnPc (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.lr)) (hit' : s'.itState = 0#8)
    (hholds' : Holds f E S s' ι')
    (hret : f.retOk S = true) :
    PointProgressWith prof c f E D resolved (k, ι) s := by
  refine .one hd hstep ?_ (by simpa [CheckedFlow, returning] using hpc')
  obtain ⟨hpres, hpost⟩ := retOk_sound sf he hpre hholds' hret
  refine .inl ⟨?_, ⟨hholds'.live, hpc', hit', hpres, hpost⟩, hholds'.frame⟩
  intro ⟨hmem, _⟩
  exact he.retOutside (hpc' ▸ hmem)

private theorem foldl_dedup_lookup_some {l : Subst} :
    ∀ (acc : Subst) (x : Var),
      (l.foldl (fun a p => if a.any (fun q => q.1 == p.1) then a else a ++ [p]) acc).lookup x =
        match acc.lookup x with
        | some e => some e
        | none => l.lookup x := by
  induction l with
  | nil =>
    intro acc x
    simp only [List.foldl_nil, List.lookup]
    cases acc.lookup x <;> rfl
  | cons p ps ih =>
    intro acc x
    simp only [List.foldl_cons]
    rw [ih]
    have hlookup_app : ∀ (a : Subst) (q : Var × IExpr),
        (a ++ [q]).lookup x = match a.lookup x with | some e => some e | none => if (x == q.1) then some q.2 else none := by
      intro a q
      induction a with
      | nil => simp only [List.nil_append, List.lookup]; cases (x == q.1) <;> rfl
      | cons hd tl iht =>
        simp only [List.cons_append, List.lookup]
        cases (x == hd.1) <;> simp [iht]
    have hany : (acc.any (fun q => q.1 == p.1)) = (acc.lookup p.1).isSome := by
      induction acc with
      | nil => rfl
      | cons hd tl iht =>
        simp only [List.any_cons, List.lookup]
        by_cases he : p.1 = hd.1
        · have h1 : (hd.1 == p.1) = true := beq_iff_eq.2 he.symm
          have h2 : (p.1 == hd.1) = true := beq_iff_eq.2 he
          simp [h1, h2]
        · have h1 : (hd.1 == p.1) = false := beq_false_of_ne (Ne.symm he)
          have h2 : (p.1 == hd.1) = false := beq_false_of_ne he
          simpa [h1, h2] using iht
    cases hex : acc.any (fun q => q.1 == p.1)
    · simp only [Bool.false_eq_true, ↓reduceIte, hlookup_app]
      cases hax : acc.lookup x with
      | some e => rfl
      | none =>
        simp only [List.lookup]
        cases (x == p.1) <;> rfl
    · simp only [↓reduceIte]
      cases hax : acc.lookup x with
      | some e => rfl
      | none =>
        simp only [List.lookup]
        by_cases hxp : x = p.1
        · subst hxp; rw [hany, hax] at hex; cases hex
        · simp [beq_false_of_ne hxp]

private theorem zipIdx_lookup {l : List Var} (hnd : l.Nodup) {x0 : Nat} :
    ∀ {v : Var} {i : Nat}, (v, i) ∈ l.zipIdx →
      (l.zipIdx.map fun (w, j) => (w, IExpr.var (x0 + j))).lookup v = some (.var (x0 + i)) := by
  have go : ∀ (xs : List Var) (k : Nat), xs.Nodup →
      ∀ {v : Var} {i : Nat}, (v, i) ∈ xs.zipIdx k →
        ((xs.zipIdx k).map fun (w, j) => (w, IExpr.var (x0 + j))).lookup v = some (.var (x0 + i)) := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ hm; cases hm
    | cons a t ih =>
      intro k hnd v i hm
      simp only [List.nodup_cons] at hnd
      simp only [List.zipIdx_cons, List.map_cons, List.lookup] at hm ⊢
      rcases List.mem_cons.1 hm with ⟨rfl, rfl⟩ | ht
      · simp
      · have hne : v ≠ a := fun he => by
          subst he
          obtain ⟨idx, hidxLt, hidxEq⟩ := List.mem_iff_getElem.1 ht
          simp only [List.length_zipIdx] at hidxLt
          simp only [List.getElem_zipIdx, Prod.mk.injEq] at hidxEq
          exact hnd.1 (hidxEq.1 ▸ List.getElem_mem hidxLt)
        simp only [beq_false_of_ne hne]
        exact ih (k + 1) hnd.2 ht
  intro v i hm
  exact go l 0 hnd hm

private theorem lookup_append_left {a b : Subst} {x : Var} {e : IExpr}
    (h : a.lookup x = some e) : (a ++ b).lookup x = some e := by
  induction a with
  | nil => cases h
  | cons hd tl ih =>
    simp only [List.cons_append, List.lookup] at h ⊢
    cases heq : (x == hd.1)
    · rw [heq] at h; exact ih h
    · rw [heq] at h; exact h

private theorem lookup_append_right {a b : Subst} {x : Var}
    (h : a.lookup x = none) : (a ++ b).lookup x = b.lookup x := by
  induction a with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.cons_append, List.lookup] at h ⊢
    cases heq : (x == hd.1)
    · rw [heq] at h; exact ih h
    · rw [heq] at h; cases h

private theorem zipIdx_lookup_none {l : List Var} {x0 : Nat} {v : Var} (hv : v ∉ l) :
    (l.zipIdx.map fun (w, j) => (w, IExpr.var (x0 + j))).lookup v = none := by
  have go : ∀ (xs : List Var) (k : Nat), v ∉ xs →
      ((xs.zipIdx k).map fun (w, j) => (w, IExpr.var (x0 + j))).lookup v = none := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons a t ih =>
      intro k hni
      simp only [List.zipIdx_cons, List.map_cons, List.lookup]
      have hne : (v == a) = false := beq_false_of_ne (fun h => hni (h ▸ List.mem_cons_self ..))
      simp only [hne]
      exact ih (k + 1) (fun hm => hni (List.mem_cons_of_mem _ hm))
  exact go l 0 hv

/-- A callee field checked by `calleeFieldOk` holds in the caller's memory. -/
theorem calleeFieldOk_sound {f : Fn} {S : Ty} {m : Addr32 → Byte} {ι : Val} {θ : Subst}
    {baseG lenG : IExpr} {g : NoCompiler.Typed.Field} {sp0 : Addr32}
    (hH : ∀ p ∈ f.hypsOf S, p.holds ι)
    (hfld : ∀ h ∈ S.fld, FieldOk f.sig ι m h)
    (hslots : NoCompiler.Typed.SlotsHold 32 4 4 f.sig.stack sp0 m S.slots4 ι)
    (hsp : ∀ v, f.spVar = some v → ι v = Int.ofNat sp0.toNat)
    (hok : f.calleeFieldOk S (f.hypsOf S) θ baseG lenG g = true) :
    g.w4 = true ∧ g.byte = false ∧ (g.off : Int) + 4 ≤ lenG.eval ι ∧
      (baseG.eval ι + g.off) % 4 = 0 ∧
      -2 ^ 31 ≤ (g.ty.subst θ).eval ι ∧ (g.ty.subst θ).eval ι < 2 ^ 31 ∧
      ((readLE m (BitVec.ofInt 32 (baseG.eval ι + g.off)) 4 : Nat) : Int) % 2 ^ 32 =
        (g.ty.subst θ).eval ι % 2 ^ 32 := by
  unfold Fn.calleeFieldOk at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hw4, hbyte⟩, hlen⟩, hlo⟩, hhi⟩, hsrc⟩ := hok
  have elen := ent_sound hlen ι hH
  have elo := ent_sound hlo ι hH
  have ehi := ent_sound hhi ι hH
  simp only [Constr.holds, Constr.lt, Constr.eval, IExpr.eval_lit, IExpr.eval_add, decide_eq_true_eq,
    Int.ofNat_eq_natCast] at elen elo ehi
  rcases hsrc with ⟨h, hhm, hhb, hmatch⟩ | ⟨hdvd, hslot⟩
  · obtain ⟨b, bc, hb, hk, _, ho, hf⟩ := hfld h hhm
    rw [hb] at hmatch
    simp only [hk, Bool.and_eq_true] at hmatch
    obtain ⟨haddr, hval⟩ := hmatch
    have eaddr := ent_sound haddr ι hH
    have eval := ent_sound hval ι hH
    simp only [Constr.holds, Constr.eval, IExpr.eval_add, IExpr.eval_lit, decide_eq_true_eq] at eaddr
    simp only [eqMod32, Constr.holds, Constr.eval, IExpr.eval_sub, decide_eq_true_eq] at eval
    unfold NoCompiler.Typed.CapW.fieldHolds at hf
    simp only [hhb, Bool.false_eq_true, ↓reduceIte] at hf
    obtain ⟨_, halign, hint⟩ := hf
    have hoff : ((h.off.toNat : Nat) : Int) = h.off := Int.toNat_of_nonneg ho
    rw [hoff] at halign hint
    rw [eaddr] at halign hint
    refine ⟨hw4, hbyte, by omega, halign, elo, ehi, ?_⟩
    unfold Logic.HasIntW NoCompiler.Typed.readW at hint
    rw [BitVec.toNat_ofNat] at hint
    simp only [Int.ofNat_eq_natCast] at hint
    have hb := NoCompiler.Machine.readLE_lt m (BitVec.ofInt 32 (baseG.eval ι + (g.off : Int))) 4
    rw [Nat.mod_eq_of_lt (by simpa using hb)] at hint
    omega
  · -- a stack slot of the caller at the field's address
    have edvd := ent_sound hdvd ι hH
    simp only [Constr.holds, Constr.eval, IExpr.eval_add, IExpr.eval_lit, decide_eq_true_eq,
      Int.ofNat_eq_natCast] at edvd
    unfold NoCompiler.ISA.Armv7EM.Typed.Fn.spExpr at hslot
    cases hspv : f.spVar with
    | none => simp [hspv] at hslot
    | some v =>
      simp only [hspv, Option.map_some, List.any_eq_true, Bool.and_eq_true] at hslot
      obtain ⟨p, hpm, haddr, hval⟩ := hslot
      have eaddr := ent_sound haddr ι hH
      have eval := ent_sound hval ι hH
      have hv := hsp v hspv
      simp only [Constr.holds, Constr.eval, IExpr.eval_add, IExpr.eval_lit, IExpr.eval_var, hv,
        decide_eq_true_eq, Int.ofNat_eq_natCast] at eaddr
      simp only [eqMod32, Constr.holds, Constr.eval, IExpr.eval_sub, decide_eq_true_eq] at eval
      obtain ⟨_, _, _, hsv⟩ := hslots p hpm
      have h1 : HasInt32 ι (BitVec.ofInt 32 (baseG.eval ι + g.off))
          (.lit (baseG.eval ι + g.off)) := Logic.HasIntW.ofInt _
      have h2 := hasInt32_add_int p.1 (hasInt32_of_toNat (ι := ι) (w := sp0) (x := v) hv)
      have h2' : HasInt32 ι (sp0 + BitVec.ofInt 32 p.1) (.lit (baseG.eval ι + g.off)) := by
        unfold HasInt32 at h2 ⊢
        simp only [IExpr.eval_add, IExpr.eval_var, IExpr.eval_lit, hv, Int.ofNat_eq_natCast] at h2 ⊢
        omega
      have hA : BitVec.ofInt 32 (baseG.eval ι + g.off) = sp0 + BitVec.ofInt 32 p.1 :=
        hasInt32_eq h1 h2'
      refine ⟨hw4, hbyte, by omega, by omega, elo, ehi, ?_⟩
      unfold NoCompiler.Typed.SlotVal at hsv
      rw [hA]
      simp only [show 8 * 4 = 32 from rfl] at hsv
      omega

/-- The caller's word at an address is the value of one of its slots or field facts. -/
theorem wordAt_mem {f : Fn} {S : Ty} {H : List Constr} {addr e : IExpr}
    (h : f.wordAt S H addr = some e) :
    (∃ p ∈ S.slots4, e = p.2) ∨ (∃ g ∈ S.fld, e = g.val) := by
  unfold Fn.wordAt at h
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h⟩
  · split at h
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
      exact .inl ⟨p, List.mem_of_find?_eq_some hp, rfl⟩
    · cases h
  · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inr ⟨g, List.mem_of_find?_eq_some hg, rfl⟩

/-- A binding of a parameter that only a field names is the value of a slot or a field fact of
    the caller. -/
theorem slotBinds_mem {f : Fn} {S : Ty} {H : List Constr} {σg : NoCompiler.Typed.Sig}
    {θ0 : Subst} {q : Var × IExpr} (hq : q ∈ f.slotBinds S H σg θ0) :
    (∃ p ∈ S.slots4, q.2 = p.2) ∨ (∃ g ∈ S.fld, q.2 = g.val) := by
  unfold Fn.slotBinds at hq
  obtain ⟨bg, _, hq⟩ := List.mem_flatMap.1 hq
  split at hq
  · obtain ⟨g, _, hg⟩ := List.mem_filterMap.1 hq
    split at hg
    · split at hg
      · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hg
        exact wordAt_mem he
      · cases hg
    · cases hg
  · cases hq

/-- Checked single-step call transition (`bl` or `blx`) together with its resumption evidence. -/
theorem applyCall_parts {prof : Profile} {c : Code} {f : Fn} {E : Env32} {D : Dom32}
    {resolved : Addr32 → NoCompiler.Typed.Sig → Dom32 → Prop}
    {S S' : Ty} {s s1 : State} {ι : Val} {k : Nat} {tgt : Addr32} {σg : NoCompiler.Typed.Sig}
    {nextIt : BitVec 8}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (hprot : Protected c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0))
    (hcall : f.CalleesWith prof c D E.T resolved) (hk : k < f.size)
    (hmemCallee : (tgt, σg) ∈ f.callees)
    (hd : InD D s)
    (hstep : Step prof c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) s s1)
    (h : Holds f E S s ι)
    (hs1_pc : s1.pc = tgt)
    (hs1_lr : s1.reg NoCompiler.ISA.Armv7EM.Reg4.lr = (f.pcOf (k + 1)) ||| 1#32)
    (hs1_it : s1.itState = nextIt)
    (hs1_halted : s1.halted = false)
    (hs1_mem : s1.mem = s.mem)
    (hs1_regs : ∀ r : Reg4, r ≠ NoCompiler.ISA.Armv7EM.Reg4.lr → r ≠ NoCompiler.ISA.Armv7EM.Reg4.pc → s1.reg r = s.reg r)
    (happ : f.applyCall S σg nextIt = some S')
    (hnext : f.callNext k σg S' = true) :
    CallTransition prof c f E D resolved (k, ι) s := by
  have hH := baseFacts_hold sf he rfl hpre h
  have hlt1 : k + 1 < f.size := by
    unfold Fn.callNext at hnext
    split at hnext
    · exact of_decide_eq_true hnext
    · unfold Fn.edgeOk at hnext
      split at hnext
      · cases hnext
      · rename_i hge; omega
  obtain ⟨htgtEven, _, hsigG, hcalleeOk, _, hGoutNd, _⟩ := sf.calleesOk (tgt, σg) hmemCallee
  obtain ⟨Dg, hDgSub, hDgApart, hMeetsG, hResG⟩ := hcall (tgt, σg) hmemCallee
  unfold NoCompiler.ISA.Armv7EM.Typed.Fn.applyCall at happ
  have hIt0 : nextIt = 0#8 := by
    by_cases h : nextIt = 0#8
    · exact h
    · exfalso; have hne : (nextIt != 0#8) = true := bne_iff_ne.2 h; simp [hne] at happ
  simp only [hIt0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at happ
  cases hcurSp : S.reg NoCompiler.ISA.Armv7EM.Reg4.sp with
  | none => simp only [hcurSp, Bool.not_false, ↓reduceIte] at happ; cases happ
  | some curSp =>
  cases hsp0E : f.spExpr with
  | none => simp only [hcurSp, hsp0E, Bool.not_false, ↓reduceIte] at happ; cases happ
  | some sp0 =>
  simp only [hcurSp, hsp0E] at happ
  cases hspOk : (ent (f.hypsOf S) (.dvd 8 curSp) &&
      ent (f.hypsOf S) (.le (sp0.sub (.lit (Int.ofNat f.sig.stack))) (curSp.sub (.lit (Int.ofNat σg.stack)))) &&
      ent (f.hypsOf S) (.le curSp sp0)) with
  | false =>
    exfalso; simp only [hspOk, Bool.not_false, ↓reduceIte] at happ; cases happ
  | true =>
  simp only [hspOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at happ
  simp only [Bool.and_eq_true] at hspOk
  obtain ⟨⟨hspDvd, hspLow⟩, hspHigh⟩ := hspOk
  obtain ⟨vsp, hvsp, rfl⟩ : ∃ vsp, f.spVar = some vsp ∧ sp0 = .var vsp := by
    unfold NoCompiler.ISA.Armv7EM.Typed.Fn.spExpr at hsp0E
    cases h : f.spVar with
    | none => rw [h] at hsp0E; cases hsp0E
    | some v => rw [h] at hsp0E; cases hsp0E; exact ⟨v, rfl, rfl⟩
  have hvspVal : ι vsp = Int.ofNat (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat := by
    have hm := lookup_mem hvsp
    rw [h.prot vsp (List.mem_append_right _ (List.mem_map.2 ⟨_, hm, rfl⟩))]
    exact entryVal_reg sf.regVarNodup E.ιp E.s0 hm
  have hcurSpHas : HasInt32 ι (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp) curSp := h.regs (NoCompiler.ISA.Armv7EM.Reg4.sp, curSp) (lookup_mem hcurSp)
  have hspDvdH := ent_sound hspDvd ι hH
  have hspLowH := ent_sound hspLow ι hH
  have hspHighH := ent_sound hspHigh ι hH
  simp only [Constr.holds, Constr.eval, IExpr.eval_sub, IExpr.eval_lit, IExpr.eval_var,
    hvspVal, decide_eq_true_eq, Int.ofNat_eq_natCast] at hspDvdH hspLowH hspHighH
  have hsp0Bnd : f.sig.stack ≤ (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat := hpre.2.2.2.2.2
  have hsp0Lt : (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat < 2 ^ 32 := (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp).isLt
  have hcurSpEq : ((s.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat : Int) = curSp.eval ι :=
    hasInt32_toNat_eq hcurSpHas (by omega) (by omega)
  have hs1_sp : s1.reg NoCompiler.ISA.Armv7EM.Reg4.sp = s.reg NoCompiler.ISA.Armv7EM.Reg4.sp := hs1_regs NoCompiler.ISA.Armv7EM.Reg4.sp (by decide) (by decide)
  let θ0 : Subst :=
    (σg.inRegs.filterMap (fun (r, e') =>
      match e'.asVar, S.reg (regOfTyped r) with
      | some x, some e => if x ∈ σg.params then some (x, e) else none
      | _, _ => none)).foldl
      (fun acc p => if acc.any (fun q => q.1 == p.1) then acc else acc ++ [p]) []
  let θ : Subst := θ0 ++ f.slotBinds S (f.hypsOf S) σg θ0
  let checks : Bool :=
    σg.params.all (fun x => (θ.lookup x).isSome) &&
    σg.inRegs.all (fun (r, e') =>
      match S.reg (regOfTyped r) with
      | some e => ent (f.hypsOf S) (eqMod32 e (e'.subst θ))
      | none => false) &&
    ent (f.hypsOf S) (σg.pre.subst θ) &&
    σg.borrow.all (fun bg =>
      match bg.cap.kind with
      | .bytes bcg =>
        let baseG := bcg.base.subst θ
        let lenG := bcg.len.subst θ
        ent (f.hypsOf S) (.le (.lit 0) baseG) &&
        ent (f.hypsOf S) (.le (.lit 0) lenG) &&
        ent (f.hypsOf S) (.le (baseG.add lenG) (.lit (2 ^ 32))) &&
        (f.callerCovers (f.hypsOf S) bcg baseG lenG ||
          NoCompiler.ISA.Armv7EM.Typed.Fn.frameCovers (f.hypsOf S) curSp (.var vsp) baseG lenG)
      | .token _ => false) &&
    (σg.borrow.zipIdx).all (fun (bi, i) =>
      match bi.cap.kind with
      | .bytes bci =>
        if bci.mode != .rw then true
        else (σg.borrow.zipIdx).all (fun (bj, j) =>
          if i == j then true
          else match bj.cap.kind with
          | .bytes bcj =>
            let bi0 := bci.base.subst θ; let li0 := bci.len.subst θ
            let bj0 := bcj.base.subst θ; let lj0 := bcj.len.subst θ
            ent (f.hypsOf S) (.le (bi0.add li0) bj0) || ent (f.hypsOf S) (.le (bj0.add lj0) bi0) ||
              ent (f.hypsOf S) (.or (.le (bi0.add li0) bj0) (.le (bj0.add lj0) bi0)) ||
              (NoCompiler.ISA.Armv7EM.Typed.Fn.frameCovers (f.hypsOf S) curSp (.var vsp) bi0 li0 &&
                f.callerCovers (f.hypsOf S) bcj bj0 lj0) ||
              (NoCompiler.ISA.Armv7EM.Typed.Fn.frameCovers (f.hypsOf S) curSp (.var vsp) bj0 lj0 &&
                f.callerCovers (f.hypsOf S) bci bi0 li0)
          | .token _ => false)
      | .token _ => false) &&
    σg.borrow.all (fun bg =>
      match bg.cap.kind with
      | .bytes bcg =>
        bcg.fields.all (f.calleeFieldOk S (f.hypsOf S) θ (bcg.base.subst θ) (bcg.len.subst θ))
      | .token _ => false)
  let θout0 : Subst := σg.outVars.zipIdx.map fun p => (p.1, IExpr.var (max f.fresh (S.maxVar + 1) + p.2))
  let outRegs0 : List (Reg4 × IExpr) := σg.outRegs.map fun p => (regOfTyped p.1, p.2.subst (θout0 ++ θ))
  let resTy : Ty := {
      regs := outRegs0 ++
        (S.regs.filter fun p => p.1 ∈ preservedRegs).filter (fun p => outRegs0.all (fun q => q.1 != p.1)),
      facts := [σg.post.subst (θout0 ++ θ)] ++ S.facts,
      flags := none,
      it := 0#8,
      slots4 := S.slots4.filter fun (c, _) => f.slotKept (f.hypsOf S) σg θ curSp (.var vsp) c,
      fld := S.fld.filter (f.fldKept (f.hypsOf S) σg θ) }
  have happ' : (if (!checks) = true then none else some resTy) = some S' := happ
  have hchecks : checks = true := by
    cases hc : checks with
    | true => rfl
    | false => exfalso; rw [hc] at happ'; cases happ'
  have hS'eq : S' = resTy := by
    rw [hchecks] at happ'; simpa using happ'.symm
  subst hS'eq
  dsimp only [checks] at hchecks
  clear happ happ' checks
  simp only [Bool.and_eq_true, List.all_eq_true] at hchecks
  obtain ⟨⟨⟨⟨⟨hallParams, hinRegsOk⟩, hpreOk⟩, hcapsOk⟩, hsepOk⟩, hfieldsOk⟩ := hchecks
  let ιg : Val := IExpr.upd ι θ
  have hretPc : returnPc (s1.reg NoCompiler.ISA.Armv7EM.Reg4.lr) = f.pcOf (k + 1) := by
    unfold returnPc
    rw [hs1_lr]
    exact even_or_one_and_mask (pcOf_even sf (k + 1))
  have hEntryG : Entry Dg tgt s1 := by
    refine ⟨hs1_pc, htgtEven, hs1_halted, by rw [hs1_it, hIt0], ?_, ?_, ?_, ?_⟩
    · rw [hs1_lr]; simp
    · rw [hs1_lr, even_or_one_toNat (pcOf_even sf (k + 1))]
      have hlt : (f.pcOf (k + 1)).toNat < 0xF0000000 := pcOf_lt_exc sf (Nat.succ_le_of_lt hk)
      have hev := pcOf_even sf (k + 1)
      have hmod2 : (f.pcOf (k + 1)).toNat % 2 = 0 := by
        rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero] at hev
        have : (f.pcOf (k + 1)).toNat % 2 ≠ 1 := by simpa using hev
        omega
      omega
    · rw [hretPc]
      exact hDgApart _ (pcOf_mem sf hlt1)
    · rw [hs1_sp]
      unfold aligned32
      have h8 : ((s.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat : Int) % 8 = 0 := by rw [hcurSpEq]; exact hspDvdH
      omega
  have hθ_eval : ∀ (e : IExpr), (e.subst θ).eval ι = e.eval ιg := fun e => IExpr.eval_subst ι θ e
  have hθ_constr : ∀ (p : Constr), (p.subst θ).eval ι = p.eval ιg := fun p => Constr.eval_subst ι θ p
  have hcallerCover : ∀ b ∈ σg.borrow, ∀ bcg, b.cap.kind = .bytes bcg →
      f.callerCovers (f.hypsOf S) bcg (bcg.base.subst θ) (bcg.len.subst θ) = true →
      ∃ bf ∈ f.sig.borrow, ∃ bcf, bf.cap.kind = .bytes bcf ∧ bcf.heap = false ∧ bf.cap.guard.holds E.ιp ∧
        (bcg.mode = .ro ∨ bcf.mode = .rw) ∧
        bcf.base.eval E.ιp ≤ bcg.base.eval ιg ∧
        bcg.base.eval ιg + bcg.len.eval ιg ≤ bcf.base.eval E.ιp + bcf.len.eval E.ιp := by
    intro b _ bcg _ hcov
    unfold NoCompiler.ISA.Armv7EM.Typed.Fn.callerCovers at hcov
    simp only [List.any_eq_true] at hcov
    obtain ⟨bf, hbfm, hbfOk⟩ := hcov
    obtain ⟨bcf, hbfKind, hbfHp⟩ := sf.sigF.borrowOk bf hbfm
    rw [hbfKind] at hbfOk
    simp only [Bool.and_eq_true] at hbfOk
    obtain ⟨hgok, hbfOk⟩ := hbfOk
    have hbfGrd := (guardOk_sound sf he hpre h hbfm hgok).1
    obtain ⟨⟨hmode, hloB⟩, hhiB⟩ := NoCompiler.Typed.byteAccessCheck_spec.mp hbfOk
    simp only [Bool.or_eq_true, beq_iff_eq] at hmode
    have e4 := ent_sound hloB ι hH
    have e5 := ent_sound hhiB ι hH
    simp only [Constr.holds, Constr.eval, IExpr.eval_lit, IExpr.eval_add,
      decide_eq_true_eq, hθ_eval] at e4 e5
    have hιpBase : bcf.base.eval ι = bcf.base.eval E.ιp :=
      IExpr.eval_congr_vars bcf.base (fun v hv => by
        have hvm : v ∈ f.sig.params := sf.sigF.borrowVars bf hbfm v (by
          unfold capVars; rw [hbfKind]; simp [hv])
        rw [h.prot v (List.mem_append_left _ hvm)]
        exact entryVal_param (fun u hu => (sf.regVarDisj u hu).1) E.ιp E.s0 hvm)
    have hιpLen : bcf.len.eval ι = bcf.len.eval E.ιp :=
      IExpr.eval_congr_vars bcf.len (fun v hv => by
        have hvm : v ∈ f.sig.params := sf.sigF.borrowVars bf hbfm v (by
          unfold capVars; rw [hbfKind]; simp [hv])
        rw [h.prot v (List.mem_append_left _ hvm)]
        exact entryVal_param (fun u hu => (sf.regVarDisj u hu).1) E.ιp E.s0 hvm)
    rw [hιpBase] at e4 e5; rw [hιpLen] at e5
    exact ⟨bf, hbfm, bcf, hbfKind, hbfHp, hbfGrd, hmode, e4, e5⟩
  -- Each callee borrow lies in a caller borrow, or in the caller's frame at or above the
  -- current sp (`frameCovers`).
  have hborrowCover : ∀ b ∈ σg.borrow,
      ∃ bcg, b.cap.kind = .bytes bcg ∧ (∀ g ∈ bcg.fields, g.w4 = true ∧ g.byte = false) ∧
      bcg.heap = false ∧ b.cap.guard = .tt ∧
      0 ≤ bcg.base.eval ιg ∧ 0 ≤ bcg.len.eval ιg ∧ bcg.base.eval ιg + bcg.len.eval ιg ≤ 2 ^ 32 ∧
      (f.callerCovers (f.hypsOf S) bcg (bcg.base.subst θ) (bcg.len.subst θ) = true ∨
        (((s.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat : Int) ≤ bcg.base.eval ιg ∧
          bcg.base.eval ιg + bcg.len.eval ιg ≤ ((E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat : Int))) := by
    intro b hbm
    obtain ⟨_, bcg, hkind, hflds, hhp, hgrd⟩ := hsigG.borrowOk b hbm
    have hcb := hcapsOk b hbm
    rw [hkind] at hcb
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hcb
    obtain ⟨⟨⟨hb0, hl0⟩, hsum⟩, hcov⟩ := hcb
    have e1 := ent_sound hb0 ι hH
    have e2 := ent_sound hl0 ι hH
    have e3 := ent_sound hsum ι hH
    simp only [Constr.holds, Constr.eval, IExpr.eval_lit, IExpr.eval_add,
      decide_eq_true_eq, hθ_eval] at e1 e2 e3
    refine ⟨bcg, hkind, hflds, hhp, hgrd, e1, e2, e3, ?_⟩
    rcases hcov with hc | hfr
    · exact .inl hc
    · right
      unfold NoCompiler.ISA.Armv7EM.Typed.Fn.frameCovers at hfr
      simp only [Bool.and_eq_true] at hfr
      obtain ⟨hlo, hhi⟩ := hfr
      have e4 := ent_sound hlo ι hH
      have e5 := ent_sound hhi ι hH
      simp only [Constr.holds, Constr.eval, IExpr.eval_add, IExpr.eval_var,
        decide_eq_true_eq, hθ_eval, hvspVal, Int.ofNat_eq_natCast] at e4 e5
      rw [hcurSpEq]
      exact ⟨e4, e5⟩
  -- The frame lent to the callee is inside the caller's stack region.
  have hframeStack : ∀ x : Addr32,
      ((s.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat : Int) ≤ (x.toNat : Int) →
      (x.toNat : Int) < ((E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat : Int) →
      (Spec.stackRegion E.s0 f.sig.stack).mem x := by
    intro x hlo hhi
    exact (Machine.Region.below_mem_iff _ _ hsp0Bnd x).2 (by omega)
  have hPreG : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre σg E.T ιg E.F s1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      have hlt14 := hsigG.inRegsLt p hp
      have hnePc : regOfTyped p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc := by
        unfold regOfTyped; intro heq
        have := congrArg Fin.val heq
        simp [NoCompiler.ISA.Armv7EM.Reg4.pc, Nat.mod_eq_of_lt (by omega : p.1.val < 16)] at this
        omega
      have hneLr : regOfTyped p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.lr := by
        unfold regOfTyped; intro heq
        have := congrArg Fin.val heq
        simp [NoCompiler.ISA.Armv7EM.Reg4.lr, Nat.mod_eq_of_lt (by omega : p.1.val < 16)] at this
        omega
      have hin := hinRegsOk p hp
      cases hsr : S.reg (regOfTyped p.1) with
      | none => rw [hsr] at hin; cases hin
      | some e =>
        rw [hsr] at hin
        have hhas := h.regs (regOfTyped p.1, e) (lookup_mem hsr)
        have hent := ent_sound hin ι hH
        have hmod := hasInt32_of_eqMod32 hhas hent
        rw [hs1_regs (regOfTyped p.1) hneLr hnePc]
        unfold HasInt32 at hmod ⊢; rwa [hθ_eval] at hmod
    · have := ent_sound hpreOk ι hH
      unfold Constr.holds at this ⊢; rwa [hθ_constr] at this
    · intro cap hcap
      unfold NoCompiler.Typed.Sig.entryCaps at hcap
      rw [hsigG.noTake, List.append_nil] at hcap
      obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hcap
      obtain ⟨bcg, hkind, hflds, hhp, hgrd, hb0, hl0, hsum, _⟩ := hborrowCover b hbm
      unfold capValid32
      intro _
      rw [hkind]
      refine ⟨hb0, hl0, hsum, fun g hf => ?_, fun h => ?_⟩
      · -- An `i32` field of the callee's borrow: a caller field fact is the same word.
        have hfo := hfieldsOk b hbm
        rw [hkind] at hfo
        simp only [List.all_eq_true] at hfo
        obtain ⟨hw4, hby, hlenF, halF, hloF, hhiF, hrdF⟩ := calleeFieldOk_sound hH h.fld h.slots4
          (fun v hv' => by
            rw [h.prot v (List.mem_append_right _ (List.mem_map.2 ⟨_, lookup_mem hv', rfl⟩))]
            exact entryVal_reg sf.regVarNodup E.ιp E.s0 (lookup_mem hv')) (hfo g hf)
        unfold NoCompiler.Typed.CapW.fieldHolds
        simp only [hby, hw4, Bool.false_eq_true, ↓reduceIte]
        rw [hs1_mem]
        simp only [hθ_eval] at hlenF halF hloF hhiF hrdF
        exact ⟨hlenF, halF, hloF, hhiF, hrdF⟩
      · rw [hhp] at h; cases h
    · unfold NoCompiler.Typed.CapW.Separated NoCompiler.Typed.Sig.entryCaps
      rw [hsigG.noTake, List.append_nil]
      intro i j hi hj hij hexcl x hfp1 hfp2
      simp only [List.length_map] at hi hj
      simp only [List.getElem_map] at hexcl hfp1 hfp2
      have hbiMem : (σg.borrow[i], i) ∈ σg.borrow.zipIdx :=
        List.mem_iff_getElem.2 ⟨i, by simp [hi], by simp [List.getElem_zipIdx]⟩
      have hbjMem : (σg.borrow[j], j) ∈ σg.borrow.zipIdx :=
        List.mem_iff_getElem.2 ⟨j, by simp [hj], by simp [List.getElem_zipIdx]⟩
      have hsep := hsepOk _ hbiMem
      obtain ⟨bci, hki, _, _, hgi, hb0i, hl0i, hsumi, _⟩ := hborrowCover _ (List.getElem_mem hi)
      obtain ⟨bcj, hkj, _, _, hgj, hb0j, hl0j, hsumj, _⟩ := hborrowCover _ (List.getElem_mem hj)
      rw [hki] at hsep
      have hrw : bci.mode = .rw := by
        unfold NoCompiler.Typed.Cap.exclusive at hexcl; rw [hki] at hexcl; simpa using hexcl
      simp only [hrw, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hsep
      have hsep2 := hsep _ hbjMem
      have hneB : (i == j) = false := beq_false_of_ne hij
      simp only [hneB, Bool.false_eq_true, ↓reduceIte, hkj, Bool.or_eq_true, Bool.and_eq_true]
        at hsep2
      have hxi := bytesCap_fp_bounds hki hgi hb0i hsumi hfp1
      have hxj := bytesCap_fp_bounds hkj hgj hb0j hsumj hfp2
      -- One borrow in the caller's frame (inside its stack region), the other in a caller borrow
      -- (outside it, by the caller's precondition).
      have hframeCaller : ∀ (k l : Nat) (hk : k < σg.borrow.length) (hl : l < σg.borrow.length)
          (bck bcl : NoCompiler.Typed.BytesCap), σg.borrow[k].cap.kind = .bytes bck →
          σg.borrow[l].cap.kind = .bytes bcl →
          NoCompiler.ISA.Armv7EM.Typed.Fn.frameCovers (f.hypsOf S) curSp (.var vsp)
            (bck.base.subst θ) (bck.len.subst θ) = true →
          f.callerCovers (f.hypsOf S) bcl (bcl.base.subst θ) (bcl.len.subst θ) = true →
          NoCompiler.Typed.CapW.fp ιg E.F σg.borrow[k].cap x →
          NoCompiler.Typed.CapW.fp ιg E.F σg.borrow[l].cap x → False := by
        intro k l hk hl bck bcl hkk hkl hfr hcl hfpk hfpl
        obtain ⟨bck', hkk', _, _, hgk, hb0k, _, hsumk, _⟩ := hborrowCover _ (List.getElem_mem hk)
        obtain ⟨bcl', hkl', _, _, hgl, hb0l, _, hsuml, _⟩ := hborrowCover _ (List.getElem_mem hl)
        rw [hkk] at hkk'; cases hkk'
        rw [hkl] at hkl'; cases hkl'
        have hxk := bytesCap_fp_bounds hkk hgk hb0k hsumk hfpk
        unfold NoCompiler.ISA.Armv7EM.Typed.Fn.frameCovers at hfr
        simp only [Bool.and_eq_true] at hfr
        obtain ⟨hlo, hhi⟩ := hfr
        have e4 := ent_sound hlo ι hH
        have e5 := ent_sound hhi ι hH
        simp only [Constr.holds, Constr.eval, IExpr.eval_add, IExpr.eval_var,
          decide_eq_true_eq, hθ_eval, hvspVal, Int.ofNat_eq_natCast] at e4 e5
        have hst := hframeStack x (by rw [hcurSpEq]; omega) (by omega)
        obtain ⟨bf, hbfm, bcf, hbfKind, _, hbfGrd, _, hle1, hle2⟩ :=
          hcallerCover _ (List.getElem_mem hl) bcl hkl hcl
        have hbfValid := hpre.2.2.1 bf.cap (List.mem_append_left _ (List.mem_map.2 ⟨bf, hbfm, rfl⟩))
        unfold capValid32 at hbfValid; rw [hbfKind] at hbfValid
        obtain ⟨hbf0, _, hbfSum, _⟩ := hbfValid hbfGrd
        have hfpCaller := bytesCap_fp_sub hkl hgl hb0l hsuml hbfKind hbfGrd hbf0 hbfSum hle1 hle2 hfpl
        exact hpre.2.2.2.2.1 bf.cap (List.mem_append_left _ (List.mem_map.2 ⟨bf, hbfm, rfl⟩)) x
          hfpCaller hst
      rcases hsep2 with (((hle1 | hle2) | hor) | ⟨hfi, hcj⟩) | ⟨hfj, hci⟩
      rotate_right 2
      · exact hframeCaller i j hi hj bci bcj hki hkj hfi hcj hfp1 hfp2
      · exact hframeCaller j i hj hi bcj bci hkj hki hfj hci hfp2 hfp1
      · have he := ent_sound hle1 ι hH
        simp only [Constr.holds, Constr.eval, IExpr.eval_add, decide_eq_true_eq, hθ_eval] at he
        omega
      · have he := ent_sound hle2 ι hH
        simp only [Constr.holds, Constr.eval, IExpr.eval_add, decide_eq_true_eq, hθ_eval] at he
        omega
      · -- a disjunction entailed as a whole (from a `disjoint` entry condition)
        have he := ent_sound hor ι hH
        simp only [Constr.holds, Constr.eval, IExpr.eval_add, decide_eq_true_eq, hθ_eval,
          Bool.or_eq_true] at he
        omega
    · intro cap hcap x hfp hst
      unfold NoCompiler.Typed.Sig.entryCaps at hcap
      rw [hsigG.noTake, List.append_nil] at hcap
      obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hcap
      obtain ⟨bcg, hkind, _, _, hgrd, hb0, hl0, hsum, hcov⟩ := hborrowCover b hbm
      rcases hcov with hcov | ⟨hflo, _⟩
      · obtain ⟨bf, hbfm, bcf, hbfKind, _, hbfGrd, _, hle1, hle2⟩ := hcallerCover b hbm bcg hkind hcov
        have hbfValid := hpre.2.2.1 bf.cap (List.mem_append_left _ (List.mem_map.2 ⟨bf, hbfm, rfl⟩))
        unfold capValid32 at hbfValid; rw [hbfKind] at hbfValid
        obtain ⟨hbf0, _, hbfSum, _⟩ := hbfValid hbfGrd
        have hfpCaller := bytesCap_fp_sub hkind hgrd hb0 hsum hbfKind hbfGrd hbf0 hbfSum hle1 hle2 hfp
        have hstCaller : (Spec.stackRegion E.s0 f.sig.stack).mem x :=
          stackRegion_sub hsp0Bnd (by rw [hs1_sp]; omega) (by rw [hs1_sp]; omega) hst
        exact hpre.2.2.2.2.1 bf.cap (List.mem_append_left _ (List.mem_map.2 ⟨bf, hbfm, rfl⟩)) x hfpCaller hstCaller
      · -- the frame lent is at or above the current sp; the callee's stack is below it
        have hxb := bytesCap_fp_bounds hkind hgrd hb0 hsum hfp
        have hσn : σg.stack ≤ (s1.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat := by rw [hs1_sp]; omega
        have hst' := (Machine.Region.below_mem_iff _ _ hσn x).1 hst
        rw [hs1_sp] at hst'
        omega
    · rw [hs1_sp]; omega
  have hPermLe : ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec σg E.T).perm (ιg, E.F) s1).le
      ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) := by
    have hStackSub : ∀ x, (Spec.stackRegion s1 σg.stack).mem x → (Spec.stackRegion E.s0 f.sig.stack).mem x :=
      fun _ hst => stackRegion_sub hsp0Bnd (by rw [hs1_sp]; omega) (by rw [hs1_sp]; omega) hst
    have hCapInCaller : ∀ b ∈ σg.borrow, ∀ x, NoCompiler.Typed.CapW.fp ιg E.F b.cap x →
        (∃ bf ∈ f.sig.borrow, NoCompiler.Typed.CapW.fp E.ιp E.F bf.cap x ∧
          (NoCompiler.Typed.Cap.exclusive b.cap = true → NoCompiler.Typed.Cap.exclusive bf.cap = true)) ∨
        (Spec.stackRegion E.s0 f.sig.stack).mem x := by
      intro b hbm x hfp
      obtain ⟨bcg, hkind, _, _, hgrd, hb0, hl0, hsum, hcov⟩ := hborrowCover b hbm
      rcases hcov with hcov | ⟨hflo, hfhi⟩
      rotate_left
      · have hxb := bytesCap_fp_bounds hkind hgrd hb0 hsum hfp
        exact .inr (hframeStack x (by omega) (by omega))
      left
      obtain ⟨bf, hbfm, bcf, hbfKind, _, hbfGrd, hmode, hle1, hle2⟩ := hcallerCover b hbm bcg hkind hcov
      have hbfValid := hpre.2.2.1 bf.cap (List.mem_append_left _ (List.mem_map.2 ⟨bf, hbfm, rfl⟩))
      unfold capValid32 at hbfValid; rw [hbfKind] at hbfValid
      obtain ⟨hbf0, _, hbfSum, _⟩ := hbfValid hbfGrd
      have hfpCaller := bytesCap_fp_sub hkind hgrd hb0 hsum hbfKind hbfGrd hbf0 hbfSum hle1 hle2 hfp
      refine ⟨bf, hbfm, hfpCaller, fun hexcl => ?_⟩
      unfold NoCompiler.Typed.Cap.exclusive at hexcl ⊢
      rw [hkind] at hexcl; rw [hbfKind]
      have : bcg.mode = .rw := by simpa using hexcl
      rcases hmode with hro | hrw
      · rw [this] at hro; cases hro
      · simp [hrw]
    refine ⟨?_, ?_⟩
    · intro x hx
      unfold Spec.perm Machine.Perm.readable NoCompiler.ISA.Armv7EM.Typed.Sig32.spec at hx ⊢
      obtain ⟨r, hr, hxr⟩ := hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with hr | (hr | rfl)
      · unfold NoCompiler.Typed.SigW.readRegions NoCompiler.Typed.Sig.entryCaps at hr
        rw [hsigG.noTake, List.append_nil] at hr
        obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.1 hr
        simp only [List.mem_filter, List.mem_map] at hc
        obtain ⟨⟨b, hbm, rfl⟩, _⟩ := hc
        rcases hCapInCaller b hbm x ⟨r, hrc, hxr⟩ with ⟨bf, hbfm, hfpC, _⟩ | hst
        rotate_left
        · exact ⟨Spec.stackRegion E.s0 f.sig.stack, List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_self ..)), hst⟩
        obtain ⟨rf, hrf, hxrf⟩ := hfpC
        by_cases hex : NoCompiler.Typed.Cap.exclusive bf.cap
        · refine ⟨rf, List.mem_append_right _ (List.mem_append_left _ ?_), hxrf⟩
          unfold NoCompiler.Typed.SigW.writeRegions NoCompiler.Typed.Sig.entryCaps
          exact List.mem_flatMap.2 ⟨bf.cap, List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_map.2 ⟨bf, hbfm, rfl⟩), hex⟩, hrf⟩
        · refine ⟨rf, List.mem_append_left _ ?_, hxrf⟩
          unfold NoCompiler.Typed.SigW.readRegions NoCompiler.Typed.Sig.entryCaps
          exact List.mem_flatMap.2 ⟨bf.cap, List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_map.2 ⟨bf, hbfm, rfl⟩), by simp [hex]⟩, hrf⟩
      · unfold NoCompiler.Typed.SigW.writeRegions NoCompiler.Typed.Sig.entryCaps at hr
        rw [hsigG.noTake, List.append_nil] at hr
        obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.1 hr
        simp only [List.mem_filter, List.mem_map] at hc
        obtain ⟨⟨b, hbm, rfl⟩, hex⟩ := hc
        rcases hCapInCaller b hbm x ⟨r, hrc, hxr⟩ with ⟨bf, hbfm, hfpC, hexC⟩ | hst
        rotate_left
        · exact ⟨Spec.stackRegion E.s0 f.sig.stack, List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_self ..)), hst⟩
        obtain ⟨rf, hrf, hxrf⟩ := hfpC
        refine ⟨rf, List.mem_append_right _ (List.mem_append_left _ ?_), hxrf⟩
        unfold NoCompiler.Typed.SigW.writeRegions NoCompiler.Typed.Sig.entryCaps
        exact List.mem_flatMap.2 ⟨bf.cap, List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_map.2 ⟨bf, hbfm, rfl⟩), hexC hex⟩, hrf⟩
      · exact ⟨Spec.stackRegion E.s0 f.sig.stack, List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_self ..)), hStackSub x hxr⟩
    · intro x hx
      unfold Spec.perm Machine.Perm.writable NoCompiler.ISA.Armv7EM.Typed.Sig32.spec at hx ⊢
      obtain ⟨r, hr, hxr⟩ := hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with hr | rfl
      · unfold NoCompiler.Typed.SigW.writeRegions NoCompiler.Typed.Sig.entryCaps at hr
        rw [hsigG.noTake, List.append_nil] at hr
        obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.1 hr
        simp only [List.mem_filter, List.mem_map] at hc
        obtain ⟨⟨b, hbm, rfl⟩, hex⟩ := hc
        rcases hCapInCaller b hbm x ⟨r, hrc, hxr⟩ with ⟨bf, hbfm, hfpC, hexC⟩ | hst
        rotate_left
        · exact ⟨Spec.stackRegion E.s0 f.sig.stack, List.mem_append_right _ (List.mem_cons_self ..), hst⟩
        obtain ⟨rf, hrf, hxrf⟩ := hfpC
        refine ⟨rf, List.mem_append_left _ ?_, hxrf⟩
        unfold NoCompiler.Typed.SigW.writeRegions NoCompiler.Typed.Sig.entryCaps
        exact List.mem_flatMap.2 ⟨bf.cap, List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_map.2 ⟨bf, hbfm, rfl⟩), hexC hex⟩, hrf⟩
      · exact ⟨Spec.stackRegion E.s0 f.sig.stack, List.mem_append_right _ (List.mem_cons_self ..), hStackSub x hxr⟩
  refine ⟨s1, tgt, σg, Dg, ιg, (fun hn => by simp [hn] at hmemCallee), hd, hstep,
    hDgSub, hDgApart, hMeetsG, hcalleeOk, hResG, hEntryG, hPreG, hPermLe,
    (fun x hx => hprot x (hPermLe.2 x hx)), hretPc, ?_⟩
  intro s2 hDoneG hFrameG
  have hpc2 : s2.pc = f.pcOf (k + 1) := hDoneG.2.1.trans hretPc
  obtain ⟨hhalt2, _, hit2, hpres2, hpostG⟩ := hDoneG
  obtain ⟨ιg', _, hιg'Eq, houtRegsG, hpostHoldG, _, _, _, _⟩ := hpostG
  -- A callee that never returns (`post false`) has no exit state to resume from.
  have hnr : σg.noReturn = false := by
    cases hnr : σg.noReturn
    · rfl
    · unfold NoCompiler.Typed.Sig.noReturn at hnr
      rw [eq_of_beq hnr] at hpostHoldG
      exact absurd hpostHoldG (by simp [Constr.holds, Constr.eval])
  have hedge := hnext
  simp only [Fn.callNext, hnr, Bool.false_eq_true, ↓reduceIte] at hedge
  let x0 := max f.fresh (S.maxVar + 1)
  have hx0F : f.fresh ≤ x0 := Nat.le_max_left ..
  have hx0S : S.maxVar + 1 ≤ x0 := Nat.le_max_right ..
  let θout : Subst := σg.outVars.zipIdx.map fun (v, i) => (v, .var (x0 + i))
  let θfull : Subst := θout ++ θ
  let ι2 : Val := fun y =>
    match σg.outVars.zipIdx.find? (fun p => x0 + p.2 == y) with
    | some (v, _) => ιg' v
    | none => ι y
  have hlow2 : ∀ y < x0, ι2 y = ι y := fun y hy => by
    have hnone : σg.outVars.zipIdx.find? (fun p => x0 + p.2 == y) = none := by
      cases hf : σg.outVars.zipIdx.find? (fun p => x0 + p.2 == y) with
      | none => rfl
      | some p =>
        have hp := List.find?_some hf
        have hpeq : x0 + p.2 = y := eq_of_beq hp
        exact False.elim (Nat.not_le.2 hy (hpeq ▸ Nat.le_add_right x0 p.2))
    simp [ι2, hnone]
  have hlowFresh : ∀ y < f.fresh, ι2 y = ι y := fun y hy =>
    hlow2 y (Nat.lt_of_lt_of_le hy hx0F)
  have hι2_outVar : ∀ {v : Var} {i : Nat}, (v, i) ∈ σg.outVars.zipIdx → ι2 (x0 + i) = ιg' v := by
    intro v i hvi
    cases hf : σg.outVars.zipIdx.find? (fun p => x0 + p.2 == x0 + i) with
    | none =>
      have := List.find?_eq_none.1 hf (v, i) hvi
      simp at this
    | some p =>
      have hp1 := List.mem_of_find?_eq_some hf
      have hp2b := List.find?_some hf
      have hp2 : x0 + p.2 = x0 + i := eq_of_beq hp2b
      have hidx : p.2 = i := Nat.add_left_cancel hp2
      have hpeq : p.1 = v := by
        obtain ⟨idx1, hidx1Lt, hidx1Eq⟩ := List.mem_iff_getElem.1 hp1
        obtain ⟨idx2, hidx2Lt, hidx2Eq⟩ := List.mem_iff_getElem.1 hvi
        simp only [List.length_zipIdx] at hidx1Lt hidx2Lt
        simp only [List.getElem_zipIdx, Nat.zero_add] at hidx1Eq hidx2Eq
        have h1a := congrArg Prod.fst hidx1Eq
        have h1b := congrArg Prod.snd hidx1Eq
        have h2a := congrArg Prod.fst hidx2Eq
        have h2b := congrArg Prod.snd hidx2Eq
        dsimp only at h1a h1b h2a h2b
        have heqIdx : idx1 = idx2 := by omega
        subst heqIdx
        rw [← h1a, h2a]
      simp [ι2, hf, hpeq]
  have hθfull_var : ∀ v, (v ∈ σg.params ∨ v ∈ σg.outVars) →
      ((IExpr.var v).subst θfull).eval ι2 = ιg' v := by
    intro v hv
    by_cases hout : v ∈ σg.outVars
    · obtain ⟨i, hiLt, hiEq⟩ := List.mem_iff_getElem.1 hout
      have hvi : (v, i) ∈ σg.outVars.zipIdx :=
        List.mem_iff_getElem.2 ⟨i, by simp [hiLt], by simp [List.getElem_zipIdx, hiEq]⟩
      have hlu : θout.lookup v = some (.var (x0 + i)) := zipIdx_lookup hGoutNd hvi
      have hluFull : θfull.lookup v = some (.var (x0 + i)) := lookup_append_left hlu
      have heval : ((IExpr.var v).subst θfull).eval ι2 = ι2 (x0 + i) := by
        rw [IExpr.eval_subst]; simp [IExpr.eval, IExpr.var, IExpr.upd, hluFull]
      rw [heval, hι2_outVar hvi]
    · have hpar : v ∈ σg.params := hv.resolve_right hout
      have hluNone : θout.lookup v = none := zipIdx_lookup_none hout
      have hluFull : θfull.lookup v = θ.lookup v := lookup_append_right hluNone
      rw [hιg'Eq v hout, IExpr.eval_subst]
      simp only [IExpr.eval_var, IExpr.upd, hluFull]
      cases hth : θ.lookup v with
      | none =>
        have hs := hallParams v hpar; rw [hth] at hs; cases hs
      | some e =>
        have hinS : ∀ w ∈ e.vars, w ≤ S.maxVar := by
          cases hth0 : θ0.lookup v with
          | none =>
            -- a stack argument bound to a slot of the caller (`slotBinds`)
            have hsb : (f.slotBinds S (f.hypsOf S) σg θ0).lookup v = some e := by
              rw [← lookup_append_right hth0]; exact hth
            rcases slotBinds_mem (lookup_mem hsb) with ⟨q, hq, hqe⟩ | ⟨g, hg, hge⟩
            · simp only at hqe
              rw [hqe]; exact S.maxVar_bound.2.2.2.1 q hq
            · simp only at hge
              rw [hge]; exact S.maxVar_bound.2.2.2.2 g hg
          | some e0 =>
          have he0 : e0 = e := by
            have h0 := lookup_append_left (b := f.slotBinds S (f.hypsOf S) σg θ0) hth0
            have h0' : θ.lookup v = some e0 := h0
            rw [h0'] at hth; cases hth; rfl
          subst he0
          have hmemRaw : (v, e0) ∈ σg.inRegs.filterMap (fun (r, e') =>
              match e'.asVar, S.reg (regOfTyped r) with
              | some x, some e => if x ∈ σg.params then some (x, e) else none
              | _, _ => none) := by
            have hfl := foldl_dedup_lookup_some (l := σg.inRegs.filterMap (fun (r, e') =>
                match e'.asVar, S.reg (regOfTyped r) with
                | some x, some e => if x ∈ σg.params then some (x, e) else none
                | _, _ => none)) [] v
            simp only [List.lookup] at hfl
            rw [hfl] at hth0
            exact lookup_mem hth0
          obtain ⟨p, _, hp⟩ := List.mem_filterMap.1 hmemRaw
          cases hasv : p.2.asVar with
          | none => simp [hasv] at hp
          | some xv =>
            cases hsr : S.reg (regOfTyped p.1) with
            | none => simp [hasv, hsr] at hp
            | some ev =>
              simp only [hasv, hsr] at hp
              by_cases hmemP : xv ∈ σg.params
              · simp only [hmemP, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp
                rw [← hp.2]
                exact S.maxVar_bound.1 _ (lookup_mem hsr)
              · simp [hmemP] at hp
        have heq := IExpr.eval_congr_vars e (fun w hw =>
          hlow2 w (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (hinS w hw)) hx0S))
        simpa [ιg, IExpr.upd, hth] using heq
  have hθfull_expr : ∀ (e : IExpr), (∀ v ∈ e.vars, v ∈ σg.params ∨ v ∈ σg.outVars) →
      (e.subst θfull).eval ι2 = e.eval ιg' := by
    intro e hvs
    rw [IExpr.eval_subst]
    apply IExpr.eval_congr_vars e
    intro v hv
    have := hθfull_var v (hvs v hv)
    rwa [IExpr.eval_subst, IExpr.eval_var] at this
  have hθfull_constr : ∀ (p : Constr), (∀ v ∈ p.vars, v ∈ σg.params ∨ v ∈ σg.outVars) →
      (p.subst θfull).eval ι2 = p.eval ιg' := by
    intro p hvs
    rw [Constr.eval_subst]
    apply Constr.eval_congr_vars p
    intro v hv
    have := hθfull_var v (hvs v hv)
    rwa [IExpr.eval_subst, IExpr.eval_var] at this
  have hHolds2 : Holds f E resTy s2 ι2 := by
    refine ⟨hhalt2, by rw [hit2], ?_, ?_, ?_, (fun _ hfl => nomatch hfl), ?_, ?_, ?_⟩
    · intro x hx
      have hlt : x < f.fresh := by
        unfold Fn.protectedVars at hx
        simp only [List.mem_append, List.mem_map] at hx
        rcases hx with h1 | ⟨p, hp, rfl⟩
        · exact sf.paramsFresh x h1
        · exact (sf.regVarDisj p.2 (List.mem_map.2 ⟨p, hp, rfl⟩)).2
      rw [hlowFresh x hlt]; exact h.prot x hx
    · intro p hp
      simp only [resTy, outRegs0, List.mem_append, List.mem_map, List.mem_filter] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨⟨hpm, hpres⟩, _⟩
      · have hhas := houtRegsG q hq
        have heq := hθfull_expr q.2 (hsigG.outRegsVars q hq)
        simp only [HasInt32, Logic.HasIntW] at hhas ⊢; rwa [heq]
      · have hpres' : p.1 ∈ preservedRegs := of_decide_eq_true hpres
        have hneLr : p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.lr := by
          intro h1; rw [h1] at hpres'; simp [preservedRegs] at hpres'
        have hnePc : p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc := by
          intro h1; rw [h1] at hpres'; simp [preservedRegs] at hpres'
        have hreq : s2.reg p.1 = s.reg p.1 := by
          rw [hpres2 p.1 hpres', hs1_regs p.1 hneLr hnePc]
        rw [hreq]
        have heq := IExpr.eval_congr_vars p.2 (fun w hw =>
          hlow2 w (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (S.maxVar_bound.1 p hpm w hw)) hx0S))
        have hhas := h.regs p hpm
        simp only [HasInt32, Logic.HasIntW] at hhas ⊢; rwa [heq]
    · intro p hp
      simp only [resTy, List.cons_append, List.nil_append, List.mem_cons] at hp
      rcases hp with rfl | hpS
      · have heq := hθfull_constr σg.post hsigG.postVars
        unfold Constr.holds at hpostHoldG ⊢; rwa [heq]
      · have heq := Constr.eval_congr_vars p (fun w hw =>
          hlow2 w (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (S.maxVar_bound.2.1 p hpS w hw)) hx0S))
        have hf := h.facts p hpS
        unfold Constr.holds at hf ⊢; rwa [heq]
    · intro p hp
      simp only [resTy, List.mem_filter] at hp
      obtain ⟨hpm, hkept⟩ := hp
      unfold NoCompiler.ISA.Armv7EM.Typed.Fn.slotKept at hkept
      simp only [Bool.and_eq_true, List.all_eq_true] at hkept
      obtain ⟨hgeCur, hlent⟩ := hkept
      obtain ⟨hc1, hc2, hc4, hval⟩ := h.slots4 p hpm
      refine ⟨hc1, hc2, hc4, ?_⟩
      have hgeH := ent_sound hgeCur ι hH
      simp only [Constr.holds, Constr.eval, IExpr.eval_add, IExpr.eval_var, IExpr.eval_lit,
        hvspVal, decide_eq_true_eq, Int.ofNat_eq_natCast] at hgeH
      have hnotW : ∀ j < 4, ¬ ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec σg E.T).perm (ιg, E.F) s1).writable
          ((E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp + BitVec.ofInt 32 p.1) + BitVec.ofNat 32 j) := by
        intro j hj hw
        have hltAddr : ((E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp + BitVec.ofInt 32 p.1) + BitVec.ofNat 32 j).toNat =
            (((E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat : Int) + p.1 + (j : Int)).toNat := by
          rw [bv_add_ofInt_ofNat]
          simp only [BitVec.toNat_add, BitVec.toNat_ofInt, Int.ofNat_eq_natCast]
          have h1 : (((p.1 + (j : Int)) % (2 ^ 32 : Int)).toNat : Int) = (p.1 + (j : Int)) % (2 ^ 32 : Int) :=
            Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
          omega
        unfold Spec.perm Machine.Perm.writable NoCompiler.ISA.Armv7EM.Typed.Sig32.spec at hw
        obtain ⟨r, hr, hxr⟩ := hw
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with hr | rfl
        · unfold NoCompiler.Typed.SigW.writeRegions NoCompiler.Typed.Sig.entryCaps at hr
          rw [hsigG.noTake, List.append_nil] at hr
          obtain ⟨cap, hcap, hrc⟩ := List.mem_flatMap.1 hr
          simp only [List.mem_filter, List.mem_map] at hcap
          obtain ⟨⟨b, hbm, rfl⟩, hexB⟩ := hcap
          obtain ⟨bcg, hkind, _, _, hgrd, hb0, hl0, hsum, _⟩ := hborrowCover b hbm
          have hl := hlent b hbm
          rw [hkind] at hl
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hl
          have hrwB : bcg.mode = .rw := by
            unfold NoCompiler.Typed.Cap.exclusive at hexB; rw [hkind] at hexB; simpa using hexB
          have hxb := bytesCap_fp_bounds hkind hgrd hb0 hsum ⟨r, hrc, hxr⟩
          rcases hl with ((hro | hcov) | hbelow) | habove
          · exact hro hrwB
          rotate_left
          · have e := ent_sound hbelow ι hH
            simp only [Constr.holds, Constr.eval, IExpr.eval_add, IExpr.eval_var, IExpr.eval_lit,
              hvspVal, decide_eq_true_eq, Int.ofNat_eq_natCast, hθ_eval] at e
            omega
          · have e := ent_sound habove ι hH
            simp only [Constr.holds, Constr.eval, IExpr.eval_add, IExpr.eval_var, IExpr.eval_lit,
              hvspVal, decide_eq_true_eq, Int.ofNat_eq_natCast, hθ_eval] at e
            omega
          obtain ⟨bf, hbfm, bcf, hbfKind, _, hbfGrd, _, hle1, hle2⟩ := hcallerCover b hbm bcg hkind hcov
          have hbfValid := hpre.2.2.1 bf.cap (List.mem_append_left _ (List.mem_map.2 ⟨bf, hbfm, rfl⟩))
          unfold capValid32 at hbfValid; rw [hbfKind] at hbfValid
          obtain ⟨hbf0, _, hbfSum, _⟩ := hbfValid hbfGrd
          have hfpC := bytesCap_fp_sub hkind hgrd hb0 hsum hbfKind hbfGrd hbf0 hbfSum hle1 hle2 ⟨r, hrc, hxr⟩
          exact cap_write_disj_slot
            (a := (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp + BitVec.ofInt 32 p.1) + BitVec.ofNat 32 j) (w := 1)
            hpre ⟨bf, hbfm, fun k hk => by
              have hk0 : k = 0 := by omega
              subst hk0; simpa using hfpC⟩ hc1 hc2 j hj 0 (by omega) (by simp)
        · unfold Spec.stackRegion Machine.Region.mem at hxr
          dsimp only at hxr
          rw [hs1_sp] at hxr
          have hσgLt : σg.stack < 2 ^ 32 := by omega
          have hcsLt := (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp).isLt
          rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hσgLt, hltAddr] at hxr
          omega
      have hreadEq : readLE s2.mem (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp + BitVec.ofInt 32 p.1) 4 =
          readLE s.mem (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp + BitVec.ofInt 32 p.1) 4 := by
        apply readLE_congr (n := 4)
        intro j hj
        rw [hFrameG _ (hnotW j hj), hs1_mem]
      have heq := IExpr.eval_congr_vars p.2 (fun w hw =>
        hlow2 w (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (S.maxVar_bound.2.2.2.1 p hpm w hw)) hx0S))
      unfold NoCompiler.Typed.SlotVal at hval ⊢; rw [hreadEq]; rwa [heq]
    · intro x hnw
      have hnwG : ¬ ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec σg E.T).perm (ιg, E.F) s1).writable x := fun hw => hnw (hPermLe.2 x hw)
      rw [hFrameG x hnwG, hs1_mem]
      exact h.frame x hnw
    · -- A kept field fact: its bytes are apart from every writable callee borrow, and from the
      -- callee's stack (inside the caller's stack region, apart from the caller's borrows).
      intro g hg
      simp only [resTy, List.mem_filter] at hg
      obtain ⟨hgm, hkept⟩ := hg
      have hok := h.fld g hgm
      obtain ⟨b, bc, hb, hk, _, _, hbytes⟩ := FieldOk.bytes sf hpre h hok
      have hbm : b ∈ f.sig.borrow := List.mem_of_getElem? hb
      unfold NoCompiler.ISA.Armv7EM.Typed.Fn.fldKept at hkept
      rw [hb] at hkept
      simp only [hk, List.all_eq_true] at hkept
      have hιBase : bc.base.eval ι = bc.base.eval E.ιp :=
        IExpr.eval_congr_vars bc.base (fun v hv => by
          have hvm : v ∈ f.sig.params := sf.sigF.borrowVars b hbm v (by
            unfold capVars; rw [hk]; simp [hv])
          rw [h.prot v (List.mem_append_left _ hvm)]
          exact entryVal_param (fun u hu => (sf.regVarDisj u hu).1) E.ιp E.s0 hvm)
      have hnotW : ∀ j < g.width,
          ¬ ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec σg E.T).perm (ιg, E.F) s1).writable
            (fieldByte bc ι g j) := by
        intro j hj hw
        obtain ⟨hfpC, hval⟩ := hbytes j hj
        unfold Spec.perm Machine.Perm.writable NoCompiler.ISA.Armv7EM.Typed.Sig32.spec at hw
        obtain ⟨r, hr, hxr⟩ := hw
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with hr | rfl
        · unfold NoCompiler.Typed.SigW.writeRegions NoCompiler.Typed.Sig.entryCaps at hr
          rw [hsigG.noTake, List.append_nil] at hr
          obtain ⟨cap, hcap, hrc⟩ := List.mem_flatMap.1 hr
          simp only [List.mem_filter, List.mem_map] at hcap
          obtain ⟨⟨bg, hbgm, rfl⟩, hexB⟩ := hcap
          obtain ⟨bcg, hkind, _, _, hgrd, hb0, hl0, hsum, _⟩ := hborrowCover bg hbgm
          have hl := hkept bg hbgm
          rw [hkind] at hl
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hl
          have hrwB : bcg.mode = .rw := by
            unfold NoCompiler.Typed.Cap.exclusive at hexB; rw [hkind] at hexB; simpa using hexB
          have hxb := bytesCap_fp_bounds hkind hgrd hb0 hsum ⟨r, hrc, hxr⟩
          rcases hl with ((hro | hbelow) | habove) | heither
          · exact hro hrwB
          · have e := ent_sound hbelow ι hH
            simp only [Constr.holds, Constr.eval, IExpr.eval_add, IExpr.eval_lit,
              decide_eq_true_eq, hθ_eval] at e
            omega
          · have e := ent_sound habove ι hH
            simp only [Constr.holds, Constr.eval, IExpr.eval_add, IExpr.eval_lit,
              decide_eq_true_eq, hθ_eval, Int.ofNat_eq_natCast] at e
            omega
          · have e := ent_sound heither ι hH
            simp only [Constr.holds, Constr.eval, IExpr.eval_add, IExpr.eval_lit,
              decide_eq_true_eq, hθ_eval, Int.ofNat_eq_natCast, Bool.or_eq_true] at e
            omega
        · have hstCaller : (Spec.stackRegion E.s0 f.sig.stack).mem (fieldByte bc ι g j) :=
            stackRegion_sub hsp0Bnd (by rw [hs1_sp]; omega) (by rw [hs1_sp]; omega) hxr
          exact hpre.2.2.2.2.1 b.cap (List.mem_append_left _ (List.mem_map.2 ⟨b, hbm, rfl⟩)) _
            hfpC hstCaller
      have hmem : FieldOk f.sig ι s2.mem g := FieldOk.mem_congr hok (fun b' bc' hb' hk' j hj => by
        rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'
        rw [hFrameG _ (hnotW j hj), hs1_mem])
      have hvalEq := IExpr.eval_congr_vars g.val (fun w hw =>
        hlow2 w (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (S.maxVar_bound.2.2.2.2 g hgm w hw)) hx0S))
      refine FieldOk.transfer (fun b' hb' x hx => hlowFresh x (sf.paramsFresh x
        (sf.sigF.borrowVars b' hb' x hx))) rfl rfl rfl ?_ hmem
      split <;> rw [hvalEq]
  obtain ⟨hk1, S'', ι'', hS'', hholds'', hrk⟩ := edgeOk_sound sf he hpre hk hHolds2 hedge
  rw [rank_congr sf hlowFresh] at hrk
  exact ⟨(k + 1, ι''), ⟨hk1, hpc2, S'', hS'', hholds''⟩, hrk⟩

end NoCompiler.ISA.Armv7EM.Typed
