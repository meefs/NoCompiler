import NoCompiler.Core.Refine
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Point
import NoCompiler.Rel.Checker.TypedPointView
import NoCompiler.Rel.Checker.TypeGuided
import NoCompiler.ISA.AArch64.Rel.Main
import NoCompiler.Rel.Certificate.InferBase
import NoCompiler.Typed.Semantics.SigCompare

open NoCompiler.Logic hiding Cert

/-
The certificate's entry facts from two AArch64 signatures (Rel/SigPre.lean's procedure; sp is
register 31 here, and the signature's meaning is `NoCompiler.ISA.AArch64.Typed.Sig.Pre`).

`sigEntails σ f`: the signature's constraints (entry constraint, in-registers, the bounds of the
byte capabilities, that they miss the stack below sp, that a writable one misses every other one)
entail the fact `f` over the entry registers, decided by the Presburger procedure.
`sigPre2_sound`: every entry state both signatures admit satisfies the certificate's facts, so
`equiv_of_sig` (total equivalence) has only the two signatures' entry conditions as hypotheses.
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.ISA.AArch64.Typed
open NoCompiler.Rel NoCompiler.Typed

abbrev spVar : Tm := .var 31

/-- Rel/SigPre.lean's `sigHyps0`, sp = register 31. -/
def sigHyps0 (σ : NoCompiler.Typed.Sig) (K : Tables) : List Constr :=
  let n := K.size
  let regs := σ.inRegs.filterMap fun (r, e) =>
    (K.A.idxOf? (Tm.var r.val)).map fun j => cDvd ((IExpr.var j).sub (IExpr.shift n e))
  let caps := σ.entryCaps.flatMap fun c =>
    match c.guard, c.kind with
    | .tt, .bytes b =>
      [cLe (.lit 0) (IExpr.shift n b.base), cLe (.lit 0) (IExpr.shift n b.len),
        cLe ((IExpr.shift n b.base).add (IExpr.shift n b.len)) (.lit two64)] ++
      (if 0 < σ.stack then ((K.A.idxOf? spVar).map fun j => sepHyp n j σ.stack b).toList else [])
    | _, _ => []
  let spOk := ((K.A.idxOf? spVar).map fun j => cLe (.lit σ.stack) (.var j)).toList
  Constr.shift n σ.pre :: (regs ++ caps ++ spOk)

def sigHyps (σ : NoCompiler.Typed.Sig) (K : Tables) : List Constr := sigHyps0 σ K ++ sigSepH σ K

def spLit : Tm × Bool := (.br .beq spVar spVar, true)

def sigEntails (σ : NoCompiler.Typed.Sig) (f : Tm) : Bool :=
  let l := litOf (norm f)
  let L := [(l.1, !l.2), spLit]
  let K := tables L
  Query.decide ⟨ranges K ++ exts K ++ L.flatMap (fun q => encF K q.1 q.2) ++ sigHyps σ K, .ff⟩

def sigPreOk2 (σL σR : NoCompiler.Typed.Sig) (fs : List Tm) : Bool :=
  fs.all fun f => sigEntails σL f || sigEntails σR f

abbrev entryEnv (s : Arm64.State) : NoCompiler.Rel.Env := NoCompiler.Rel.Gen.entryEnv (M := mach) s

theorem entry_var (s : Arm64.State) (r : NoCompiler.Reg) :
    (Tm.var r.val).W (entryEnv s) = NoCompiler.ISA.AArch64.reg s r := by
  simp [entryEnv, NoCompiler.Rel.Gen.entryEnv, NoCompiler.Rel.Gen.regN, mach, regN_reg, r.isLt]

theorem sigHyps0_holds {T : TokEnv} {ι : Val} {F : TokFp} {s : Arm64.State} {σ : NoCompiler.Typed.Sig}
    (K : Tables) (hp : Sig.Pre σ T ι F s) : ∀ p ∈ sigHyps0 σ K, p.holds (ival (entryEnv s) K ι) := by
  obtain ⟨hregs, hpre, hcaps, _, hst, hK⟩ := hp
  have hsh : ∀ c : Constr, (Constr.shift (K.size) c).holds
      (ival (entryEnv s) K ι) ↔ c.holds ι := by
    intro c; unfold Constr.holds; rw [Constr.eval_shift, ival_shift]
  have hsE : ∀ e : IExpr, (IExpr.shift (K.size) e).eval
      (ival (entryEnv s) K ι) = e.eval ι := by
    intro e; rw [IExpr.eval_shift, ival_shift]
  have hspv : ∀ j, K.A.idxOf? spVar = some j →
      ival (entryEnv s) K ι j = ((NoCompiler.ISA.AArch64.reg s Reg.sp).toNat : Int) := by
    intro j hj
    simp only [ival, idx_lt hj, if_true, idx_get hj]
    rw [show spVar = Tm.var (Reg.sp : NoCompiler.Reg).val from rfl, entry_var]
  intro p hp
  simp only [sigHyps0, List.mem_cons, List.mem_append, List.mem_filterMap, List.mem_flatMap] at hp
  rcases hp with rfl | (⟨⟨r, e⟩, hre, hpe⟩ | ⟨c, hc, hpc⟩) | hsp
  rotate_left 3
  · cases hj : K.A.idxOf? spVar with
    | none => simp [hj] at hsp
    | some j =>
      simp only [hj, Option.map_some, Option.toList_some, List.mem_singleton] at hsp
      subst hsp
      rw [le_ev, IExpr.eval_lit, IExpr.eval_var, hspv j hj]; exact_mod_cast hK
  · exact (hsh _).2 hpre
  · cases hj : K.A.idxOf? (Tm.var r.val) with
    | none => rw [hj] at hpe; cases hpe
    | some j =>
      rw [hj] at hpe; cases hpe
      have hv : ival (entryEnv s) K ι j = ((NoCompiler.ISA.AArch64.reg s r).toNat : Int) := by
        simp only [ival, idx_lt hj, if_true, idx_get hj]; rw [entry_var]
      have := hregs (r, e) hre
      unfold HasInt at this
      rw [dvd_ev, IExpr.eval_sub, IExpr.eval_var, hv, hsE]
      unfold two64; dsimp only at this ⊢; omega
  · have hv := hcaps c hc
    revert hpc
    split
    · rename_i b hg hk
      intro hpc
      have := hv (by rw [Constr.holds, hg]; rfl)
      rw [hk] at this
      obtain ⟨h1, h2, h3, _⟩ := this
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpc
      rcases hpc with (rfl | rfl | rfl) | hpc
      · rw [le_ev, IExpr.eval_lit, hsE]; exact h1
      · rw [le_ev, IExpr.eval_lit, hsE]; exact h2
      · rw [le_ev, IExpr.eval_add, IExpr.eval_lit, hsE, hsE]; unfold two64; exact h3
      · split at hpc
        · rename_i hpos
          cases hj : K.A.idxOf? spVar with
          | none => simp [hj] at hpc
          | some j =>
            simp only [hj, Option.map_some, Option.toList_some, List.mem_singleton] at hpc
            subst hpc
            have hsep := sep_of_disjoint _ _ σ.stack (NoCompiler.ISA.AArch64.reg s Reg.sp) hpos hK h1 h3 (by
              intro x hx hxs
              apply hst c hc x _ hxs
              refine ⟨b.region ι, ?_, hx⟩
              simp [Cap.regions, hg, hk, Constr.eval])
            unfold sepHyp Constr.holds
            simp only [Constr.eval, Bool.or_eq_true]
            rw [← Constr.holds, ← Constr.holds, ← Constr.holds, le_ev, le_ev, le_ev]
            simp only [IExpr.eval_add, IExpr.eval_sub, IExpr.eval_lit, IExpr.eval_var, hsE, hspv j hj]
            omega
        · simp at hpc
    · intro hpc; simp at hpc

theorem sigSepH_holds {T : TokEnv} {ι : Val} {F : TokFp} {s : Arm64.State} {σ : NoCompiler.Typed.Sig}
    (K : Tables) (hp : Sig.Pre σ T ι F s) : ∀ p ∈ sigSepH σ K, p.holds (ival (entryEnv s) K ι) := by
  obtain ⟨_, _, hcaps, hsep, _, _⟩ := hp
  have hsE : ∀ e : IExpr, (IExpr.shift (K.size) e).eval
      (ival (entryEnv s) K ι) = e.eval ι := by
    intro e; rw [IExpr.eval_shift, ival_shift]
  intro p hp
  simp only [sigSepH, List.mem_flatMap, List.mem_filterMap, List.mem_range] at hp
  obtain ⟨i, hi, j, hj, hpd⟩ := hp
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at hpd
  simp only at hpd
  split at hpd
  · rename_i hcd
    cases hb : bytesOf σ.entryCaps[i] with
    | none => rw [hb] at hpd; cases hpd
    | some b =>
      cases hb' : bytesOf σ.entryCaps[j] with
      | none => rw [hb, hb'] at hpd; cases hpd
      | some b' =>
        rw [hb, hb'] at hpd; cases hpd
        obtain ⟨hg, hk⟩ := bytesOf_some hb
        obtain ⟨hg', hk'⟩ := bytesOf_some hb'
        have vc := hcaps _ (List.getElem_mem hi)
        have vd := hcaps _ (List.getElem_mem hj)
        unfold Cap.valid at vc vd
        have vc' := vc (by rw [Constr.holds, hg]; rfl)
        have vd' := vd (by rw [Constr.holds, hg']; rfl)
        rw [hk] at vc'; rw [hk'] at vd'
        obtain ⟨c1, c2, c3, _⟩ := vc'
        obtain ⟨d1, d2, d3, _⟩ := vd'
        have hdis := bytes_disjoint _ _ _ _ c1 c3 d1 d3 (by
          intro x hx hx'
          apply hsep i j hi hj hcd.1 hcd.2 x
          · exact ⟨b.region ι, by simp [Cap.regions, hg, hk, Constr.eval], hx⟩
          · exact ⟨b'.region ι, by simp [Cap.regions, hg', hk', Constr.eval], hx'⟩)
        unfold disjC Constr.holds
        simp only [Constr.eval, Bool.or_eq_true]
        rw [← Constr.holds, ← Constr.holds, ← Constr.holds, ← Constr.holds, le_ev, le_ev, le_ev,
          le_ev]
        simp only [IExpr.eval_add, IExpr.eval_lit, hsE]
        omega
  · cases hpd

theorem sigEntails_sound {T : TokEnv} {ι : Val} {F : TokFp} {s : Arm64.State} {σ : NoCompiler.Typed.Sig}
    {f : Tm} (h : sigEntails σ f = true) (hp : Sig.Pre σ T ι F s) : f.B (entryEnv s) = true := by
  unfold sigEntails at h
  apply Classical.byContradiction; intro hf
  have hl := litOf_B (entryEnv s) (norm f)
  rw [norm_B] at hl
  have := Query.decide_sound h (ival (entryEnv s) (tables [((litOf (norm f)).1, !(litOf (norm f)).2), spLit]) ι)
    (by
      intro p hp'
      rcases List.mem_append.1 hp' with hp' | hp'
      · rcases List.mem_append.1 hp' with hp' | hp'
        · rcases List.mem_append.1 hp' with hp' | hp'
          · exact ranges_holds _ _ p hp'
          · exact exts_holds _ _ p hp'
        · obtain ⟨q, hq, hp'⟩ := List.mem_flatMap.1 hp'
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · refine encF_holds _ _ _ _ ?_ p hp'
            simp only; revert hl hf; cases f.B (entryEnv s) <;> cases (litOf (norm f)).1.B (entryEnv s) <;>
              cases (litOf (norm f)).2 <;> simp
          · exact encF_holds _ _ _ _ (by simp [spLit, evalBr]) p hp'
      · rcases List.mem_append.1 hp' with hp' | hp'
        · exact sigHyps0_holds _ hp p hp'
        · exact sigSepH_holds _ hp p hp')
  simp [Constr.holds, Constr.eval] at this

theorem sigPre2_sound {T : TokEnv} {ι ι' : Val} {F F' : TokFp} {s : Arm64.State}
    {σL σR : NoCompiler.Typed.Sig} {X : Rel.Cert} {eR : Word} (h : sigPreOk2 σL σR X.pre = true)
    (hpL : Sig.Pre σL T ι F s) (hpR : Sig.Pre σR T ι' F' (s.setPC eR)) : Pre X s := by
  intro f hf
  have := List.all_eq_true.1 h f hf
  rcases Bool.or_eq_true_iff.1 this with h1 | h1
  · exact sigEntails_sound h1 hpL
  · exact sigEntails_sound h1 hpR

/-- The certificate's observation covers what the signatures promise: every output register
    of either signature is compared, and the unchecked zone below sp is no larger than the larger
    stack (the bytes either function may write there). Without it, a certificate with fewer
    result registers (`--outs ''`) would let two functions whose outputs contradict be
    "equivalent" on what is left. -/
def outsOk (σL σR : NoCompiler.Typed.Sig) (X : Rel.Cert) : Bool :=
  σL.outRegs.all (fun p => X.outs.contains p.1) && σR.outRegs.all (fun p => X.outs.contains p.1) &&
    decide (X.zone ≤ max σL.stack σR.stack)

/-- **Total equivalence of two typed AArch64 functions.** Both meet their signatures (the type
    checker's theorem, `NoCompiler.ISA.AArch64.Typed.Fn.check_sound`), the relational checker accepts the certificate,
    the signatures entail its entry facts, and its observation covers the signatures' outputs
    (`outsOk`). Then from every state both signatures admit, both runs finish, both meet their
    signatures, and what the caller observes is equal: every output register of either
    signature, the callee-saved registers, the memory outside the stack. -/
theorem equiv_of_sig {cL cR : Code} {DL DR : Dom} {eL eR : Word} {T : TokEnv} {σL σR : NoCompiler.Typed.Sig}
    {X : Rel.Cert} (hL : Meets cL DL eL T σL) (hR : Meets cR DR eR T σR)
    (hpe : PartialEquiv cL DL eL cR DR eR (Pre X) (obsOf X))
    (hpre : sigPreOk2 σL σR X.pre = true) (_hout : outsOk σL σR X = true)
    (s : Arm64.State) (a b : Val × TokFp)
    (heL : Entry DL eL s) (hpL : (Sig.spec σL T).pre a s)
    (hmL : Mapped ((Sig.spec σL T).perm a s) s.mem)
    (heR : Entry DR eR (s.setPC eR)) (hpR : (Sig.spec σR T).pre b (s.setPC eR))
    (hmR : Mapped ((Sig.spec σR T).perm b (s.setPC eR)) (s.setPC eR).mem)
    (hkL : Protected cL ((Sig.spec σL T).perm a s))
    (hkR : Protected cR ((Sig.spec σR T).perm b (s.setPC eR))) :
    (∃ sL sR, Run cL DL s sL ∧ Run cR DR (s.setPC eR) sR) ∧
    (∀ sL, Run cL DL s sL → (Sig.spec σL T).Done a s sL) ∧
    (∀ sR, Run cR DR (s.setPC eR) sR → (Sig.spec σR T).Done b (s.setPC eR) sR) ∧
    (∀ sL sR, Run cL DL s sL → Run cR DR (s.setPC eR) sR → (obsOf X).Eq s sL sR) :=
  equiv_of_meets hL hR hpe s a b heL hpL hmL heR hpR hmR hkL hkR (sigPre2_sound hpre hpL hpR)

/-! ## The right signature asks no more than the left one -/

/-- Rel/SigPre.lean's `sigWeaker`: the right function's in-registers are among the left one's,
    the same capabilities, no larger stack, its constraint entailed by the left one's. -/
def sigWeaker (σL σR : NoCompiler.Typed.Sig) : Bool :=
  σL.entryWeaker σR

theorem stackRegion_mono {s : Arm64.State} {n m : Nat} (h : n ≤ m)
    (hm : m ≤ (NoCompiler.ISA.AArch64.reg s Reg.sp).toNat) {x : Word} (hx : (Spec.stackRegion s n).mem x) :
    (Spec.stackRegion s m).mem x := by
  simp only [Spec.stackRegion, Machine.Region.mem] at *
  have hm' : m < 2 ^ 64 := by have := (NoCompiler.ISA.AArch64.reg s Reg.sp).isLt; omega
  have e : x - (NoCompiler.ISA.AArch64.reg s Reg.sp - BitVec.ofNat 64 m) =
      (x - (NoCompiler.ISA.AArch64.reg s Reg.sp - BitVec.ofNat 64 n)) + BitVec.ofNat 64 (m - n) := by
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) h |>.symm] <;> try omega
    · bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := m - n) (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem reg_setPC (s : Arm64.State) (pc : Word) (r : NoCompiler.Reg) :
    NoCompiler.ISA.AArch64.reg (s.setPC pc) r = NoCompiler.ISA.AArch64.reg s r := rfl

theorem sigWeaker_sound {T : TokEnv} {ι : Val} {F : TokFp} {s : Arm64.State} {σL σR : NoCompiler.Typed.Sig}
    (h : sigWeaker σL σR = true) (hp : Sig.Pre σL T ι F s) (pc : Word) :
    Sig.Pre σR T ι F (s.setPC pc) := by
  simp only [sigWeaker, NoCompiler.Typed.Sig.entryWeaker, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hr, hc⟩, hs⟩, hq⟩ := h
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq'
    have hm : q ∈ σL.inRegs := by simpa using hr q hq'
    exact p1 q hm
  · exact Query.decide_sound hq ι (by simpa using p2)
  · rw [hc]; exact p3
  · rw [hc]; exact p4
  · rw [hc]; intro c hcm x hx hst
    exact p5 c hcm x hx (stackRegion_mono hs p6 hst)
  · exact Nat.le_trans hs p6

/-- The right function's permission is within the left one's when its signature is weaker
    (same capabilities, no larger stack): what the caller mapped for the left one covers it. -/
theorem writable_weaker {T : TokEnv} {σL σR : NoCompiler.Typed.Sig} {a : Val × TokFp} {s : Arm64.State}
    (h : sigWeaker σL σR = true) (hp : Sig.Pre σL T a.1 a.2 s) (pc : Word) (x : Word)
    (hx : ((Sig.spec σR T).perm a (s.setPC pc)).writable x) :
    ((Sig.spec σL T).perm a s).writable x := by
  simp only [sigWeaker, NoCompiler.Typed.Sig.entryWeaker, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, hc⟩, hs⟩, _⟩ := h
  have p6 := hp.2.2.2.2.2
  have hst : ∀ x, (Spec.stackRegion (s.setPC pc) σR.stack).mem x →
      (Spec.stackRegion s σL.stack).mem x := fun x hx => stackRegion_mono hs p6 hx
  have hwr : (Sig.spec σR T).writes a (s.setPC pc) = (Sig.spec σL T).writes a s := by
    simp only [Sig.spec, NoCompiler.Typed.Sig.writeRegions, hc]
  have hstk : (Sig.spec σR T).stack = σR.stack := rfl
  have hstk' : (Sig.spec σL T).stack = σL.stack := rfl
  obtain ⟨r, hr, hx⟩ := hx
  simp only [Spec.perm, hwr, hstk, List.mem_append, List.mem_singleton] at hr
  rcases hr with hr | rfl
  · exact ⟨r, by simp [Spec.perm, hr], hx⟩
  · exact ⟨_, by simp [Spec.perm, hstk'], hst x hx⟩

/-- The left function's protection carries to the rewrite's permission (it writes no more). -/
theorem protected_weaker {T : TokEnv} {σL σR : NoCompiler.Typed.Sig} {a : Val × TokFp} {s : Arm64.State}
    {c : Code} (h : sigWeaker σL σR = true) (hp : Sig.Pre σL T a.1 a.2 s) (pc : Word)
    (hk : Protected c ((Sig.spec σL T).perm a s)) :
    Protected c ((Sig.spec σR T).perm a (s.setPC pc)) :=
  fun x hx => hk x (writable_weaker h hp pc x hx)

theorem mapped_weaker {T : TokEnv} {σL σR : NoCompiler.Typed.Sig} {a : Val × TokFp} {s : Arm64.State}
    (h : sigWeaker σL σR = true) (hp : Sig.Pre σL T a.1 a.2 s) (pc : Word)
    (hm : Mapped ((Sig.spec σL T).perm a s) s.mem) :
    Mapped ((Sig.spec σR T).perm a (s.setPC pc)) (s.setPC pc).mem := by
  simp only [sigWeaker, NoCompiler.Typed.Sig.entryWeaker, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, hc⟩, hs⟩, _⟩ := h
  have p6 := hp.2.2.2.2.2
  have hst : ∀ x, (Spec.stackRegion (s.setPC pc) σR.stack).mem x →
      (Spec.stackRegion s σL.stack).mem x := fun x hx => stackRegion_mono hs p6 hx
  have hrd : (Sig.spec σR T).reads a (s.setPC pc) = (Sig.spec σL T).reads a s := by
    simp only [Sig.spec, NoCompiler.Typed.Sig.readRegions, hc]
  have hwr : (Sig.spec σR T).writes a (s.setPC pc) = (Sig.spec σL T).writes a s := by
    simp only [Sig.spec, NoCompiler.Typed.Sig.writeRegions, hc]
  have hstk : (Sig.spec σR T).stack = σR.stack := rfl
  have hstk' : (Sig.spec σL T).stack = σL.stack := rfl
  obtain ⟨m1, m2⟩ := hm
  have wr : ∀ x, ((Sig.spec σR T).perm a (s.setPC pc)).writable x →
      ((Sig.spec σL T).perm a s).writable x := by
    intro x ⟨r, hr, hx⟩
    simp only [Spec.perm, hwr, hstk, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact ⟨r, by simp [Spec.perm, hr], hx⟩
    · exact ⟨_, by simp [Spec.perm, hstk'], hst x hx⟩
  refine ⟨fun x ⟨r, hr, hx⟩ => ?_, fun x hx => m2 x (wr x hx)⟩
  simp only [Spec.perm, List.mem_append] at hr
  rcases hr with hr | hr
  · rw [hrd] at hr; exact m1 x ⟨r, by simp [Spec.perm, hr], hx⟩
  · exact m1 x (Machine.Perm.readable_of_writable (wr x ⟨r, by simpa [Spec.perm] using hr, hx⟩))

/-- **Total equivalence on the left function's inputs.** When the right signature asks no more
    than the left one (`sigWeaker`), every entry state the left signature admits is covered: the
    equivalence does not silently assume a stronger (or disjoint) precondition of the rewrite. -/
theorem equiv_of_sig_left {cL cR : Code} {DL DR : Dom} {eL eR : Word} {T : TokEnv}
    {σL σR : NoCompiler.Typed.Sig} {X : Rel.Cert} (hL : Meets cL DL eL T σL) (hR : Meets cR DR eR T σR)
    (hpe : PartialEquiv cL DL eL cR DR eR (Pre X) (obsOf X))
    (hpre : sigPreOk2 σL σR X.pre = true) (hout : outsOk σL σR X = true)
    (hw : sigWeaker σL σR = true)
    (s : Arm64.State) (a : Val × TokFp)
    (heL : Entry DL eL s) (hpL : (Sig.spec σL T).pre a s)
    (hmL : Mapped ((Sig.spec σL T).perm a s) s.mem) (heR : Entry DR eR (s.setPC eR))
    (hkL : Protected cL ((Sig.spec σL T).perm a s)) (hkR : Protected cR ((Sig.spec σL T).perm a s)) :
    (∃ sL sR, Run cL DL s sL ∧ Run cR DR (s.setPC eR) sR) ∧
    (∀ sL, Run cL DL s sL → (Sig.spec σL T).Done a s sL) ∧
    (∀ sR, Run cR DR (s.setPC eR) sR → (Sig.spec σR T).Done a (s.setPC eR) sR) ∧
    (∀ sL sR, Run cL DL s sL → Run cR DR (s.setPC eR) sR → (obsOf X).Eq s sL sR) :=
  equiv_of_sig hL hR hpe hpre hout s a a heL hpL hmL heR (sigWeaker_sound hw hpL eR)
    (mapped_weaker hw hpL eR hmL) hkL (protected_weaker hw hpL eR hkR)

/-! ## Entry facts a signature implies (untrusted: proposals, each re-checked by `sigEntails`) -/

/-- Signed bounds of an entry register tighter than 32 bits (a shift amount, a small index):
    `lo ≤ r` and `r ≤ hi` for the tightest candidates the signature entails. -/
def sigSBounds (σ : NoCompiler.Typed.Sig) (r : Nat) : List Tm :=
  let ge := fun (k : Int) => Tm.bnot (.br .blt (.var r) (.lit (BitVec.ofInt 64 k)))
  let le := fun (k : Int) => Tm.bnot (.br .blt (.lit (BitVec.ofInt 64 k)) (.var r))
  let his : List Int := (List.range 65).map (fun (i : Nat) => (i : Int)) ++
    (List.range 24).map (fun (j : Nat) => (2 : Int) ^ (j + 7) - 1)
  let los : List Int := (List.range 65).map (fun (i : Nat) => -(i : Int)) ++
    (List.range 24).map (fun (j : Nat) => -(2 : Int) ^ (j + 7))
  -- only when some bound tighter than 32 bits holds (one query each when none does)
  let hi := if sigEntails σ (le (2 ^ 30 - 1)) then (his.find? fun k => sigEntails σ (le k)).map le
    else none
  let lo := if sigEntails σ (ge (-2 ^ 30)) then (los.find? fun k => sigEntails σ (ge k)).map ge
    else none
  lo.toList ++ hi.toList

def sigBounds0 (σ : NoCompiler.Typed.Sig) : List Tm :=
  σ.inRegs.flatMap fun (r, _) =>
    let le := fun (j : Nat) => Tm.bnot (.br .bltu (.lit (BitVec.ofNat 64 (2 ^ j))) (.var r.val))
    let lt := fun (j : Nat) => Tm.br .bltu (.var r.val) (.lit (BitVec.ofNat 64 (2 ^ j)))
    (((List.range 64).find? fun j => sigEntails σ (le j)).map le).toList ++
      (((List.range 64).find? fun j => sigEntails σ (lt j)).map lt).toList ++
      sigSBounds σ r.val

def sigSeps (σ : NoCompiler.Typed.Sig) : List Tm :=
  σ.entryCaps.flatMap fun c =>
    match c.guard, c.kind with
    | .tt, .bytes b =>
      match iexprTm σ b.base, iexprTm σ b.len with
      | some base, some len =>
        let e := Tm.rop .add base len
        let sp := spVar
        let lo := Tm.rop .add sp (.lit (-(BitVec.ofNat 64 σ.stack)))
        let sep : Tm := .ite (.br .beq len (.lit 0)) (.blit true)
          (.ite (.br .bltu (.rop .add e (.lit (-1))) lo) (.blit true) (.bnot (.br .bltu base sp)))
        let nowrap : Tm := .ite (.br .beq len (.lit 0)) (.blit true)
          (.bnot (.br .bltu (.rop .add e (.lit (-1))) base))
        let spOk : Tm := .bnot (.br .bltu sp (.lit (BitVec.ofNat 64 σ.stack)))
        ([nowrap] ++ if 0 < σ.stack then [sep, spOk] else []).filter (sigEntails σ ·)
      | _, _ => []
    | _, _ => []

def sigAligns (σ : NoCompiler.Typed.Sig) : List Tm :=
  σ.inRegs.filterMap fun (r, _) =>
    [3, 2, 1].findSome? fun j =>
      let t := Tm.br .beq (.rop .and (.var r.val) (.lit (BitVec.ofNat 64 (2 ^ j - 1)))) (.lit 0)
      if sigEntails σ t then some t else none

def sigCapSeps (σ : NoCompiler.Typed.Sig) : List Tm :=
  let tm := fun (e : IExpr) => iexprTm σ e
  let bs := capTms tm σ.entryCaps
  (bs.zipIdx.flatMap fun ((ex, b, l), i) => bs.zipIdx.filterMap fun ((_, b', l'), j) =>
    if i != j && ex then some (disjRangeT b l b' l') else none).filter (sigEntails σ)

def sigBounds (σ : NoCompiler.Typed.Sig) : List Tm :=
  sigBounds0 σ ++ sigSeps σ ++ sigAligns σ ++ sigCapSeps σ

end NoCompiler.ISA.AArch64.Rel

namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.ISA.AArch64.Typed
open NoCompiler.Rel NoCompiler.Typed Arm64

/-- What the relational checker reads from the point type `S` of `f`. -/
def tyView (f : Fn) (S : Ty) : PointFact :=
  PointFact.ofTyped 64 (·.val) S.toTy f.regVar (PointFact.parameterFacts f.sig.params f.sig.pre)

theorem regN_val (s : Arm64.State) (r : Reg) : regN s r.val = NoCompiler.ISA.AArch64.reg s r := by
  simp [regN, r.isLt]

/-- The typed invariant at a state gives the view's content over the entry registers (`s0`) and
    the registers of the state. -/
theorem tyView_holds {f : Fn} {T : TokEnv} {ιp : Val} {F : TokFp} {s0 s : Arm64.State} {S : Ty}
    {ι : Val} {w h' : Nat → Word} (hw : ∀ r : NoCompiler.Reg, w r.val = NoCompiler.ISA.AArch64.reg s0 r)
    (hh : ∀ r : NoCompiler.Reg, h' r.val = NoCompiler.ISA.AArch64.reg s r) (hn : f.protectedVars.Nodup)
    (hpre : f.sig.pre.holds ιp) (h : Holds f (f.env T ιp F s0) S s ι) :
    (tyView f S).Holds w h' ι := by
  apply PointFact.ofTyped_holds (read := reg s) h.regs (fun p _ => congrArg BitVec.toNat (hh p.1)) h.facts
  · apply PointFact.parameterFacts_hold hpre
    intro x hx
    rw [h.prot x (param_protected hx)]
    exact entryVal_param hn ιp s0 hx
  · intro p hp
    have hprot : p.2 ∈ f.protectedVars := by
      unfold Fn.protectedVars
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨_, hp, rfl⟩))
    rw [h.prot p.2 hprot, hw]
    exact entryVal_reg hn ιp s0 hp

/-! ## Typed facts at cuts -/

/-- The view of the type at `pc`, if `pc` is a point of `f`. -/
def viewAt (f : Fn) (pc : Word) : Option PointFact :=
  PointFact.atPc f.size (fun p => (p - f.entry).toNat / 4) f.pcOf f.tyAt (tyView f) pc

/-- Every cut's unary facts follow from the types at its points (`Gen.uniOkG`). -/
def uniOkWith (fL fR : Fn) (X : Rel.Cert) : Bool :=
  NoCompiler.Rel.Gen.uniOkG (viewAt fL) (viewAt fR) X

/-- The AArch64 checker with the cuts' unary facts assumed (`Gen.checkWithU`). -/
def checkU (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Rel.Cert) : Bool :=
  NoCompiler.Rel.Gen.checkWithU isa (decArithWith (refutesT X.table X.search)) preservedRegs cL DL eL cR DR eR X

/-- The same, with the table's refutations checked apart (`TableOk`). -/
def checkUV (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Rel.Cert) : Bool :=
  NoCompiler.Rel.Gen.checkWithU isa (decArithWith (refutesV X.table)) preservedRegs cL DL eL cR DR eR X

/-- The entry condition with the cuts' unary facts holding on the runs. -/
def PreU (cL : Code) (DL : Dom) (cR : Code) (DR : Dom) (eR : Word) (X : Rel.Cert) (s : Arm64.State) :
    Prop :=
  Pre X s ∧ NoCompiler.Rel.Gen.UniFromG (M := mach) X cL DL cR DR s (s.setPC eR)

theorem checkWithU_sound' {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {cL cR : Code}
    {DL DR : Dom} {eL eR : Word} {X : Rel.Cert}
    (h : NoCompiler.Rel.Gen.checkWithU isa dec preservedRegs cL DL eL cR DR eR X = true) :
    PartialEquiv cL DL eL cR DR eR (PreU cL DL cR DR eR X) (obsOf X) := by
  intro s sL sR ⟨hpc, hent, hpre, huni⟩ hrL hrR
  apply final_eq
  have e : mach.reg s isa.ra = reg s NoCompiler.ISA.AArch64.Reg.x30 := regN_reg s NoCompiler.ISA.AArch64.Reg.x30
  exact NoCompiler.Rel.Gen.checkWithU_sound (M := mach) sym_sound hdec h s sL sR hpc hent.live
    (e ▸ hent.retL) (e ▸ hent.retR) (e ▸ hent.retAligned) hpre huni hrL hrR trivial trivial

theorem checkU_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Rel.Cert}
    (h : checkU cL DL eL cR DR eR X = true) :
    PartialEquiv cL DL eL cR DR eR (PreU cL DL cR DR eR X) (obsOf X) :=
  checkWithU_sound' (decArithWith_sound (refutesT_sound X.table X.search)) h

theorem checkUV_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Rel.Cert}
    (h : checkUV cL DL eL cR DR eR X = true) (ht : TableOk X.table) :
    PartialEquiv cL DL eL cR DR eR (PreU cL DL cR DR eR X) (obsOf X) :=
  checkWithU_sound' (decArithWith_sound (refutesV_sound ht)) h

end NoCompiler.ISA.AArch64.Rel

namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.ISA.AArch64.Typed
open NoCompiler.Rel NoCompiler.Typed Arm64

/-- What a typed side gives the relational checker: the function checks, is a leaf, total. -/
def typedLeafOk (f : Fn) (c : Code) : Bool :=
  f.check c && f.leaf c && !f.sig.isPartial

theorem viewAt_some {f : Fn} {pc : Word} {V : PointFact} (h : viewAt f pc = some V) :
    ∃ k S, k < f.size ∧ f.pcOf k = pc ∧ f.tyAt k = some S ∧ V = tyView f S :=
  PointFact.atPc_some h

/-- Find the linked function whose code extent contains the current PC. -/
def linkedOwner (fs : List Fn) (pc : Word) : Option Fn :=
  PointFact.ownerAt (fun f p => Machine.Dom.mem [(f.entry, 4 * f.size)] p) fs pc

theorem linkedOwner_spec {fs : List Fn} {pc : Word} {f : Fn}
    (lookup : linkedOwner fs pc = some f) :
    f ∈ fs ∧ Machine.Dom.mem [(f.entry, 4 * f.size)] pc :=
  PointFact.ownerAt_some lookup

theorem linkedOwner_agrees {fs : List Fn} {pc : Word} {f g : Fn}
    (lookup : linkedOwner fs pc = some g) (member : f ∈ fs)
    (inside : Machine.Dom.mem [(f.entry, 4 * f.size)] pc)
    (disjoint : ∀ a ∈ fs, ∀ b ∈ fs, a ≠ b → ∀ p,
      Machine.Dom.mem [(a.entry, 4 * a.size)] p →
      ¬ Machine.Dom.mem [(b.entry, 4 * b.size)] p) : f = g :=
  PointFact.ownerAt_agrees lookup member inside disjoint

/-- Linked views keep point facts but omit bindings to the root entry registers. -/
def linkedViewAt (owner : Word → Option Fn) (pc : Word) : Option PointFact :=
  PointFact.linkedView owner viewAt pc

/-- Project the active checked point to Gen. The owner table must agree with
    the active frame wherever it provides a view. -/
theorem points_of_linked {c : Code} {D : Dom} {T : TokEnv} {s0 : Arm64.State}
    {owner : Word → Option Fn} {w : Nat → Word}
    (active : ∀ u, Core.Steps (NoCompiler.ISA.AArch64.Step c Perm.top) (InD D) s0 u →
      u.status = .Running → ∀ f, owner u.pc = some f →
        ∃ frame : PointFrame, frame.fn = f ∧ frame.atPoint T u ∧
          f.structOk = true ∧ Sig.Pre f.sig T frame.parameters frame.loans frame.entryState) :
    NoCompiler.Rel.Gen.PointsHold (M := mach) (linkedViewAt owner) c D s0 w := by
  intro u steps live V hv
  change linkedViewAt owner u.pc = some V at hv
  obtain ⟨f, original, ho, hview, rfl⟩ := PointFact.linkedView_some hv
  obtain ⟨frame, hf, atPoint, checked, pre⟩ := active u steps live f ho
  subst f
  obtain ⟨k, S, hk, hpk, hS, rfl⟩ := viewAt_some hview
  obtain ⟨⟨j, ι⟩, hj, hpj, S', hS', holds⟩ := atPoint
  have heq : j = k := by
    have eq := congrArg (fun pc => (pc - frame.fn.entry).toNat) (hpj.symm.trans hpk.symm)
    simp only [pcOf_sub checked hj, pcOf_sub checked hk] at eq
    omega
  subst j
  rw [hS] at hS'
  cases hS'
  obtain ⟨-, -, hn, -⟩ := structOk_spec checked
  have h := tyView_holds (h' := NoCompiler.Rel.Gen.regN (M := mach) u)
    (fun r => regN_val frame.entryState r)
    (fun r => by simp only [NoCompiler.Rel.Gen.regN, mach, r.isLt, ite_true]; exact regN_val u r)
    hn pre.2.1 holds
  exact ⟨ι, h.withoutEntry⟩


/-- The linked prefix and owner certificates discharge Gen's point premise. -/
theorem points_of_linked_dispatch {f : Fn} {c : Code} {D : Dom} {T : TokEnv}
    {ιp : Val} {F : TokFp} {s0 : Arm64.State}
    {owner : Word → Option Fn} {w : Nat → Word}
    {suspended : PointFrame → List PointFrame → Prop}
    {resume : PointFrame → PointFrame → Arm64.State → Prop}
    (checked : f.check c = true) (entry : Entry D f.entry s0)
    (pre : Sig.Pre f.sig T ιp F s0)
    (initial : suspended ⟨f, s0, ιp, F, D⟩ [])
    (dispatch : ∀ {a stack s t}, InD D s → NoCompiler.ISA.AArch64.Step c Perm.top s t →
      a.atPoint T s → suspended a stack → InD D t →
      ∃ b next, NoCompiler.Core.FrameMove resume a t stack b next ∧ b.atPoint T t ∧ suspended b next)
    (inDomain : ∀ {pc g}, owner pc = some g → D.mem pc)
    (agrees : ∀ {a stack u g}, a.atPoint T u → suspended a stack → owner u.pc = some g →
      a.fn = g ∧ g.structOk = true ∧ Sig.Pre g.sig T a.parameters a.loans a.entryState) :
    NoCompiler.Rel.Gen.PointsHold (M := mach) (linkedViewAt owner) c D s0 w := by
  apply points_of_linked (T := T)
  intro u steps live g lookup
  obtain ⟨frame, stack, point, pending⟩ :=
    reach_linked_points checked entry pre initial dispatch steps ⟨inDomain lookup, live⟩
  obtain ⟨hf, hc, hp⟩ := agrees point pending lookup
  exact ⟨frame, hf, point, hc, hp⟩

/-- A disjoint linked function table supplies Gen's owner agreement. -/
theorem points_of_linked_table {f : Fn} {c : Code} {D : Dom} {T : TokEnv}
    {ιp : Val} {F : TokFp} {s0 : Arm64.State} {fs : List Fn} {w : Nat → Word}
    {suspended : PointFrame → List PointFrame → Prop}
    {resume : PointFrame → PointFrame → Arm64.State → Prop}
    (checked : f.check c = true) (entry : Entry D f.entry s0)
    (pre : Sig.Pre f.sig T ιp F s0)
    (initial : suspended ⟨f, s0, ιp, F, D⟩ [])
    (dispatch : ∀ {a stack s t}, InD D s → NoCompiler.ISA.AArch64.Step c Perm.top s t →
      a.atPoint T s → suspended a stack → InD D t →
      ∃ b next, NoCompiler.Core.FrameMove resume a t stack b next ∧ b.atPoint T t ∧ suspended b next)
    (covers : ∀ g ∈ fs, Machine.Dom.sub [(g.entry, 4 * g.size)] D)
    (disjoint : ∀ a ∈ fs, ∀ b ∈ fs, a ≠ b → ∀ p,
      Machine.Dom.mem [(a.entry, 4 * a.size)] p →
      ¬ Machine.Dom.mem [(b.entry, 4 * b.size)] p)
    (valid : ∀ {a stack}, suspended a stack → a.fn ∈ fs ∧ a.fn.structOk = true ∧
      Sig.Pre a.fn.sig T a.parameters a.loans a.entryState) :
    NoCompiler.Rel.Gen.PointsHold (M := mach) (linkedViewAt (linkedOwner fs)) c D s0 w := by
  apply points_of_linked_dispatch checked entry pre initial dispatch
  · intro pc g lookup
    obtain ⟨member, inside⟩ := linkedOwner_spec lookup
    exact covers g member pc inside
  · intro a stack u g point pending lookup
    obtain ⟨member, structureOk, pre⟩ := valid pending
    obtain ⟨_, hk, hpc, _⟩ := point
    have inside : Machine.Dom.mem [(a.fn.entry, 4 * a.fn.size)] u.pc := by
      rw [hpc]
      exact pcOf_mem structureOk hk
    have h := linkedOwner_agrees lookup member inside disjoint
    subst g
    exact ⟨rfl, structureOk, pre⟩

/-- A checked linked table discharges Gen's premise for a non-leaf root. -/
theorem points_of_checked_table {f : Fn} {c : Code} {D : Dom} {T : TokEnv}
    {ιp : Val} {F : TokFp} {s0 : Arm64.State} {table : List (Fn × Dom)} {w : Nat → Word}
    (member : (f, D) ∈ table) (entry : Entry D f.entry s0)
    (pre : Sig.Pre f.sig T ιp F s0)
    (mapped : Mapped ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem)
    (bodies : ∀ g d, (g, d) ∈ table → g.check c = true)
    (links : ∀ g d, (g, d) ∈ table → g.CalleesWith c d T (linkedTarget table))
    (covers : ∀ g ∈ table.map Prod.fst, Machine.Dom.sub [(g.entry, 4 * g.size)] D)
    (disjoint : ∀ a ∈ table.map Prod.fst, ∀ b ∈ table.map Prod.fst, a ≠ b → ∀ pc,
      Machine.Dom.mem [(a.entry, 4 * a.size)] pc →
      ¬ Machine.Dom.mem [(b.entry, 4 * b.size)] pc) :
    NoCompiler.Rel.Gen.PointsHold (M := mach) (linkedViewAt (linkedOwner (table.map Prod.fst))) c D s0 w := by
  apply points_of_linked_table (suspended := fun a stack => a.Ready T table ∧ PointStack T table D a stack)
    (resume := fun _ caller u => caller.atPoint T u) (bodies f D member) entry pre
  · exact ⟨⟨member, entry, pre, mapped⟩, .root fun _ h => h.1⟩
  · intro a stack u v _ step point pending inside
    exact checkedStackStep bodies links point step inside pending.1 pending.2
  · exact covers
  · exact disjoint
  · intro a stack pending
    have checked := bodies _ _ pending.1.member
    unfold Fn.check at checked
    simp only [Bool.and_eq_true] at checked
    exact ⟨List.mem_map.2 ⟨_, pending.1.member, rfl⟩, checked.1.1, pending.1.pre⟩

/-- The closed program checker supplies the bodies and linked call domains. -/
theorem points_of_closed_program {f : Fn} {c : Code} {D : Dom} {T : TokEnv}
    {ιp : Val} {F : TokFp} {s0 : Arm64.State} {fs : List Fn} {w : Nat → Word}
    (checked : Prog.check c [] fs = true)
    (member : (f, D) ∈ Prog.frameTable [] fs) (entry : Entry D f.entry s0)
    (pre : Sig.Pre f.sig T ιp F s0)
    (mapped : Mapped ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem)
    (covers : ∀ g ∈ (Prog.frameTable [] fs).map Prod.fst, Machine.Dom.sub [(g.entry, 4 * g.size)] D)
    (disjoint : ∀ a ∈ (Prog.frameTable [] fs).map Prod.fst,
      ∀ b ∈ (Prog.frameTable [] fs).map Prod.fst, a ≠ b → ∀ pc,
      Machine.Dom.mem [(a.entry, 4 * a.size)] pc →
      ¬ Machine.Dom.mem [(b.entry, 4 * b.size)] pc) :
    NoCompiler.Rel.Gen.PointsHold (M := mach)
      (linkedViewAt (linkedOwner ((Prog.frameTable [] fs).map Prod.fst))) c D s0 w := by
  obtain ⟨bodies, links⟩ := Prog.closed_frameTable_sound (T := T) checked
  exact points_of_checked_table member entry pre mapped bodies links covers disjoint

/-- The views of a typed leaf function hold on its runs (`Gen.PointsHold`, the AArch64 adapter's
    soundness). -/
theorem points_of_typed {f : Fn} {c : Code} (hok : typedLeafOk f c = true) {T : TokEnv} {ιp : Val}
    {F : TokFp} {s0 : Arm64.State} (he : Entry [(f.entry, 4 * f.size)] f.entry s0)
    (hpre : Sig.Pre f.sig T ιp F s0)
    (hmap : Mapped ((Sig.spec f.sig T).perm (ιp, F) s0) s0.mem) {w : Nat → Word}
    (hw : ∀ r : NoCompiler.Reg, w r.val = NoCompiler.ISA.AArch64.reg s0 r) :
    NoCompiler.Rel.Gen.PointsHold (M := mach) (viewAt f) c [(f.entry, 4 * f.size)] s0 w := by
  simp only [typedLeafOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨hc, hleaf⟩, -⟩ := hok
  intro u hs hlive V hv
  obtain ⟨k, S, hk, hpk, hS, rfl⟩ := viewAt_some hv
  have hst : f.structOk = true := by
    unfold Fn.check at hc; simp only [Bool.and_eq_true] at hc; exact hc.1.1
  obtain ⟨S', ι, hS', hH⟩ := NoCompiler.ISA.AArch64.Typed.reach_at hc hleaf he hpre hmap hs hlive hk hpk.symm
  rw [hS] at hS'; cases hS'
  obtain ⟨-, -, hn, -⟩ := structOk_spec hst
  exact ⟨ι, tyView_holds (h' := NoCompiler.Rel.Gen.regN (M := mach) u) hw
    (fun r => by simp only [NoCompiler.Rel.Gen.regN, mach, r.isLt, ite_true]; exact regN_val u r) hn hpre.2.1 hH⟩

/-- **The cuts' unary facts from the two typed functions** (`UniFromG`, what `checkU_sound`
    assumes), when both are typed leaf functions and `uniOkWith` checked the facts. -/
theorem uniFrom_of_typed {fL fR : Fn} {cL cR : Code} {X : Rel.Cert}
    (hL : typedLeafOk fL cL = true) (hR : typedLeafOk fR cR = true)
    (hu : uniOkWith fL fR X = true) {T : TokEnv} {s : Arm64.State} {a b : Val × TokFp}
    (heL : Entry [(fL.entry, 4 * fL.size)] fL.entry s) (hpL : (Sig.spec fL.sig T).pre a s)
    (hmL : Mapped ((Sig.spec fL.sig T).perm a s) s.mem)
    (heR : Entry [(fR.entry, 4 * fR.size)] fR.entry (s.setPC fR.entry))
    (hpR : (Sig.spec fR.sig T).pre b (s.setPC fR.entry))
    (hmR : Mapped ((Sig.spec fR.sig T).perm b (s.setPC fR.entry)) (s.setPC fR.entry).mem) :
    NoCompiler.Rel.Gen.UniFromG (M := mach) X cL [(fL.entry, 4 * fL.size)] cR [(fR.entry, 4 * fR.size)] s
      (s.setPC fR.entry) :=
  NoCompiler.Rel.Gen.uniFromG_of_points (points_of_typed hL heL hpL hmL (fun r => regN_val s r))
    (points_of_typed hR heR hpR hmR (fun r => regN_val s r)) hu

/-- **Total equivalence with the cuts' unary facts from the types** (`equiv_of_sig` for
    `checkU`): the facts the relational certificate assumed at its cuts are discharged by the two
    typed checkers (`uniFrom_of_typed`), so the hypotheses are again only the two signatures'
    entry conditions. -/
theorem equiv_of_sigU {cL cR : Code} {fL fR : Fn} {T : TokEnv} {X : Rel.Cert}
    (hL : typedLeafOk fL cL = true) (hR : typedLeafOk fR cR = true)
    (hnL : fL.callees = []) (hnR : fR.callees = [])
    (hpe : PartialEquiv cL [(fL.entry, 4 * fL.size)] fL.entry cR [(fR.entry, 4 * fR.size)] fR.entry
      (PreU cL [(fL.entry, 4 * fL.size)] cR [(fR.entry, 4 * fR.size)] fR.entry X) (obsOf X))
    (huni : uniOkWith fL fR X = true)
    (hpre : sigPreOk2 fL.sig fR.sig X.pre = true) (_hout : outsOk fL.sig fR.sig X = true)
    (s : Arm64.State) (a b : Val × TokFp)
    (heL : Entry [(fL.entry, 4 * fL.size)] fL.entry s) (hpL : (Sig.spec fL.sig T).pre a s)
    (hmL : Mapped ((Sig.spec fL.sig T).perm a s) s.mem)
    (heR : Entry [(fR.entry, 4 * fR.size)] fR.entry (s.setPC fR.entry))
    (hpR : (Sig.spec fR.sig T).pre b (s.setPC fR.entry))
    (hmR : Mapped ((Sig.spec fR.sig T).perm b (s.setPC fR.entry)) (s.setPC fR.entry).mem)
    (hkL : Protected cL ((Sig.spec fL.sig T).perm a s))
    (hkR : Protected cR ((Sig.spec fR.sig T).perm b (s.setPC fR.entry))) :
    (∃ sL sR, Run cL [(fL.entry, 4 * fL.size)] s sL ∧
      Run cR [(fR.entry, 4 * fR.size)] (s.setPC fR.entry) sR) ∧
    (∀ sL, Run cL [(fL.entry, 4 * fL.size)] s sL → (Sig.spec fL.sig T).Done a s sL) ∧
    (∀ sR, Run cR [(fR.entry, 4 * fR.size)] (s.setPC fR.entry) sR →
      (Sig.spec fR.sig T).Done b (s.setPC fR.entry) sR) ∧
    (∀ sL sR, Run cL [(fL.entry, 4 * fL.size)] s sL →
      Run cR [(fR.entry, 4 * fR.size)] (s.setPC fR.entry) sR → (obsOf X).Eq s sL sR) := by
  have okL := hL
  have okR := hR
  simp only [typedLeafOk, Bool.and_eq_true, Bool.not_eq_true'] at okL okR
  exact equiv_of_meets (Fn.check_sound fL cL T okL.1.1 hnL okL.2)
    (Fn.check_sound fR cR T okR.1.1 hnR okR.2) hpe s a b heL hpL hmL heR hpR hmR hkL hkR
    ⟨sigPre2_sound hpre hpL hpR, uniFrom_of_typed hL hR huni heL hpL hmL heR hpR hmR⟩

/-- `equiv_of_sigU` on every input of the left function, when the right signature asks no more
    (`sigWeaker`, as `equiv_of_sig_left`). -/
theorem equiv_of_sigU_left {cL cR : Code} {fL fR : Fn} {T : TokEnv} {X : Rel.Cert}
    (hL : typedLeafOk fL cL = true) (hR : typedLeafOk fR cR = true)
    (hnL : fL.callees = []) (hnR : fR.callees = [])
    (hpe : PartialEquiv cL [(fL.entry, 4 * fL.size)] fL.entry cR [(fR.entry, 4 * fR.size)] fR.entry
      (PreU cL [(fL.entry, 4 * fL.size)] cR [(fR.entry, 4 * fR.size)] fR.entry X) (obsOf X))
    (huni : uniOkWith fL fR X = true)
    (hpre : sigPreOk2 fL.sig fR.sig X.pre = true) (hout : outsOk fL.sig fR.sig X = true)
    (hw : sigWeaker fL.sig fR.sig = true)
    (s : Arm64.State) (a : Val × TokFp)
    (heL : Entry [(fL.entry, 4 * fL.size)] fL.entry s) (hpL : (Sig.spec fL.sig T).pre a s)
    (hmL : Mapped ((Sig.spec fL.sig T).perm a s) s.mem)
    (heR : Entry [(fR.entry, 4 * fR.size)] fR.entry (s.setPC fR.entry))
    (hkL : Protected cL ((Sig.spec fL.sig T).perm a s))
    (hkR : Protected cR ((Sig.spec fL.sig T).perm a s)) :
    (∃ sL sR, Run cL [(fL.entry, 4 * fL.size)] s sL ∧
      Run cR [(fR.entry, 4 * fR.size)] (s.setPC fR.entry) sR) ∧
    (∀ sL, Run cL [(fL.entry, 4 * fL.size)] s sL → (Sig.spec fL.sig T).Done a s sL) ∧
    (∀ sR, Run cR [(fR.entry, 4 * fR.size)] (s.setPC fR.entry) sR →
      (Sig.spec fR.sig T).Done a (s.setPC fR.entry) sR) ∧
    (∀ sL sR, Run cL [(fL.entry, 4 * fL.size)] s sL →
      Run cR [(fR.entry, 4 * fR.size)] (s.setPC fR.entry) sR → (obsOf X).Eq s sL sR) :=
  equiv_of_sigU hL hR hnL hnR hpe huni hpre hout s a a heL hpL hmL heR
    (sigWeaker_sound hw hpL fR.entry) (mapped_weaker hw hpL fR.entry hmL) hkL
    (protected_weaker hw hpL fR.entry hkR)

end NoCompiler.ISA.AArch64.Rel


namespace NoCompiler.ISA.AArch64.Rel

/-- The typed checker provides executions with signature permissions. A
relational proof may compare their results using any observation policy. -/
theorem typedRefinement {cL cR : Code} {DL DR : Dom} {l0 r0 : Arm64.State}
    {PL PR : Perm} {QL QR : Arm64.State → Prop} {obs : Arm64.State → Arm64.State → Prop}
    (left : NoCompiler.ISA.AArch64.Exec cL PL DL QL l0)
    (right : NoCompiler.ISA.AArch64.Exec cR PR DR QR r0)
    (agree : ∀ l r, Run cL DL l0 l → Run cR DR r0 r → obs l r) :
    Core.TotalRefine (Step cL PL) (Step cR PR) (InD DL) (InD DR) obs l0 r0 :=
  Core.TotalRefine.of_exec left right fun l r hl hr =>
    agree l r (hl.liftStep step_top) (hr.liftStep step_top)

end NoCompiler.ISA.AArch64.Rel
