import NoCompiler.ISA.AArch64.Rel.Approx
import NoCompiler.Rel.Approx.SeqCheck

/-!
# Error-bounded equivalence of loops run one side at a time (AArch64)

Two sides that unroll a reduction differently (an `-O3` main loop by 2 against one by 4, each
followed by a remainder loop) are checked by a product program that runs one side at a time: the
left from its cuts while the right waits where the entry left it, then, after the left's return,
the right (`Cut.stepL`/`stepR`/`retL`). Each side's accumulator lanes are bounded against the exact
sum of the elements done so far (`Rel/Approx/SeqCheck.lean`, the per-element polynomial a hint);
the outputs are each within their bound of the exact sum of all the elements, the bounds adding up
to at most `eps`. The statement is `ApproxEquiv`, the same as the lockstep checker's: the hints
(`SeqHint`) are not part of it.
-/
namespace NoCompiler.ISA.AArch64.Rel.Approx
open NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Approx NoCompiler.FP Arm64
open NoCompiler.ISA.AArch64 (preservedRegs)
open NoCompiler.ISA.AArch64.Rel (mach isa Obs obsOf RelEntry sym_sound)

/-- The hints of a sequential run (inferred, not trusted): the per-element polynomial (over the
    loop's arrays, by index), each cut's, the left and right outputs' bounds. -/
structure SeqHint where
  P : EPoly
  cuts : List SeqCut
  eL : Rat
  eR : Rat
  deriving Repr

/-- The run's shared part: from the specification (the loop's trip count, its bound and arrays,
    the inputs) and the polynomial. -/
def ASpec.seqOf (S : ASpec) (L : ALoopSpec) (Hn : SeqHint) : SeqH :=
  { S := { dbl := S.dbl, arrs := L.arrs, n := L.n, N := L.N, rng := S.toF.normed.rng, P := Hn.P },
    cuts := Hn.cuts, eL := Hn.eL }

def ASpec.seqH (S : ASpec) (Hn : SeqHint) : Option SeqH := S.loop.map fun L => S.seqOf L Hn

/-- The outputs: the left's (kept since its return, or from it) within `eL`, the right's from its
    return within `eR`, of the same exact sum; `eL + eR ≤ eps`. -/
def seqOut (H : SeqH) (eR : Rat) (dec : Path → Tm → Option Bool) (P : Path) (t : Tol) (tL tR : Tm) : Bool :=
  H.leftOut dec P tL && (H.srcs true).any (fun src => H.S.outTo dec P src eR tR) &&
    decide (0 ≤ t.rel) && decide (H.eL + eR ≤ t.abs)

def seqChecks (dec : Path → Tm → Option Bool) (X : Cert) (F : AFull) (H : SeqH) (eR : Rat) :
    SegmentChecks where
  cut := fun C cr σL σR P =>
    C.memRight.isNone && !C.keepMemL && H.cutOk dec C (pin C cr σL σR) (C.base σL σR) P
  final := finalWith dec X F (seqOut H eR dec) (fun P ML MR => memEqX (eqUnder dec 4 P) X.zone F ML MR)

/-- The sequential checker. -/
def checkSeqWith (dec : Path → Tm → Option Bool) (cL : Code) (DL : Dom) (eL : Word) (cR : Code)
    (DR : Dom) (eR : Word) (X : Cert) (S : ASpec) (Hn : SeqHint) : Bool :=
  match S.seqH Hn with
  | none => false
  | some H =>
    X.entryMemR == 0 && S.outs.all regOnly && S.aout.isNone && H.static &&
      checkWithChecks isa (decLem X.lemmas dec) (seqChecks (decLem X.lemmas dec) X S.toF.normed H Hn.eR)
        (fun _ _ p => p) cL DL cR DR X (entrySide eL) (X.rightEntry eR)

/-- What the proof keeps about each segment's valuation. -/
def SeqInvA (H : SeqH) (s : Arm64.State) (env : Env) : Prop :=
  env.u = fpU ∧ (∀ i, i < 32 → env.w i = mach.reg s i) ∧ env.m 0 = mach.mem s ∧ H.Inv env

theorem checkSeqWith_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {cL cR : Code}
    {DL DR : Dom} {eL eR : Word} {X : Cert} {S : ASpec} {Hn : SeqHint}
    (h : checkSeqWith dec cL DL eL cR DR eR X S Hn = true) :
    ApproxEquiv cL DL eL cR DR eR (Rel.Pre X) (obsOf X) S := by
  unfold checkSeqWith at h
  split at h
  · cases h
  rename_i H hH
  intro s sL sR ⟨hpc, hent, hpre, hS⟩ hrL hrR
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨hmemR, hreg⟩, hao⟩, hst⟩, hck⟩ := h
  have hdec' := decLem_sound (ls := X.lemmas) hdec
  obtain ⟨L, hL, rfl⟩ : ∃ L, S.loop = some L ∧ H = S.seqOf L Hn := by
    unfold ASpec.seqH at hH
    cases hl : S.loop with
    | none => rw [hl] at hH; cases hH
    | some L => rw [hl] at hH; cases hH; exact ⟨L, rfl, rfl⟩
  have era : (entryEnv (M := mach) s).w isa.ra = mach.reg s isa.ra := by
    simp [entryEnv, Gen.regN, isa]
  have hctx : Gen.Ctx (M := mach) isa (entryEnv (M := mach) s) s DL DR X.entryMemR
      (mach.mem (mach.setPc s eR)) :=
    ⟨by rw [era]; exact hent.retL, by rw [era]; exact hent.retR, by rw [era]; exact hent.retAligned,
      fun i hi => by simp [entryEnv, Gen.regN, hi], rfl, fun h => absurd hmemR h⟩
  have hR : Gen.Rep mach isa.ra (entryEnv (M := mach) s) (X.rightEntry eR) (mach.setPc s eR) := by
    have e : entryEnv (M := mach) (mach.setPc s eR) = entryEnv (M := mach) s := by
      have : Gen.regN (M := mach) (mach.setPc s eR) = Gen.regN (M := mach) s := by
        funext r; rfl
      rfl
    have := entrySide_rep (M := mach) isa.ra (mach.setPc s eR) eR (mach.setPc_pc s eR trivial)
      ((mach.setPc_live s eR).2 hent.live) ((mach.setPc_xinit s eR).2 trivial)
    rw [e] at this
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, mach.setPc_mem s eR, this.2.2.2.2.2⟩
  have hLr := entrySide_rep (M := mach) isa.ra s eL hpc hent.live trivial
  have hck0 := hck
  simp only [checkWithChecks, Bool.and_eq_true, List.all_eq_true] at hck0
  have hwfAll := hck0.1.1.1
  -- the invariant at the entry
  have hentry : SeqInvA (S.seqOf L Hn) s (entryEnv (M := mach) s) := by
    refine ⟨rfl, fun i hi => by simp [entryEnv, Gen.regN, hi], rfl, ?_⟩
    obtain ⟨hn, -, harr⟩ := hS.2.1 L hL
    refine SeqH.inv_entry _ ⟨hn, AFull.normed_ok hS.1.1, ufSpec_of rfl, fun q hq i hi => ?_⟩
      (entry_zero s) (fun j => rfl) hst
    obtain ⟨v, hv, hb⟩ := harr L.arrs[q] (List.getElem_mem hq) i hi
    refine ⟨v, ?_, ?_⟩
    · have hq' : q < (S.seqOf L Hn).S.arrs.length := hq
      have e : ((S.seqOf L Hn).S.el0 i q).W (entryEnv (M := mach) s) =
          BitVec.ofNat 64 (readLE (mach.mem s) (L.arrs[q].1.W (entryEnv (M := mach) s) +
            BitVec.ofNat 64 (S.w * i)) S.w) := by
        unfold SeqS.el0
        rw [SeqS.el_W]
        have e1 : (S.seqOf L Hn).S.arrs.getD q (.lit 0, Range.sym 0) = L.arrs[q] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq']; rfl
        have e2 : (S.seqOf L Hn).S.w = S.w := by
          unfold ASpec.seqOf SeqS.w ASpec.w AOut.w
          cases S.toAOut.dbl <;> rfl
        rw [e1, e2]
        have e3 : BitVec.ofNat 64 S.w * (Tm.lit 0).W (entryEnv (M := mach) s) +
            BitVec.ofNat 64 (S.w * i) = BitVec.ofNat 64 (S.w * i) := by
          show _ * 0#64 + _ = _
          rw [BitVec.mul_zero, BitVec.zero_add]
        rw [e3]; rfl
      rw [e]; exact hv
    · have e1 : (S.seqOf L Hn).S.arrs.getD q (.lit 0, Range.sym 0) = L.arrs[q] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]; rfl
      rw [e1]; exact hb
  exact checkWith_sound_with (M := mach) (Inv := SeqInvA (S.seqOf L Hn) s)
    (Observation := ObsEq (obsOf X) S.toF s) sym_sound hdec' hck
    (fun _ _ _ _ _ h => h)
    (fun C cr a b path ρ uL uR hC inv hpath hcheck hcut => by
      obtain ⟨hu, hw, hm0, hI⟩ := inv
      have hcc := hcheck
      unfold checkCut at hcc
      simp only [Bool.and_eq_true] at hcc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hvarsC⟩, hMb⟩, hMR⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hcc
      simp only [seqChecks, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hcut
      obtain ⟨⟨hmr, hkm⟩, hok⟩ := hcut
      have hwf := hwfAll C hC
      have hn32 : ∀ i, i < 32 → i ∉ C.vars := fun i hi hm => by
        simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
        have := hwf.1.1.1.1.1.1.1.1 i hm; omega
      have hmne : C.mem ≠ 0 := by
        unfold SeqH.cutOk at hok
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
        exact hok.1.1.1
      have hμ : ∀ j, C.memories a b j = if j = C.mem then some (C.base a b) else none := by
        intro j
        simp only [Cut.memories, hmr, hkm]
        by_cases hj : j = C.mem <;> simp [hj]
      refine ⟨hu, fun i hi => ?_, ?_, ?_⟩
      · show (ρ.cutUsing (pin C cr a b) (C.memories a b)).w i = _
        simp only [Env.cutUsing, pin_none (hn32 i hi)]; exact hw i hi
      · show (ρ.cutUsing (pin C cr a b) (C.memories a b)).m 0 = _
        simp only [Env.cutUsing, hμ, Ne.symm hmne, if_false]; exact hm0
      · exact SeqH.preserve _ hdec' (θ := pin C cr a b) (base := C.base a b) (ρ := ρ)
          (ρ' := Gen.startEnv (M := mach) (ρ.cutUsing (pin C cr a b) (C.memories a b)) uL uR)
          (fun v hv => pin_none hv)
          (fun v t ht => by simp [Gen.startEnv, Env.cutUsing, ht])
          (fun v ht => by simp [Gen.startEnv, Env.cutUsing, ht])
          (by simp [Gen.startEnv, Env.cutUsing, hμ])
          (fun j hj => by simp [Gen.startEnv, Env.cutUsing, hμ, hj]) rfl hI hpath hok)
    hctx hLr hR rfl rfl (factsPath_holds hpre) hentry
    (fun env a b path u v inv hpath checked ctx left right hpcab _ => by
      obtain ⟨hu, -, -, hI⟩ := inv
      have eqs (x y : Tm) (h : eqUnder (decLem X.lemmas dec) 4 path x y = true) :=
        eqUnder_sound hdec' 4 path x y h hpath
      have hA : ∀ A ∈ S.outs, A.W env = A.W (entryEnv (M := mach) s) := fun A hA =>
        regOnly_W (fun i hi => by rw [ctx.regs i hi]; simp [entryEnv, Gen.regN, hi]) A (hreg A hA)
      have checked' : finalWith (decLem X.lemmas dec) X S.toF.normed
          (seqOut (S.seqOf L Hn) Hn.eR (decLem X.lemmas dec))
          (fun P ML MR => memEqX (eqUnder (decLem X.lemmas dec) 4 P) X.zone S.toF.normed ML MR)
          a b path = true := checked
      refine (finalWith_sound (S := S.toF.normed) hdec' hpath checked' ctx left right hpcab hreg ?_ ?_ :
        ObsEq (obsOf X) S.toF.normed s u v)
      · intro t tL tR ho
        simp only [seqOut, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at ho
        obtain ⟨⟨⟨hl, src, hsrc, hr⟩, hrel⟩, hsum⟩ := ho
        obtain ⟨vL, hvL, hbL⟩ := SeqH.leftOut_sound _ hdec' hI hpath hl
        obtain ⟨vR, hvR, hbR⟩ := SeqS.outTo_sound _ hdec' hpath hI.1 (SeqH.srcs_inv _ hI src hsrc) hr
        refine ⟨vL, vR, hvL, hvR, Tol.ok_of_abs hrel ?_⟩
        have e : vL - vR = (vL - (S.seqOf L Hn).S.ex env ((S.seqOf L Hn).S.n.W env).toNat) +
            -(vR - (S.seqOf L Hn).S.ex env ((S.seqOf L Hn).S.n.W env).toNat) := by grind
        rw [e]
        refine Rat.le_trans (abs_add_le _ _) ?_
        rw [Rat.abs_neg]
        grind
      · intro hmem
        refine ⟨fun x hx ho _ => ?_, fun p hp => ?_⟩
        · refine memEqX_sound env eqs hmem x ?_ (fun A hA' => by rw [hA A hA']; exact ho A hA')
          have e : env.w Lanes.isa.sp = reg s Reg.sp := by
            change env.w isa.sp = _
            rw [ctx.regs isa.sp (by decide)]; exact regN_reg s Reg.sp
          simp only [zoneRegion, Spec.stackRegion, e] at hx ⊢
          exact hx
        · have : S.toF.normed.aout = none := by simp [AFull.normed, ASpec.toF, hao]
          rw [this] at hp; cases hp)
    hrL hrR

/-- The sequential checker with the arithmetic decision procedure. -/
def checkSeqA (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert)
    (S : ASpec) (Hn : SeqHint) : Bool :=
  checkSeqWith (decArithWith (refutesT X.table X.search)) cL DL eL cR DR eR X S Hn

/-- **Soundness**: an accepted sequential certificate proves error-bounded equivalence. -/
theorem checkSeqA_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert} {S : ASpec}
    {Hn : SeqHint} (h : checkSeqA cL DL eL cR DR eR X S Hn = true) :
    ApproxEquiv cL DL eL cR DR eR (Rel.Pre X) (obsOf X) S :=
  checkSeqWith_sound (decArithWith_sound (refutesT_sound X.table X.search)) h

end NoCompiler.ISA.AArch64.Rel.Approx
