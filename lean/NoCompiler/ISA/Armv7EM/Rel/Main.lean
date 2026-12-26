import NoCompiler.ISA.Armv7EM.Model.Adequacy
import NoCompiler.Core.Refine
import NoCompiler.Rel.Checker.TypedPointView
import NoCompiler.Rel.Checker.TypeGuided
import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness.Point
import NoCompiler.ISA.Armv7EM.Rel.Sound
import NoCompiler.ISA.Armv7EM.Rel.Spec
import NoCompiler.ISA.Armv7EM.Typed.Sem

/-!
# The ARMv7E-M / Thumb-2 relational theorems

* `sym_sound` (in `Sound.lean`): the ARMv7E-M symbolic step represents `NoCompiler.ISA.Armv7EM.Step prof c NoCompiler.ISA.Armv7EM.Perm32.top`
  (`NoCompiler.Rel.Gen.Sym`).
* `check` / `checkV`: shared `NoCompiler.Rel.Gen.checkWith` instantiated with `NoCompiler.ISA.Armv7EM.Rel.isa prof` and
  AAPCS32 callee-saved registers (`r4..r11`, `sp`).
* `check_sound` / `checkV_sound`: an accepted certificate proves `NoCompiler.ISA.Armv7EM.Rel.PartialEquiv`.
* `equiv_of_exec` / `equiv_of_meets`: lifts `PartialEquiv` with both sides' unary termination and
  permission-checked safety (`NoCompiler.ISA.Armv7EM.Exec` / `NoCompiler.ISA.Armv7EM.Typed.Meets`) to total equivalence via
  `Core.equiv_of_exec`.
-/
namespace NoCompiler.ISA.Armv7EM.Rel
open NoCompiler.ISA.Armv7EM.Typed
open NoCompiler.Typed (PointFact)

open NoCompiler
open NoCompiler.Rel

/-- AAPCS32 callee-saved registers embedded into the shared 0..31 `NoCompiler.Reg` numbering. -/
def keepRegs : List NoCompiler.Reg :=
  preservedRegs.map fun r => ⟨r.val, by omega⟩

/-- The ARMv7E-M relational checker: the shared `NoCompiler.Rel.Gen.checkWith` with the ARMv7E-M symbolic step
    for architectural profile `prof`, path + Presburger arithmetic decision procedure, and AAPCS32
    callee-saved registers checked at every return. -/
def check (prof : Profile) (cL : Code) (DL : Dom32) (eL : Addr32)
    (cR : Code) (DR : Dom32) (eR : Addr32) (X : Cert) : Bool :=
  NoCompiler.Rel.Gen.checkWith (isa prof) (decArithWith (refutesT X.table X.search)) keepRegs
    cL DL (eL.zeroExtend 64) cR DR (eR.zeroExtend 64) X

/-- The same, with the table's refutations checked apart (`TableOk`). -/
def checkV (prof : Profile) (cL : Code) (DL : Dom32) (eL : Addr32)
    (cR : Code) (DR : Dom32) (eR : Addr32) (X : Cert) : Bool :=
  NoCompiler.Rel.Gen.checkWith (isa prof) (decArithWith (refutesV X.table)) keepRegs
    cL DL (eL.zeroExtend 64) cR DR (eR.zeroExtend 64) X

/-- Certificate entry facts on an ARMv7E-M entry state (`var r` is zero-extended core register
    `r0..r14`, `mvar 0` is `embedMem s.mem`). -/
def Pre (prof : Profile) (X : Cert) (s : State) : Prop :=
  NoCompiler.Rel.Gen.Pre (M := mach prof) X s

/-- Observation specification induced by a relational certificate `X`. -/
def obsOf (X : Cert) : Obs :=
  ⟨X.outs.filterMap fun r => if h : r.val < 15 then some ⟨r.val, by omega⟩ else none, X.zone⟩

theorem zeroExtend_inj32 {x y : Word32} (h : x.zeroExtend 64 = y.zeroExtend 64) : x = y := by
  have := congrArg (BitVec.truncate 32) h
  simpa [truncate_zeroExtend_eq] using this

private theorem pow32_lt_pow64 : (2 ^ 32 : Nat) < 2 ^ 64 := by decide

theorem regN_reg4 (s : State) (r : Reg4) (hr : r.val < 15) :
    regN s r.val = (s.reg r).zeroExtend 64 := by
  have hne : r ≠ NoCompiler.ISA.Armv7EM.Reg4.pc := fun e => by subst e; simp at hr
  simp only [regN, hr, ↓reduceDIte, State.reg, hne, ↓reduceIte]

theorem inD_eq_mach (prof : Profile) (D : Dom32) :
    InD D = (mach prof).inD D := by
  funext s
  apply propext
  constructor
  · intro ⟨hm, hl⟩
    have hlt : (s.pc.zeroExtend 64).toNat < 2 ^ 32 := by
      have := s.pc.isLt
      simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans this pow32_lt_pow64)]
      exact this
    exact ⟨⟨hlt, by simpa [mach, truncate_zeroExtend_eq] using hm⟩, hl⟩
  · intro ⟨⟨_, hm⟩, hl⟩
    exact ⟨by simpa [mach, truncate_zeroExtend_eq] using hm, hl⟩

theorem returnPc_eq (lr : Word32) :
    (retPc32 (lr.zeroExtend 64)).truncate 32 = returnPc lr := by
  unfold retPc32 returnPc
  have hm1 : (0xFFFFFFFE#32 : Word32) = ~~~(1#32) := by decide
  have hm2 : (0xFFFFFFFE#64 : Word) = (~~~(1#32)).setWidth 64 := by decide
  rw [hm1, hm2]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    hi, show i < 64 by omega, decide_true, Bool.true_and]

private theorem zone_mem_stack {sp x : Addr32} {z : Nat} (hz : z ≤ sp.toNat)
    (h : (zoneRegion (sp.zeroExtend 64) z).mem (x.zeroExtend 64)) :
    (Machine.Region.mk (sp - BitVec.ofNat 32 z) z).mem x := by
  have hsp := sp.isLt
  have hx := x.isLt
  have hsp64 : sp.toNat < 2 ^ 64 := Nat.lt_trans hsp (by decide)
  have hx64 : x.toNat < 2 ^ 64 := Nat.lt_trans hx (by decide)
  have hz64 : z < 2 ^ 64 := by omega
  have hb64 : (sp.zeroExtend 64 - BitVec.ofNat 64 z).toNat = sp.toNat - z := by
    simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hsp64, Nat.mod_eq_of_lt hz64]
    omega
  have hb32 : (sp - BitVec.ofNat 32 z).toNat = sp.toNat - z := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show z < 2 ^ 32 by omega)]
    omega
  unfold zoneRegion Machine.Region.mem at h
  unfold Machine.Region.mem
  simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx64, hb64] at h
  simp only [BitVec.toNat_sub, hb32]
  omega

theorem final_eq {prof : Profile} {X : Cert} {s sL sR : State} (hsp : X.zone ≤ (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat)
    (h : NoCompiler.Rel.Gen.Final (M := mach prof) keepRegs (isa prof) X.outs X.zone s sL sR) :
    (obsOf X).Eq s sL sR := by
  obtain ⟨hpc, hL, hR, hregs, hmem, hxL, hxR⟩ := h
  refine ⟨zeroExtend_inj32 hpc, hL.trans hR.symm, hxL, hxR, ?_, ?_⟩
  · intro r hr
    rcases List.mem_append.1 hr with hrOut | hrPres
    · simp only [obsOf, List.mem_filterMap] at hrOut
      obtain ⟨q, hq, hqEq⟩ := hrOut
      by_cases hq15 : q.val < 15
      · simp only [hq15, ↓reduceDIte, Option.some.injEq] at hqEq
        subst hqEq
        have heq := hregs q (List.mem_append_left _ hq)
        have heq' : regN sL q.val = regN sR q.val := heq
        rw [regN_reg4 sL ⟨q.val, by omega⟩ hq15, regN_reg4 sR ⟨q.val, by omega⟩ hq15] at heq'
        exact zeroExtend_inj32 heq'
      · simp [hq15] at hqEq
    · have hr15 : r.val < 15 := by
        simp only [preservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hrPres
        rcases hrPres with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hq : (⟨r.val, by omega⟩ : NoCompiler.Reg) ∈ keepRegs :=
        List.mem_map.2 ⟨r, hrPres, rfl⟩
      have heq := hregs ⟨r.val, by omega⟩ (List.mem_append_right _ hq)
      simp only [mach, regN_reg4 _ r hr15] at heq
      exact zeroExtend_inj32 heq
  · intro x hx
    have hnotz : ¬ (zoneRegion ((mach prof).reg s (isa prof).sp) X.zone).mem (x.zeroExtend 64) := by
      intro hz
      have hregSp : (mach prof).reg s (isa prof).sp = (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp).zeroExtend 64 := rfl
      rw [hregSp] at hz
      exact hx (zone_mem_stack hsp hz)
    have hm := hmem (x.zeroExtend 64) hnotz
    have hxlt : (x.zeroExtend 64).toNat < 2 ^ 32 := by
      have := x.isLt
      simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans this (by decide : 2 ^ 32 < 2 ^ 64))]
      exact this
    simp only [mach, embedMem, hxlt, ↓reduceIte, truncate_zeroExtend_eq] at hm
    exact hm

theorem checkWith_sound {prof : Profile} {dec : Path → Tm → Option Bool} (hdec : DecSound dec)
    {cL cR : Code} {DL DR : Dom32} {eL eR : Addr32} {X : Cert}
    (h : NoCompiler.Rel.Gen.checkWith (isa prof) dec keepRegs cL DL (eL.zeroExtend 64) cR DR (eR.zeroExtend 64) X = true) :
    PartialEquiv prof cL DL eL cR DR eR (Pre prof X) (obsOf X) := by
  intro s sL sR ⟨hpc, hent, hpre⟩ hrL hrR
  apply final_eq hent.spNoWrap
  have hpc' : (mach prof).pc s = eL.zeroExtend 64 := congrArg (BitVec.zeroExtend 64) hpc
  have hretOk : (mach prof).retOk ((mach prof).reg s (isa prof).ra) := by
    dsimp only [mach, isa, retOk32]
    rw [regN_reg4 s NoCompiler.ISA.Armv7EM.Reg4.lr (by decide)]
    refine ⟨?_, ?_⟩
    · have hlt := (s.reg NoCompiler.ISA.Armv7EM.Reg4.lr).isLt
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans hlt pow32_lt_pow64)]
      exact hent.lrNotExc
    · simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, show (0 : Nat) < 64 by decide,
        decide_true, Bool.true_and, hent.lrThumb]
  have hretL : ¬ (mach prof).inDom DL ((mach prof).retPc ((mach prof).reg s (isa prof).ra)) := by
    intro ⟨_, hmem⟩
    dsimp only [mach, isa] at hmem
    rw [regN_reg4 s NoCompiler.ISA.Armv7EM.Reg4.lr (by decide), returnPc_eq] at hmem
    exact hent.retL hmem
  have hretR : ¬ (mach prof).inDom DR ((mach prof).retPc ((mach prof).reg s (isa prof).ra)) := by
    intro ⟨_, hmem⟩
    dsimp only [mach, isa] at hmem
    rw [regN_reg4 s NoCompiler.ISA.Armv7EM.Reg4.lr (by decide), returnPc_eq] at hmem
    exact hent.retR hmem
  have heR : (mach prof).pcValid (eR.zeroExtend 64) := by
    have := eR.isLt
    simp [mach, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans this pow32_lt_pow64)]
    exact this
  have hrL' : Core.Run ((mach prof).step cL) ((mach prof).inD DL) s sL := by
    rw [← inD_eq_mach prof DL]; exact hrL
  have hrR' : Core.Run ((mach prof).step cR) ((mach prof).inD DR) ((mach prof).setPc s (eR.zeroExtend 64)) sR := by
    have hset : (mach prof).setPc s (eR.zeroExtend 64) = s.setPc eR := by simp [mach]
    rw [← inD_eq_mach prof DR, hset]; exact hrR
  exact NoCompiler.Rel.Gen.checkWith_sound (M := mach prof) (sym_sound prof) hdec h s sL sR
    hpc' hent.live hretL hretR hretOk hpre hrL' hrR' hent.itClear heR

/-- **Soundness**: an accepted ARMv7E-M relational certificate proves `PartialEquiv` on all entry
    states satisfying `RelEntry` and the certificate's entry facts `Pre`. -/
theorem check_sound {prof : Profile} {cL cR : Code} {DL DR : Dom32} {eL eR : Addr32} {X : Cert}
    (h : check prof cL DL eL cR DR eR X = true) :
    PartialEquiv prof cL DL eL cR DR eR (Pre prof X) (obsOf X) :=
  checkWith_sound (decArithWith_sound (refutesT_sound X.table X.search)) h

/-- Soundness for `checkV` with separately checked refutation table `TableOk`. -/
theorem checkV_sound {prof : Profile} {cL cR : Code} {DL DR : Dom32} {eL eR : Addr32} {X : Cert}
    (h : checkV prof cL DL eL cR DR eR X = true) (ht : TableOk X.table) :
    PartialEquiv prof cL DL eL cR DR eR (Pre prof X) (obsOf X) :=
  checkWith_sound (decArithWith_sound (refutesV_sound ht)) h

/-! ## Lifting partial equivalence with unary termination / permission-checked safety -/

theorem perm32_le_top (P : Perm32) : P.le NoCompiler.ISA.Armv7EM.Perm32.top :=
  ⟨fun x _ => NoCompiler.ISA.Armv7EM.Perm32.top_readable x, fun x _ => NoCompiler.ISA.Armv7EM.Perm32.top_writable x⟩

/-- **Total equivalence from unary `Exec` on both sides.** Combines permission-checked terminating
    executions `Exec prof cL PL DL QL s` and `Exec prof cR PR DR QR (s.setPc eR)` with
    `PartialEquiv` via `Core.equiv_of_exec`. -/
theorem equiv_of_exec {prof : Profile} {cL cR : Code} {PL PR : Perm32} {DL DR : Dom32}
    {eL eR : Addr32} {pre : State → Prop} {o : Obs} {QL QR : State → State → Prop}
    (hpe : PartialEquiv prof cL DL eL cR DR eR pre o)
    (s : State)
    (xL : Exec prof cL PL DL (QL s) s)
    (xR : Exec prof cR PR DR (QR (s.setPc eR)) (s.setPc eR))
    (hpc : s.pc = eL) (hent : RelEntry DL DR o.zone s) (hpre : pre s) :
    (∃ sL sR, Run prof cL DL s sL ∧ Run prof cR DR (s.setPc eR) sR) ∧
    (∀ sL, Run prof cL DL s sL → QL s sL) ∧
    (∀ sR, Run prof cR DR (s.setPc eR) sR → QR (s.setPc eR) sR) ∧
    (∀ sL sR, Run prof cL DL s sL → Run prof cR DR (s.setPc eR) sR → o.Eq s sL sR) :=
  Core.equiv_of_exec
    (stepL := Step prof cL NoCompiler.ISA.Armv7EM.Perm32.top) (stepR := Step prof cR NoCompiler.ISA.Armv7EM.Perm32.top)
    (stepL' := Step prof cL PL) (stepR' := Step prof cR PR)
    (inL := InD DL) (inR := InD DR)
    (pre := fun s => s.pc = eL ∧ RelEntry DL DR o.zone s ∧ pre s) (obs := o.Eq)
    (enterL := fun s => s) (enterR := fun s => s.setPc eR)
    (QL := QL) (QR := fun s s' => QR (s.setPc eR) s')
    (fun _ _ h => Step.mono (perm32_le_top PL) h) (fun _ _ _ h1 h2 => Step.restrict h1 h2)
    (fun _ _ h => Step.mono (perm32_le_top PR) h) (fun _ _ _ h1 h2 => Step.restrict h1 h2)
    hpe s xL xR ⟨hpc, hent, hpre⟩

/-- **Total equivalence from `NoCompiler.ISA.Armv7EM.Typed.Meets` on both sides** (e.g. from `NoCompiler.ISA.Armv7EM.Typed.Fn.check_sound`). -/
theorem equiv_of_meets {prof : Profile} {cL cR : Code} {DL DR : Dom32} {eL eR : Addr32}
    {TL TR : TokEnv32} {σL σR : NoCompiler.Typed.Sig} {pre : State → Prop} {o : Obs}
    (hL : Meets prof cL DL eL TL σL) (hR : Meets prof cR DR eR TR σR)
    (hpe : PartialEquiv prof cL DL eL cR DR eR pre o)
    (s : State) (a b : Logic.Val × TokFp32)
    (heL : Entry DL eL s) (hpL : (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec σL TL).pre a s)
    (hkL : Protected cL ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec σL TL).perm a s))
    (heR : Entry DR eR (s.setPc eR)) (hpR : (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec σR TR).pre b (s.setPc eR))
    (hkR : Protected cR ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec σR TR).perm b (s.setPc eR)))
    (hsp : o.zone ≤ (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat) (hpre : pre s) :
    (∃ sL sR, Run prof cL DL s sL ∧ Run prof cR DR (s.setPc eR) sR) ∧
    (∀ sL, Run prof cL DL s sL → (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec σL TL).Done a s sL) ∧
    (∀ sR, Run prof cR DR (s.setPc eR) sR → (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec σR TR).Done b (s.setPc eR) sR) ∧
    (∀ sL sR, Run prof cL DL s sL → Run prof cR DR (s.setPc eR) sR → o.Eq s sL sR) := by
  have xL := hL a s heL hpL hkL
  have xR := hR b (s.setPc eR) heR hpR hkR
  have hent : RelEntry DL DR o.zone s :=
    ⟨heL.live, heL.itClear, heL.lrThumb, heL.lrNotExc, heL.retOutside,
      by simpa [State.setPc, State.reg] using heR.retOutside, hsp⟩
  exact equiv_of_exec hpe s xL xR heL.pc hent hpre

/-- The execution relation used by a certificate must cover every run
from a valid typed entry. No additional caller assumptions are allowed. -/
def CoversTypedRuns (prof : Profile) (f : Fn) (c : Code) (step : State → State → Prop) : Prop :=
  ∀ (T : TokEnv32) (a : Logic.Val × TokFp32) (s t : State),
    Entry [(f.entry,f.byteSize)] f.entry s →
    (Sig32.spec f.sig T).pre a s →
    Protected c ((Sig32.spec f.sig T).perm a s) →
    Run prof c [(f.entry,f.byteSize)] s t →
    Core.Run step (InD [(f.entry,f.byteSize)]) s t

theorem preAtRight {fL fR : Fn} {T : TokEnv32} {a : Logic.Val × TokFp32} {s : State}
    (hs : fL.sig = fR.sig) (hin : ∀ p ∈ fL.sig.inRegs, regOfTyped p.1 ≠ Reg4.pc)
    (hp : (Sig32.spec fL.sig T).pre a s) : (Sig32.spec fR.sig T).pre a (s.setPc fR.entry) := by
    rw [← hs]
    refine ⟨?_,hp.2⟩
    intro p hm
    simpa [State.reg, State.setPc, hin p hm] using hp.1 p hm


/-- Only register bounds entailed by an unconditional entry capability can be
    imported into a certificate. The byte length must be a positive constant. -/
def entryBound (σ : NoCompiler.Typed.Sig) (t : Tm) : Bool :=
  σ.inRegs.any fun (r,e) => decide (r.val < 15) && σ.entryCaps.any fun c =>
    match c.guard, c.kind with
    | .tt, .bytes b =>
      b.base == e && b.len.terms.isEmpty && decide (0 < b.len.const ∧ b.len.const ≤ 2^32) &&
        t == .bnot (.br .bltu (.lit (BitVec.ofNat 64 (2^32 - b.len.const.toNat))) (.var r.val))
    | _, _ => false

theorem entryBound_sound {σ : NoCompiler.Typed.Sig} {T : TokEnv32} {a : Logic.Val × TokFp32}
    {s : State} {t : Tm} (prof : Profile) (hp : (Sig32.spec σ T).pre a s)
    (h : entryBound σ t = true) : t.B (Gen.entryEnv (M := mach prof) s) = true := by
  obtain ⟨⟨r,e⟩,mem,ok⟩ := List.any_eq_true.mp h
  obtain ⟨hr,cs⟩ := Bool.and_eq_true_iff.mp ok
  have hr : r.val < 15 := of_decide_eq_true hr
  obtain ⟨c,mc,hc⟩ := List.any_eq_true.mp cs
  have valid := hp.2.2.1 c mc
  split at hc <;> try contradiction
  rename_i b guard kind
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨base,len⟩,pos,lim⟩,rfl⟩ := hc
  rw [capValid32_eq,NoCompiler.Typed.CapW.valid,guard,kind] at valid
  obtain ⟨lo,_,hi,_⟩ := valid rfl
  rw [base] at hi lo
  have L : b.len.eval a.1 = b.len.const := by simp [Logic.IExpr.eval,len]
  rw [L] at hi
  have val := hp.1 (r,e) mem
  change ((s.reg (regOfTyped r)).toNat : Int) % 2^32 = e.eval a.1 % 2^32 at val
  rw [Int.emod_eq_of_lt (by omega) (by have := (s.reg (regOfTyped r)).isLt; omega),
      Int.emod_eq_of_lt (by omega) (by omega)] at val
  have hreg : regOfTyped r ≠ Reg4.pc := by
    simp [regOfTyped,Reg4.pc,Fin.ext_iff]; omega
  rw [State.reg,ite_eq_right hreg] at val
  simp [Tm.B,Tm.eval,evalBr,Gen.entryEnv,Gen.regN,mach,regN,hr,show r.val < 32 by omega,
    BitVec.ult,regOfTyped,Nat.mod_eq_of_lt (show r.val < 16 by omega)] at val ⊢
  omega

/-- Reuse the relational check under the original Thumb signature. No
certificate entry assumptions or enlarged private stack are allowed. -/
theorem typedRefinement {prof : Profile} {cL cR : Code} {fL fR : Fn} {X : Cert}
    (hL : fL.check prof cL = true) (hR : fR.check prof cR = true)
    (hnL : fL.callees = []) (hnR : fR.callees = [])
    (hs : fL.sig = fR.sig)
    {stepL stepR : State → State → Prop}
    (hpe : Core.PartialEquiv stepL (InD [(fL.entry,fL.byteSize)])
      stepR (InD [(fR.entry,fR.byteSize)]) (fun s => s) (fun s => s.setPc fR.entry)
      (fun s => s.pc = fL.entry ∧ RelEntry [(fL.entry,fL.byteSize)] [(fR.entry,fR.byteSize)]
        (obsOf X).zone s ∧ Pre prof X s) (obsOf X).Eq)
    (coverL : CoversTypedRuns prof fL cL stepL) (coverR : CoversTypedRuns prof fR cR stepR)
    (bounds : X.pre.all (entryBound fL.sig) = true)
    (hz : (obsOf X).zone ≤ fL.sig.stack)
    (hin : ∀ p ∈ fL.sig.inRegs, regOfTyped p.1 ≠ Reg4.pc)
    (hout : ∀ p ∈ fL.sig.outRegs, regOfTyped p.1 ∈ (obsOf X).outs)
    (T : TokEnv32) (a : Logic.Val × TokFp32) (s : State)
    (heL : Entry [(fL.entry, fL.byteSize)] fL.entry s)
    (heR : Entry [(fR.entry, fR.byteSize)] fR.entry (s.setPc fR.entry))
    (hp : (Sig32.spec fL.sig T).pre a s)
    (hkL : Protected cL ((Sig32.spec fL.sig T).perm a s))
    (hkR : Protected cR ((Sig32.spec fR.sig T).perm a (s.setPc fR.entry)))
    (hfL : fL.sig.isPartial = false := by rfl) (hfR : fR.sig.isPartial = false := by rfl) :
    Core.TotalRefine (Step prof cL ((Sig32.spec fL.sig T).perm a s))
      (Step prof cR ((Sig32.spec fR.sig T).perm a (s.setPc fR.entry)))
      (InD [(fL.entry, fL.byteSize)]) (InD [(fR.entry, fR.byteSize)])
      ((obsOf X).Eq s) s (s.setPc fR.entry) ∧
    (∀ p ∈ fL.sig.outRegs, regOfTyped p.1 ∈ (obsOf X).outs) ∧
    (∃ l r, Core.Run (Step prof cL ((Sig32.spec fL.sig T).perm a s)) (InD [(fL.entry, fL.byteSize)]) s l ∧
      Core.Run (Step prof cR ((Sig32.spec fR.sig T).perm a (s.setPc fR.entry))) (InD [(fR.entry, fR.byteSize)]) (s.setPc fR.entry) r ∧ (obsOf X).Eq s l r) := by
  have hpR := preAtRight (fL := fL) (fR := fR) hs hin hp
  have left := fL.check_sound cL T hL hnL hfL
  have right := fR.check_sound cR T hR hnR hfR
  have hpre : Pre prof X s := fun _ hm =>
    entryBound_sound (a := a) prof hp (List.all_eq_true.mp bounds _ hm)
  have partialAt : PartialEquiv prof cL [(fL.entry,fL.byteSize)] fL.entry
      cR [(fR.entry,fR.byteSize)] fR.entry (fun u => u = s) (obsOf X) := by
    rintro u l r ⟨pc, entry, eq⟩ rl rr
    subst u
    exact hpe s l r ⟨pc,entry,hpre⟩ (coverL T a s l heL hp hkL rl)
      (coverR T a _ r heR hpR hkR rr)
  have pair := equiv_of_meets left right partialAt s a a heL hp hkL heR hpR hkR
    (Nat.le_trans hz hp.2.2.2.2.2) rfl
  have agree := pair.2.2.2
  obtain ⟨l,rl,_⟩ := Core.Exec.run_exists (fun _ _ h => h) (left a s heL hp hkL)
  obtain ⟨r,rr,_⟩ := Core.Exec.run_exists (fun _ _ h => h) (right a _ heR hpR hkR)
  refine ⟨Core.TotalRefine.of_exec (left a s heL hp hkL) (right a _ heR hpR hkR) ?_, hout, l, r, rl, rr,
    agree l r (rl.liftStep (Step.mono (perm32_le_top _))) (rr.liftStep (Step.mono (perm32_le_top _)))⟩
  exact fun l r hl hr => agree l r (hl.liftStep (Step.mono (perm32_le_top _)))
    (hr.liftStep (Step.mono (perm32_le_top _)))

end NoCompiler.ISA.Armv7EM.Rel

namespace NoCompiler.ISA.Armv7EM.Rel
open NoCompiler.ISA.Armv7EM.Typed
open NoCompiler
open NoCompiler.Typed (PointFact)
open NoCompiler.Rel
open NoCompiler.Logic (Constr Val)

/-- The view of a point type of `f`. -/
def tyView (f : Fn) (S : Ty) : PointFact :=
  PointFact.ofTyped 32 (·.val) S.toTy f.regVar (PointFact.parameterFacts f.sig.params f.sig.pre)

private theorem reg4_lt15 {r : Reg4} (hr : r ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) : r.val < 15 := by
  have := r.isLt
  rcases Nat.lt_or_ge r.val 15 with h | h
  · exact h
  · exact absurd (Fin.ext (by simp; omega)) hr

theorem genRegN_reg4 (prof : Profile) (s : State) (r : Reg4) (hr : r ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) :
    NoCompiler.Rel.Gen.regN (M := mach prof) s r.val = (s.reg r).zeroExtend 64 := by
  have h15 : r.val < 15 := reg4_lt15 hr
  have h32 : r.val < 32 := by omega
  simp only [NoCompiler.Rel.Gen.regN, h32, ↓reduceIte]
  exact regN_reg4 s r h15

theorem toNat_zeroExtend32 (x : Word32) : (x.zeroExtend 64).toNat = x.toNat := by
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 64))]

/-- The typed invariant at a state gives the view's content over any entry register map `w`
    agreeing with `E.s0` on non-PC registers and the registers of the state. -/
theorem tyView_holds_of {prof : Profile} {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    {w : Nat → Word}
    (hw : ∀ r : Reg4, r ≠ NoCompiler.ISA.Armv7EM.Reg4.pc → (w r.val).toNat = (E.s0.reg r).toNat)
    (sf : StructFacts f) (hnoPc : ∀ p ∈ S.regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) (hpre : f.sig.pre.holds E.ιp)
    (h : Holds f E S s ι) :
    (tyView f S).Holds w (NoCompiler.Rel.Gen.regN (M := mach prof) s) ι := by
  apply PointFact.ofTyped_holds (read := s.reg) h.regs
    (fun p hp => by rw [genRegN_reg4 prof s p.1 (hnoPc p hp), toNat_zeroExtend32])
    h.facts
  · apply PointFact.parameterFacts_hold hpre
    intro x hx
    rw [h.prot x (List.mem_append_left _ hx)]
    exact entryVal_param (fun v hv => (sf.regVarDisj v hv).1) E.ιp E.s0 hx
  · intro p hp
    have hprot : p.2 ∈ f.protectedVars := List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩)
    rw [h.prot p.2 hprot, entryVal_reg sf.regVarNodup E.ιp E.s0 hp, hw p.1 (sf.noPc p hp)]
    rfl

/-- The typed invariant at a state gives the view's content over the entry registers (`E.s0`)
    and the registers of the state. -/
theorem tyView_holds {prof : Profile} {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (sf : StructFacts f) (hnoPc : ∀ p ∈ S.regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) (hpre : f.sig.pre.holds E.ιp)
    (h : Holds f E S s ι) :
    (tyView f S).Holds (NoCompiler.Rel.Gen.regN (M := mach prof) E.s0) (NoCompiler.Rel.Gen.regN (M := mach prof) s) ι :=
  tyView_holds_of
    (fun r hr => by rw [genRegN_reg4 prof E.s0 r hr, toNat_zeroExtend32])
    sf hnoPc hpre h

/-- The index of the point of `f` at `pc`. -/
def pointAt (f : Fn) (pc : Word) : Option Nat :=
  (List.range f.size).find? fun k => (f.pcOf k).zeroExtend 64 == pc

/-- The view of the type at `pc`, if `pc` is a point of `f`. -/
def viewAt (f : Fn) : Word → Option PointFact :=
  PointFact.atIndex (pointAt f) f.tyAt (tyView f)

theorem viewAt_some {f : Fn} {pc : Word} {V : PointFact} (h : viewAt f pc = some V) :
    ∃ k S, k < f.size ∧ (f.pcOf k).zeroExtend 64 = pc ∧ f.tyAt k = some S ∧ V = tyView f S := by
  obtain ⟨k, S, found, hS, eq⟩ := PointFact.atIndex_some h
  unfold pointAt at found
  exact ⟨k, S, List.mem_range.1 (List.mem_of_find?_eq_some found),
    eq_of_beq (List.find?_some (p := fun k => (f.pcOf k).zeroExtend 64 == pc) found), hS, eq⟩

/-- Every cut's unary facts follow from the types at its points. -/
def uniOkWith (fL fR : Fn) (X : Cert) : Bool :=
  NoCompiler.Rel.Gen.uniOkG (viewAt fL) (viewAt fR) X

/-- The Thumb-2 checker with the cuts' unary facts assumed (`Gen.checkWithU`). -/
def checkU (prof : Profile) (cL : Code) (DL : Dom32) (eL : Addr32) (cR : Code) (DR : Dom32)
    (eR : Addr32) (X : Cert) : Bool :=
  NoCompiler.Rel.Gen.checkWithU (isa prof) (decArithWith (refutesT X.table X.search)) keepRegs
    cL DL (eL.zeroExtend 64) cR DR (eR.zeroExtend 64) X

/-- The same, with the table's refutations checked apart (`TableOk`). -/
def checkUV (prof : Profile) (cL : Code) (DL : Dom32) (eL : Addr32) (cR : Code) (DR : Dom32)
    (eR : Addr32) (X : Cert) : Bool :=
  NoCompiler.Rel.Gen.checkWithU (isa prof) (decArithWith (refutesV X.table)) keepRegs
    cL DL (eL.zeroExtend 64) cR DR (eR.zeroExtend 64) X

/-- The entry condition with the cuts' unary facts holding on the runs. -/
def PreU (prof : Profile) (cL : Code) (DL : Dom32) (cR : Code) (DR : Dom32) (eR : Addr32)
    (X : Cert) (s : State) : Prop :=
  Pre prof X s ∧ NoCompiler.Rel.Gen.UniFromG (M := mach prof) X cL DL cR DR s (s.setPc eR)

private theorem pow32_lt_pow64' : (2 ^ 32 : Nat) < 2 ^ 64 := by decide

theorem checkWithU_sound' {prof : Profile} {dec : Path → Tm → Option Bool} (hdec : DecSound dec)
    {cL cR : Code} {DL DR : Dom32} {eL eR : Addr32} {X : Cert}
    (h : NoCompiler.Rel.Gen.checkWithU (isa prof) dec keepRegs cL DL (eL.zeroExtend 64) cR DR
      (eR.zeroExtend 64) X = true) :
    PartialEquiv prof cL DL eL cR DR eR (PreU prof cL DL cR DR eR X) (obsOf X) := by
  intro s sL sR ⟨hpc, hent, hpre, huni⟩ hrL hrR
  apply final_eq hent.spNoWrap
  have hpc' : (mach prof).pc s = eL.zeroExtend 64 := congrArg (BitVec.zeroExtend 64) hpc
  have hretOk : (mach prof).retOk ((mach prof).reg s (isa prof).ra) := by
    dsimp only [mach, isa, retOk32]
    rw [regN_reg4 s NoCompiler.ISA.Armv7EM.Reg4.lr (by decide)]
    refine ⟨?_, ?_⟩
    · have hlt := (s.reg NoCompiler.ISA.Armv7EM.Reg4.lr).isLt
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans hlt pow32_lt_pow64')]
      exact hent.lrNotExc
    · simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, show (0 : Nat) < 64 by decide,
        decide_true, Bool.true_and, hent.lrThumb]
  have hretL : ¬ (mach prof).inDom DL ((mach prof).retPc ((mach prof).reg s (isa prof).ra)) := by
    intro ⟨_, hmem⟩
    dsimp only [mach, isa] at hmem
    rw [regN_reg4 s NoCompiler.ISA.Armv7EM.Reg4.lr (by decide), returnPc_eq] at hmem
    exact hent.retL hmem
  have hretR : ¬ (mach prof).inDom DR ((mach prof).retPc ((mach prof).reg s (isa prof).ra)) := by
    intro ⟨_, hmem⟩
    dsimp only [mach, isa] at hmem
    rw [regN_reg4 s NoCompiler.ISA.Armv7EM.Reg4.lr (by decide), returnPc_eq] at hmem
    exact hent.retR hmem
  have heR : (mach prof).pcValid (eR.zeroExtend 64) := by
    have := eR.isLt
    simp [mach, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans this pow32_lt_pow64')]
    exact this
  have hset : (mach prof).setPc s (eR.zeroExtend 64) = s.setPc eR := by simp [mach]
  have hrL' : Core.Run ((mach prof).step cL) ((mach prof).inD DL) s sL := by
    rw [← inD_eq_mach prof DL]; exact hrL
  have hrR' : Core.Run ((mach prof).step cR) ((mach prof).inD DR)
      ((mach prof).setPc s (eR.zeroExtend 64)) sR := by
    rw [← inD_eq_mach prof DR, hset]; exact hrR
  exact NoCompiler.Rel.Gen.checkWithU_sound (M := mach prof) (sym_sound prof) hdec h s sL sR
    hpc' hent.live hretL hretR hretOk hpre (hset ▸ huni) hrL' hrR' hent.itClear heR

theorem checkU_sound {prof : Profile} {cL cR : Code} {DL DR : Dom32} {eL eR : Addr32} {X : Cert}
    (h : checkU prof cL DL eL cR DR eR X = true) :
    PartialEquiv prof cL DL eL cR DR eR (PreU prof cL DL cR DR eR X) (obsOf X) :=
  checkWithU_sound' (decArithWith_sound (refutesT_sound X.table X.search)) h

theorem checkUV_sound {prof : Profile} {cL cR : Code} {DL DR : Dom32} {eL eR : Addr32} {X : Cert}
    (h : checkUV prof cL DL eL cR DR eR X = true) (ht : TableOk X.table) :
    PartialEquiv prof cL DL eL cR DR eR (PreU prof cL DL cR DR eR X) (obsOf X) :=
  checkWithU_sound' (decArithWith_sound (refutesV_sound ht)) h

/-! ## Discharging `PointsHold` and `UniFromG` from `NoCompiler.ISA.Armv7EM.Typed.Fn.reach_inv` -/

/-- **The point types hold on the runs (leaf functions).** Every live state a run from a typed
    entry reaches at point `k` satisfies the type at `k`. -/
theorem reach_at {prof : Profile} {f : Fn} {c : Code} {D : Dom32}
    (h : f.check prof c = true) (hleaf : f.callees = [])
    (hD : Machine.Dom.sub [(f.entry, f.byteSize)] D)
    {T : TokEnv32} {ιp : Val} {F : TokFp32} {s0 u : State}
    (he : Entry D f.entry s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig T ιp F s0)
    (hprot : Protected c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig T).perm (ιp, F) s0))
    (hs : Core.Steps (Step prof c NoCompiler.ISA.Armv7EM.Perm32.top) (InD D) s0 u)
    (hlive : u.halted = false) {k : Nat} (hk : k < f.size) (hpc : u.pc = f.pcOf k) :
    ∃ S ι, f.tyAt k = some S ∧ Holds f ⟨T, ιp, F, s0⟩ S u ι := by
  have hst : f.structOk = true := by
    unfold Fn.check at h; simp only [Bool.and_eq_true] at h; exact h.1.1
  have sf := structOk_spec hst
  have hin : InD D u := ⟨hD _ (hpc ▸ pcOf_mem sf hk), hlive⟩
  obtain ⟨⟨k', ι⟩, hk', hpc', S, hS, hH⟩ := Fn.reach_inv h hleaf hD he hpre hprot hs hin
  have hkEq : k' = k := by
    have hidx : f.indexOfPc (f.pcOf k') = f.indexOfPc (f.pcOf k) := by
      rw [← hpc', hpc]
    rw [Fn.indexOfPc_pcOf sf hk', Fn.indexOfPc_pcOf sf hk] at hidx
    exact Option.some.inj hidx
  subst hkEq
  exact ⟨S, ι, hS, hH⟩

/-- The views of a checked leaf function hold on its runs (`NoCompiler.Rel.Gen.PointsHold`). -/
theorem points_of_typed {prof : Profile} {f : Fn} {c : Code} {D : Dom32}
    (h : f.check prof c = true) (hleaf : f.callees = [])
    (hD : Machine.Dom.sub [(f.entry, f.byteSize)] D)
    {T : TokEnv32} {ιp : Val} {F : TokFp32} {s0 : State}
    (he : Entry D f.entry s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig T ιp F s0)
    (hprot : Protected c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig T).perm (ιp, F) s0))
    {w : Nat → Word}
    (hw : ∀ r : Reg4, r ≠ NoCompiler.ISA.Armv7EM.Reg4.pc → (w r.val).toNat = (s0.reg r).toNat) :
    NoCompiler.Rel.Gen.PointsHold (M := mach prof) (viewAt f) c D s0 w := by
  have hst : f.structOk = true := by
    unfold Fn.check at h; simp only [Bool.and_eq_true] at h; exact h.1.1
  have sf := structOk_spec hst
  intro u hs hlive V hv
  obtain ⟨k, S, hk, hpk, hS, rfl⟩ := viewAt_some hv
  have hs' : Core.Steps (Step prof c NoCompiler.ISA.Armv7EM.Perm32.top) (InD D) s0 u := by
    rw [inD_eq_mach prof D]; exact hs
  have hpc : u.pc = f.pcOf k := (zeroExtend_inj32 hpk).symm
  obtain ⟨S', ι, hS', hH⟩ := reach_at h hleaf hD he hpre hprot hs' hlive hk hpc
  rw [hS] at hS'; cases hS'
  have hnoPc : ∀ p ∈ S.regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc := sf.tysNoPc (k, S) (lookup_mem hS)
  exact ⟨ι, tyView_holds_of hw sf hnoPc hpre.2.1 hH⟩

/-- **The cuts' unary facts from two checked leaf functions** (`NoCompiler.Rel.Gen.UniFromG`),
    discharging the cut-fact premise of `checkU_sound` / `checkUV_sound`. -/
theorem uniFrom_of_typed {prof : Profile} {fL fR : Fn} {cL cR : Code} {DL DR : Dom32} {X : Cert}
    (hL : fL.check prof cL = true) (hR : fR.check prof cR = true)
    (hnL : fL.callees = []) (hnR : fR.callees = [])
    (hDL : Machine.Dom.sub [(fL.entry, fL.byteSize)] DL)
    (hDR : Machine.Dom.sub [(fR.entry, fR.byteSize)] DR)
    (hu : uniOkWith fL fR X = true)
    {TL TR : TokEnv32} {s : State} {a b : Val × TokFp32}
    (heL : Entry DL fL.entry s) (hpL : (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec fL.sig TL).pre a s)
    (hkL : Protected cL ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec fL.sig TL).perm a s))
    (heR : Entry DR fR.entry (s.setPc fR.entry))
    (hpR : (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec fR.sig TR).pre b (s.setPc fR.entry))
    (hkR : Protected cR ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec fR.sig TR).perm b (s.setPc fR.entry))) :
    NoCompiler.Rel.Gen.UniFromG (M := mach prof) X cL DL cR DR s (s.setPc fR.entry) :=
  NoCompiler.Rel.Gen.uniFromG_of_points
    (points_of_typed hL hnL hDL heL hpL hkL
      (fun r hr => by
        rw [show (mach prof).reg s r.val = (s.reg r).zeroExtend 64 from regN_reg4 s r (reg4_lt15 hr),
          toNat_zeroExtend32]))
    (points_of_typed hR hnR hDR heR hpR hkR
      (fun r hr => by
        rw [show (mach prof).reg s r.val = (s.reg r).zeroExtend 64 from regN_reg4 s r (reg4_lt15 hr),
          toNat_zeroExtend32]
        simp [State.setPc, State.reg, hr]))
    hu

/-- **Total equivalence with the cuts' unary facts discharged from the typed leaf functions.**
    Combines `Fn.check_sound` on both sides with `checkU_sound` / `checkUV_sound` via
    `equiv_of_meets` and `uniFrom_of_typed`, eliminating the `NoCompiler.Rel.Gen.UniFromG` assumption from
    `PreU`. -/
theorem equiv_of_sigU {prof : Profile} {cL cR : Code} {fL fR : Fn} {TL TR : TokEnv32} {X : Cert}
    (hL : fL.check prof cL = true) (hR : fR.check prof cR = true)
    (hnL : fL.callees = []) (hnR : fR.callees = [])
    (hpe : PartialEquiv prof cL [(fL.entry, fL.byteSize)] fL.entry
      cR [(fR.entry, fR.byteSize)] fR.entry
      (PreU prof cL [(fL.entry, fL.byteSize)] cR [(fR.entry, fR.byteSize)] fR.entry X) (obsOf X))
    (huni : uniOkWith fL fR X = true)
    (s : State) (a b : Val × TokFp32)
    (heL : Entry [(fL.entry, fL.byteSize)] fL.entry s) (hpL : (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec fL.sig TL).pre a s)
    (hkL : Protected cL ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec fL.sig TL).perm a s))
    (heR : Entry [(fR.entry, fR.byteSize)] fR.entry (s.setPc fR.entry))
    (hpR : (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec fR.sig TR).pre b (s.setPc fR.entry))
    (hkR : Protected cR ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec fR.sig TR).perm b (s.setPc fR.entry)))
    (hsp : (obsOf X).zone ≤ (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat)
    (hpre : Pre prof X s)
    (hfL : fL.sig.isPartial = false := by rfl) (hfR : fR.sig.isPartial = false := by rfl) :
    (∃ sL sR, Run prof cL [(fL.entry, fL.byteSize)] s sL ∧
      Run prof cR [(fR.entry, fR.byteSize)] (s.setPc fR.entry) sR) ∧
    (∀ sL, Run prof cL [(fL.entry, fL.byteSize)] s sL → (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec fL.sig TL).Done a s sL) ∧
    (∀ sR, Run prof cR [(fR.entry, fR.byteSize)] (s.setPc fR.entry) sR →
      (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec fR.sig TR).Done b (s.setPc fR.entry) sR) ∧
    (∀ sL sR, Run prof cL [(fL.entry, fL.byteSize)] s sL →
      Run prof cR [(fR.entry, fR.byteSize)] (s.setPc fR.entry) sR → (obsOf X).Eq s sL sR) :=
  equiv_of_meets (Fn.check_sound fL cL TL hL hnL hfL) (Fn.check_sound fR cR TR hR hnR hfR) hpe s a b
    heL hpL hkL heR hpR hkR hsp
    ⟨hpre, uniFrom_of_typed hL hR hnL hnR (fun _ hm => hm) (fun _ hm => hm) huni
      heL hpL hkL heR hpR hkR⟩

/-! ## Call-crossing point invariants for linked programs (`Prog.frameTable`) -/

/-- Find the linked function whose mixed-width code extent contains `pc` (zero-extended 32-bit). -/
def linkedOwner (fs : List Fn) (pc : Word) : Option Fn :=
  if pc.toNat < 2 ^ 32 then
    fs.find? fun f => Machine.Dom.mem [(f.entry, f.byteSize)] (BitVec.ofNat 32 pc.toNat)
  else none

theorem linkedOwner_spec {fs : List Fn} {pc : Word} {f : Fn}
    (lookup : linkedOwner fs pc = some f) :
    pc.toNat < 2 ^ 32 ∧ f ∈ fs ∧
      Machine.Dom.mem [(f.entry, f.byteSize)] (BitVec.ofNat 32 pc.toNat) := by
  unfold linkedOwner at lookup
  split at lookup
  · rename_i hlt
    exact ⟨hlt, List.mem_of_find?_eq_some lookup,
      List.find?_some
        (p := fun g : Fn => Machine.Dom.mem [(g.entry, g.byteSize)] (BitVec.ofNat 32 pc.toNat))
        lookup⟩
  · cases lookup

theorem linkedOwner_agrees {fs : List Fn} {pc : Word} {f g : Fn}
    (lookup : linkedOwner fs pc = some g) (member : f ∈ fs)
    (inside : Machine.Dom.mem [(f.entry, f.byteSize)] (BitVec.ofNat 32 pc.toNat))
    (disjoint : ∀ a ∈ fs, ∀ b ∈ fs, a ≠ b → ∀ p,
      Machine.Dom.mem [(a.entry, a.byteSize)] p →
      ¬ Machine.Dom.mem [(b.entry, b.byteSize)] p) : f = g := by
  obtain ⟨_, found, covers⟩ := linkedOwner_spec lookup
  by_cases equal : f = g
  · exact equal
  · exact False.elim (disjoint f member g found equal _ inside covers)

/-- Linked views keep point facts (and register/parameter facts) while omitting bindings to
    the root activation's entry registers (since callees have their own entry states). -/
def linkedViewAt (owner : Word → Option Fn) (pc : Word) : Option PointFact :=
  PointFact.linkedView owner viewAt pc

/-- Project the active checked point of a linked execution to `NoCompiler.Rel.Gen.PointsHold`.
    The owner table must agree with the active frame wherever it provides a view. -/
theorem points_of_linked {prof : Profile} {c : Code} {D : Dom32} {T : TokEnv32} {s0 : State}
    {owner : Word → Option Fn} {w : Nat → Word}
    (active : ∀ u, Core.Steps (Step prof c NoCompiler.ISA.Armv7EM.Perm32.top) (InD D) s0 u →
      u.halted = false → ∀ f, owner (u.pc.zeroExtend 64) = some f →
        ∃ frame : PointFrame, frame.fn = f ∧ frame.atPoint T u ∧
          f.structOk = true ∧ NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig T frame.parameters frame.loans frame.entryState) :
    NoCompiler.Rel.Gen.PointsHold (M := mach prof) (linkedViewAt owner) c D s0 w := by
  intro u steps live V hv
  change linkedViewAt owner (u.pc.zeroExtend 64) = some V at hv
  obtain ⟨f, original, ho, hview, rfl⟩ := PointFact.linkedView_some hv
  have steps' : Core.Steps (Step prof c NoCompiler.ISA.Armv7EM.Perm32.top) (InD D) s0 u := by
    rw [inD_eq_mach prof D]; exact steps
  obtain ⟨frame, hf, atPoint, checked, pre⟩ := active u steps' live f ho
  subst f
  obtain ⟨k, S, hk, hpk, hS, rfl⟩ := viewAt_some hview
  obtain ⟨⟨j, ι⟩, hj, hpj, S', hS', holds⟩ := atPoint
  have sf := structOk_spec checked
  have hpc : u.pc = frame.fn.pcOf k := (zeroExtend_inj32 hpk).symm
  have heq : j = k := by
    have hidx : frame.fn.indexOfPc (frame.fn.pcOf j) = frame.fn.indexOfPc (frame.fn.pcOf k) := by
      rw [← hpj, hpc]
    rw [Fn.indexOfPc_pcOf sf hj, Fn.indexOfPc_pcOf sf hk] at hidx
    exact Option.some.inj hidx
  subst j
  rw [hS] at hS'
  cases hS'
  have hnoPc : ∀ p ∈ S.regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc := sf.tysNoPc (k, S) (lookup_mem hS)
  have h := tyView_holds (prof := prof) sf hnoPc pre.2.1 holds
  exact ⟨ι, h.withoutEntry⟩

/-- The linked prefix and owner certificates discharge `NoCompiler.Rel.Gen.PointsHold`. -/
theorem points_of_linked_dispatch {prof : Profile} {f : Fn} {c : Code} {D : Dom32} {T : TokEnv32}
    {ιp : Val} {F : TokFp32} {s0 : State} {owner : Word → Option Fn} {w : Nat → Word}
    {suspended : PointFrame → List PointFrame → Prop}
    {resume : PointFrame → PointFrame → State → Prop}
    (checked : f.check prof c = true) (entry : Entry D f.entry s0)
    (pre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig T ιp F s0)
    (initial : suspended ⟨f, s0, ιp, F, D⟩ [])
    (dispatch : ∀ {a stack s t}, InD D s → Step prof c NoCompiler.ISA.Armv7EM.Perm32.top s t →
      a.atPoint T s → suspended a stack → InD D t →
      ∃ b next, NoCompiler.Core.FrameMove resume a t stack b next ∧ b.atPoint T t ∧ suspended b next)
    (inDomain : ∀ {pc : Addr32} {g}, owner (pc.zeroExtend 64) = some g → D.mem pc)
    (agrees : ∀ {a stack u g}, a.atPoint T u → suspended a stack →
      owner (u.pc.zeroExtend 64) = some g →
      a.fn = g ∧ g.structOk = true ∧ NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre g.sig T a.parameters a.loans a.entryState) :
    NoCompiler.Rel.Gen.PointsHold (M := mach prof) (linkedViewAt owner) c D s0 w := by
  apply points_of_linked (T := T)
  intro u steps live g lookup
  obtain ⟨frame, stack, point, pending⟩ :=
    reach_linked_points checked entry pre initial dispatch steps ⟨inDomain lookup, live⟩
  obtain ⟨hf, hc, hp⟩ := agrees point pending lookup
  exact ⟨frame, hf, point, hc, hp⟩

/-- A disjoint linked function table supplies owner agreement for `NoCompiler.Rel.Gen.PointsHold`. -/
theorem points_of_linked_table {prof : Profile} {f : Fn} {c : Code} {D : Dom32} {T : TokEnv32}
    {ιp : Val} {F : TokFp32} {s0 : State} {fs : List Fn} {w : Nat → Word}
    {suspended : PointFrame → List PointFrame → Prop}
    {resume : PointFrame → PointFrame → State → Prop}
    (checked : f.check prof c = true) (entry : Entry D f.entry s0)
    (pre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig T ιp F s0)
    (initial : suspended ⟨f, s0, ιp, F, D⟩ [])
    (dispatch : ∀ {a stack s t}, InD D s → Step prof c NoCompiler.ISA.Armv7EM.Perm32.top s t →
      a.atPoint T s → suspended a stack → InD D t →
      ∃ b next, NoCompiler.Core.FrameMove resume a t stack b next ∧ b.atPoint T t ∧ suspended b next)
    (covers : ∀ g ∈ fs, Machine.Dom.sub [(g.entry, g.byteSize)] D)
    (disjoint : ∀ a ∈ fs, ∀ b ∈ fs, a ≠ b → ∀ p,
      Machine.Dom.mem [(a.entry, a.byteSize)] p →
      ¬ Machine.Dom.mem [(b.entry, b.byteSize)] p)
    (valid : ∀ {a stack}, suspended a stack → a.fn ∈ fs ∧ a.fn.structOk = true ∧
      NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre a.fn.sig T a.parameters a.loans a.entryState) :
    NoCompiler.Rel.Gen.PointsHold (M := mach prof) (linkedViewAt (linkedOwner fs)) c D s0 w := by
  have hofNat : ∀ pc : Addr32, BitVec.ofNat 32 (pc.zeroExtend 64).toNat = pc := fun pc => by
    rw [toNat_zeroExtend32]; exact BitVec.eq_of_toNat_eq (by simp)
  apply points_of_linked_dispatch checked entry pre initial dispatch
  · intro pc g lookup
    obtain ⟨_, member, inside⟩ := linkedOwner_spec lookup
    rw [hofNat] at inside
    exact covers g member pc inside
  · intro a stack u g point pending lookup
    obtain ⟨member, structureOk, pre⟩ := valid pending
    obtain ⟨_, hk, hpc, _⟩ := point
    have inside : Machine.Dom.mem [(a.fn.entry, a.fn.byteSize)]
        (BitVec.ofNat 32 (u.pc.zeroExtend 64).toNat) := by
      rw [hofNat, hpc]
      exact pcOf_mem (structOk_spec structureOk) hk
    have h := linkedOwner_agrees lookup member inside disjoint
    subst g
    exact ⟨rfl, structureOk, pre⟩

/-- A checked linked table discharges `NoCompiler.Rel.Gen.PointsHold` for a non-leaf root. -/
theorem points_of_checked_table {prof : Profile} {f : Fn} {c : Code} {D : Dom32} {T : TokEnv32}
    {ιp : Val} {F : TokFp32} {s0 : State} {table : List (Fn × Dom32)} {w : Nat → Word}
    (member : (f, D) ∈ table) (entry : Entry D f.entry s0)
    (pre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig T ιp F s0)
    (prot : Protected c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig T).perm (ιp, F) s0))
    (bodies : ∀ g d, (g, d) ∈ table → g.check prof c = true)
    (doms : ∀ g d, (g, d) ∈ table → Machine.Dom.sub [(g.entry, g.byteSize)] d)
    (links : ∀ g d, (g, d) ∈ table → g.CalleesWith prof c d T (linkedTarget table))
    (covers : ∀ g ∈ table.map Prod.fst, Machine.Dom.sub [(g.entry, g.byteSize)] D)
    (disjoint : ∀ a ∈ table.map Prod.fst, ∀ b ∈ table.map Prod.fst, a ≠ b → ∀ pc,
      Machine.Dom.mem [(a.entry, a.byteSize)] pc →
      ¬ Machine.Dom.mem [(b.entry, b.byteSize)] pc) :
    NoCompiler.Rel.Gen.PointsHold (M := mach prof) (linkedViewAt (linkedOwner (table.map Prod.fst))) c D s0 w := by
  apply points_of_linked_table
    (suspended := fun a stack => a.Ready T c table ∧ PointStack T c table D a stack)
    (resume := fun _ caller u => caller.atPoint T u) (bodies f D member) entry pre
  · exact ⟨⟨member, entry, pre, prot⟩, .root fun _ h => h.1⟩
  · intro a stack u v _ step point pending inside
    exact checkedStackStep bodies doms links point step inside pending.1 pending.2
  · exact covers
  · exact disjoint
  · intro a stack pending
    have checked := bodies _ _ pending.1.member
    unfold Fn.check at checked
    simp only [Bool.and_eq_true] at checked
    exact ⟨List.mem_map.2 ⟨_, pending.1.member, rfl⟩, checked.1.1, pending.1.pre⟩

/-- The closed program checker supplies the bodies, domains, and linked call transitions for
    `NoCompiler.Rel.Gen.PointsHold` across calls and returns. -/
theorem points_of_closed_program {prof : Profile} {f : Fn} {c : Code} {D : Dom32} {T : TokEnv32}
    {ιp : Val} {F : TokFp32} {s0 : State} {fs : List Fn} {w : Nat → Word}
    (checked : Prog.check prof c [] fs = true)
    (member : (f, D) ∈ Prog.frameTable [] fs) (entry : Entry D f.entry s0)
    (pre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig T ιp F s0)
    (prot : Protected c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig T).perm (ιp, F) s0))
    (covers : ∀ g ∈ (Prog.frameTable [] fs).map Prod.fst, Machine.Dom.sub [(g.entry, g.byteSize)] D)
    (disjoint : ∀ a ∈ (Prog.frameTable [] fs).map Prod.fst,
      ∀ b ∈ (Prog.frameTable [] fs).map Prod.fst, a ≠ b → ∀ pc,
      Machine.Dom.mem [(a.entry, a.byteSize)] pc →
      ¬ Machine.Dom.mem [(b.entry, b.byteSize)] pc) :
    NoCompiler.Rel.Gen.PointsHold (M := mach prof)
      (linkedViewAt (linkedOwner ((Prog.frameTable [] fs).map Prod.fst))) c D s0 w := by
  obtain ⟨bodies, doms, links⟩ := Prog.closed_frameTable_sound (T := T) checked
  exact points_of_checked_table member entry pre prot bodies doms links covers disjoint

/-- Discharge `NoCompiler.Rel.Gen.UniFromG` for two checked closed multi-function programs. -/
theorem uniFrom_of_closed_program {prof : Profile} {fL fR : Fn} {cL cR : Code}
    {DL DR : Dom32} {fsL fsR : List Fn} {X : Cert}
    (checkedL : Prog.check prof cL [] fsL = true)
    (checkedR : Prog.check prof cR [] fsR = true)
    (memL : (fL, DL) ∈ Prog.frameTable [] fsL)
    (memR : (fR, DR) ∈ Prog.frameTable [] fsR)
    (coversL : ∀ g ∈ (Prog.frameTable [] fsL).map Prod.fst, Machine.Dom.sub [(g.entry, g.byteSize)] DL)
    (coversR : ∀ g ∈ (Prog.frameTable [] fsR).map Prod.fst, Machine.Dom.sub [(g.entry, g.byteSize)] DR)
    (disjointL : ∀ a ∈ (Prog.frameTable [] fsL).map Prod.fst,
      ∀ b ∈ (Prog.frameTable [] fsL).map Prod.fst, a ≠ b → ∀ pc,
      Machine.Dom.mem [(a.entry, a.byteSize)] pc →
      ¬ Machine.Dom.mem [(b.entry, b.byteSize)] pc)
    (disjointR : ∀ a ∈ (Prog.frameTable [] fsR).map Prod.fst,
      ∀ b ∈ (Prog.frameTable [] fsR).map Prod.fst, a ≠ b → ∀ pc,
      Machine.Dom.mem [(a.entry, a.byteSize)] pc →
      ¬ Machine.Dom.mem [(b.entry, b.byteSize)] pc)
    (hu : NoCompiler.Rel.Gen.uniOkG
      (linkedViewAt (linkedOwner ((Prog.frameTable [] fsL).map Prod.fst)))
      (linkedViewAt (linkedOwner ((Prog.frameTable [] fsR).map Prod.fst))) X = true)
    {TL TR : TokEnv32} {s : State} {a b : Val × TokFp32}
    (heL : Entry DL fL.entry s) (hpL : (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec fL.sig TL).pre a s)
    (hkL : Protected cL ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec fL.sig TL).perm a s))
    (heR : Entry DR fR.entry (s.setPc fR.entry))
    (hpR : (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec fR.sig TR).pre b (s.setPc fR.entry))
    (hkR : Protected cR ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec fR.sig TR).perm b (s.setPc fR.entry))) :
    NoCompiler.Rel.Gen.UniFromG (M := mach prof) X cL DL cR DR s (s.setPc fR.entry) :=
  NoCompiler.Rel.Gen.uniFromG_of_points
    (points_of_closed_program checkedL memL heL hpL hkL coversL disjointL)
    (points_of_closed_program checkedR memR heR hpR hkR coversR disjointR)
    hu

end NoCompiler.ISA.Armv7EM.Rel

namespace NoCompiler.ISA.Armv7EM.Rel

theorem loadedRun {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {s t : State}
    (protectedCode : Protected c P) (loaded : c.Loaded s.mem)
    (trace : Core.Run (Step prof c P) (InD D) s t) :
    Core.Run (HwStep prof) (InD D) s t := by
  induction trace with
  | done out => exact .done out
  | step inside step _ ih =>
    exact .step inside (Step.toHw loaded step) (ih (Loaded.of_step loaded protectedCode step))

private theorem hardwareDet {prof : Profile} {s a b : State}
    (l : HwStep prof s a) (r : HwStep prof s b) : a = b := by
  cases l with
  | exec _ fetch decode act =>
    cases r with
    | exec _ fetch' decode' act' =>
      rw [fetch] at fetch'
      cases fetch'
      rw [decode] at decode'
      cases decode'
      rw [act] at act'
      cases act'
      rfl

/-- The same observations on actual instruction fetches, using the checked
    permission at each step to keep the executable image intact. -/
theorem hardwareRefinement {prof : Profile} {cl cr : Code} {pl pr : Perm32}
    {dl dr : Dom32} {s u : State} {obs : State → State → Prop}
    (hl : Protected cl pl) (hr : Protected cr pr) (ll : cl.Loaded s.mem) (lr : cr.Loaded u.mem)
    (runs : ∃ a b, Core.Run (Step prof cl pl) (InD dl) s a ∧
      Core.Run (Step prof cr pr) (InD dr) u b ∧ obs a b) :
    Core.TotalRefine (HwStep prof) (HwStep prof) (InD dl) (InD dr) obs s u := by
  obtain ⟨a,b,left,right,equal⟩ := runs
  exact Core.TotalRefine.of_matched_runs (fun _ _ _ _ => hardwareDet)
    (fun _ _ _ _ => hardwareDet) (loadedRun hl ll left) (loadedRun hr lr right) equal

end NoCompiler.ISA.Armv7EM.Rel
