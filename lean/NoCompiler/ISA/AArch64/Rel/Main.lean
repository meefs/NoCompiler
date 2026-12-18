import NoCompiler.ISA.AArch64.Rel.VecStructure
import NoCompiler.Rel.Symbolic.Jump
import NoCompiler.Rel.Replacement.Checker.RelatedEntries
import NoCompiler.ISA.AArch64.Rel.Spec
import NoCompiler.ISA.AArch64.Typed.Sem
import NoCompiler.ISA.AArch64.Ext.Lemmas
import NoCompiler.ISA.AArch64.Rel.VecCut

/-!
# The AArch64 relational theorems

* `sym_sound`: the AArch64 symbolic step represents `NoCompiler.ISA.AArch64.Step c Perm.top` (`Gen.Sym`).
* `check_sound`: an accepted certificate proves `NoCompiler.ISA.AArch64.Rel.PartialEquiv` (A64/Rel/Spec.lean).
* `equiv_of_meets`: with both functions' `NoCompiler.ISA.AArch64.Typed.Meets`, total equivalence.
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.ISA.AArch64.Typed
open NoCompiler.Rel Arm64

/-- Additional symbolic rules for interleaved transfers and jump tables. -/
def extraStep (p : Word) (i : Arm64.Instr) (σ : Side) : Res :=
  match i with
  | .simdLdStMulti load q size n rn post rm vt => structureT p σ load q size n rn post rm vt
  | .br rn =>
    match jumpCases (rd64 σ rn) σ with
    | some bs => .cases bs
    | none => .stuck
  | _ => .stuck

theorem extraStep_sound {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) (i : Arm64.Instr)
    {p : Word} (pc : s.pc = p) (live : (exec i s).status = .Running) :
    Gen.Covers mach 30 ρ (exec i s) (extraStep p i σ) := by
  cases i
  case simdLdStMulti => exact structureT_sound h _ _ _ _ _ _ _ _ _ pc live
  case br rn =>
    have hx : exec (.br rn) s = s.setPC (s.readReg64 rn) := by
      simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc]
    simp only [extraStep]
    cases hj : jumpCases (rd64 σ rn) σ with
    | none => trivial
    | some bs =>
      obtain ⟨b, hb, hc, he⟩ := jumpCases_sound ρ hj
      refine ⟨b, hb, hc, ?_⟩
      rw [he, hx, ← rd64_W h rn]
      exact rep_setPC h _
  all_goals trivial

/-- Fetch the AArch64 instruction and run its shared symbolic lowering. -/
def sym (c : Code) (ld : LdOp → Tm → Tm → Tm) (pc : Word) (σ : Side) : Res :=
  match instrAt c pc with
  | some i =>
    match symViaLowering ld (.inl i) σ with
    | .stuck => extraStep pc i σ
    | r => r
  | none =>
    match extAt c pc with
    | some i => symViaLowering ld (.inr i) σ
    | none => .dead

/-- A 64-bit half of a vector register (slot `vS j 0` or `vS j 1`) in the 64-bit layout: the
    word a cut may bind (`vxw`). -/
def xget (regs : Nat → Tm) (r : Nat) : Bool :=
  decide (64 ≤ r ∧ (r - 64) / 17 < 32 ∧ 1 ≤ (r - 64) % 17 ∧ (r - 64) % 17 ≤ 2) &&
    esOf (regs (vL ((r - 64) / 17))) == 64

def isa : NoCompiler.Rel.Gen.Isa :=
  { inDom := fun D p => decide (D.mem p), sym, ra := 30, sp := 31, xget, atCut }

/-- Ordinary AArch64 execution is represented by the exact shared lowering. -/
theorem sym_sound : NoCompiler.Rel.Gen.Sym mach isa where
  ra_lt := by decide
  sp_lt := by decide
  inDom_iff := fun _ _ => decide_eq_true_iff
  cutOk_sound := fun _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩
  calls_ok h := by simp [isa] at h
  xget_sound := by
    intro ρ σ s r hr hg
    simp only [isa, xget, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
    obtain ⟨⟨h1, h2, h3, h4⟩, he⟩ := hg
    have hv := hr.2.2.2.2.2 ((r - 64) / 17) h2 ((r - 64) % 17 - 1) (by rw [he]; omega)
    rw [he, show vS ((r - 64) / 17) ((r - 64) % 17 - 1) = r by unfold vS; omega] at hv
    show _ = vxw s r
    rw [hv]; unfold vxw; rw [if_pos ⟨h1, h2, h3, h4⟩]
  atCut_sound := by
    intro ρ σ s hr
    show Gen.Rep mach 30 ρ (atCut σ) s
    unfold atCut
    split
    · exact hr
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hr
      exact ⟨h1, h2, fun r hr' => by
          rw [h3 r hr']; simp only [Gen.get, vcutRegs_low (show r < 64 by omega)],
        fun k hk => by
          simp only [Gen.get, vcutRegs_low (show 32 + k < 64 by change k < 7 at hk; omega)]
          exact h4 k hk, h5, atCut_vrep h6⟩
  sound := by
    intro c ld ρ σ s s' p hld hr hp _ hu step
    have hpc : s.pc = p := Rep.pcEq hr hp
    cases step with
    | @exec i hrun hi _ hrun' =>
      show Cov ρ (exec i s) (sym c ld p σ)
      unfold sym
      rw [← hpc, hi, hpc]
      have hlow : Cov ρ (exec i s) (symViaLowering ld (.inl i) σ) := symViaLowering_sound hld hu hr (by
        change NoCompiler.ISA.AArch64.Lowering.execute i s = some (exec i s)
        simp [NoCompiler.ISA.AArch64.Lowering.execute, hrun, hrun'])
      show Cov ρ (exec i s)
        (match symViaLowering ld (.inl i) σ with | .stuck => extraStep p i σ | r => r)
      generalize symViaLowering ld (.inl i) σ = R at hlow ⊢
      cases R <;> first | exact extraStep_sound hr i hpc hrun' | exact hlow
    | @ext i hrun hi _ _ =>
      show Cov ρ (NoCompiler.ISA.AArch64.Ext.exec i s) (sym c ld p σ)
      unfold sym
      rw [← hpc, instrAt_none_of_extAt hi, hi]
      exact symViaLowering_sound hld hu hr (by
        change NoCompiler.ISA.AArch64.Lowering.executeExt i s = some (NoCompiler.ISA.AArch64.Ext.exec i s)
        simp [NoCompiler.ISA.AArch64.Lowering.executeExt, hrun])
    | @svc _ _ hi _ _ =>
      show Cov ρ _ (sym c ld p σ)
      unfold sym
      rw [← hpc, hi]
      exact trivial

/-! ## The checker -/

/-- The AArch64 relational checker: the generic one with the AArch64 symbolic step, conditions
    decided by the path and Presburger arithmetic, and AAPCS64's callee-saved registers compared
    at the return. -/
def check (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert) : Bool :=
  NoCompiler.Rel.Gen.checkWith isa (decArithWith (refutesT X.table X.search)) preservedRegs cL DL eL cR DR eR X

/-- The same, with the table's refutations checked apart (`TableOk`). -/
def checkV (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert) : Bool :=
  NoCompiler.Rel.Gen.checkWith isa (decArithWith (refutesV X.table)) preservedRegs cL DL eL cR DR eR X

/-- The certificate's entry facts on an AArch64 entry state (`var r` is register `r`, x0..x30
    and sp, `mvar 0` the memory). -/
def Pre (X : Cert) (s : Arm64.State) : Prop := NoCompiler.Rel.Gen.Pre (M := mach) X s

def obsOf (X : Cert) : Obs := ⟨X.outs, X.zone⟩

theorem regN_reg (s : Arm64.State) (r : NoCompiler.Reg) : regN s r.val = NoCompiler.ISA.AArch64.reg s r := by
  simp [regN, r.isLt]

theorem final_eq {X : Cert} {s sL sR : Arm64.State}
    (h : NoCompiler.Rel.Gen.Final (M := mach) preservedRegs isa X.outs X.zone s sL sR) :
    (obsOf X).Eq s sL sR := by
  obtain ⟨hpc, hL, hR, hregs, hmem, _⟩ := h
  refine ⟨hpc, hL.trans hR.symm, fun r hr => ?_, fun x hx => ?_⟩
  · have := hregs r hr
    simp only [mach, regN_reg] at this
    exact this
  · have e : zoneRegion (mach.reg s isa.sp) X.zone = Spec.stackRegion s X.zone := by
      have e : regN s isa.sp = reg s Reg.sp := regN_reg s Reg.sp
      simp only [zoneRegion, Spec.stackRegion, mach, e]
    exact hmem x (by rw [e]; exact hx)

theorem checkWith_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {cL cR : Code}
    {DL DR : Dom} {eL eR : Word} {X : Cert}
    (h : NoCompiler.Rel.Gen.checkWith isa dec preservedRegs cL DL eL cR DR eR X = true) :
    PartialEquiv cL DL eL cR DR eR (Pre X) (obsOf X) := by
  intro s sL sR ⟨hpc, hent, hpre⟩ hrL hrR
  apply final_eq
  have e : mach.reg s isa.ra = reg s NoCompiler.ISA.AArch64.Reg.x30 := regN_reg s NoCompiler.ISA.AArch64.Reg.x30
  exact NoCompiler.Rel.Gen.checkWith_sound (M := mach) sym_sound hdec h s sL sR hpc hent.live
    (e ▸ hent.retL) (e ▸ hent.retR) (e ▸ hent.retAligned) hpre hrL hrR trivial trivial

/-- **Soundness**: an accepted certificate proves partial equivalence on the entry states where
    its entry facts hold. -/
theorem check_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    (h : check cL DL eL cR DR eR X = true) : PartialEquiv cL DL eL cR DR eR (Pre X) (obsOf X) :=
  checkWith_sound (decArithWith_sound (refutesT_sound X.table X.search)) h

theorem check_sound_fromEntries {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    (checked : check cL DL eL cR DR eR X = true)
    {s t l r : Arm64.State} {ρ : Env}
    (ctx : NoCompiler.Rel.Gen.Ctx (M := mach) isa ρ s DL DR X.entryMemR (NoCompiler.ISA.AArch64.mem t))
    (left : NoCompiler.Rel.Gen.Rep mach isa.ra ρ (entrySide eL) s)
    (right : NoCompiler.Rel.Gen.Rep mach isa.ra ρ (X.rightEntry eR) t)
    (pre : (factsPath X.pre).Holds ρ)
    (runL : Run cL DL s l) (runR : Run cR DR t r) :
    NoCompiler.Rel.Gen.FinalFrom (M := mach) preservedRegs isa X.outs X.zone s l r (NoCompiler.ISA.AArch64.mem t) :=
  NoCompiler.Rel.Gen.checkWith_sound_fromEntries (M := mach) sym_sound
    (decLem_sound (decArithWith_sound (refutesT_sound X.table X.search))) checked ctx left right rfl rfl pre runL runR

theorem checkV_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    (h : checkV cL DL eL cR DR eR X = true) (ht : TableOk X.table) :
    PartialEquiv cL DL eL cR DR eR (Pre X) (obsOf X) :=
  checkWith_sound (decArithWith_sound (refutesV_sound ht)) h

/-- Check independent entries that agree on the specified registers. -/
def checkRelatedV (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) (shared : List Nat) : Bool :=
  NoCompiler.Rel.Gen.checkRelated isa (decArithWith (refutesV X.table)) preservedRegs
    cL DL eL cR DR eR X shared

theorem checkRelatedV_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    {shared : List Nat} {s t l r : Arm64.State}
    (checked : checkRelatedV cL DL eL cR DR eR X shared = true) (table : TableOk X.table)
    (pc : s.pc = eL) (live : s.status = .Running)
    (entry : NoCompiler.Rel.Gen.RelatedEntry (M := mach) X shared eR s t)
    (retL : ¬ DL.mem (regN s 30)) (retR : ¬ DR.mem (regN s 30))
    (retAligned : aligned (regN s 30) 4)
    (pre : ∀ fact ∈ X.pre, fact.B (NoCompiler.Rel.Gen.relatedEnv (M := mach) X s t) = true)
    (runL : Run cL DL s l) (runR : Run cR DR t r) :
    NoCompiler.Rel.Gen.FinalFrom (M := mach) preservedRegs isa X.outs X.zone s l r (NoCompiler.ISA.AArch64.mem t) :=
  NoCompiler.Rel.Gen.checkRelated_sound sym_sound (decArithWith_sound (refutesV_sound table)) checked
    pc live trivial entry retL retR retAligned pre runL runR

/-! ## With the unary guarantees -/

/-- **Total equivalence.** Two functions that meet their signatures (`NoCompiler.ISA.AArch64.Typed.Meets`, e.g. from the
    type checker), partially equivalent: from a state that enters both and satisfies both
    signatures' entry conditions, both runs finish, meet their signatures, and every pair of
    finished runs is observably equal. -/
theorem equiv_of_meets {cL cR : Code} {DL DR : Dom} {eL eR : Word} {T : NoCompiler.Typed.TokEnv}
    {σL σR : NoCompiler.Typed.Sig} {pre : Arm64.State → Prop} {o : Obs}
    (hL : Meets cL DL eL T σL) (hR : Meets cR DR eR T σR)
    (hpe : PartialEquiv cL DL eL cR DR eR pre o)
    (s : Arm64.State) (a b : Logic.Val × NoCompiler.Typed.TokFp)
    (heL : Entry DL eL s) (hpL : (Sig.spec σL T).pre a s)
    (hmL : Mapped ((Sig.spec σL T).perm a s) s.mem)
    (heR : Entry DR eR (s.setPC eR)) (hpR : (Sig.spec σR T).pre b (s.setPC eR))
    (hmR : Mapped ((Sig.spec σR T).perm b (s.setPC eR)) (s.setPC eR).mem)
    (hkL : Protected cL ((Sig.spec σL T).perm a s))
    (hkR : Protected cR ((Sig.spec σR T).perm b (s.setPC eR))) (hpre : pre s) :
    (∃ sL sR, Run cL DL s sL ∧ Run cR DR (s.setPC eR) sR) ∧
    (∀ sL, Run cL DL s sL → (Sig.spec σL T).Done a s sL) ∧
    (∀ sR, Run cR DR (s.setPC eR) sR → (Sig.spec σR T).Done b (s.setPC eR) sR) ∧
    (∀ sL sR, Run cL DL s sL → Run cR DR (s.setPC eR) sR → o.Eq s sL sR) := by
  have xL := hL a s heL hpL hmL hkL
  have xR := hR b _ heR hpR hmR hkR
  have hent : RelEntry DL DR s :=
    ⟨heL.live, heL.ret, by simpa [NoCompiler.ISA.AArch64.reg, State.setPC] using heR.ret, heL.retAligned⟩
  exact Core.equiv_of_exec (stepL := NoCompiler.ISA.AArch64.Step cL Perm.top) (stepR := NoCompiler.ISA.AArch64.Step cR Perm.top)
    (stepL' := NoCompiler.ISA.AArch64.Step cL ((Sig.spec σL T).perm a s)) (stepR' := NoCompiler.ISA.AArch64.Step cR ((Sig.spec σR T).perm b (s.setPC eR)))
    (inL := NoCompiler.ISA.AArch64.InD DL) (inR := NoCompiler.ISA.AArch64.InD DR)
    (pre := fun s => s.pc = eL ∧ RelEntry DL DR s ∧ pre s) (obs := o.Eq)
    (enterL := fun s => s) (enterR := fun s => s.setPC eR)
    (QL := fun s s' => (Sig.spec σL T).Done a s s') (QR := fun s s' => (Sig.spec σR T).Done b (s.setPC eR) s')
    (fun _ _ h => step_top h) (fun _ _ _ h1 h2 => step_restrict h1 h2)
    (fun _ _ h => step_top h) (fun _ _ _ h1 h2 => step_restrict h1 h2)
    hpe s xL xR ⟨heL.pc, hent, hpre⟩

end NoCompiler.ISA.AArch64.Rel
