import NoCompiler.Core.Point
import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness.Transfer
import NoCompiler.Core.Driver

/-!
Soundness of the ARMv7E-M typed assembly checker (`Fn.check_sound`, `Prog.check_sound`)
and hardware adequacy corollary (`Fn.check_sound_hw`).
-/

namespace NoCompiler.ISA.Armv7EM.Typed
open NoCompiler.Typed NoCompiler.Logic

/-! ## Typed control-flow soundness -/

/-- Eliminate a checker `if ent … .ff then true else m` whose condition is known false. -/
private theorem ite_true_elim {b m : Bool} (h : (if b = true then true else m) = true)
    (hb : b = false) : m = true := by
  subst hb; simpa using h

set_option maxHeartbeats 4000000 in
/-- Soundness of executing instruction `i` (not skipped by IT) checked by `NoCompiler.ISA.Armv7EM.Typed.Fn.stepExecuted`. -/
private theorem takenEdge_sound {prof : Profile} {c : Code} {f : Fn} {E : Env32} {D : Dom32}
    {resolved : Addr32 → NoCompiler.Typed.Sig → Dom32 → Prop}
    {S : Ty} {s : State} {ι : Val} {k : Nat} {i : Instr}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (hprot : Protected c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0))
    (hD : Machine.Dom.sub [(f.entry,f.byteSize)] D)
    (hcall : f.CalleesWith prof c D E.T resolved)
    (hk : k < f.size) (hpc : s.pc = f.pcOf k) (hd : InD D s)
    (hi : c.instr s.pc = some i)
    (hprof : prof.allowsFeature i.feature = true)
    (hw : f.offOf (k + 1) = f.offOf k + i.width)
    (hill : itIllegal i s = false)
    (hcond : s.inITBlock = true → condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = true)
    (hnoPc : ∀ p ∈ S.regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc)
    (hitWf : !s.inITBlock → s.itState = 0#8)
    (h : Holds f E S s ι)
    (hstep : f.stepExecuted k S i = true) :
    PointProgressWith prof c f E D resolved (k, ι) s := by
  have hH := baseFacts_hold sf he rfl hpre h
  obtain ⟨_, hstep⟩ : f.spGuard S i = true ∧ f.stepBody k S i = true := by
    unfold NoCompiler.ISA.Armv7EM.Typed.Fn.stepExecuted at hstep; simpa only [Bool.and_eq_true] using hstep
  have hinIT : s.inITBlock = ((S.it.toNat &&& 0xF) != 0) := by
    unfold NoCompiler.ISA.Armv7EM.State.inITBlock; rw [h.it]
  have loweredStep {j : Instr} {post : NoCompiler.ISA.Armv7EM.Typed.Fn.ValueFlow → Bool}
      (hjProf : prof.allowsFeature j.feature = true)
      (hc : f.checkLowered k S j post = true) :
      ∃ s' q ι', InstrOk prof ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) j s ∧
        exec prof j s = some s' ∧ s'.pc = (if q.returning then returnPc (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.lr) else q.pc) ∧
        Holds f E q.ty s' ι' ∧ (∀ x < f.fresh, ι' x = ι x) ∧ post q = true := by
    unfold NoCompiler.ISA.Armv7EM.Typed.Fn.checkLowered at hc
    cases hl : Lowering.lower j with
    | none => simp [hl] at hc
    | some ops =>
      cases hb : NoCompiler.ISA.Armv7EM.Lowering.takenBody j.width (NoCompiler.ISA.Armv7EM.Typed.Fn.branchAllowed S) ops with
      | none => simp [hl, hb] at hc
      | some body =>
        simp [hl, hb] at hc
        exact NoCompiler.ISA.Armv7EM.Typed.Fn.ValueFlow.checkExecuted_sound (prof := prof) sf he hpre h hpc hnoPc hcond hjProf hl hb hc
  have taken : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = false := by
    cases hIn : s.inITBlock
    · rfl
    · simp [hcond hIn]
  have linearStep {j : Instr} (hj : c.instr s.pc = some j)
      (hjProf : prof.allowsFeature j.feature = true)
      (localPc : returnOp j = false) (hc : f.checkLinear k S j = true) :
      PointProgressWith prof c f E D resolved (k, ι) s := by
    obtain ⟨s', q, ι', hok, hex, hpc', hnext, hlow, hpost⟩ := loweredStep hjProf hc
    obtain ⟨hleft, hedge⟩ := Bool.and_eq_true_iff.mp hpost
    obtain ⟨hnotRet, hnextPc⟩ := Bool.and_eq_true_iff.mp hleft
    have hretFalse : q.returning = false := by simpa only [Bool.not_eq_true'] using hnotRet
    have hpcNext : s'.pc = f.pcOf (k + 1) := by
      simpa [hretFalse, eq_of_beq hnextPc] using hpc'
    exact step_to_edge sf he hpre hk hd (.exec hd.2 hj hok hex) hD (by simp [exitsAt,taken,hj,localPc]) hpcNext hnext hlow hedge
  have returnStep {j : Instr} (hj : c.instr s.pc = some j)
      (hjProf : prof.allowsFeature j.feature = true)
      (exitPc : returnOp j = true) (hc : f.checkReturn k S j = true) :
      PointProgressWith prof c f E D resolved (k, ι) s := by
    obtain ⟨s', q, ι', hok, hex, hpc', hnext, _, hpost⟩ := loweredStep hjProf hc
    obtain ⟨hleft, hretOk⟩ := Bool.and_eq_true_iff.mp hpost
    obtain ⟨hret, hit⟩ := Bool.and_eq_true_iff.mp hleft
    exact step_to_ret sf he hpre hd (.exec hd.2 hj hok hex) (by simp [exitsAt,taken,hj,exitPc]) (by simpa [hret] using hpc')
      (hnext.it.trans (eq_of_beq hit)) hnext hretOk
  have callStep {j : Instr} (hj : c.instr s.pc = some j)
      (hjProf : prof.allowsFeature j.feature = true)
      (hjLegal : itIllegal j s = false)
      (hjWidth : f.offOf (k + 1) = f.offOf k + j.width)
      (hjLink : (∃ imm, j = .bl imm) ∨ (∃ rm, j = .blx rm))
      (hc : f.checkCall k S j = true) :
      PointProgressWith prof c f E D resolved (k, ι) s := by
    obtain ⟨t, q, ι', hok, hex, hpc', hnext, _, hpost⟩ := loweredStep hjProf hc
    obtain ⟨hnotRet, hcheck⟩ := Bool.and_eq_true_iff.mp hpost
    have hretFalse : q.returning = false := by simpa only [Bool.not_eq_true'] using hnotRet
    have htgt : t.pc = q.pc := by simpa [hretFalse] using hpc'
    cases hfound : f.callees.lookup q.pc with
    | none => simp [hfound] at hcheck
    | some sig =>
      cases happ : f.applyCall S sig q.ty.it with
      | none => simp [hfound, happ] at hcheck
      | some TyRet =>
        have hedge : f.callNext k sig TyRet = true := by simpa [hfound, happ] using hcheck
        have ⟨hlink, hmem, hregs⟩ := NoCompiler.ISA.Armv7EM.Lowering.link_effects_lowered hjLink hjLegal hcond hex
        have hpcNext : s.pc + BitVec.ofNat 32 j.width = f.pcOf (k + 1) := by
          rw [hpc]
          exact pcOf_step hjWidth
        rw [hpcNext] at hlink
        have hm := lookup_mem hfound
        exact .call (applyCall_parts sf he hpre hprot hcall hk hm hd
          (.exec hd.2 hj hok hex) h htgt hlink hnext.it hnext.live hmem hregs happ hedge)
  by_cases hlinear : NoCompiler.ISA.Armv7EM.Typed.Fn.linearTransfer i = true
  · exact linearStep hi hprof (by cases i <;> simp_all only [Fn.linearTransfer,returnOp,Bool.not_eq_true',Bool.false_eq_true]) (by simpa only [NoCompiler.ISA.Armv7EM.Typed.Fn.stepBody, hlinear, ↓reduceIte] using hstep)
  simp only [NoCompiler.ISA.Armv7EM.Typed.Fn.stepBody, hlinear] at hstep
  cases i with
  | nop | it | barrier =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    obtain ⟨q, hok, hex, hpost⟩ := NoCompiler.ISA.Armv7EM.Lowering.checkTaken_sound prof _ hpc h.it hitWf hcond hstep
    obtain ⟨hnext, hedge⟩ := Bool.and_eq_true_iff.mp hpost
    have hpc' : q.pc = f.pcOf (k + 1) := beq_iff_eq.mp hnext
    rw [hpc'] at hex
    exact step_to_edge sf he hpre hk hd (.exec hd.2 hi hok hex) hD (by simp [exitsAt,hi,returnOp]) rfl
      (h.setPc_it hnoPc (f.pcOf (k + 1)) q.it) (fun _ _ => rfl) hedge
  | pop | ldm => exact returnStep hi hprof (by simpa [Fn.linearTransfer, returnOp] using hlinear) hstep
  | b =>
    dsimp only at hstep
    obtain ⟨s', q, ι', hok, hex, hpc', hnext, hlow, hpost⟩ := loweredStep hprof hstep
    obtain ⟨hnotRet, hcheck⟩ := Bool.and_eq_true_iff.mp hpost
    cases hidx : f.indexOfPc q.pc with
    | none => simp [hidx] at hcheck
    | some k' =>
      have hedge : f.edgeOk k k' q.ty = true := by simpa [hidx] using hcheck
      have htarget : q.pc = f.pcOf k' := by
        unfold NoCompiler.ISA.Armv7EM.Typed.Fn.indexOfPc at hidx
        have hb := List.find?_some hidx
        exact (eq_of_beq hb).symm
      have hretFalse : q.returning = false := by simpa only [Bool.not_eq_true'] using hnotRet
      have hpcNext : s'.pc = f.pcOf k' := by
        simpa [hretFalse, htarget] using hpc'
      exact step_to_edge sf he hpre hk hd (.exec hd.2 hi hok hex) hD (by simp [exitsAt,hi,returnOp]) hpcNext hnext hlow hedge
  | bCond cond imm wd =>
    dsimp only at hstep
    by_cases hIn : ((S.it.toNat &&& 0xF) != 0) = true
    · simp [hIn] at hstep
    have hInF : ((S.it.toNat &&& 0xF) != 0) = false := Bool.eq_false_iff.2 hIn
    simp only [hInF, Bool.false_eq_true, ↓reduceIte] at hstep
    simp only [Bool.and_eq_true] at hstep
    obtain ⟨htakenOk, hfallOk⟩ := hstep
    have hsInF : s.inITBlock = false := by rw [hinIT]; exact hInF
    have hsIt : s.itState = 0 := hitWf (by simp [hsInF])
    let P := (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0
    cases hc : condHolds cond s.flagN s.flagZ s.flagC s.flagV with
    | true =>
      have hSt : Holds f E (match S.flags.bind (fun fl => NoCompiler.ISA.Armv7EM.Typed.Fn.condFact (f.hypsOf S) fl cond true) with
          | some p => S.addFacts [p] | none => S) s ι := by
        cases hfl : S.flags with
        | none => exact h
        | some fl =>
          cases hcf : NoCompiler.ISA.Armv7EM.Typed.Fn.condFact (f.hypsOf S) fl cond true with
          | none => simp only [Option.bind_some, hcf]; exact h
          | some φ =>
            simp only [Option.bind_some, hcf]
            have hφ := condFact_sound hH (h.flags fl hfl) hcf hc
            exact h.withFacts (fun p hp => by simp at hp; subst hp; exact hφ)
      have hHSt := baseFacts_hold sf he rfl hpre hSt
      by_cases hbot : ent (f.hypsOf (match S.flags.bind (fun fl => NoCompiler.ISA.Armv7EM.Typed.Fn.condFact (f.hypsOf S) fl cond true) with
          | some p => S.addFacts [p] | none => S)) .ff = true
      · exfalso; have := ent_sound hbot ι hHSt; simp [Constr.holds, Constr.eval] at this
      · replace htakenOk := ite_true_elim htakenOk (Bool.eq_false_iff.2 fun hb => hbot hb)
        obtain ⟨q, hok, hex, hpost⟩ := NoCompiler.ISA.Armv7EM.Lowering.checkConditional_sound prof P hpc hsIt hc htakenOk
        cases hidx : f.indexOfPc q.pc with
        | none => rw [hidx] at hpost; cases hpost
        | some k' =>
          rw [hidx] at hpost
          have htgtEq : f.pcOf k' = q.pc := by
            unfold NoCompiler.ISA.Armv7EM.Typed.Fn.indexOfPc at hidx
            have hp := List.find?_some hidx
            exact eq_of_beq hp
          have hnoPcSt : ∀ p ∈ (match S.flags.bind (fun fl => NoCompiler.ISA.Armv7EM.Typed.Fn.condFact (f.hypsOf S) fl cond true) with
              | some p => S.addFacts [p] | none => S).regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc := by
            cases S.flags.bind (fun fl => NoCompiler.ISA.Armv7EM.Typed.Fn.condFact (f.hypsOf S) fl cond true) <;> exact hnoPc
          exact step_to_edge sf he hpre hk hd (.exec hd.2 hi hok hex) hD (by simp [exitsAt,hi,returnOp]) htgtEq.symm
            (hSt.setPc_it hnoPcSt q.pc q.it) (fun _ _ => rfl) hpost
    | false =>
      have hSf : Holds f E (match S.flags.bind (fun fl => NoCompiler.ISA.Armv7EM.Typed.Fn.condFact (f.hypsOf S) fl cond false) with
          | some p => S.addFacts [p] | none => S) s ι := by
        cases hfl : S.flags with
        | none => exact h
        | some fl =>
          cases hcf : NoCompiler.ISA.Armv7EM.Typed.Fn.condFact (f.hypsOf S) fl cond false with
          | none => simp only [Option.bind_some, hcf]; exact h
          | some φ =>
            simp only [Option.bind_some, hcf]
            have hφ := condFact_sound hH (h.flags fl hfl) hcf hc
            exact h.withFacts (fun p hp => by simp at hp; subst hp; exact hφ)
      have hHSf := baseFacts_hold sf he rfl hpre hSf
      by_cases hbot : ent (f.hypsOf (match S.flags.bind (fun fl => NoCompiler.ISA.Armv7EM.Typed.Fn.condFact (f.hypsOf S) fl cond false) with
          | some p => S.addFacts [p] | none => S)) .ff = true
      · exfalso; have := ent_sound hbot ι hHSf; simp [Constr.holds, Constr.eval] at this
      · replace hfallOk := ite_true_elim hfallOk (Bool.eq_false_iff.2 fun hb => hbot hb)
        obtain ⟨q, hok, hex, hpost⟩ := NoCompiler.ISA.Armv7EM.Lowering.checkConditional_sound prof P hpc hsIt hc hfallOk
        obtain ⟨hnext, hedge⟩ := Bool.and_eq_true_iff.mp hpost
        have hnoPcSf : ∀ p ∈ (match S.flags.bind (fun fl => NoCompiler.ISA.Armv7EM.Typed.Fn.condFact (f.hypsOf S) fl cond false) with
            | some p => S.addFacts [p] | none => S).regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc := by
          cases S.flags.bind (fun fl => NoCompiler.ISA.Armv7EM.Typed.Fn.condFact (f.hypsOf S) fl cond false) <;> exact hnoPc
        exact step_to_edge sf he hpre hk hd (.exec hd.2 hi hok hex) hD (by simp [exitsAt,hi,returnOp]) (eq_of_beq hnext)
          (hSf.setPc_it hnoPcSf q.pc q.it) (fun _ _ => rfl) hedge
  | cbz nz rn imm =>
    dsimp only at hstep
    by_cases hIn : ((S.it.toNat &&& 0xF) != 0) = true
    · simp [hIn] at hstep
    have hInF : ((S.it.toNat &&& 0xF) != 0) = false := Bool.eq_false_iff.2 hIn
    simp only [hInF, Bool.false_eq_true, ↓reduceIte] at hstep
    obtain ⟨htakenOk, hfallOk⟩ := Bool.and_eq_true_iff.mp hstep
    have hsInF : s.inITBlock = false := by rw [hinIT]; exact hInF
    have hsIt : s.itState = 0 := hitWf (by simp [hsInF])
    let P := (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0
    let eq0Of (e : IExpr) : Constr :=
      let u32 := ent (f.hypsOf S) (.le (.lit 0) e) && ent (f.hypsOf S) (.lt e (.lit (2 ^ 32)))
      if u32 then Constr.eq e (.lit 0) else eqMod32 e (.lit 0)
    have hEqFact : ∀ (e : IExpr), S.reg rn = some e →
        (s.reg rn == 0#32) = true → (eq0Of e).holds ι := fun e hsr h0 => by
      have hz : s.reg rn = 0#32 := eq_of_beq h0
      have hhas : HasInt32 ι (s.reg rn) e := h.regs (rn, e) (lookup_mem hsr)
      dsimp only [eq0Of]
      split
      · rename_i hu
        rw [Bool.and_eq_true] at hu
        have h1 := ent_sound hu.1 ι hH; have h2 := ent_sound hu.2 ι hH
        simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_lit, IExpr.eval_add,
          decide_eq_true_eq] at h1 h2
        have hlt32 : e.eval ι < 2 ^ 32 := by omega
        have heq := hasInt32_toNat_eq hhas h1 hlt32
        simp only [Constr.holds, Constr.eval, IExpr.eval_lit, decide_eq_true_eq]
        rw [hz] at heq; simp at heq; omega
      · rw [hz, hasInt32_iff] at hhas
        simp only [eqMod32, Constr.holds, Constr.eval, IExpr.eval_sub, IExpr.eval_lit, Int.sub_zero, decide_eq_true_eq]
        simpa using hhas.symm
    have hNeFact : ∀ (e : IExpr), S.reg rn = some e →
        (s.reg rn == 0#32) = false → (Constr.not (eq0Of e)).holds ι := fun e hsr hne => by
      have hne' : s.reg rn ≠ 0#32 := fun hz => by rw [hz] at hne; simp at hne
      have hhas : HasInt32 ι (s.reg rn) e := h.regs (rn, e) (lookup_mem hsr)
      dsimp only [eq0Of]
      split
      · rename_i hu
        rw [Bool.and_eq_true] at hu
        have h1 := ent_sound hu.1 ι hH; have h2 := ent_sound hu.2 ι hH
        simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_lit, IExpr.eval_add,
          decide_eq_true_eq] at h1 h2
        have hlt32 : e.eval ι < 2 ^ 32 := by omega
        have heq := hasInt32_toNat_eq hhas h1 hlt32
        simp only [Constr.holds, Constr.eval, IExpr.eval_lit, Bool.not_eq_true', decide_eq_false_iff_not]
        intro h0; apply hne'; apply BitVec.eq_of_toNat_eq; simp; omega
      · rw [hasInt32_iff] at hhas
        simp only [eqMod32, Constr.holds, Constr.eval, IExpr.eval_sub, IExpr.eval_lit, Int.sub_zero,
          Bool.not_eq_true', decide_eq_false_iff_not]
        intro h0; apply hne'; apply BitVec.eq_of_toNat_eq
        have hlt := (s.reg rn).isLt
        have hmod0 : e.eval ι % (2 ^ 32 : Int) = 0 := h0
        rw [hmod0] at hhas
        simp; omega
    let fPair : Option Constr × Option Constr := match S.reg rn with
      | some e =>
        if nz then (some (Constr.not (eq0Of e)), some (eq0Of e)) else (some (eq0Of e), some (Constr.not (eq0Of e)))
      | none => (none, none)
    cases htaken : (if nz then !(s.reg rn == 0#32) else (s.reg rn == 0#32)) with
    | true =>
      have hSt : Holds f E (match fPair.1 with | some p => S.addFacts [p] | none => S) s ι := by
        cases hsr : S.reg rn with
        | none => simp [fPair, hsr]; exact h
        | some e =>
          simp only [fPair, hsr]
          cases nz with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at htaken ⊢
            exact h.withFacts (fun p hp => by simp at hp; subst hp; exact hEqFact e hsr htaken)
          | true =>
            simp only [↓reduceIte, Bool.not_eq_true'] at htaken ⊢
            exact h.withFacts (fun p hp => by simp at hp; subst hp; exact hNeFact e hsr htaken)
      have hHSt := baseFacts_hold sf he rfl hpre hSt
      by_cases hbot : ent (f.hypsOf (match fPair.1 with | some p => S.addFacts [p] | none => S)) .ff = true
      · exfalso; have := ent_sound hbot ι hHSt; simp [Constr.holds, Constr.eval] at this
      · replace htakenOk := ite_true_elim htakenOk (Bool.eq_false_iff.2 fun hb => hbot hb)
        obtain ⟨q, hok, hex, hpost⟩ := NoCompiler.ISA.Armv7EM.Lowering.checkCompareBranch_sound prof P hpc hsIt htaken htakenOk
        cases hidx : f.indexOfPc q.pc with
        | none => rw [hidx] at hpost; cases hpost
        | some k' =>
          rw [hidx] at hpost
          have htgtEq : f.pcOf k' = q.pc := by
            unfold NoCompiler.ISA.Armv7EM.Typed.Fn.indexOfPc at hidx
            have hp := List.find?_some hidx
            exact eq_of_beq hp
          have hnoPcSt : ∀ p ∈ (match fPair.1 with | some p => S.addFacts [p] | none => S).regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc := by
            cases fPair.1 <;> exact hnoPc
          exact step_to_edge sf he hpre hk hd (.exec hd.2 hi hok hex) hD (by simp [exitsAt,hi,returnOp]) htgtEq.symm
            (hSt.setPc_it hnoPcSt q.pc q.it) (fun _ _ => rfl) hpost
    | false =>
      have hSf : Holds f E (match fPair.2 with | some p => S.addFacts [p] | none => S) s ι := by
        cases hsr : S.reg rn with
        | none => simp [fPair, hsr]; exact h
        | some e =>
          simp only [fPair, hsr]
          cases nz with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at htaken ⊢
            exact h.withFacts (fun p hp => by simp at hp; subst hp; exact hNeFact e hsr htaken)
          | true =>
            simp only [↓reduceIte, Bool.not_eq_false'] at htaken ⊢
            exact h.withFacts (fun p hp => by simp at hp; subst hp; exact hEqFact e hsr htaken)
      have hHSf := baseFacts_hold sf he rfl hpre hSf
      by_cases hbot : ent (f.hypsOf (match fPair.2 with | some p => S.addFacts [p] | none => S)) .ff = true
      · exfalso; have := ent_sound hbot ι hHSf; simp [Constr.holds, Constr.eval] at this
      · replace hfallOk := ite_true_elim hfallOk (Bool.eq_false_iff.2 fun hb => hbot hb)
        obtain ⟨q, hok, hex, hpost⟩ := NoCompiler.ISA.Armv7EM.Lowering.checkCompareBranch_sound prof P hpc hsIt htaken hfallOk
        obtain ⟨hnext, hedge⟩ := Bool.and_eq_true_iff.mp hpost
        have hnoPcSf : ∀ p ∈ (match fPair.2 with | some p => S.addFacts [p] | none => S).regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc := by
          cases fPair.2 <;> exact hnoPc
        exact step_to_edge sf he hpre hk hd (.exec hd.2 hi hok hex) hD (by simp [exitsAt,hi,returnOp]) (eq_of_beq hnext)
          (hSf.setPc_it hnoPcSf q.pc q.it) (fun _ _ => rfl) hedge
  | bl imm => exact callStep hi hprof hill hw (.inl ⟨imm, rfl⟩) hstep
  | blx rm => exact callStep hi hprof hill hw (.inr ⟨rm, rfl⟩) hstep
  | bx => exact returnStep hi hprof rfl hstep
  | _ => cases hstep

set_option maxHeartbeats 2000000 in
/-- Point-level soundness for `NoCompiler.ISA.Armv7EM.Typed.Fn.instrOk`: handles normal instructions, IT-block taken/skipped
    paths, returns, and resolved single-step calls. -/
theorem point_progress_with {prof : Profile} {c : Code} {f : Fn} {D : Dom32}
    {resolved : Addr32 → NoCompiler.Typed.Sig → Dom32 → Prop}
    (sf : StructFacts f) (hD : Machine.Dom.sub [(f.entry, f.byteSize)] D)
    (hck : ∀ k < f.size, f.instrOk prof c k = true)
    {T : TokEnv32} {ιp : Val} {F : TokFp32} {s0 : State}
    (he : Entry D f.entry s0) (hcall : f.CalleesWith prof c D T resolved)
    (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig T ιp F s0)
    (hprot : Protected c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig T).perm (ιp, F) s0))
    (hitTypes : ∀ p ∈ f.types, (p.2.it.toNat &&& 0xF) = 0 → p.2.it = 0#8)
    (a : Nat × Val) (s : State) (hat : At f ⟨T, ιp, F, s0⟩ a s) :
    PointProgressWith prof c f ⟨T, ιp, F, s0⟩ D resolved a s := by
  obtain ⟨k, ι⟩ := a
  obtain ⟨hk, hpc, S, hS, h⟩ := hat
  dsimp only at hk hpc hS h
  have hd : InD D s := ⟨by rw [hpc]; exact hD _ (pcOf_mem sf hk), h.live⟩
  have hnoPc : ∀ p ∈ S.regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc := sf.tysNoPc (k, S) (lookup_mem hS)
  have hitWf : !s.inITBlock → s.itState = 0#8 := fun hnot => by
    unfold NoCompiler.ISA.Armv7EM.State.inITBlock at hnot
    have h0 : (S.it.toNat &&& 0xF) = 0 := by
      rw [h.it] at hnot
      have : (S.it.toNat &&& 0xF != 0) = false := by simpa using hnot
      simpa using this
    rw [h.it]
    exact hitTypes (k, S) (lookup_mem hS) h0
  have hi0 := hck k hk
  unfold NoCompiler.ISA.Armv7EM.Typed.Fn.instrOk at hi0
  rw [hS] at hi0
  cases hi : c.instr (f.pcOf k) with
  | none => rw [hi] at hi0; cases hi0
  | some i =>
    rw [hi] at hi0
    have hi' : c.instr s.pc = some i := by rw [hpc]; exact hi
    cases hl : NoCompiler.ISA.Armv7EM.Lowering.lowerFor prof i with
    | none => simp [hl] at hi0
    | some ops =>
      have hprof := (NoCompiler.ISA.Armv7EM.Lowering.lowerFor_some hl).1
      simp only [hl, Option.isNone, Bool.false_eq_true, ↓reduceIte] at hi0
      by_cases hw : f.offOf (k + 1) = f.offOf k + i.width
      · simp only [hw, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hi0
        have hinIT : s.inITBlock = ((S.it.toNat &&& 0xF) != 0) := by
          unfold NoCompiler.ISA.Armv7EM.State.inITBlock; rw [h.it]
        have hcond_false : ∀ (b x : Bool), (if b = true then false else x) = true → b = false ∧ x = true := by
          intro b x; cases b <;> simp
        obtain ⟨hillF, hi0⟩ := hcond_false _ _ hi0
        have hill : itIllegal i s = false := by
          have hitS := h.it
          unfold itIllegal NoCompiler.ISA.Armv7EM.State.lastInITBlock
          rw [hinIT, hitS]
          cases i <;> try simpa [bne] using hillF
          all_goals (split at hillF <;> simp_all [bne, Instr.isBranch])
        by_cases hIn : ((S.it.toNat &&& 0xF) != 0) = true
        · -- Inside IT block: split on `condHolds s.currentCond ...`!
          simp only [hIn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hi0
          obtain ⟨htakenOk, hskipOk⟩ := hi0
          have hsIn : s.inITBlock = true := by rw [hinIT]; exact hIn
          have hH := baseFacts_hold sf he rfl hpre h
          let cond : Cond := BitVec.ofNat 4 (S.it.toNat >>> 4)
          have hcurCond : s.currentCond = cond := by
            unfold NoCompiler.ISA.Armv7EM.State.currentCond; rw [hsIn, h.it]; rfl
          cases hch : condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV with
          | true =>
            -- Taken IT instruction: add `takenFact` to S and call `takenEdge_sound`
            have hc : condHolds cond s.flagN s.flagZ s.flagC s.flagV = true := by rw [← hcurCond]; exact hch
            let St := match S.flags.bind (fun fl => NoCompiler.ISA.Armv7EM.Typed.Fn.condFact (f.hypsOf S) fl cond true) with
              | some p => S.addFacts [p] | none => S
            have hSt : Holds f ⟨T, ιp, F, s0⟩ St s ι := by
              dsimp only [St]
              cases hfl : S.flags with
              | none => exact h
              | some fl =>
                cases hcf : NoCompiler.ISA.Armv7EM.Typed.Fn.condFact (f.hypsOf S) fl cond true with
                | none => simp only [Option.bind_some, hcf]; exact h
                | some φ =>
                  simp only [Option.bind_some, hcf]
                  have hφ := condFact_sound hH (h.flags fl hfl) hcf hc
                  exact h.withFacts (fun p hp => by simp at hp; subst hp; exact hφ)
            rcases htakenOk with hbot | hstOk
            · exfalso
              have hHSt := baseFacts_hold sf he rfl hpre hSt
              have := ent_sound hbot ι hHSt; simp [Constr.holds, Constr.eval] at this
            · have hnoPcSt : ∀ p ∈ St.regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc := by
                dsimp only [St]; cases S.flags.bind (fun fl => NoCompiler.ISA.Armv7EM.Typed.Fn.condFact (f.hypsOf S) fl cond true) <;> exact hnoPc
              exact takenEdge_sound sf he hpre hprot hD hcall hk hpc hd hi' hprof hw hill
                (fun _ => hch) hnoPcSt hitWf hSt hstOk
          | false =>
            -- Skipped IT instruction: `exec` does nothing except advance PC and advance IT!
            have hc : condHolds cond s.flagN s.flagZ s.flagC s.flagV = false := by rw [← hcurCond]; exact hch
            let Ss := match S.flags.bind (fun fl => NoCompiler.ISA.Armv7EM.Typed.Fn.condFact (f.hypsOf S) fl cond false) with
              | some p => S.addFacts [p] | none => S
            have hSs : Holds f ⟨T, ιp, F, s0⟩ Ss s ι := by
              dsimp only [Ss]
              cases hfl : S.flags with
              | none => exact h
              | some fl =>
                cases hcf : NoCompiler.ISA.Armv7EM.Typed.Fn.condFact (f.hypsOf S) fl cond false with
                | none => simp only [Option.bind_some, hcf]; exact h
                | some φ =>
                  simp only [Option.bind_some, hcf]
                  have hφ := condFact_sound hH (h.flags fl hfl) hcf hc
                  exact h.withFacts (fun p hp => by simp at hp; subst hp; exact hφ)
            rcases hskipOk with hbot | hedgeOk
            · exfalso
              have hHSs := baseFacts_hold sf he rfl hpre hSs
              have := ent_sound hbot ι hHSs; simp [Constr.holds, Constr.eval] at this
            · obtain ⟨hokSkip, hexSkip⟩ :=
                NoCompiler.ISA.Armv7EM.Lowering.skipped_sound (P := (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig T).perm (ιp, F) s0) hl hsIn hch hill
              have hpcNext : s.pc + BitVec.ofNat 32 i.width = f.pcOf (k + 1) := by
                rw [hpc]; exact pcOf_step hw
              rw [hpcNext, h.it] at hexSkip
              have hst : Step prof c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig T).perm (ιp, F) s0) s
                  { s with pc := f.pcOf (k + 1), itState := NoCompiler.ISA.Armv7EM.State.itAdvance S.it } :=
                .exec hd.2 hi' hokSkip hexSkip
              have hnoPcSs : ∀ p ∈ Ss.regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc := by
                dsimp only [Ss]; cases S.flags.bind (fun fl => NoCompiler.ISA.Armv7EM.Typed.Fn.condFact (f.hypsOf S) fl cond false) <;> exact hnoPc
              exact step_to_edge sf he hpre hk hd hst hD (by simp [exitsAt,hsIn,hch]) rfl (hSs.setPc_it hnoPcSs _ _) (fun _ _ => rfl) hedgeOk
        · -- Not in IT block: call `takenEdge_sound` directly!
          have hInF : ((S.it.toNat &&& 0xF) != 0) = false := Bool.eq_false_iff.2 hIn
          simp only [hInF, Bool.not_false, ↓reduceIte] at hi0
          exact takenEdge_sound sf he hpre hprot hD hcall hk hpc hd hi' hprof hw hill
            (fun hInS => by rw [hinIT, hInF] at hInS; cases hInS) hnoPc hitWf h hi0
      · have hne : (f.offOf (k + 1) != f.offOf k + i.width) = true := bne_iff_ne.2 hw
        simp [hne] at hi0

/-- Ranked progress, including summarized calls. -/
theorem point_sound {prof : Profile} {c : Code} {f : Fn} {D : Dom32}
    (sf : StructFacts f) (hD : Machine.Dom.sub [(f.entry, f.byteSize)] D)
    (hck : ∀ k < f.size, f.instrOk prof c k = true)
    {T : TokEnv32} {ιp : Val} {F : TokFp32} {s0 : State}
    (he : Entry D f.entry s0) (hcall : f.CalleesOkA prof c D T)
    (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig T ιp F s0)
    (hprot : Protected c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig T).perm (ιp, F) s0))
    (hitTypes : ∀ p ∈ f.types, (p.2.it.toNat &&& 0xF) = 0 → p.2.it = 0#8)
    (hf : f.sig.isPartial = false)
    (a : Nat × Val) (s : State) (hat : At f ⟨T, ιp, F, s0⟩ a s) :
    Reach prof c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig T).perm (ιp, F) s0) D
      (PointPost f ⟨T, ιp, F, s0⟩ D a) s :=
  (point_progress_with sf hD hck he hcall.withTrivial hpre hprot hitTypes a s hat).toReach hf

/-- Progress of a `partial` function without ranks: one checked step from a point, after which
    every prefix reaches a clean exit or another point (a call runs the callee's `ExecP`). -/
theorem PointProgressWith.toReachP {prof : Profile} {c : Code} {f : Fn} {E : Env32} {D : Dom32}
    {resolved : Addr32 → NoCompiler.Typed.Sig → Dom32 → Prop} {a : Nat × Val} {s : State}
    (h : PointProgressWith prof c f E D resolved a s) :
    InD D s ∧
      (∃ t, Step prof c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) s t) ∧
      ∀ t, Step prof c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) s t →
        ∀ m, ReachP prof c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) D
          (fun u => (¬ InD D u ∧ (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).Done (E.ιp, E.F) E.s0 u ∧
              Frame ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) E.s0.mem u.mem) ∨
            ∃ a', At f E a' u) m t := by
  cases h with
  | one hd hs hp _ =>
    refine ⟨hd, ⟨_, hs⟩, fun t' ht' m => ?_⟩
    obtain rfl := Step.det hs ht'
    refine Core.ReachP.of_done ?_ m
    unfold PointPost at hp
    rcases hp with hret | ⟨a', hat', _⟩
    · exact .inl hret
    · exact .inr ⟨a', hat'⟩
  | call tr =>
    obtain ⟨t, tgt, sig, Dg, ιg, tr⟩ := tr
    refine ⟨tr.inside, ⟨t, tr.step⟩, fun t' ht' m => ?_⟩
    obtain rfl := Step.det tr.step ht'
    have run := tr.meets.partial (ιg, E.F) t tr.entryG tr.preG tr.protG m
    exact ((thumbTarget prof).liftPrefix (img := c) tr.dgSub tr.permLe run).mono
      (fun v ⟨_, hDone, hFrame⟩ => .inr (let ⟨a', hat', _⟩ := tr.resume v hDone hFrame; ⟨a', hat'⟩))

/-! ## Top-level soundness theorems (`Fn.check_sound*` and `Prog.check_sound`) -/

theorem itTypesWf_spec {f : Fn} (h : f.itTypesWf = true) :
    ∀ p ∈ f.types, (p.2.it.toNat &&& 0xF) = 0 → p.2.it = 0#8 := by
  unfold NoCompiler.ISA.Armv7EM.Typed.Fn.itTypesWf at h
  rw [List.all_eq_true] at h
  intro p hp h0
  have h1 := h p hp
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h1
  exact h1.resolve_left (fun hc => hc h0)

theorem at_entry {f : Fn} {D : Dom32} {T : TokEnv32} {ιp : Val}
    {F : TokFp32} {s0 : State} {S0 : Ty} (sf : StructFacts f)
    (he : Entry D f.entry s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig T ιp F s0)
    (hty0 : f.tyAt 0 = some S0) (hentry : f.sub f.entryTy S0 (f.inferSubst f.entryTy S0) = true) :
    ∃ a, At f ⟨T, ιp, F, s0⟩ a s0 := by
  have hpre' : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig T ιp F s0 := hpre
  have h0 := entryTy_holds sf he hpre'
  have h1 := sub_sound (E := ⟨T, ιp, F, s0⟩) sf he hpre' h0 hentry
  have hk0 : 0 < f.size := by have := sf.offsetsLen; unfold Fn.size; omega
  have hpc0 : s0.pc = f.pcOf 0 := by
    unfold Fn.pcOf Fn.offOf
    cases hoff : f.offsets with
    | nil => have := sf.offsetsHead; rw [hoff] at this; cases this
    | cons a _ =>
      have hh := sf.offsetsHead; rw [hoff] at hh; cases hh
      simp [he.pc]
  exact ⟨(0, _), hk0, hpc0, S0, hty0, h1⟩

/-- The checked postcondition holds after any unrestricted step of a leaf. -/
theorem point_step_flow {prof : Profile} {f : Fn} {c : Code} {D : Dom32}
    (sf : StructFacts f) (hck : ∀ k < f.size, f.instrOk prof c k = true)
    (hleaf : f.callees = []) (hD : Machine.Dom.sub [(f.entry, f.byteSize)] D)
    {T : TokEnv32} {ιp : Val} {F : TokFp32} {s0 s t : State} {a : Nat × Val}
    (he : Entry D f.entry s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig T ιp F s0)
    (hprot : Protected c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig T).perm (ιp, F) s0))
    (hat : At f ⟨T, ιp, F, s0⟩ a s)
    (hstep : Step prof c NoCompiler.ISA.Armv7EM.Perm32.top s t) :
    PointPost f ⟨T, ιp, F, s0⟩ D a t ∧ CheckedFlow c D s0 s t := by
  have hcall : f.CalleesOk prof c D T := fun _ hm => by rw [hleaf] at hm; cases hm
  cases point_progress_with sf hD hck he hcall.withTrivial hpre hprot (itTypesWf_spec sf.itWf) a s hat with
  | call tr =>
    obtain ⟨_, _, _, _, _, tr⟩ := tr
    exact absurd hleaf tr.hasCallee
  | one _ hs hp flow =>
    have eq := Step.det hs (Step.restrict hs hstep)
    subst t
    exact ⟨hp, flow⟩

theorem point_step {prof : Profile} {f : Fn} {c : Code} {D : Dom32}
    (sf : StructFacts f) (hck : ∀ k < f.size, f.instrOk prof c k = true)
    (hleaf : f.callees = []) (hD : Machine.Dom.sub [(f.entry, f.byteSize)] D)
    {T : TokEnv32} {ιp : Val} {F : TokFp32} {s0 s t : State} {a : Nat × Val}
    (he : Entry D f.entry s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig T ιp F s0)
    (hprot : Protected c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig T).perm (ιp, F) s0))
    (hat : At f ⟨T, ιp, F, s0⟩ a s)
    (hstep : Step prof c NoCompiler.ISA.Armv7EM.Perm32.top s t) :
    PointPost f ⟨T, ιp, F, s0⟩ D a t :=
  (point_step_flow sf hck hleaf hD he hpre hprot hat hstep).1

private theorem offsets_strict : ∀ (xs : List Nat) (i j : Nat),
    NoCompiler.ISA.Armv7EM.Typed.Fn.offsetsOk xs = true → i < j → j < xs.length → xs.getD i 0 < xs.getD j 0
  | [], _, _, _, _, hj => by simp at hj
  | [_], _, _, _, hij, hj => by simp at hj; omega
  | a :: b :: bs, i, j, h, hij, hj => by
    have ⟨hab, htail⟩ : (b == a + 2 || b == a + 4) = true ∧
        NoCompiler.ISA.Armv7EM.Typed.Fn.offsetsOk (b :: bs) = true := Bool.and_eq_true_iff.mp h
    cases j with
    | zero => omega
    | succ j =>
      have hj' : j < (b :: bs).length := by simp at hj ⊢; omega
      cases i with
      | zero =>
        have hlt : a < b := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hab
          rcases hab with rfl | rfl <;> omega
        cases j with
        | zero => simpa using hlt
        | succ j =>
          simpa using Nat.lt_trans hlt
            (offsets_strict (b :: bs) 0 (j + 1) htail (by omega) hj')
      | succ i =>
        simpa using offsets_strict (b :: bs) i j htail (by omega) hj'

/-- The checker and the reachability proof identify the same mixed-width instruction index. -/
theorem Fn.indexOfPc_pcOf {f : Fn} (sf : StructFacts f) {k : Nat} (hk : k < f.size) :
    f.indexOfPc (f.pcOf k) = some k := by
  unfold NoCompiler.ISA.Armv7EM.Typed.Fn.indexOfPc
  cases h : (List.range f.size).find? (fun j => f.pcOf j == f.pcOf k) with
  | none =>
    exact absurd (beq_self_eq_true (f.pcOf k))
      (List.find?_eq_none.mp h k (List.mem_range.mpr hk))
  | some j =>
    have hj := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have hb := List.find?_some (p := fun i => f.pcOf i == f.pcOf k) h
    have he := eq_of_beq hb
    have value {i : Nat} (hi : i < f.size) : (f.pcOf i - f.entry).toNat = f.offOf i := by
      have hoff : f.offOf i < f.byteSize := offsetsOk_mono f.offsets i sf.offsetsOk hi
      have he := sf.noWrap
      rw [show f.pcOf i - f.entry = BitVec.ofNat 32 (f.offOf i) by unfold Fn.pcOf; bv_omega,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have heq : f.offOf j = f.offOf k := by
      rw [← value hj, ← value hk, he]
    congr 1
    rcases Nat.lt_trichotomy j k with hlt | h | hlt
    · have hn := offsets_strict f.offsets j k sf.offsetsOk hlt (by unfold Fn.size at hk; omega)
      unfold Fn.offOf at heq; omega
    · exact h
    · have hn := offsets_strict f.offsets k j sf.offsetsOk hlt (by unfold Fn.size at hj; omega)
      unfold Fn.offOf at heq; omega

/-- Checked leaf point types hold along every finite prefix in the code domain. -/
theorem Fn.reach_inv {prof : Profile} {f : Fn} {c : Code} {D : Dom32}
    (h : f.check prof c = true) (hleaf : f.callees = [])
    (hD : Machine.Dom.sub [(f.entry, f.byteSize)] D)
    {T : TokEnv32} {ιp : Val} {F : TokFp32} {s0 u : State}
    (he : Entry D f.entry s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig T ιp F s0)
    (hprot : Protected c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig T).perm (ιp, F) s0))
    (steps : Core.Steps (Step prof c NoCompiler.ISA.Armv7EM.Perm32.top) (InD D) s0 u) :
    NoCompiler.Core.PtInv (InD D) (fun s => ∃ a, At f ⟨T, ιp, F, s0⟩ a s) u := by
  unfold Fn.check at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hst, hentry⟩, hinstr⟩ := h
  have sf := structOk_spec hst
  cases hty : f.tyAt 0 with
  | none => rw [hty] at hentry; cases hentry
  | some S =>
    rw [hty] at hentry
    refine NoCompiler.Core.reach_inv (fun _ => at_entry sf he hpre hty hentry) ?_ steps
    intro s t _ hstep ⟨a, hat⟩ ht
    rcases point_step sf hinstr hleaf hD he hpre hprot hat hstep with
      hret | ⟨a', hat', _⟩
    · exact absurd ht hret.1
    · exact ⟨a', hat'⟩

/-- **Soundness of the ARMv7E-M checker** for a total function whose callees meet `MeetsFA`. -/
theorem Fn.check_soundInA {prof : Profile} (f : Fn) (c : Code) (T : TokEnv32) {D : Dom32}
    (hD : Machine.Dom.sub [(f.entry, f.byteSize)] D)
    (hcall : f.CalleesOkA prof c D T)
    (h : f.check prof c = true)
    (hf : f.sig.isPartial = false) :
    MeetsF prof c D f.entry T f.sig := by
  unfold Fn.check at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hst, hentry⟩, hinstr⟩ := h
  have sf := structOk_spec hst
  intro ⟨ιp, F⟩ s0 he hpre hprot
  cases hty0 : f.tyAt 0 with
  | none => rw [hty0] at hentry; cases hentry
  | some S0 =>
    rw [hty0] at hentry
    obtain ⟨a, hat⟩ := at_entry sf he hpre hty0 hentry
    exact Core.Reach.points f.rk (fun a s => At f ⟨T, ιp, F, s0⟩ a s)
      (fun b s hb => (point_sound sf hD hinstr he hcall hpre hprot (itTypesWf_spec sf.itWf) hf
        b s hb).mono fun u hu => by
          unfold PointPost at hu
          rcases hu with hret | ⟨b', hat', hdesc⟩
          · exact .inl hret
          · rw [hf] at hdesc
            exact .inr ⟨b', hat', hdesc.resolve_left Bool.false_ne_true⟩)
      a s0 hat

/-- **Soundness of the ARMv7E-M checker**, with callees (`MeetsF`). -/
theorem Fn.check_soundIn {prof : Profile} (f : Fn) (c : Code) (T : TokEnv32) {D : Dom32}
    (hD : Machine.Dom.sub [(f.entry, f.byteSize)] D)
    (hcall : f.CalleesOk prof c D T)
    (h : f.check prof c = true)
    (hf : f.sig.isPartial = false := by rfl) :
    MeetsF prof c D f.entry T f.sig :=
  f.check_soundInA c T hD hcall.toA h hf

/-- **Soundness of the ARMv7E-M checker** for a `partial` function (`MeetsFP`): every finite
    prefix of every run is safe, and a run that returns meets the signature with frame. Callees
    may be total or `partial`; one with `post false` never returns, so the caller needs no point
    after the call. -/
theorem Fn.check_soundP {prof : Profile} (f : Fn) (c : Code) (T : TokEnv32) {D : Dom32}
    (hD : Machine.Dom.sub [(f.entry, f.byteSize)] D)
    (hcall : f.CalleesOkA prof c D T)
    (h : f.check prof c = true) :
    MeetsFP prof c D f.entry T f.sig := by
  unfold Fn.check at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hst, hentry⟩, hinstr⟩ := h
  have sf := structOk_spec hst
  intro ⟨ιp, F⟩ s0 he hpre hprot
  cases hty0 : f.tyAt 0 with
  | none => rw [hty0] at hentry; cases hentry
  | some S0 =>
    rw [hty0] at hentry
    obtain ⟨a, hat⟩ := at_entry sf he hpre hty0 hentry
    intro n
    exact Core.ReachP.points (fun a s => At f ⟨T, ιp, F, s0⟩ a s)
      (fun b s hb => (point_progress_with sf hD hinstr he hcall.withTrivial hpre hprot
        (itTypesWf_spec sf.itWf) b s hb).toReachP) n a s0 hat

/-- **Soundness of the ARMv7E-M checker**, total or `partial` (`MeetsFA`). A total function's
    callees are total (`Fn.structOk`). -/
theorem Fn.check_soundA {prof : Profile} (f : Fn) (c : Code) (T : TokEnv32) {D : Dom32}
    (hD : Machine.Dom.sub [(f.entry, f.byteSize)] D)
    (hcall : f.CalleesOkA prof c D T)
    (h : f.check prof c = true) :
    MeetsFA prof c D f.entry T f.sig := by
  unfold MeetsFA
  split
  · exact f.check_soundP c T hD hcall h
  · rename_i hp
    exact f.check_soundInA c T hD hcall h (by simpa using hp)

/-- **Soundness of the ARMv7E-M checker** for a leaf function (no callees), with memory frame (`MeetsF`). -/
theorem Fn.check_soundF {prof : Profile} (f : Fn) (c : Code) (T : TokEnv32)
    (h : f.check prof c = true)
    (hn : f.callees = [] := by rfl) (hf : f.sig.isPartial = false := by rfl) :
    MeetsF prof c [(f.entry, f.byteSize)] f.entry T f.sig :=
  f.check_soundIn c T (fun _ hm => hm) (fun _ hp => by rw [hn] at hp; cases hp) h hf

/-- **Soundness of the ARMv7E-M checker** for a `partial` leaf function (`MeetsFP`): every
    finite prefix of a run from a precondition state is safe, and a return meets the
    postcondition (`ensures false`: it never returns). -/
theorem Fn.check_soundFP {prof : Profile} (f : Fn) (c : Code) (T : TokEnv32)
    (h : f.check prof c = true) (hn : f.callees = [] := by rfl) :
    MeetsFP prof c [(f.entry, f.byteSize)] f.entry T f.sig :=
  f.check_soundP c T (fun _ hm => hm) (fun _ hp => by rw [hn] at hp; cases hp) h

/-- **Soundness of the ARMv7E-M checker** for a leaf function (`Meets`). -/
theorem Fn.check_sound {prof : Profile} (f : Fn) (c : Code) (T : TokEnv32)
    (h : f.check prof c = true)
    (hn : f.callees = [] := by rfl) (hf : f.sig.isPartial = false := by rfl) :
    Meets prof c [(f.entry, f.byteSize)] f.entry T f.sig :=
  (f.check_soundF c T h hn hf).meets

/-- **Hardware adequacy corollary**: a checked function running on actual loaded RAM bytes
    (mixed-width 16-bit/32-bit Thumb-2 halfwords) terminates cleanly and meets its signature. -/
theorem Fn.check_sound_hw {prof : Profile} (f : Fn) (c : Code) (T : TokEnv32) {D : Dom32}
    (hD : Machine.Dom.sub [(f.entry, f.byteSize)] D)
    (hcall : f.CalleesOk prof c D T)
    (h : f.check prof c = true)
    {ιp : Val} {F : TokFp32} {s0 : State}
    (he : Entry D f.entry s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig T ιp F s0)
    (hload : c.Loaded s0.mem)
    (hprot : Protected c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig T).perm (ιp, F) s0))
    (hf : f.sig.isPartial = false := by rfl) :
    (∀ t, HwRun prof D s0 t → InD D t →
      (∃ t', HwStep prof t t') ∧
        ∀ t', HwStep prof t t' → Step prof c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig T).perm (ιp, F) s0) t t') ∧
    (∀ t, HwRun prof D s0 t → ¬ InD D t → (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig T).Done (ιp, F) s0 t) ∧
    (¬ ∃ seq : Nat → State, seq 0 = s0 ∧ ∀ n, InD D (seq n) ∧ HwStep prof (seq n) (seq (n + 1))) :=
  VerifiedImg.hw (f.check_soundIn c T hD hcall h hf).meets (a := (ιp, F)) he hpre hprot hload

/-! ## Multi-function program soundness (`Prog.check_sound`) -/

/-- Every library entry meets its signature: `MeetsF`, or `MeetsFP` if it is `partial`. -/
def Lib.Ok (prof : Profile) (c : Code) (T : TokEnv32) (L : Lib) : Prop :=
  ∀ e σ Dg, L.lookup e = some (σ, Dg) → MeetsFA prof c Dg e T σ

theorem apartFrom_spec {f : Fn} {Dg : Dom32} (h : f.apartFrom Dg = true) :
    ∀ a, Machine.Dom.mem [(f.entry, f.byteSize)] a → ¬ Dg.mem a := by
  unfold Fn.apartFrom at h
  rw [List.all_eq_true] at h
  intro a ha hDg
  simp only [Machine.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq] at ha
  rw [Machine.Dom.mem, List.any_eq_true] at hDg
  obtain ⟨r, hr, har⟩ := hDg
  simp only [decide_eq_true_eq] at har
  have hap := of_decide_eq_true (h r hr)
  have h1 : (a - f.entry).toNat < f.byteSize := ha
  have h2 : (a - r.1).toNat < r.2 := har
  -- Disjoint modular intervals [f.entry, f.entry + f.byteSize) and [r.1, r.1 + r.2)
  have hsum1 : (r.1 - f.entry).toNat + (f.entry - r.1).toNat = 2 ^ 32 ∨ r.1 = f.entry := by
    by_cases heq : r.1 = f.entry
    · exact .inr heq
    · left
      have hne : r.1.toNat ≠ f.entry.toNat := fun h' => heq (BitVec.eq_of_toNat_eq h')
      have hr := r.1.isLt; have hf := f.entry.isLt
      simp only [BitVec.toNat_sub]; omega
  have htri : (a - f.entry).toNat = ((r.1 - f.entry).toNat + (a - r.1).toNat) % 2 ^ 32 := by
    have : a - f.entry = (r.1 - f.entry) + (a - r.1) := by bv_omega
    rw [this, BitVec.toNat_add]
  rcases hsum1 with hsum | heq
  · omega
  · rw [heq] at hap; simp at hap; omega

theorem domIn_sub_self (f : Fn) (L : Lib) :
    Machine.Dom.sub [(f.entry, f.byteSize)] (f.domIn L) := by
  intro a ha
  unfold Fn.domIn
  unfold Machine.Dom.mem at ha ⊢
  simp only [List.any_cons, List.any_nil, Bool.or_false] at ha ⊢
  rw [Bool.or_eq_true]; exact .inl ha

theorem domIn_sub_callee {f : Fn} {L : Lib} {p : Addr32 × NoCompiler.Typed.Sig} {σ : NoCompiler.Typed.Sig} {Dg : Dom32}
    (hp : p ∈ f.callees) (hlu : L.lookup p.1 = some (σ, Dg)) :
    Machine.Dom.sub Dg (f.domIn L) := by
  intro a ha
  unfold Fn.domIn
  unfold Machine.Dom.mem at ha ⊢
  rw [List.any_cons, Bool.or_eq_true]
  right
  rw [List.any_eq_true] at ha ⊢
  obtain ⟨r, hr, har⟩ := ha
  refine ⟨r, List.mem_flatMap.2 ⟨p, hp, ?_⟩, har⟩
  rw [hlu]; exact hr

theorem Prog.check_sound {prof : Profile} {c : Code} {T : TokEnv32} {L : Lib}
    (fs : List Fn) (hL : Lib.Ok prof c T L)
    (h : Prog.check prof c L fs = true) :
    Lib.Ok prof c T (Prog.lib L fs) := by
  induction fs generalizing L with
  | nil => exact hL
  | cons f rest ih =>
    unfold Prog.check at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hfc, hcalls⟩, hrest⟩ := h
    have hcalOk : f.CalleesOkA prof c (f.domIn L) T := by
      intro p hp
      unfold Fn.callsOk at hcalls
      rw [List.all_eq_true] at hcalls
      have hc := hcalls p hp
      cases hlu : L.lookup p.1 with
      | none => rw [hlu] at hc; cases hc
      | some sg =>
        rcases sg with ⟨σ, Dg⟩
        rw [hlu] at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨hσ, hap⟩ := hc
        subst hσ
        exact ⟨Dg, domIn_sub_callee hp hlu, apartFrom_spec hap, hL p.1 p.2 Dg hlu⟩
    have hfMeets : MeetsFA prof c (f.domIn L) f.entry T f.sig :=
      f.check_soundA c T (domIn_sub_self f L) hcalOk hfc
    have hL' : Lib.Ok prof c T ((f.entry, f.sig, f.domIn L) :: L) := by
      intro e σ Dg hlu
      simp only [List.lookup] at hlu
      cases heq : (e == f.entry) with
      | true =>
        rw [heq] at hlu; cases hlu
        have : e = f.entry := eq_of_beq heq
        subst this; exact hfMeets
      | false =>
        rw [heq] at hlu
        exact hL e σ Dg hlu
    exact ih hL' hrest

theorem Prog.meets_of_mem {prof : Profile} {c : Code} {T : TokEnv32} {L : Lib}
    {fs : List Fn} (hL : Lib.Ok prof c T L)
    (h : Prog.check prof c L fs = true)
    {e : Addr32} {σ : NoCompiler.Typed.Sig} {Dg : Dom32}
    (hlu : (Prog.lib L fs).lookup e = some (σ, Dg)) :
    MeetsFA prof c Dg e T σ :=
  Prog.check_sound fs hL h e σ Dg hlu

end NoCompiler.ISA.Armv7EM.Typed
