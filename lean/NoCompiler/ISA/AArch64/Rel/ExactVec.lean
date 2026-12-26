import NoCompiler.ISA.AArch64.Rel.Hand

/-! Exact vector observations of the shared AArch64 path checker. -/
namespace NoCompiler.ISA.AArch64.Rel.ExactVec

open NoCompiler.Rel NoCompiler.Rel.Gen Arm64

/-- Compare selected 64-bit halves as raw bits, including NaN payloads and signed zero. -/
def ObsEq (obs : Rel.Obs) (halves : List (Nat × Nat)) (s l r : Arm64.State) : Prop :=
  obs.Eq s l r ∧ l.pstate = r.pstate ∧
    ∀ q ∈ halves, laneN (vreg l q.1) 64 q.2 = laneN (vreg r q.1) 64 q.2

def allHalves : List (Nat × Nat) :=
  (List.range 32).flatMap fun r => [(r, 0), (r, 1)]

private def flagSlot (r : Nat) : Prop := 32 ≤ r ∧ r < 39
  deriving Decidable

private def flagEntry (e : Word) : Side :=
  { entrySide e with regs := fun r =>
      if (flagSlot r) then .br .bne (.var r) (.lit 0) else .var r }

private def flagEnv (s : Arm64.State) : Env :=
  { entryEnv (M := mach) s with w := fun r =>
      if (flagSlot r) then bool64 (flagOf s.pstate (r - 32)) else Gen.regN (M := mach) s r }

private theorem flagEntry_rep (s : Arm64.State) (e : Word) (pc : s.pc = e)
    (live : s.status = .Running) : Rep (flagEnv s) (flagEntry e) s := by
  refine ⟨pc, live, ?_, ?_, rfl, ?_⟩
  · intro r hr
    simp [Gen.get, flagEntry, flagEnv, flagSlot, Gen.regN, hr, show ¬32 ≤ r by omega]
  · intro k hk _
    have hk' : k < 7 := hk
    have slot : flagSlot (32 + k) := ⟨by omega, by omega⟩
    simp only [Gen.get, flagEntry, flagEnv, slot, ite_true, Nat.add_sub_cancel_left,
      Tm.B, Tm.eval, NoCompiler.Rel.V.W, evalBr]
    change (bool64 (flagOf s.pstate k) != 0) = flagOf s.pstate k
    cases flagOf s.pstate k <;> rfl
  · apply VRep.init
    intro r hr
    have notSlot : ¬flagSlot r := by unfold flagSlot; omega
    simp [flagEntry, flagEnv, notSlot, Gen.regN, hr, show ¬ r < 32 by omega] <;> rfl

def Pre (X : Cert) (s : Arm64.State) : Prop :=
  ∀ f ∈ X.pre, f.B (flagEnv s) = true

def PartialEquiv (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) (halves : List (Nat × Nat)) : Prop :=
  Core.PartialEquiv (NoCompiler.ISA.AArch64.Step cL Perm.top) (NoCompiler.ISA.AArch64.InD DL)
    (NoCompiler.ISA.AArch64.Step cR Perm.top) (NoCompiler.ISA.AArch64.InD DR)
    (fun s => s) (fun s => s.setPC eR) (fun s => s.pc = eL ∧ RelEntry DL DR s ∧ Pre X s)
    (ObsEq (obsOf X) halves)

def checks (dec : Path → Tm → Option Bool) (X : Cert)
    (halves : List (Nat × Nat)) : SegmentChecks where
  final := fun l r path =>
    (defaultChecks isa dec preservedRegs X).final l r path &&
      ((List.range 4).all fun k =>
        (get l (32 + k)).isB && (get r (32 + k)).isB &&
          eqUnder dec 4 path (.b2w (get l (32 + k))) (.b2w (get r (32 + k)))) &&
      halves.all fun (j, i) =>
        decide (j < 32 ∧ i < 2) && eqUnder dec 4 path (rdL l j 64 i) (rdL r j 64 i)

def checkWith (dec : Path → Tm → Option Bool)
    (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) (halves : List (Nat × Nat)) : Bool :=
  X.entryMemR == 0 && X.entryZone == 0 &&
    checkWithChecks isa (decLem X.lemmas dec) (checks (decLem X.lemmas dec) X halves)
      (fun _ _ path => path) cL DL cR DR X (flagEntry eL) (flagEntry eR)

theorem checkWith_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec)
    {cL : Code} {DL : Dom} {eL : Word} {cR : Code} {DR : Dom} {eR : Word}
    {X : Cert} {halves : List (Nat × Nat)}
    (checked : checkWith dec cL DL eL cR DR eR X halves = true) :
    PartialEquiv cL DL eL cR DR eR X halves := by
  intro s l r ⟨hpc, entry, hpre⟩ runL runR
  simp only [checkWith, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨hmem, _⟩, hcheck⟩ := checked
  have hdec' := decLem_sound (ls := X.lemmas) hdec
  have ctx : Gen.Ctx (M := mach) isa (flagEnv s) s DL DR X.entryMemR
      (mach.mem (mach.setPc s eR)) :=
    ⟨entry.retL, entry.retR, entry.retAligned,
      fun i hi => by simp [flagEnv, flagSlot, Gen.regN, hi, show ¬32 ≤ i by omega],
      rfl, fun h => absurd hmem h⟩
  have left := flagEntry_rep s eL hpc entry.live
  have right : Rep (flagEnv s) (flagEntry eR) (s.setPC eR) := by
    have eqEnv : flagEnv (s.setPC eR) = flagEnv s := by
      unfold flagEnv
      congr 1
    simpa only [eqEnv] using flagEntry_rep (s.setPC eR) eR rfl entry.live
  apply checkWith_sound_with (M := mach) (Inv := fun _ => True)
    (Observation := ObsEq (obsOf X) halves s) sym_sound hdec' hcheck
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    ctx left right rfl rfl (factsPath_holds hpre) trivial _ runL runR
  intro env a b path u v _ hp hfinal hctx ha hb hpc _
  simp only [checks, defaultChecks, Bool.and_eq_true] at hfinal
  obtain ⟨⟨⟨hcut, hregs, hmemory⟩, hflags⟩, hv⟩ := hfinal
  have hf := final_obs sym_sound hdec' hp hcut hregs hmemory hctx ha hb hpc
  obtain ⟨hPc, hlive, hrive, hregs, hmemory, hx⟩ := hf
  refine ⟨final_eq ⟨hPc, hlive, hrive, hregs, fun x h => hmemory x h rfl, hx⟩, ?_, ?_⟩
  · have same (k : Nat) (hk : k < 4) : flagOf u.pstate k = flagOf v.pstate k := by
      have flagCheck := List.all_eq_true.mp hflags k (List.mem_range.mpr hk)
      simp only [Bool.and_eq_true] at flagCheck
      obtain ⟨⟨hl, hr⟩, heq⟩ := flagCheck
      have eq := eqUnder_sound hdec' 4 path _ _ heq hp
      change bool64 ((get a (32 + k)).B env) = bool64 ((get b (32 + k)).B env) at eq
      have kBound : k < mach.nB := by change k < 7; omega
      rw [ha.2.2.2.1 k kBound hl, hb.2.2.2.1 k kBound hr] at eq
      change bool64 (flagOf u.pstate k) = bool64 (flagOf v.pstate k) at eq
      cases hu : flagOf u.pstate k <;> cases hv : flagOf v.pstate k <;> simp [hu, hv, bool64] at eq ⊢
    have hn : u.pstate.n = v.pstate.n := same 0 (by decide)
    have hz : u.pstate.z = v.pstate.z := same 1 (by decide)
    have hc : u.pstate.c = v.pstate.c := same 2 (by decide)
    have hv : u.pstate.v = v.pstate.v := same 3 (by decide)
    cases hU : u.pstate <;> cases hV : v.pstate <;> simpa [hU, hV] using And.intro hn (And.intro hz (And.intro hc hv))
  · intro q hq
    have h := List.all_eq_true.mp hv q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hj, hi⟩, heq⟩ := h
    have e := eqUnder_sound hdec' 4 path _ _ heq hp
    rw [rdL_W ha.2.2.2.2.2 hj (by decide) hi, rdL_W hb.2.2.2.2.2 hj (by decide) hi] at e
    exact e

def check (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) (halves : List (Nat × Nat)) : Bool :=
  checkWith (decArithWith (refutesT X.table X.search)) cL DL eL cR DR eR X halves

theorem check_sound {cL : Code} {DL : Dom} {eL : Word} {cR : Code} {DR : Dom} {eR : Word}
    {X : Cert} {halves : List (Nat × Nat)}
    (h : check cL DL eL cR DR eR X halves = true) :
    PartialEquiv cL DL eL cR DR eR X halves :=
  checkWith_sound (decArithWith_sound (refutesT_sound X.table X.search)) h

/-- The fixed slice contract compares every GPR, NZCV, both halves of every SIMD
    register, and every byte of memory. Certificates supply cut invariants. -/
def fixedObs : Rel.Obs := ⟨List.finRange 32, 0⟩

def FixedEquivalence (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) : Prop :=
  Core.PartialEquiv (NoCompiler.ISA.AArch64.Step cL Perm.top) (NoCompiler.ISA.AArch64.InD DL)
    (NoCompiler.ISA.AArch64.Step cR Perm.top) (NoCompiler.ISA.AArch64.InD DR)
    (fun s => s) (fun s => s.setPC eR) (fun s => s.pc = eL ∧ RelEntry DL DR s)
    (ObsEq fixedObs allHalves)

def checkFixedWith (dec : Path → Tm → Option Bool)
    (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert) : Bool :=
  X.pre.isEmpty && X.zone == 0 && decide (X.outs = fixedObs.outs) &&
    checkWith dec cL DL eL cR DR eR X allHalves

theorem checkFixedWith_sound {dec : Path → Tm → Option Bool} (sound : DecSound dec)
    {cL : Code} {DL : Dom} {eL : Word} {cR : Code} {DR : Dom} {eR : Word}
    {X : Cert} (checked : checkFixedWith dec cL DL eL cR DR eR X = true) :
    FixedEquivalence cL DL eL cR DR eR := by
  simp only [checkFixedWith, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨hp, hz⟩, ho⟩, hc⟩ := checked
  intro s l r ⟨hpc, he⟩ hl hr
  have pre : Pre X s := by simp [Pre, hp]
  have obs : obsOf X = fixedObs := by
    cases X
    simp_all [obsOf, fixedObs]
  exact obs ▸ checkWith_sound sound hc s l r ⟨hpc, he, pre⟩ hl hr

def checkFixed (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) : Bool :=
  checkFixedWith (decArithWith (refutesT X.table X.search)) cL DL eL cR DR eR X

theorem checkFixed_sound {cL : Code} {DL : Dom} {eL : Word} {cR : Code} {DR : Dom} {eR : Word}
    {X : Cert} (h : checkFixed cL DL eL cR DR eR X = true) :
    FixedEquivalence cL DL eL cR DR eR :=
  checkFixedWith_sound (decArithWith_sound (refutesT_sound X.table X.search)) h

def checkFixedH (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) (hand : HandRefs) : Bool :=
  checkFixedWith (decH hand (refutesT X.table X.search)) cL DL eL cR DR eR X

theorem checkFixedH_sound {cL : Code} {DL : Dom} {eL : Word} {cR : Code} {DR : Dom} {eR : Word}
    {X : Cert} {hand : HandRefs} (h : checkFixedH cL DL eL cR DR eR X hand = true)
    (hHand : HandOk hand) : FixedEquivalence cL DL eL cR DR eR :=
  checkFixedWith_sound (decH_sound hHand (refutesT_sound X.table X.search)) h


/-- Low halves that an AAPCS64 callee must return unchanged. -/
def savedD : List Nat := List.range' 8 8

/-- The replacement preserves each saved SIMD half relative to its own entry.
    This is a partial correctness statement under the same entry contract as the pair. -/
def PreservesD (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) : Prop :=
  Core.PartialEquiv (NoCompiler.ISA.AArch64.Step cL Perm.top) (NoCompiler.ISA.AArch64.InD DL)
    (NoCompiler.ISA.AArch64.Step cR Perm.top) (NoCompiler.ISA.AArch64.InD DR)
    (fun s => s) (fun s => s.setPC eR) (fun s => s.pc = eL ∧ RelEntry DL DR s ∧ Pre X s)
    (fun s _ r => ∀ j, 8 ≤ j → j < 16 → laneN (vreg r j) 64 0 = laneN (vreg s j) 64 0)

def savedChecks (dec : Path → Tm → Option Bool) : SegmentChecks where
  final := fun _ r path => savedD.all fun j =>
    eqUnder dec 4 path (rdL r j 64 0) (.var (vS j 0))

def checkSavedWith (dec : Path → Tm → Option Bool)
    (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert) : Bool :=
  X.entryMemR == 0 && X.entryZone == 0 &&
    (X.cuts.all fun C => savedD.all fun j => decide (vS j 0 ∉ C.vars)) &&
    checkWithChecks isa (decLem X.lemmas dec) (savedChecks (decLem X.lemmas dec))
      (fun _ _ path => path) cL DL cR DR X (flagEntry eL) (flagEntry eR)

theorem checkSavedWith_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec)
    {cL : Code} {DL : Dom} {eL : Word} {cR : Code} {DR : Dom} {eR : Word}
    {X : Cert} (checked : checkSavedWith dec cL DL eL cR DR eR X = true) :
    PreservesD cL DL eL cR DR eR X := by
  intro s l r ⟨hpc, entry, hpre⟩ runL runR
  simp only [checkSavedWith, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨hmem, _⟩, fresh⟩, hcheck⟩ := checked
  have hdec' := decLem_sound (ls := X.lemmas) hdec
  have ctx : Gen.Ctx (M := mach) isa (flagEnv s) s DL DR X.entryMemR
      (mach.mem (mach.setPc s eR)) :=
    ⟨entry.retL, entry.retR, entry.retAligned,
      fun i hi => by simp [flagEnv, flagSlot, Gen.regN, hi, show ¬32 ≤ i by omega],
      rfl, fun h => absurd hmem h⟩
  have left := flagEntry_rep s eL hpc entry.live
  have right : Rep (flagEnv s) (flagEntry eR) (s.setPC eR) := by
    have eqEnv : flagEnv (s.setPC eR) = flagEnv s := by
      unfold flagEnv
      congr 1
    simpa only [eqEnv] using flagEntry_rep (s.setPC eR) eR rfl entry.live
  let Inv := fun env : Env => ∀ j ∈ savedD, env.w (vS j 0) = laneN (vreg s j) 64 0
  have init : Inv (flagEnv s) := by
    intro j hj
    obtain ⟨h8, h16⟩ := List.mem_range'_1.mp hj
    have e := left.2.2.2.2.2 j (by omega) 0
    have layout : (flagEntry eL).regs (vL j) = .var (vL j) := by
      simp [flagEntry, flagSlot, vL, show ¬ 64 + 17 * j < 39 by omega]
    have value : (flagEntry eL).regs (vS j 0) = .var (vS j 0) := by
      simp [flagEntry, flagSlot, vS, show ¬ 64 + 17 * j + 1 < 39 by omega]
    rw [layout, value] at e
    exact e (by change 0 < 128 / 64; decide)
  apply checkWith_sound_with (M := mach) (Inv := Inv)
    (Observation := fun _ v => ∀ j, 8 ≤ j → j < 16 →
      laneN (vreg v j) 64 0 = laneN (vreg s j) 64 0) sym_sound hdec' hcheck
    (fun _ _ _ _ _ h => h) _ ctx left right rfl rfl (factsPath_holds hpre) init _ runL runR
  · intro C cr a b path env u v hc inv _ _ _ j hj
    simp only [startEnv, Env.cutUsing, pin_none (fresh C hc j hj)]
    exact inv j hj
  · intro env a b path u v inv hp hfinal _ _ hb _ _ j h8 h16
    have hj : j ∈ savedD := List.mem_range'_1.mpr ⟨h8, by omega⟩
    have he := eqUnder_sound hdec' 4 path _ _ (List.all_eq_true.mp hfinal j hj) hp
    rw [rdL_W hb.2.2.2.2.2 (by omega) (by decide) (by decide)] at he
    exact he.trans (inv j hj)

def checkSaved (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) : Bool :=
  checkSavedWith (decArithWith (refutesT X.table X.search)) cL DL eL cR DR eR X

theorem checkSaved_sound {cL : Code} {DL : Dom} {eL : Word} {cR : Code} {DR : Dom} {eR : Word}
    {X : Cert} (checked : checkSaved cL DL eL cR DR eR X = true) :
    PreservesD cL DL eL cR DR eR X :=
  checkSavedWith_sound (decArithWith_sound (refutesT_sound X.table X.search)) checked

end NoCompiler.ISA.AArch64.Rel.ExactVec
