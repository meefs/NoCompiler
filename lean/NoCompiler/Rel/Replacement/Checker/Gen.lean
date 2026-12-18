import NoCompiler.Rel.Checker.Gen.Sound
import NoCompiler.Core.RelComposition

/-!
The ISA-generic relational checker (`NoCompiler.ISA.RV64.Rel.Gen`) as a region theorem between two *different* entry
states (docs/specification/replacement.md): the adapter the replacement composition consumes for
RV64Mixed, AArch64 and ARMv7E-M.

`checkWith_sound` (Rel/Gen/Sound.lean) starts the right side at the left entry state moved to the
right entry (`M.setPc s eR`). A replacement needs a right entry state `t` of its own whose memory
may differ: the candidate's code bytes, an added segment, a moved stack slot. With a certificate
in split-entry mode (`X.entryMemR ≠ 0`), the right side's memory is a separate variable, so the
checker's comparison is sound for any right memory; `checkWith_sound_split` states that for
concrete states, from the certificate's own entry facts, and concludes `FinalFrom`: equal results
and kept registers, and memory equal outside the stack zone *wherever the two entry memories
agreed*. With `X.entryMemR = 0` the two entry memories must be equal.

The statement mentions only `Core.Run` of the two machines and the certificate's facts; no
symbolic state appears (`ReplaceGen.splitEnv` is the valuation of the entry facts).
-/
namespace NoCompiler.Rel.Gen

section
variable {Img DomT : Type} {M : Mach Img DomT}

/-- The valuation of a split entry: registers from the left state, memory `0` the left memory,
    memory `X.entryMemR` (when not `0`) the right one. -/
def splitEnv (X : Cert) (s t : M.S) : Env :=
  ⟨regN s, fun _ _ => 0,
    fun i => if i = X.entryMemR ∧ X.entryMemR ≠ 0 then M.mem t else M.mem s, M.uf⟩

/-- The certificate's entry facts on a split entry (`Pre` when the memories are the same). -/
def PreSplit (X : Cert) (s t : M.S) : Prop := ∀ f ∈ X.pre, f.B (splitEnv X s t) = true

/-- The right entry state of a replacement: the left one's registers and further state, at the
    right entry, running, with its own memory (the same memory unless split-entry). -/
structure SplitEntry (X : Cert) (eR : Word) (s t : M.S) : Prop where
  pc : M.pc t = eR
  live : M.live t
  xinit : M.xinit t
  regs : ∀ r, r < 32 → M.reg t r = M.reg s r
  xw : ∀ r, 64 ≤ r → M.xw t r = M.xw s r
  mem : X.entryMemR = 0 → M.mem t = M.mem s

theorem splitEnv_w (X : Cert) (s t : M.S) (r : Nat) : (splitEnv X s t).w r = regN s r := rfl

theorem splitEnv_m0 (X : Cert) (s t : M.S) : (splitEnv X s t).m 0 = M.mem s := by
  simp only [splitEnv]
  split
  · next h => exact absurd (h.1 ▸ rfl) h.2
  · rfl

theorem splitEnv_mR (X : Cert) (s t : M.S) (h : SplitEntry X eR s t) :
    (splitEnv X s t).m X.entryMemR = M.mem t := by
  simp only [splitEnv]
  by_cases hz : X.entryMemR = 0
  · rw [if_neg (fun h' => h'.2 hz), h.mem hz]
  · rw [if_pos ⟨trivial, hz⟩]

theorem splitLeft_rep (ra : Nat) (X : Cert) (s t : M.S) (e : Word) (he : M.pc s = e)
    (hx : M.live s) (hxi : M.xinit s) :
    Rep M ra (splitEnv X s t) (entrySide e) s := by
  refine ⟨he, hx, ?_, ?_, ?_, ?_⟩
  · intro r hr; simp [Gen.get, entrySide, splitEnv, regN, hr]
  · intro k _ hb; simp [Gen.get, entrySide, Tm.isB] at hb
  · show M.mem s = (Tm.mvar 0).M (splitEnv X s t)
    simp only [Tm.M, Tm.eval, V.M]
    exact (splitEnv_m0 X s t).symm
  · apply M.xrep_init _ _ _ hxi
    intro r hr
    exact ⟨(fun w h => by cases h), by simp [entrySide, Tm.W, Tm.eval, splitEnv, regN, hr,
      show ¬ r < 32 by omega]⟩

theorem splitRight_rep (ra : Nat) (X : Cert) (s t : M.S) (eR : Word) (h : SplitEntry X eR s t) :
    Rep M ra (splitEnv X s t) (X.rightEntry eR) t := by
  refine ⟨h.pc, h.live, ?_, ?_, ?_, ?_⟩
  · intro r hr; simp [Gen.get, Cert.rightEntry, entrySide, splitEnv, regN, hr, h.regs r hr]
  · intro k _ hb; simp [Gen.get, Cert.rightEntry, entrySide, Tm.isB] at hb
  · show M.mem t = (Tm.mvar X.entryMemR).M (splitEnv X s t)
    simp only [Tm.M, Tm.eval, V.M]
    exact (splitEnv_mR X s t h).symm
  · apply M.xrep_init _ _ _ h.xinit
    intro r hr
    exact ⟨(fun w h => by cases h), by simp [Cert.rightEntry, entrySide, Tm.W, Tm.eval, splitEnv,
      regN, hr, show ¬ r < 32 by omega, h.xw r hr]⟩

variable {I : Isa Img DomT} {keep : List Reg} {dec : Path → Tm → Option Bool} {cL cR : Img}
  {DL DR : DomT} {eL eR : Word} {X : Cert}

/-- **Split-entry soundness.** An accepted certificate: from a left entry `s` (at `eL`, live,
    `xinit`, return address outside both regions and `retOk`) and a right entry `t` that is `s`'s
    registers at `eR` with its own memory (`SplitEntry`), under the certificate's entry facts,
    any two finished runs end alike: same pc, live, equal results and kept registers, memory equal
    outside the stack zone wherever `s` and `t` agreed, `xinit`. -/
theorem checkWith_sound_split (hI : Sym M I) (hdec : DecSound dec)
    (hck : checkWith I dec keep cL DL eL cR DR eR X = true) {s t l r : M.S}
    (hpc : M.pc s = eL) (hlive : M.live s) (hxinit : M.xinit s)
    (hretL : ¬ M.inDom DL (M.retPc (M.reg s I.ra))) (hretR : ¬ M.inDom DR (M.retPc (M.reg s I.ra)))
    (hretOk : M.retOk (M.reg s I.ra)) (ht : SplitEntry X eR s t) (hpre : PreSplit X s t)
    (runL : Core.Run (M.step cL) (M.inD DL) s l) (runR : Core.Run (M.step cR) (M.inD DR) t r) :
    FinalFrom keep I X.outs X.zone s l r (M.mem t) := by
  have era : (splitEnv X s t).w I.ra = M.reg s I.ra := by simp [splitEnv, regN, hI.ra_lt]
  have ctx : Ctx I (splitEnv X s t) s DL DR X.entryMemR (M.mem t) :=
    ⟨by rw [era]; exact hretL, by rw [era]; exact hretR, by rw [era]; exact hretOk,
      fun i hi => by simp [splitEnv, regN, hi], rfl,
      fun _ => ⟨splitEnv_m0 X s t, splitEnv_mR X s t ht⟩⟩
  exact checkWith_sound_fromEntries hI (decLem_sound hdec) hck ctx
    (splitLeft_rep I.ra X s t eL hpc hlive hxinit) (splitRight_rep I.ra X s t eR ht)
    rfl rfl (factsPath_holds hpre) runL runR

/-- The common-entry case: the right entry is the left state at `eR` (`checkWith_sound`'s
    setting) satisfies `SplitEntry` whenever the memory is shared. -/
theorem SplitEntry.setPc (X : Cert) (s : M.S) (eR : Word) (hv : M.pcValid eR) (hlive : M.live s)
    (hxi : M.xinit s) : SplitEntry X eR s (M.setPc s eR) :=
  ⟨M.setPc_pc s eR hv, (M.setPc_live s eR).2 hlive, (M.setPc_xinit s eR).2 hxi,
    fun r _ => M.setPc_reg s eR r, fun r _ => M.setPc_xw s eR r, fun _ => M.setPc_mem s eR⟩


/-! ## As a `Core.RegionRefines` (one adapter for every `NoCompiler.ISA.RV64.Rel.Gen` ISA) -/

/-- The region contract of an accepted `NoCompiler.ISA.RV64.Rel.Gen` certificate.
    - `Rin`: the split-entry hypotheses of `checkWith_sound_split`, plus a right-side precondition
      `PreR` under which the candidate region is total.
    - `Rout`: its `FinalFrom`. -/
def genContract (keep : List Reg) (I : Isa Img DomT) (X : Cert) (DL DR : DomT) (eL eR : Word)
    (PreR : M.S → Prop) : Core.RegionContract M.S where
  Rin s t := M.pc s = eL ∧ M.live s ∧ M.xinit s ∧ ¬ M.inDom DL (M.retPc (M.reg s I.ra)) ∧
    ¬ M.inDom DR (M.retPc (M.reg s I.ra)) ∧ M.retOk (M.reg s I.ra) ∧ SplitEntry X eR s t ∧
    PreSplit X s t ∧ PreR t
  Rout s t l r := FinalFrom keep I X.outs X.zone s l r (M.mem t)

/-- **`NoCompiler.ISA.RV64.Rel.Gen` certificates give `RegionRefines`.**
    - The partial part is `checkWith_sound_split`.
    - The termination part is the candidate region's totality under `PreR` (`totR`). `NoCompiler.ISA.RV64.Rel.Gen` proves
      nothing about termination; an ISA's typed checker supplies `totR`.
    - No ISA-specific statement appears here: RV64Mixed, AArch64 and ARMv7E-M reuse this one adapter. -/
theorem regionRefines_of_gen (hI : Sym M I) (hdec : DecSound dec)
    (hck : checkWith I dec keep cL DL eL cR DR eR X = true) {PreR : M.S → Prop}
    (totR : ∀ t, PreR t → Core.Exec (M.step cR) (M.inD DR) (fun _ => True) t) :
    Core.RegionRefines (M.step cL) (M.step cR) (M.inD DL) (M.inD DR)
      (genContract keep I X DL DR eL eR PreR) := by
  rintro s t ⟨hpc, hlive, hxi, hL, hR, hok, ht, hpre, hPR⟩
  exact ⟨fun _ l r _ hl hr => checkWith_sound_split hI hdec hck hpc hlive hxi hL hR hok ht hpre hl hr,
    fun _ => totR t hPR⟩


/-- Lift an accepted relational certificate to a function using a typed
original execution and checked connections at the region boundaries. -/
theorem totalRefineFunction_of_gen (hI : Sym M I) (hdec : DecSound dec)
    (hck : checkWith I dec keep cL DL eL cR DR eR X = true)
    {PreR wholeL wholeR prefixL prefixR : M.S → Prop}
    {obs : M.S → M.S → Prop} {s t : M.S}
    (totR : ∀ u, PreR u → Core.Exec (M.step cR) (M.inD DR) (fun _ => True) u)
    (prefixInL : ∀ u, prefixL u → wholeL u)
    (prefixInR : ∀ u, prefixR u → wholeR u)
    (regionInL : ∀ u, M.inD DL u → wholeL u)
    (regionInR : ∀ u, M.inD DR u → wholeR u)
    (detL : Core.Det (M.step cL) wholeL) (detR : Core.Det (M.step cR) wholeR)
    (original : Core.Exec (M.step cL) wholeL (fun _ => True) s)
    (matchPrefix : ∀ a, Core.Run (M.step cL) prefixL s a →
      ∃ b, Core.Run (M.step cR) prefixR t b ∧ (genContract keep I X DL DR eL eR PreR).Rin a b)
    (continuation : ∀ a b l r f,
      Core.Run (M.step cL) prefixL s a → Core.Run (M.step cR) prefixR t b →
      (genContract keep I X DL DR eL eR PreR).Rout a b l r → Core.Run (M.step cL) wholeL l f →
      ∃ g, Core.Run (M.step cR) wholeR r g ∧ obs f g) :
    Core.TotalRefine (M.step cL) (M.step cR) wholeL wholeR obs s t :=
  (regionRefines_of_gen hI hdec hck totR).totalRefineFunction
    prefixInL prefixInR regionInL regionInR detL detR original matchPrefix continuation

end

end NoCompiler.Rel.Gen
