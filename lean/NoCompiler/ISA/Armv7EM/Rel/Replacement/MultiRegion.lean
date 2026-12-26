import NoCompiler.Rel.Replacement.MultiRegion
import NoCompiler.ISA.Armv7EM.Lowering

/-!
# ARMv7E-M (Thumb-2) instance of ISA-generic multi-region whole-program replacement

Instantiates `NoCompiler.Rel.Replacement.MultiRegion.MixedMach 32` for ARMv7E-M / Thumb-2 using
`NoCompiler.ISA.Armv7EM.Lowering.isa prof` (bare-metal: no syscalls, `isHandoff := False`).

- `thumbMach prof`: bare-metal `MixedMach 32` over `NoCompiler.ISA.Armv7EM.Code`.
- `step_iff_thumbStep`: pointwise equivalence with `NoCompiler.ISA.Armv7EM.Step prof c (Machine.Perm.top 32)` on any
  domain `P` whose instructions lower under `NoCompiler.ISA.Armv7EM.Lowering.isa prof`.
- `refineMM_step`: lifts `NoCompiler.Rel.Replacement.MultiRegion.refineMM (thumbMach prof)` directly to
  `Core.TotalRefine (NoCompiler.ISA.Armv7EM.Step prof codeL (Machine.Perm.top 32)) (NoCompiler.ISA.Armv7EM.Step prof codeR (Machine.Perm.top 32)) (NoCompiler.ISA.Armv7EM.InD P) (NoCompiler.ISA.Armv7EM.InD P)`.
-/
namespace NoCompiler.ISA.Armv7EM.Rel.Replacement.MultiRegion
open NoCompiler.Rel
open NoCompiler NoCompiler.Machine NoCompiler.Core NoCompiler.Rel.Replacement
open NoCompiler.Rel.Replacement.MultiRegion
open NoCompiler.Rel.Replacement.Safe (FaultFreeS TermS)

/-- ARMv7E-M running predicate: `s.halted = false`. -/
def live (s : NoCompiler.ISA.Armv7EM.State) : Prop := s.halted = false

theorem live_ag (prof : NoCompiler.ISA.Armv7EM.Profile) {Z : BitVec 32 → Prop} {s t : NoCompiler.ISA.Armv7EM.State}
    (ag : AgM (NoCompiler.ISA.Armv7EM.Lowering.isa prof) Z s t) : live s ↔ live t := by
  have h : s.halted = t.halted := congrArg (fun a => a.2.1) (agm_aux ag)
  simp [live, h]

/-- **Bare-metal ARMv7E-M / Thumb-2 `MixedMach 32`** over `NoCompiler.ISA.Armv7EM.Code`. -/
def thumbMach (prof : NoCompiler.ISA.Armv7EM.Profile) : MixedMach 32 :=
  MixedMach.ofBareLowering (NoCompiler.ISA.Armv7EM.Lowering.isa prof) NoCompiler.ISA.Armv7EM.Code (fun c pc => c.instr pc)
    live (live_ag prof)

theorem inP_iff (prof : NoCompiler.ISA.Armv7EM.Profile) (P : Machine.Dom 32) (s : NoCompiler.ISA.Armv7EM.State) :
    inP (thumbMach prof) P s ↔ NoCompiler.ISA.Armv7EM.InD P s := Iff.rfl

/-- Every instruction in `c` at pcs of `P` lowers to a `sys`-free micro-op list under `prof`. -/
def CodeLowered (prof : NoCompiler.ISA.Armv7EM.Profile) (c : NoCompiler.ISA.Armv7EM.Code) (P : Machine.Dom 32) : Prop :=
  ∀ pc, P.mem pc → ∀ i, c.instr pc = some i → lowerOk (NoCompiler.ISA.Armv7EM.Lowering.isa prof) i = true

/-- Pointwise equivalence between `(thumbMach prof).step () c` and `NoCompiler.ISA.Armv7EM.Step prof c (Machine.Perm.top 32)`
    on `P`. -/
theorem step_iff_thumbStep {prof : NoCompiler.ISA.Armv7EM.Profile} {c : NoCompiler.ISA.Armv7EM.Code} {P : Machine.Dom 32}
    (hlow : CodeLowered prof c P) {s t : NoCompiler.ISA.Armv7EM.State} (hs : NoCompiler.ISA.Armv7EM.InD P s) :
    (thumbMach prof).step () c s t ↔ NoCompiler.ISA.Armv7EM.Step prof c (Machine.Perm.top 32) s t := by
  constructor
  · intro h
    obtain ⟨i, _, hci, _, _, hiok, hex⟩ := h
    exact .exec hs.2 hci hiok hex
  · intro h
    cases h with
    | exec _ hi hiok hex =>
      obtain ⟨ops, hl, hsf⟩ := lowerOk_spec (hlow s.pc hs.1 _ hi)
      exact ⟨_, ops, hi, hl, hsf, hiok, hex⟩

/-- A segment certificate on `NoCompiler.ISA.Armv7EM.Step` gives a `Seg (thumbMach prof)`. -/
def segOfThumbStep {prof : NoCompiler.ISA.Armv7EM.Profile} {codeL codeR : NoCompiler.ISA.Armv7EM.Code} {P : Machine.Dom 32}
    {Z : BitVec 32 → Prop} (hL : CodeLowered prof codeL P) (hR : CodeLowered prof codeR P)
    (D : Machine.Dom 32) (e : BitVec 32) (Pre : NoCompiler.ISA.Armv7EM.State → Prop)
    (hsub : ∀ pc, D.mem pc → P.mem pc)
    (hmatch : ∀ l r, live l → l.pc = e → Pre l → AgM (NoCompiler.ISA.Armv7EM.Lowering.isa prof) Z l r →
      ∀ l', Core.Run (NoCompiler.ISA.Armv7EM.Step prof codeL (Machine.Perm.top 32)) (NoCompiler.ISA.Armv7EM.InD D) l l' →
        ∃ r', Core.Run (NoCompiler.ISA.Armv7EM.Step prof codeR (Machine.Perm.top 32)) (NoCompiler.ISA.Armv7EM.InD D) r r' ∧
          AgM (NoCompiler.ISA.Armv7EM.Lowering.isa prof) Z l' r') :
    Seg (thumbMach prof) () codeL codeR Z where
  D := D
  e := e
  Pre := Pre
  matchR l r hl hpc hpre ag l' run := by
    have runT := run_of_step_iff (inP_iff prof D)
      (fun u _ hu => step_iff_thumbStep hL ⟨hsub _ hu.1, hu.2⟩) run
    obtain ⟨r', hr', ag'⟩ := hmatch l r hl hpc hpre ag l' runT
    refine ⟨r', run_of_step_iff (fun u => (inP_iff prof D u).symm)
      (fun u _ hu => (step_iff_thumbStep hR ⟨hsub _ hu.1, hu.2⟩).symm) hr', ag'⟩

/-- **Multi-region whole-program refinement directly on `NoCompiler.ISA.Armv7EM.Step`**: instantiates
    `NoCompiler.Rel.Replacement.MultiRegion.refineMM (thumbMach prof)` and transports across `step_iff_thumbStep`. -/
theorem refineMM_step {prof : NoCompiler.ISA.Armv7EM.Profile} {codeL codeR : NoCompiler.ISA.Armv7EM.Code} {P : Machine.Dom 32}
    {s0 r0 : NoCompiler.ISA.Armv7EM.State} {Z : BitVec 32 → Prop}
    {gs : List (Seg (thumbMach prof) () codeL codeR Z)}
    (hL : CodeLowered prof codeL P) (hR : CodeLowered prof codeR P)
    (hdisj : Disjoint (thumbMach prof) gs)
    (hfetch : ∀ pc, ¬ (unionD (thumbMach prof) gs).mem pc → codeL.instr pc = codeR.instr pc)
    (hsub : ∀ g ∈ gs, ∀ pc, g.D.mem pc → P.mem pc)
    (ag0 : AgM (NoCompiler.ISA.Armv7EM.Lowering.isa prof) Z s0 r0)
    (hsafe : FaultFreeS ((thumbMach prof).step () codeL) (inP (thumbMach prof) P) s0)
    (hterm : TermS ((thumbMach prof).step () codeL) (inP (thumbMach prof) P) s0)
    (hcfi : CfiHyps (thumbMach prof) () codeL codeR P s0 Z gs)
    (hentry : EntryHyps (thumbMach prof) () codeL codeR P s0 Z gs)
    (hmiss : MissHyp (thumbMach prof) () codeL P s0 (unionD (thumbMach prof) gs) Z) :
    Core.TotalRefine (NoCompiler.ISA.Armv7EM.Step prof codeL (Machine.Perm.top 32))
      (NoCompiler.ISA.Armv7EM.Step prof codeR (Machine.Perm.top 32))
      (NoCompiler.ISA.Armv7EM.InD P) (NoCompiler.ISA.Armv7EM.InD P) (InvMM (thumbMach prof) () codeL codeR P s0 Z gs) s0 r0 :=
  totalRefine_of_step_iff (inP_iff prof P) (inP_iff prof P)
    (fun _ _ hu => step_iff_thumbStep hL hu)
    (fun _ _ hu => step_iff_thumbStep hR hu)
    (refineMM (thumbMach prof) hdisj hfetch hsub ag0 hsafe hterm hcfi hentry hmiss
      (sysHyp_of_noHandoff (thumbMach prof) (fun _ h => h)))

/-- H-safe and H-term on `thumbMach prof` from an `NoCompiler.ISA.Armv7EM.Exec` proof on `P`. -/
theorem safe_term_of_exec {prof : NoCompiler.ISA.Armv7EM.Profile} {c : NoCompiler.ISA.Armv7EM.Code} {P : Machine.Dom 32}
    {Q : NoCompiler.ISA.Armv7EM.State → Prop} {s0 : NoCompiler.ISA.Armv7EM.State} (hlow : CodeLowered prof c P)
    (h : NoCompiler.ISA.Armv7EM.Exec prof c (Machine.Perm.top 32) P Q s0) :
    FaultFreeS ((thumbMach prof).step () c) (inP (thumbMach prof) P) s0 ∧
      TermS ((thumbMach prof).step () c) (inP (thumbMach prof) P) s0 :=
  NoCompiler.Rel.Replacement.MultiRegion.safe_term_of_exec (thumbMach prof)
    (exec_of_step_iff (fun u => (inP_iff prof P u).symm)
      (fun _ _ hu => (step_iff_thumbStep hlow hu).symm) h)

end NoCompiler.ISA.Armv7EM.Rel.Replacement.MultiRegion
