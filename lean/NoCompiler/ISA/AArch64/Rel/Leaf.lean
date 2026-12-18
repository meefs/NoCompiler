import NoCompiler.Core.Refine
import NoCompiler.ISA.AArch64.Ext.Lemmas
import NoCompiler.ISA.AArch64.Rel.ExactVec

/-! Termination evidence for straight-line functions. The path checker remains
responsible for equivalence. The fixed exact route additionally checks FPSR preservation. -/
namespace NoCompiler.ISA.AArch64.Rel.ExactVec

def Leaf (c : Code) (D : Dom) (pc : Word) (keepFPSR : Bool := true) : Prop :=
  ∀ s : Arm64.State, s.pc = pc → s.status = .Running → ¬ D.mem (reg s Reg.x30) →
    ∃ t, Core.Run (Step c Perm.top) (InD D) s t ∧ (keepFPSR = true → t.fpsr = s.fpsr) ∧
      t.pc = reg s Reg.x30 ∧ t.status = .Running ∧
      Core.Exec (Step c Perm.top) (InD D) (· = t) s

private theorem advance {c : Code} {D : Dom} {s t : Arm64.State} {i : Arm64.Instr}
    (inside : D.mem s.pc) (live : s.status = .Running)
    (atPc : instrAt c s.pc = some i) (ok : InstrOk Perm.top i s)
    (running : (exec i s).status = .Running)
    (tail : Core.Exec (Step c Perm.top) (InD D) (· = t) (exec i s)) :
    Core.Exec (Step c Perm.top) (InD D) (· = t) s :=
  .step ⟨inside, live⟩ ⟨_, .exec live atPc ok running⟩
    (fun _ step => (Step.upstream atPc ok step).1.symm ▸ tail)

def instruction (c : Code) (pc : Word) := (instrAt c pc).getD .nop

theorem next {keep : Bool} {c : Code} {D : Dom} {pc : Word}
    (inside : D.mem pc)
    (fetch : instrAt c pc = some (instruction c pc))
    (effect : ∀ s : Arm64.State, let a := { s with pc, status := .Running }
      let b := exec (instruction c pc) a
      InstrOk Perm.top (instruction c pc) a ∧ b.status = .Running ∧
      b.pc = pc + 4 ∧ (keep = true → b.fpsr = a.fpsr) ∧ reg b Reg.x30 = reg a Reg.x30)
    (tail : Leaf c D (pc + 4) keep) : Leaf c D pc keep := by
  intro s hp hs hr
  have e : ({s with pc, status := .Running} : Arm64.State) = s := by rw [← hp, ← hs]
  have h := effect s
  dsimp only at h
  rw [e] at h
  obtain ⟨ok, running, fall, fpsr, lr⟩ := h
  obtain ⟨t, run, fp, addr, status, total⟩ := tail _ fall running (lr ▸ hr)
  have decoded : instrAt c s.pc = some (instruction c pc) := by rw [hp]; exact fetch
  exact ⟨t, .step ⟨hp ▸ inside, hs⟩ (.exec hs decoded ok running) run,
    fun h => (fp h).trans (fpsr h), addr.trans lr, status,
    advance (hp ▸ inside) hs decoded ok running total⟩

theorem ret {keep : Bool} {c : Code} {D : Dom} {pc : Word} (inside : D.mem pc)
    (fetch : instrAt c pc = some (.ret .lr)) :
    Leaf c D pc keep := by
  intro s hp hs hr
  subst pc
  have outside : ¬ InD D (exec (.ret .lr) s) := fun h => hr h.1
  exact ⟨_, .step ⟨inside, hs⟩ (.exec hs fetch trivial hs) (.done outside), fun _ => rfl,
    rfl, hs, advance inside hs fetch trivial hs (.done ⟨outside, rfl⟩)⟩

/-- The concrete entry contract includes totality of both sides. -/
def FixedRefinement (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) : Prop :=
  Leaf cL DL eL ∧ Leaf cR DR eR ∧ FixedEquivalence cL DL eL cR DR eR ∧
  ∀ s : Arm64.State, s.pc = eL → RelEntry DL DR s →
    Core.TotalRefine (Step cL Perm.top) (Step cR Perm.top) (InD DL) (InD DR)
      (fun l r => ObsEq fixedObs allHalves s l r ∧ l.fpsr = r.fpsr) s (s.setPC eR)

theorem refineFixed {cL : Code} {DL : Dom} {eL : Word} {cR : Code} {DR : Dom} {eR : Word}
    (checked : FixedEquivalence cL DL eL cR DR eR)
    (left : Leaf cL DL eL) (right : Leaf cR DR eR) : FixedRefinement cL DL eL cR DR eR := by
  refine ⟨left, right, checked, ?_⟩
  intro s pc entry
  obtain ⟨l, _, fl, _, _, original⟩ := left s pc entry.live entry.retL
  obtain ⟨r, _, fr, _, _, total⟩ := right (s.setPC eR) rfl entry.live entry.retR
  apply Core.TotalRefine.of_exec original total
  intro t u lt ru
  have orig : t = l := Core.Exec.run_all (fun _ _ _ _ h => h) original t lt
  have eq : u = r := Core.Exec.run_all (fun _ _ _ _ h => h) total u ru
  refine ⟨checked s t u ⟨pc, entry⟩ lt ru, ?_⟩
  rw [orig, eq, fl rfl, fr rfl]
  rfl

end NoCompiler.ISA.AArch64.Rel.ExactVec

/-- Elaborate the progress obligations from the actual decoder. The producer
supplies neither a step count nor any instruction-specific proof. -/
macro "verify_leaf" : tactic => `(tactic|
  (repeat
    first
    | exact NoCompiler.ISA.AArch64.Rel.ExactVec.ret (by decide +kernel) rfl
    | (apply NoCompiler.ISA.AArch64.Rel.ExactVec.next
       · decide +kernel
       · rfl
       · intro s
         refine ⟨?_, rfl, rfl, ?_, rfl⟩
         · first | exact True.intro | exact NoCompiler.Machine.Perm.top_canRead _ _ | exact NoCompiler.Machine.Perm.top_canWrite _ _
         · intro h; first | rfl | cases h)))
