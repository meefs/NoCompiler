import NoCompiler.ISA.AArch64.Model.HardwareSteps
import NoCompiler.ISA.AArch64.Rel.Replacement.MultiRegion

/-! Lift one-sided executions of unchanged AArch64 code to paired hardware runs.
The original trace certifies that instruction fetches and reads miss the edits.
The proof uses the standard lowering congruence, including memory writes. -/
namespace NoCompiler.ISA.AArch64
open NoCompiler.Core Arm64 NoCompiler.Rel.Replacement NoCompiler.Rel.Replacement.MultiRegion

abbrev AgreeExcept (Z : Word → Prop) (l r : State) := AgM Lowering.isa Z l r

namespace AgreeExcept
variable {Z : Word → Prop} {l r : State}

theorem pc (h : AgreeExcept Z l r) : l.pc = r.pc := agm_pc h
theorem sp (h : AgreeExcept Z l r) : l.sp = r.sp := agm_reg h .sp
theorem regs (h : AgreeExcept Z l r) : l.regs = r.regs := by
  have e : ∀ i, l.regs.read i = r.regs.read i := fun i => agm_reg h (.gpr i)
  exact (show ∀ x y : RegFile, (∀ i, x.read i = y.read i) → x = y from by
    rintro ⟨x⟩ ⟨y⟩ eq; exact congrArg RegFile.mk (funext eq)) _ _ e

theorem mem (h : AgreeExcept Z l r) : MemZ Z l.mem r.mem := agm_mem h
theorem status (h : AgreeExcept Z l r) : l.status = r.status := by
  have eq := congrArg State.status (agm_aux h)
  exact eq
theorem vec (h : AgreeExcept Z l r) : l.vregs = r.vregs := by
  have eq := congrArg State.vregs (agm_aux h)
  exact eq

theorem perms (h : AgreeExcept Z l r) : PermEqZ (fun _ => False) l.mem r.mem := by
  have e : Lowering.eraseBytes l.mem = Lowering.eraseBytes r.mem := congrArg State.mem (agm_aux h)
  intro a _
  exact ⟨by rw [← Lowering.erase_perm, e, Lowering.erase_perm],
         by rw [← Lowering.erase_lazyFree, e, Lowering.erase_lazyFree]⟩

theorem fetch (h : AgreeExcept Z l r)
    (miss : ∀ j < 4, ¬ Z (l.pc + BitVec.ofNat 64 j)) :
    fetchMem l.mem l.pc = fetchMem r.mem l.pc := by
  have eq : l.mem.read32 l.pc = r.mem.read32 l.pc := by
    unfold Memory.read32
    rw [h.mem _ (miss 0 (by decide)), h.mem _ (miss 1 (by decide)),
        h.mem _ (miss 2 (by decide)), h.mem _ (miss 3 (by decide))]
  unfold fetchMem
  rw [eq, Adequacy.canExec_congr (m := r.mem) (m' := l.mem) (fun a => (h.perms a id).1)]

end AgreeExcept

/-- A successful lowered step whose fetch and data reads miss the replacement. -/
def UnchangedStep (Z : Word → Prop) (s u : State) : Prop :=
  LoweredStep Lowering.isa (fetchMem s.mem) Perm.top s u ∧
  (∀ j < 4, ¬ Z (s.pc + BitVec.ofNat 64 j)) ∧
  (∀ i ops, fetchMem s.mem s.pc = some i → Lowering.lower i = some ops →
    ∀ e ∈ (Machine.MOp.run Lowering.sem ops (Lowering.view s)).2, MissesRd Z e)

private theorem lowered_hw {s u : State}
    (h : LoweredStep Lowering.isa (fetchMem s.mem) Perm.top s u) : HwS s u := by
  obtain ⟨i, ops, hf, hl, _, _, he⟩ := h
  change Lowering.execute i s = some u at he
  unfold Lowering.execute at he
  split at he
  · rename_i ok
    cases he
    exact hwStep_of_fetch ok.1 hf (by
      intro e
      subst i
      change Lowering.lower (.system false 0#16) = some ops at hl
      rw [Rel.Replacement.MultiRegion.lower_svc_none] at hl
      contradiction)
  · contradiction

/-- The run on the patched image is constructed, with no termination assumption on it. -/
theorem unchanged_run {Z : Word → Prop} {D : State → Prop} {s t a : State}
    (dom : ∀ l r, AgreeExcept Z l r → (D l ↔ D r))
    (front : Run (UnchangedStep Z) D s a) (ag : AgreeExcept Z s t) :
    Run HwS D s a ∧ ∃ b, Run HwS D t b ∧ AgreeExcept Z a b := by
  induction front generalizing t with
  | done out => exact ⟨.done out, _, .done (fun h => out ((dom _ _ ag).mpr h)), ag⟩
  | @step s u a hin h _ ih =>
    obtain ⟨v, st, ag'⟩ := LoweredStep.congr (L := Lowering.isa) (codeR := fetchMem t.mem) (t := t) h.1 (ag.fetch h.2.1) h.2.2 ag
    obtain ⟨left, b, right, final⟩ := ih ag'
    exact ⟨.step hin (lowered_hw h.1) left, b, .step ((dom _ _ ag).mp hin) (lowered_hw st) right, final⟩

end NoCompiler.ISA.AArch64
