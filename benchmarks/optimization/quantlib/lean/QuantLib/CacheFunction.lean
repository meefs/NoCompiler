import QuantLib.Binding
import QuantLib.CacheEquiv

namespace QuantLib.CacheEquiv
open NoCompiler NoCompiler.Core NoCompiler.ISA.AArch64 Arm64
open NoCompiler.Deployment.ELF.Image QuantLib.Steps QuantLib.Binding

/-- Execute to the caller's return address, including PCs outside the fast region. -/
def beforeReturn (lr : Word) (s : State) : Prop := s.pc ≠ lr ∧ s.status = .Running

/-- The normal return ABI and the exact dead saved-register area. -/
def returned (Z : Word → Prop) (s f g : State) : Prop :=
  f.pc = s.regs.read 30#5 ∧ g.pc = s.regs.read 30#5 ∧
  f.status = .Running ∧ g.status = .Running ∧
  f.sp = s.sp ∧ g.sp = s.sp ∧
  f.regs.read 0#5 = g.regs.read 0#5 ∧
  (∀ j : BitVec 5, j.toNat ≥ 18 → f.regs.read j = g.regs.read j) ∧
  MemZ (fun a => Z a ∨ InFrame s.sp a) f.mem g.mem

/-- A return from the original search (as opposed to a transfer to cold code)
suffices. No hypothesis on the candidate's path or termination is required. -/
theorem cache_totalRefineFunction {L R : Image} (ok : check L R = true)
    (s : State) (m : Memory) (hl : Mapped L s.mem) (hr : Mapped R m)
    (data : ∀ a : Word, L.executable a.toNat = false → ¬ zone L a → s.mem.read8 a = m.read8 a)
    (pc : s.pc = 0xd2d598#64) (live : s.status = .Running)
    (left : CacheMemOk (zone L) s.sp (s.regs.read 0#5) s.mem)
    (right : CacheMemOk (zone L) s.sp (s.regs.read 0#5) m)
    (outside : ¬ DR.mem (s.regs.read 30#5))
    (caller : s.regs.read 30#5 ≠ 0xd2d64c#64 ∧ s.regs.read 30#5 ≠ 0xd2d798#64)
    {ret : State} (normal : Run HwS (InD DL) s ret)
    (atLR : ret.pc = s.regs.read 30#5) (running : ret.status = .Running) :
    TotalRefine HwS HwS (beforeReturn (s.regs.read 30#5)) (beforeReturn (s.regs.read 30#5))
      (returned (zone L) s) s {s with mem := m} := by
  obtain ⟨ol, or'⟩ := loaded ok hl hr
  have entry : EntryRel (zone L) s {s with mem := m} :=
    ⟨pc, pc, live, live, rfl, rfl, rfl, rfl, rfl, memZ ok hl hr data,
      ol _ (by simp [originals]), or' _ (by simp [replacements]), or' _ (by simp [replacements]),
      outside, left, right⟩
  let whole := beforeReturn (s.regs.read 30#5)
  have subL : ∀ u, InD DL u → whole u := fun u h =>
    ⟨fun e => run_not_inD normal ⟨(e.trans atLR.symm) ▸ h.1, running⟩, h.2⟩
  have subR : ∀ u, InD DR u → whole u := fun u h => ⟨fun e => outside (e ▸ h.1), h.2⟩
  have original : Run HwS whole s ret := normal.append subL (.done fun h => h.1 atLR)
  -- Retain the left run in the postcondition so the continuation can rule out cold exits.
  have region : RegionRefines HwS HwS (InD DL) (InD DR)
      ⟨EntryRel (zone L), fun a b l r => Run HwS (InD DL) a l ∧ ExitObs (zone L) a b l r⟩ := by
    intro a b hab
    obtain ⟨part, term⟩ := cache_regionRefines _ a b hab
    exact ⟨fun i l r hi rl rr => ⟨rl, part i l r hi rl rr⟩, term⟩
  apply region.totalRefineFunction (prefixL := fun _ => False) (prefixR := fun _ => False)
    (fun _ h => h.elim) (fun _ h => h.elim) subL subR (hwStep_det _ _) (hwStep_det _ _)
    (original.exec (hwStep_det _ _) trivial)
  · intro a front
    cases front with
    | done => exact ⟨_, .done id, entry⟩
    | step h => contradiction
  · intro a b l r f front _ post rest
    cases front with
    | step h => contradiction
    | done =>
      obtain ⟨run, exit⟩ := post
      have eq := Run.det (hwStep_det noSyscalls (InD DL)) run normal
      subst l
      rcases exit with hot | cold
      · cases rest with
        | step h => exact absurd atLR h.1
        | done => exact ⟨r, .done (fun h => h.1 hot.2.1), hot⟩
      · rcases cold.1 with h | h
        · exact absurd (atLR.symm.trans h) caller.1
        · exact absurd (atLR.symm.trans h) caller.2

end QuantLib.CacheEquiv
