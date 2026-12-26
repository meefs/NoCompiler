import QuantLib.Epilogue
import QuantLib.Binding
import NoCompiler.ISA.AArch64.Model.Unchanged

namespace QuantLib.Epilogue
open NoCompiler NoCompiler.Core NoCompiler.ISA.AArch64 Arm64
open NoCompiler.Deployment.ELF.Image QuantLib.Binding

set_option genSizeOf false

def front (lr entry : Word) (s : State) := whole lr s ∧ s.pc ≠ entry

/-- One normal path of the original. The candidate has only image and access
obligations, quantified over any runs it may have. -/
structure Path (L R : Image) (s t a l : State) (start entry exitPC : Word)
    (DL DR : Dom) (c : Code) (ops : List Op) : Prop where
  checked : check L R = true
  initial : AgreeExcept (zone L) s t
  startPC : s.pc = start
  running : s.status = .Running
  before : Run (UnchangedStep (zone L)) (front (s.regs.read 30) entry) s a
  atCut : a.pc = entry
  live : a.status = .Running
  left : Mapped L a.mem
  right : ∀ b, Run HwS (front (s.regs.read 30) entry) t b → Mapped R b.mem
  body : Run HwS (InD DL) a l
  normal : l.pc = exitPC ∧ l.status = .Running
  outsideL : ¬ DL.mem (s.regs.read 30)
  outsideR : ¬ DR.mem (s.regs.read 30)
  ready : c.LoadedA l.mem ∧ safe (zone L) (s.regs.read 30) ops l
  saved : (finish ops l).regs.read 30#5 = s.regs.read 30
  access : ∀ b r, Run HwS (front (s.regs.read 30) entry) t b → Run HwS (InD DR) b r →
    r.pc = exitPC → r.status = .Running →
    c.LoadedA r.mem ∧ safe (zone L) (s.regs.read 30) ops r

theorem Path.lift {L R : Image} {s t a l : State} {start entry exitPC : Word}
    {DL DR : Dom} {c : Code} {ops : List Op} {C : RegionContract State}
    (p : Path L R s t a l start entry exitPC DL DR c ops)
    (dec : decoded c ops exitPC) (region : RegionRefines HwS HwS (InD DL) (InD DR) C)
    (enter : ∀ b, Run HwS (front (s.regs.read 30) entry) t b → AgreeExcept (zone L) a b →
      C.Rin a b)
    (leave : ∀ b r, C.Rout a b l r → r.pc = exitPC ∧ r.status = .Running ∧ Same (zone L) ops l r) :
    TotalRefine HwS HwS (whole (s.regs.read 30)) (whole (s.regs.read 30))
      (Output (zone L) (s.regs.read 30)) s t := by
  obtain ⟨pre, b, preR, ag⟩ := unchanged_run (fun u v h => by
    unfold front whole; rw [h.pc, h.status]) p.before p.initial
  let lr := s.regs.read 30
  have subL : ∀ u, InD DL u → whole lr u := fun _ h => ⟨fun e => p.outsideL (e ▸ h.1 : DL.mem lr), h.2⟩
  have subR : ∀ u, InD DR u → whole lr u := fun _ h => ⟨fun e => p.outsideR (e ▸ h.1 : DR.mem lr), h.2⟩
  have back := run (s := l) (p.normal.1.symm ▸ dec : decoded c ops l.pc)
    p.ready.1 p.normal.2 p.ready.2 p.saved
  have orig := pre.append (fun _ h => h.1) (p.body.append subL back)
  have strong : RegionRefines HwS HwS (InD DL) (InD DR)
      ⟨C.Rin, fun x y u v => Run HwS (InD DL) x u ∧ Run HwS (InD DR) y v ∧ C.Rout x y u v⟩ := by
    intro x y h
    obtain ⟨part, term⟩ := region x y h
    exact ⟨fun i u v hi rl rr => ⟨rl, rr, part i u v hi rl rr⟩, term⟩
  apply strong.totalRefineFunction (prefixL := front lr entry) (prefixR := front lr entry)
    (fun _ h => h.1) (fun _ h => h.1) subL subR (hwStep_det _ _) (hwStep_det _ _)
    (orig.exec (hwStep_det _ _) trivial)
  · intro x hx
    cases Run.det (hwStep_det noSyscalls _) pre hx
    exact ⟨b, preR, enter b preR ag⟩
  · rintro x y u v f hx hy ⟨rl, rr, post⟩ rest
    cases Run.det (hwStep_det noSyscalls _) pre hx
    cases Run.det (hwStep_det noSyscalls _) p.body rl
    cases Run.det (hwStep_det noSyscalls _) back rest
    obtain ⟨pc, live, same⟩ := leave y v post
    obtain ⟨load, ok⟩ := p.access y v hy rr pc live
    have eq := finish_same p.ready.2 same
    have saved := (eq.2.2 30#5 (by exact ⟨by decide, by decide⟩)).symm.trans p.saved
    exact ⟨_, run (s := v) (pc.symm ▸ dec : decoded c ops v.pc) load live ok saved,
      rfl, rfl, (finish_live ops l).trans p.normal.2, (finish_live ops v).trans live, eq⟩

end QuantLib.Epilogue
