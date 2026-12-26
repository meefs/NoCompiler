import QuantLib.Function
import QuantLib.SobolEquiv

namespace QuantLib.SobolEquiv
open NoCompiler NoCompiler.Core NoCompiler.ISA.AArch64 Arm64
open NoCompiler.Deployment.ELF.Image Binding Epilogue Code Steps

set_option maxHeartbeats 1200000

/-- The original bit search is a pure trace of the original image. -/
def bitStep (m : Memory) (u v : State) :=
  u.mem = m ∧ u.status = .Running ∧ v.status = .Running ∧
  ∃ i, instrAt sobolOrigCode u.pc = some i ∧ i ≠ .system false 0#16 ∧
    access i u = .pure ∧ v = NoCompiler.ISA.AArch64.exec i u

private theorem bitRuns {a l : State} {m : Memory} (load : sobolOrigCode.LoadedA m)
    (body : Run (bitStep m) (InD DL) a l) :
    Run SL (InD DL) a l ∧ Run HwS (InD DL) a l := by
  induction body with
  | done out => exact ⟨.done out, .done out⟩
  | step inside h _ ih =>
    obtain ⟨eq, live, live', i, hi, ns, pure, rfl⟩ := h
    exact ⟨.step inside (.exec live hi (by simp [InstrOk, pure]) live') ih.1,
      .step inside (hwStep_of_fetch live (fetchMem_of_instrAt (eq.symm ▸ load) hi) ns) ih.2⟩

def resetScratch (s : State) : State :=
  {s with pc := 0x9fe7b0#64, regs := (s.regs.write 8#5 (s.mem.read64 (s.regs.read 19#5))).write 10#5 24#64}

private theorem joinRun {lr : Word} {s f : State}
    (pc : s.pc = 0x9fe7a4#64) (live : s.status = .Running) (load : sobolJoin.LoadedA s.mem)
    (rd : s.mem.canRead (s.regs.read 19#5) 8 = true) (nz : s.mem.read64 (s.regs.read 19#5) ≠ 0#64)
    (out : 0x9fe7a4#64 ≠ lr ∧ 0x9fe7a8#64 ≠ lr ∧ 0x9fe7ac#64 ≠ lr)
    (rest : Run HwS (whole lr) (resetScratch s) f) : Run HwS (whole lr) s f := by
  let u := (setR s 8#5 (s.mem.read64 (s.regs.read 19#5))).advancePC
  have a : HwS s u := by
    have hi : instrAt sobolJoin s.pc =
        some (.ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 19#5) 0#64)) := by rw [pc]; rfl
    have h := hwStep_of_fetch (s := s) live (fetchMem_of_instrAt load hi) (by decide)
    rw [exec_ldr64_off _ (by decide) (by decide) _ (by simpa using rd), BitVec.add_zero] at h
    exact h
  have up : u.pc = 0x9fe7a8#64 := by change s.pc + 4#64 = _; rw [pc]; rfl
  have b : HwS u u.advancePC := by
    have hi : instrAt sobolJoin u.pc = some (.cbz .W64 false (.gpr 8#5) (-0xe4#64)) := by rw [up]; rfl
    have h := hwStep_of_fetch (s := u) live (fetchMem_of_instrAt load hi) (by decide)
    rw [exec_cbz64 _ _ (by decide)] at h
    have e : u.regs.read 8#5 ≠ 0#64 := by simpa [u, State.advancePC, setR] using nz
    simpa [e] using h
  have vp : u.advancePC.pc = 0x9fe7ac#64 := by change u.pc + 4#64 = _; rw [up]; rfl
  have c : HwS u.advancePC (resetScratch s) := by
    have hi : instrAt sobolJoin u.advancePC.pc = some (.moveWide .W32 .MOVZ (.gpr 10#5) 24#16 0) := by
      rw [vp]; rfl
    have h := hwStep_of_fetch (s := u.advancePC) live (fetchMem_of_instrAt load hi) (by decide)
    have e : NoCompiler.ISA.AArch64.exec (.moveWide .W32 .MOVZ (.gpr 10#5) 24#16 0) u.advancePC =
        {u.advancePC with pc := u.advancePC.pc + 4#64, regs := u.regs.write 10#5 24#64} := by rfl
    rw [e, vp] at h
    exact h
  exact .step ⟨pc.symm ▸ out.1, live⟩ a (.step ⟨up.symm ▸ out.2.1, live⟩ b
    (.step ⟨vp.symm ▸ out.2.2, live⟩ c rest))

def optExit (a : State) : State :=
  { a with
    pc := 0x9fe7a4#64
    regs := a.regs.write 9#5 (BitVec.ofNat 64 (trailingOnesFrom ((a.regs.read 8#5).truncate 32) 32 0))}

private theorem sync {Z : Word → Prop} {a b l : State}
    (ag : AgreeExcept Z a b) (shape : l = {a with pc := 0x9fe7a4#64, regs := l.regs})
    (obs : FullObs a l (optExit a)) (miss : ∀ i < 8, ¬ Z (l.regs.read 19#5 + BitVec.ofNat 64 i)) :
    AgreeExcept Z (resetScratch l) (resetScratch (optExit b)) := by
  have mem : l.mem = a.mem := obs.2.2.1
  have regs : ∀ i, i ≠ 8#5 → i ≠ 10#5 → l.regs.read i = (optExit b).regs.read i := by
    intro i h k
    rw [obs.2.2.2.2.2.2 i h k]
    simp only [optExit, ag.regs]
  have dim : l.mem.read64 (l.regs.read 19#5) =
      (optExit b).mem.read64 ((optExit b).regs.read 19#5) := by
    rw [mem, ag.mem.read64 miss, regs 19#5 (by decide) (by decide)]
    rfl
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · intro i _
    cases i with
    | gpr j =>
      change (resetScratch l).regs.read j = (resetScratch (optExit b)).regs.read j
      by_cases h : j = 10#5
      · subst j; simp [resetScratch]
      by_cases k : j = 8#5
      · subst j; simp [resetScratch, read_write_ne _ h, dim]
      simp only [resetScratch, read_write_ne _ h, read_write_ne _ k, regs j k h]
    | sp => exact obs.2.1.trans ag.sp
    | _ => rfl
  · rw [shape]; exact ag.flag
  · rw [shape]; exact ag.mem
  · rw [shape]; exact ag.aux

theorem sobol_totalRefineFunction {L R : Image} (ok : check L R = true)
    {s t a l f : State} (initial : AgreeExcept (zone L) s t)
    (_start : s.pc = 0x9fe65c#64)
    (before : Run (UnchangedStep (zone L)) (front (s.regs.read 30) 0x9fe69c) s a)
    (cut : Pre a) (hl : Mapped L a.mem)
    (hr : ∀ b, Run HwS (front (s.regs.read 30) 0x9fe69c) t b → Mapped R b.mem)
    (body : Run (bitStep a.mem) (InD DL) a l)
    (rd : Readable (zone L) l (l.regs.read 19#5)) (nz : l.mem.read64 (l.regs.read 19#5) ≠ 0#64)
    (outL : ¬ DL.mem (s.regs.read 30)) (outR : ¬ DR.mem (s.regs.read 30))
    (out : 0x9fe7a4#64 ≠ s.regs.read 30 ∧ 0x9fe7a8#64 ≠ s.regs.read 30 ∧ 0x9fe7ac#64 ≠ s.regs.read 30)
    (tailRun : Run (UnchangedStep (zone L)) (whole (s.regs.read 30)) (resetScratch l) f)
    (ret : f.pc = s.regs.read 30 ∧ f.status = .Running) :
    TotalRefine HwS HwS (whole (s.regs.read 30)) (whole (s.regs.read 30))
      (fun u v => u.pc = s.regs.read 30 ∧ v.pc = s.regs.read 30 ∧
        u.status = .Running ∧ v.status = .Running ∧ AgreeExcept (zone L) u v) s t := by
  obtain ⟨pl,b,pr,ag⟩ := unchanged_run (fun u v h => by unfold front whole; rw [h.pc,h.status]) before initial
  obtain ⟨ol, or'⟩ := loaded ok hl (hr b pr)
  obtain ⟨sl, bl⟩ := bitRuns (ol _ (by simp [originals])) body
  obtain ⟨g, sr, obs, shape⟩ := sobol_match_shape a l cut sl
  have eg : optExit a = g := Run.det detR (opt_run_exact _ cut.1 cut.2) sr
  subst g
  have pc := ag.pc.symm.trans cut.1
  have live := ag.status.symm.trans cut.2
  have br : Run HwS (InD DR) b (optExit b) := by
    apply opt_run_with HwS b _ pc live
    intro u i eq running hi ns _ _
    have load : sobolOptCode.LoadedA u.mem := eq.symm ▸ or' _ (by simp [replacements])
    exact hwStep_of_fetch running (fetchMem_of_instrAt load hi) ns
  have synced := sync ag shape obs rd.2
  obtain ⟨tl,v,tr,final⟩ := unchanged_run (fun x y h => by unfold whole; rw [h.pc,h.status]) tailRun synced
  have mem : l.mem = a.mem := obs.2.2.1
  have e : l.regs.read 19#5 = (optExit b).regs.read 19#5 := by
    rw [obs.2.2.2.2.2.2 19#5 (by decide) (by decide)]
    simp only [optExit, ag.regs]
  have rd' := rd.1
  rw [mem, permEqZ_canRead ag.perms (fun _ _ => id), e] at rd'
  rw [mem, ag.mem.read64 rd.2, e] at nz
  have tl' := joinRun (s := l) (by rw [shape]) (by rw [shape]; exact cut.2)
    (mem.symm ▸ ol _ (by simp [originals, returns])) rd.1
    (by rw [mem, ag.mem.read64 rd.2, e]; exact nz) out tl
  have tr' := joinRun (s := optExit b) rfl live (or' _ (by simp [replacements, returns])) rd' nz out tr
  have subL : ∀ u, InD DL u → whole (s.regs.read 30) u := fun _ h => ⟨fun e => outL (e ▸ h.1), h.2⟩
  have subR : ∀ u, InD DR u → whole (s.regs.read 30) u := fun _ h => ⟨fun e => outR (e ▸ h.1), h.2⟩
  have orig := pl.append (fun _ h => h.1) (bl.append subL tl')
  have region : RegionRefines HwS HwS (InD DL) (InD DR)
      ⟨fun x y => x = a ∧ y = b, fun _ _ x y => x = l ∧ y = optExit b⟩ := by
    apply regionRefines_of_run_match (hwStep_det _ _)
    · rintro _ _ ⟨rfl,rfl⟩
      exact ⟨⟨cut.1 ▸ by decide, cut.2⟩, ⟨pc ▸ by decide, live⟩⟩
    · rintro _ _ u ⟨rfl,rfl⟩ hu
      exact ⟨_, br, Run.det (hwStep_det noSyscalls _) hu bl, rfl⟩
  apply region.totalRefineFunction (prefixL := front (s.regs.read 30) 0x9fe69c)
    (prefixR := front (s.regs.read 30) 0x9fe69c)
    (fun _ h => h.1) (fun _ h => h.1) subL subR (hwStep_det _ _) (hwStep_det _ _)
    (orig.exec (hwStep_det _ _) trivial)
  · exact fun _ hx => ⟨_, pr, Run.det (hwStep_det noSyscalls _) hx pl, rfl⟩
  · rintro _ _ _ _ w _ _ ⟨rfl,rfl⟩ rest
    cases Run.det (hwStep_det noSyscalls _) tl' rest
    exact ⟨_, tr', ret.1, final.pc.symm.trans ret.1, ret.2, final.status.symm.trans ret.2, final⟩

end QuantLib.SobolEquiv
