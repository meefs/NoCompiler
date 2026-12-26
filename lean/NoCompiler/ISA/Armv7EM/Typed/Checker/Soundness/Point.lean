import NoCompiler.Core.Point
import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness

/-!
Checked point soundness for ARMv7E-M (Thumb-2) functions and linked call stacks,
instantiating `NoCompiler.Core.FrameMove` and `NoCompiler.Core.reach_frames` (matching AArch64's
`A64/Sound/Point.lean` and `A64/Sound/Prog.lean`).
-/

namespace NoCompiler.ISA.Armv7EM.Typed
open NoCompiler.Typed NoCompiler.Logic

/-! ## Closed program frame tables (`Prog.frameTable`) -/

theorem Lib.ok_nil (prof : Profile) (c : Code) (T : TokEnv32) : Lib.Ok prof c T [] :=
  fun _ _ _ h => by cases h

/-- Resolve a checked callee target to its body and domain in the linked table. -/
def linkedTarget (table : List (Fn × Dom32)) (target : Addr32) (sig : NoCompiler.Typed.Sig) (D : Dom32) : Prop :=
  ∃ f, (f, D) ∈ table ∧ f.entry = target ∧ f.sig = sig

/-- The library signatures and domains carried by a frame table. -/
def frameLib (table : List (Fn × Dom32)) : Lib :=
  table.map fun (f, d) => (f.entry, f.sig, d)

/-- Build the frame table in parallel with `Prog.check` (callees first). -/
def Prog.frameTable (table : List (Fn × Dom32)) : List Fn → List (Fn × Dom32)
  | [] => table
  | f :: fs => frameTable ((f, f.domIn (frameLib table)) :: table) fs

theorem callsOk_soundWith {prof : Profile} {c : Code} {T : TokEnv32} {L : Lib}
    {resolved : Addr32 → NoCompiler.Typed.Sig → Dom32 → Prop} {f : Fn}
    (hL : Lib.Ok prof c T L) (hcalls : f.callsOk L = true)
    (hres : ∀ e σ Dg, L.lookup e = some (σ, Dg) → resolved e σ Dg) :
    f.CalleesWith prof c (f.domIn L) T resolved := by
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
    exact ⟨Dg, domIn_sub_callee hp hlu, apartFrom_spec hap, hL p.1 p.2 Dg hlu, hres p.1 p.2 Dg hlu⟩

theorem Prog.frameTable_sound (prof : Profile) (c : Code) (T : TokEnv32) :
    ∀ (table : List (Fn × Dom32)) (fs : List Fn),
      Prog.check prof c (frameLib table) fs = true →
      Lib.Ok prof c T (frameLib table) →
      (∀ f d, (f, d) ∈ table → f.check prof c = true) →
      (∀ f d, (f, d) ∈ table → Machine.Dom.sub [(f.entry, f.byteSize)] d) →
      (∀ f d, (f, d) ∈ table → f.CalleesWith prof c d T (linkedTarget table)) →
      (∀ f d, (f, d) ∈ Prog.frameTable table fs → f.check prof c = true) ∧
      (∀ f d, (f, d) ∈ Prog.frameTable table fs → Machine.Dom.sub [(f.entry, f.byteSize)] d) ∧
      (∀ f d, (f, d) ∈ Prog.frameTable table fs →
        f.CalleesWith prof c d T (linkedTarget (Prog.frameTable table fs)))
  | table, [], _, _, bodies, doms, links => ⟨bodies, doms, links⟩
  | table, f :: fs, checked, libOk, bodies, doms, links => by
    unfold Prog.check at checked
    simp only [Bool.and_eq_true] at checked
    obtain ⟨⟨body, calls⟩, rest⟩ := checked
    let D := f.domIn (frameLib table)
    have hSelf : Machine.Dom.sub [(f.entry, f.byteSize)] D := domIn_sub_self f (frameLib table)
    have hRes : f.CalleesWith prof c D T (linkedTarget table) :=
      callsOk_soundWith libOk calls fun e σ Dg hlu => by
        have hm := lookup_mem hlu
        obtain ⟨⟨g, d⟩, hgd, heq⟩ := List.mem_map.1 hm
        cases heq
        exact ⟨g, hgd, rfl, rfl⟩
    have hCallsOk : f.CalleesOkA prof c D T := fun p hp => by
      obtain ⟨Dg, h1, h2, h3, _⟩ := hRes p hp
      exact ⟨Dg, h1, h2, h3⟩
    have hMeets : MeetsFA prof c D f.entry T f.sig :=
      f.check_soundA c T hSelf hCallsOk body
    let next := (f, D) :: table
    have hLibNext : Lib.Ok prof c T (frameLib next) := by
      intro e σ Dg hlu
      simp only [frameLib, next, List.map_cons, List.lookup] at hlu
      cases heq : (e == f.entry) with
      | true =>
        rw [heq] at hlu; cases hlu
        have : e = f.entry := eq_of_beq heq
        subst this; exact hMeets
      | false =>
        rw [heq] at hlu
        exact libOk e σ Dg hlu
    exact Prog.frameTable_sound prof c T next fs rest hLibNext
      (fun g d hm => by
        rcases List.mem_cons.1 hm with hEq | old
        · cases hEq; exact body
        · exact bodies g d old)
      (fun g d hm => by
        rcases List.mem_cons.1 hm with hEq | old
        · cases hEq; exact hSelf
        · exact doms g d old)
      (fun g d hm p hp => by
        have valid : g.CalleesWith prof c d T (linkedTarget table) := by
          rcases List.mem_cons.1 hm with hEq | old
          · cases hEq; exact hRes
          · exact links g d old
        obtain ⟨Dg, h1, h2, h3, hfn, hmem, hent, hsig⟩ := valid p hp
        exact ⟨Dg, h1, h2, h3, hfn, List.mem_cons_of_mem _ hmem, hent, hsig⟩)

theorem Prog.closed_frameTable_sound {prof : Profile} {c : Code} {T : TokEnv32} {fs : List Fn}
    (checked : Prog.check prof c [] fs = true) :
    (∀ f d, (f, d) ∈ Prog.frameTable [] fs → f.check prof c = true) ∧
    (∀ f d, (f, d) ∈ Prog.frameTable [] fs → Machine.Dom.sub [(f.entry, f.byteSize)] d) ∧
    (∀ f d, (f, d) ∈ Prog.frameTable [] fs →
      f.CalleesWith prof c d T (linkedTarget (Prog.frameTable [] fs))) :=
  Prog.frameTable_sound prof c T [] fs checked (Lib.ok_nil prof c T)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)

/-! ## Dynamic call frames and stack-preserving transitions -/

/-- A dynamic Thumb-2 activation with its own entry state, parameter valuation, token footprint,
    and code domain. -/
structure PointFrame where
  fn : Fn
  entryState : State
  parameters : Val
  loans : TokFp32
  domain : Dom32

/-- The state `s` satisfies a checked point invariant of `frame`. -/
def PointFrame.atPoint (T : TokEnv32) (frame : PointFrame) (s : State) : Prop :=
  ∃ a, At frame.fn ⟨T, frame.parameters, frame.loans, frame.entryState⟩ a s

/-- The entry point's checked type holds at a typed entry state. -/
theorem at_entry_checked {prof : Profile} {f : Fn} {c : Code} {D : Dom32} {T : TokEnv32}
    {ιp : Val} {F : TokFp32} {s0 : State}
    (checked : f.check prof c = true) (entry : Entry D f.entry s0)
    (pre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig T ιp F s0) :
    (PointFrame.mk f s0 ιp F D).atPoint T s0 := by
  unfold Fn.check at checked
  simp only [Bool.and_eq_true] at checked
  obtain ⟨⟨hst, hentry⟩, _⟩ := checked
  have sf := structOk_spec hst
  cases hty0 : f.tyAt 0 with
  | none => rw [hty0] at hentry; cases hentry
  | some S0 =>
    rw [hty0] at hentry
    exact at_entry sf entry pre hty0 hentry

/-- The result of a concrete return from an activation. -/
def PointFrame.Returned (a : PointFrame) (T : TokEnv32) (D : Dom32) (t : State) : Prop :=
  ¬ InD D t ∧
    (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec a.fn.sig T).Done (a.parameters, a.loans) a.entryState t ∧
    Frame ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec a.fn.sig T).perm (a.parameters, a.loans) a.entryState) a.entryState.mem t.mem

/-- Entry and return evidence retained for a resolved ordinary call (`bl` or `blx`). -/
def PointFrame.CallContinuation (caller : PointFrame) (prof : Profile) (T : TokEnv32) (c : Code)
    (table : List (Fn × Dom32)) (t : State) : Prop :=
  ∃ callee : PointFrame, (callee.fn, callee.domain) ∈ table ∧
    callee.entryState = t ∧ callee.atPoint T t ∧
    callee.fn.check prof c = true ∧
    Entry callee.domain callee.fn.entry t ∧
    NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre callee.fn.sig T callee.parameters callee.loans t ∧
    Protected c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec callee.fn.sig T).perm (callee.parameters, callee.loans) t) ∧
    (∀ u, callee.Returned T callee.domain u → caller.atPoint T u)

/-- Classify an unrestricted Thumb-2 machine step from a checked point of `a` into:
    a local intra-function step, a return out of `a.domain`, or a resolved call pushing a frame. -/
theorem PointFrame.checkedStep {a : PointFrame} {prof : Profile} {T : TokEnv32} {c : Code}
    {table : List (Fn × Dom32)} {s t : State}
    (checked : a.fn.check prof c = true)
    (domSub : Machine.Dom.sub [(a.fn.entry, a.fn.byteSize)] a.domain)
    (entry : Entry a.domain a.fn.entry a.entryState)
    (pre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre a.fn.sig T a.parameters a.loans a.entryState)
    (prot : Protected c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec a.fn.sig T).perm (a.parameters, a.loans) a.entryState))
    (calls : a.fn.CalleesWith prof c a.domain T (linkedTarget table))
    (bodyChecked : ∀ f d, (f, d) ∈ table → f.check prof c = true)
    (point : a.atPoint T s) (step : Step prof c NoCompiler.ISA.Armv7EM.Perm32.top s t) :
    a.atPoint T t ∨ a.Returned T a.domain t ∨ a.CallContinuation prof T c table t := by
  unfold Fn.check at checked
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at checked
  obtain ⟨⟨hst, _⟩, hck⟩ := checked
  have sf := structOk_spec hst
  obtain ⟨pt, hat⟩ := point
  cases point_progress_with sf domSub hck entry calls pre prot (itTypesWf_spec sf.itWf) pt s hat with
  | one _ hs hp _ =>
    have eq := Step.det hs (Step.restrict hs step)
    subst t
    rcases hp with hret | ⟨a', hat', _⟩
    · exact .inr (.inl hret)
    · exact .inl ⟨a', hat'⟩
  | call tr =>
    obtain ⟨t0, tgt, sig, Dg, ιg, tr⟩ := tr
    have eq := Step.det tr.step (Step.restrict tr.step step)
    subst t
    obtain ⟨g, hmem, hEntryEq, hSigEq⟩ := tr.resolvedOk
    have hgCheck := bodyChecked g Dg hmem
    have hEntryG : Entry Dg g.entry t0 := hEntryEq.symm ▸ tr.entryG
    have hPreG : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre g.sig T ιg a.loans t0 := hSigEq.symm ▸ tr.preG
    have hProtG : Protected c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec g.sig T).perm (ιg, a.loans) t0) :=
      hSigEq.symm ▸ tr.protG
    refine .inr (.inr ⟨⟨g, t0, ιg, a.loans, Dg⟩, hmem, rfl,
      at_entry_checked hgCheck hEntryG hPreG, hgCheck, hEntryG, hPreG, hProtG, ?_⟩)
    intro u hret
    have hret' : ¬ InD Dg u ∧
        (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec sig T).Done (ιg, a.loans) t0 u ∧
        Frame ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec sig T).perm (ιg, a.loans) t0) t0.mem u.mem := by
      simpa [PointFrame.Returned, hSigEq] using hret
    obtain ⟨a', hat', _⟩ := tr.resume u hret'.2.1 hret'.2.2
    exact ⟨a', hat'⟩

/-- Facts retained with each activation, independent of the current state. -/
structure PointFrame.Ready (a : PointFrame) (T : TokEnv32) (c : Code)
    (table : List (Fn × Dom32)) : Prop where
  member : (a.fn, a.domain) ∈ table
  entry : Entry a.domain a.fn.entry a.entryState
  pre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre a.fn.sig T a.parameters a.loans a.entryState
  prot : Protected c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec a.fn.sig T).perm (a.parameters, a.loans) a.entryState)

/-- The top continuation consumes the active activation's return evidence.
    Lower continuations retain their own activation evidence. -/
inductive PointStack (T : TokEnv32) (c : Code) (table : List (Fn × Dom32)) (component : Dom32) :
    PointFrame → List PointFrame → Prop where
  | root {a} (exit : ∀ t, a.Returned T a.domain t → ¬ InD component t) :
      PointStack T c table component a []
  | pending {a caller rest} (ready : caller.Ready T c table)
      (resume : ∀ t, a.Returned T a.domain t → caller.atPoint T t)
      (below : PointStack T c table component caller rest) :
      PointStack T c table component a (caller :: rest)

/-- Derive `NoCompiler.Core.FrameMove` stack preservation from linked checker evidence for an actual step. -/
theorem checkedStackStep {prof : Profile} {T : TokEnv32} {table : List (Fn × Dom32)}
    {D : Dom32} {c : Code} {a : PointFrame} {stack : List PointFrame} {s t : State}
    (bodies : ∀ f d, (f, d) ∈ table → f.check prof c = true)
    (doms : ∀ f d, (f, d) ∈ table → Machine.Dom.sub [(f.entry, f.byteSize)] d)
    (links : ∀ f d, (f, d) ∈ table → f.CalleesWith prof c d T (linkedTarget table))
    (point : a.atPoint T s) (step : Step prof c NoCompiler.ISA.Armv7EM.Perm32.top s t) (inside : InD D t)
    (ready : a.Ready T c table) (stackOk : PointStack T c table D a stack) :
    ∃ b next, NoCompiler.Core.FrameMove (fun _ caller u => caller.atPoint T u) a t stack b next ∧
      b.atPoint T t ∧ b.Ready T c table ∧ PointStack T c table D b next := by
  rcases a.checkedStep (bodies _ _ ready.member) (doms _ _ ready.member)
      ready.entry ready.pre ready.prot (links _ _ ready.member) bodies point step with
    localPoint | returned | call
  · exact ⟨a, stack, .stay _, localPoint, ready, stackOk⟩
  · cases stackOk with
    | root exit => exact False.elim (exit t returned inside)
    | pending callerReady resume below =>
      have resumed := resume t returned
      exact ⟨_, _, .pop _ _ resumed, resumed, callerReady, below⟩
  · obtain ⟨b, member, entryEq, atCallee, _, entry, pre, prot, continuation⟩ := call
    have bReady : b.Ready T c table := ⟨member, by simpa only [entryEq] using entry,
      by simpa only [entryEq] using pre, by simpa only [entryEq] using prot⟩
    refine ⟨b, a :: stack, .push _ _, atCallee, bReady, .pending ready ?_ stackOk⟩
    intro u exited
    exact continuation u exited

/-- Machine-prefix soundness for a linked Thumb-2 component with certified frame transitions,
    instantiating `NoCompiler.Core.reach_frames`. -/
theorem reach_linked_points {prof : Profile} {f : Fn} {c : Code} {D : Dom32} {T : TokEnv32}
    {ιp : Val} {F : TokFp32} {s0 u : State}
    {suspended : PointFrame → List PointFrame → Prop}
    {resume : PointFrame → PointFrame → State → Prop}
    (checked : f.check prof c = true) (entry : Entry D f.entry s0)
    (pre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig T ιp F s0)
    (initial : suspended ⟨f, s0, ιp, F, D⟩ [])
    (dispatch : ∀ {a stack s t}, InD D s → Step prof c NoCompiler.ISA.Armv7EM.Perm32.top s t →
      a.atPoint T s → suspended a stack → InD D t →
      ∃ b next, NoCompiler.Core.FrameMove resume a t stack b next ∧ b.atPoint T t ∧ suspended b next)
    (steps : Core.Steps (Step prof c NoCompiler.ISA.Armv7EM.Perm32.top) (InD D) s0 u) (inside : InD D u) :
    ∃ frame stack, frame.atPoint T u ∧ suspended frame stack := by
  have start : (PointFrame.mk f s0 ιp F D).atPoint T s0 := at_entry_checked checked entry pre
  exact NoCompiler.Core.reach_frames start initial dispatch steps inside

/-- Every in-domain state reached from a checked closed program's root activation sits at a
    checked point of some active frame in `Prog.frameTable [] fs`, with a valid call stack. -/
theorem reach_closed_program {prof : Profile} {f : Fn} {c : Code} {D : Dom32} {T : TokEnv32}
    {ιp : Val} {F : TokFp32} {s0 u : State} {fs : List Fn}
    (checked : Prog.check prof c [] fs = true)
    (member : (f, D) ∈ Prog.frameTable [] fs)
    (entry : Entry D f.entry s0) (pre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig T ιp F s0)
    (prot : Protected c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig T).perm (ιp, F) s0))
    (steps : Core.Steps (Step prof c NoCompiler.ISA.Armv7EM.Perm32.top) (InD D) s0 u) (inside : InD D u) :
    ∃ frame stack, frame.atPoint T u ∧
      frame.Ready T c (Prog.frameTable [] fs) ∧
      PointStack T c (Prog.frameTable [] fs) D frame stack := by
  obtain ⟨bodies, doms, links⟩ := Prog.closed_frameTable_sound (T := T) checked
  obtain ⟨frame, stack, point, ready, stackOk⟩ :=
    reach_linked_points (suspended := fun a st => a.Ready T c (Prog.frameTable [] fs) ∧
        PointStack T c (Prog.frameTable [] fs) D a st)
      (resume := fun _ caller v => caller.atPoint T v)
      (bodies f D member) entry pre
      ⟨⟨member, entry, pre, prot⟩, .root fun _ h => h.1⟩
      (fun _ step pt pending hin =>
        checkedStackStep bodies doms links pt step hin pending.1 pending.2)
      steps inside
  exact ⟨frame, stack, point, ready, stackOk⟩

end NoCompiler.ISA.Armv7EM.Typed
