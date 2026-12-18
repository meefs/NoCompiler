import NoCompiler.Rel.Checker.Gen.Segment
import NoCompiler.ISA.RV64.Rel.Composition.WriteFootprint
import NoCompiler.ISA.RV64.Rel.Composition.Point
open NoCompiler.ISA.RV64

namespace NoCompiler.ISA.RV64.Rel
open NoCompiler.Rel

/-- Use the existing explorer with a user-selected decision and load resolver.
    The corresponding consumption rule requires both soundness proofs. -/
def exploreSeededWith (dec : Path → Tm → Option Bool)
    (loads : Path → LdOp → Tm → Tm → Tm) (c : Code) (D : Dom)
    (cuts : List (Word × Nat)) (fuel : Nat) (pc : Word) (seed : Path) :
    Option (List (Side × Path)) :=
  Gen.explore NoCompiler.ISA.RV64.Rel.Lowered.isa { segmentCfg c D cuts with dec := dec, ldf := loads }
    fuel [] (entrySide pc) seed

/-- Seeded exploration with the default segment configuration. -/
def exploreSeeded (c : Code) (D : Dom) (cuts : List (Word × Nat)) (fuel : Nat)
    (pc : Word) (seed : Path) : Option (List (Side × Path)) :=
  exploreSeededWith Path.lookup (segmentCfg c D cuts).ldf c D cuts fuel pc seed

/-- Rebase a unary point fact into the segment environment. Current registers
    become segment variables. The caller supplies expressions for the original
    function's registers, which can differ from the segment's current ones. -/
def rebasePointFact (entry : Nat → Tm) : Tm → Tm
  | .var r => entry r
  | .hv _ r => .var r
  | .rop op a b => .rop op (rebasePointFact entry a) (rebasePointFact entry b)
  | .rwop op a b => .rwop op (rebasePointFact entry a) (rebasePointFact entry b)
  | .uop op a => .uop op (rebasePointFact entry a)
  | .sh op a n => .sh op (rebasePointFact entry a) n
  | .shw op a n => .shw op (rebasePointFact entry a) n
  | .ld op m a => .ld op (rebasePointFact entry m) (rebasePointFact entry a)
  | .b2w a => .b2w (rebasePointFact entry a)
  | .br op a b => .br op (rebasePointFact entry a) (rebasePointFact entry b)
  | .bnot a => .bnot (rebasePointFact entry a)
  | .ite c a b => .ite (rebasePointFact entry c) (rebasePointFact entry a) (rebasePointFact entry b)
  | .st w m a v => .st w (rebasePointFact entry m) (rebasePointFact entry a) (rebasePointFact entry v)
  | t => t

theorem rebasePointFact_eval {side : Bool} {s u : State} {entry : Nat → Tm} {t : Tm}
    (unary : uniOk side t = true)
    (agree : ∀ r ∈ tmVars t, (entry r).isW = true ∧ (entry r).W (entryEnv u) = regN s r) :
    (rebasePointFact entry t).eval (entryEnv u) = t.eval (uniEnv side s u) := by
  induction t with
  | var r =>
    obtain ⟨word, value⟩ := agree r (List.mem_singleton_self _)
    rw [rebasePointFact, Tm.eval_of_isW word, value]
    rfl
  | hv b r =>
    have eq : b = side := beq_iff_eq.mp unary
    subst b
    simp [rebasePointFact, Tm.eval, entryEnv, uniEnv]
  | lit | blit => rfl
  | mvar | uf => cases unary
  | rop _ l r ihL ihR | rwop _ l r ihL ihR | br _ l r ihL ihR | ld _ l r ihL ihR =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp unary
    have el := ihL hl (fun i hi => agree i (by simp [tmVars, hi]))
    have er := ihR hr (fun i hi => agree i (by simp [tmVars, hi]))
    simp only [rebasePointFact, Tm.eval, el, er]
  | uop _ a ih | sh _ a _ ih | shw _ a _ ih | b2w a ih | bnot a ih =>
    have eq := ih unary agree
    simp only [rebasePointFact, Tm.eval, eq]
  | ite l m r ihL ihM ihR | st _ l m r ihL ihM ihR =>
    obtain ⟨hlm, hr⟩ := Bool.and_eq_true_iff.mp unary
    obtain ⟨hl, hm⟩ := Bool.and_eq_true_iff.mp hlm
    have el := ihL hl (fun i hi => agree i (by simp [tmVars, hi]))
    have em := ihM hm (fun i hi => agree i (by simp [tmVars, hi]))
    have er := ihR hr (fun i hi => agree i (by simp [tmVars, hi]))
    simp only [rebasePointFact, Tm.eval, el, em, er]

/-- Translate a checked list of terms using the caller's partial translation.
    Every requested term must translate before a seed is returned. -/
def translatePointSeed (translate : Tm → Option Tm) (facts : List Tm) : Option Path :=
  if facts.all (fun t => (translate t).isSome) then
    some (factsPath (facts.filterMap translate))
  else none

theorem translatePointSeed_sound {translate : Tm → Option Tm} {facts : List Tm}
    {seed : Path} {source target : Env} (computed : translatePointSeed translate facts = some seed)
    (checked : ∀ t ∈ facts, t.B source = true)
    (sound : ∀ t ∈ facts, ∀ result, translate t = some result →
      t.B source = true → result.B target = true) :
    seed.Holds target := by
  unfold translatePointSeed at computed
  split at computed
  · cases computed
    apply factsPath_holds
    intro result member
    obtain ⟨t, ht, eq⟩ := List.mem_filterMap.mp member
    exact sound t ht result eq (checked t ht)
  · cases computed

/-- Build a seed at the reached state without fixing a strategy for translating
    the user's terms. The translator relates the function-entry/current
    valuation used by the type checker to the segment-entry valuation. -/
theorem translatePointSeed_of_point {f : ISA.RV64.Typed.Fn} {T : Typed.TokEnv}
    {a : Logic.Val × Typed.TokFp} {s0 u : State} {c : Code} {D : Dom}
    {pc : Word} {side : Bool} {facts : List Tm} {translate : Tm → Option Tm} {seed : Path}
    (points : PointsHold f T a s0 c D) (args : ArgsAt f a s0) (history : Steps c D s0 u)
    (structureOk : f.StructSpec) (atPC : u.pc = pc) (live : u.exit = none)
    (checked : uniCheck side f pc facts = true)
    (computed : translatePointSeed translate facts = some seed)
    (sound : ∀ t ∈ facts, ∀ result, translate t = some result →
      t.B (uniEnv side s0 u) = true → result.B (entryEnv u) = true) :
    seed.Holds (entryEnv u) :=
  translatePointSeed_sound computed
    (uniCheck_sound checked structureOk args (points u history) atPC live) sound

/-- Translate caller-selected checker terms and use the existing path
    normalizer. Unbound function-entry words require explicit agreement. -/
def pointSeed (entry : Nat → Tm) (facts : List Tm) : Path :=
  factsPath (facts.map (rebasePointFact entry))

theorem pointSeed_of_point {f : ISA.RV64.Typed.Fn} {T : Typed.TokEnv}
    {a : Logic.Val × Typed.TokFp} {s0 u : State} {c : Code} {D : Dom}
    {pc : Word} {side : Bool} {entry : Nat → Tm} {facts : List Tm}
    (points : PointsHold f T a s0 c D) (args : ArgsAt f a s0) (history : Steps c D s0 u)
    (structureOk : f.StructSpec) (atPC : u.pc = pc) (live : u.exit = none)
    (checked : uniCheck side f pc facts = true) (unary : facts.all (uniOk side) = true)
    (agree : ∀ t ∈ facts, ∀ r ∈ tmVars t,
      (entry r).isW = true ∧ (entry r).W (entryEnv u) = regN s0 r) :
    (pointSeed entry facts).Holds (entryEnv u) := by
  have computed : translatePointSeed (fun t => some (rebasePointFact entry t)) facts =
      some (pointSeed entry facts) := by
    simp [translatePointSeed, pointSeed, List.filterMap_eq_map', List.all_eq_true]
  apply translatePointSeed_of_point points args history structureOk atPC live checked computed
  intro t ht result eq known
  cases eq
  unfold Tm.B
  rw [rebasePointFact_eval (List.all_eq_true.mp unary _ ht) (agree _ ht)]
  exact known

/-- Account for the stores represented at the endpoint. This is an endpoint
    effect relative to the identified base memory. -/
def evalFootprint (ρ : Env) (regions : List (Tm × Nat)) : NoCompiler.Machine.Footprint :=
  regions.map fun (addr, width) => ⟨addr.W ρ, width⟩

def endpointWrites (mem : Tm) (s : State) : NoCompiler.Machine.Footprint :=
  evalFootprint (entryEnv s) (stores mem)

/-- Use a certified frame for the base of an explored memory expression.
    This also applies when that base is a fresh memory obtained from a summary. -/
theorem endpointMemoryFrame {ρ : Env} {mem : Tm} {before after : Mem}
    (initial : (base mem).M ρ = before) (effect : after = mem.M ρ) :
    NoCompiler.Machine.MemoryFrame (evalFootprint ρ (stores mem)) before after := by
  intro x outside
  rw [effect, M_of_not_stores ρ x mem, initial]
  intro p hp
  exact Nat.le_of_not_lt fun hit =>
    outside ⟨⟨p.1.W ρ, p.2⟩, List.mem_map_of_mem hp, hit⟩

theorem endpointFrame_over {ρ : Env} {mem : Tm} {v u : State}
    (initial : (base mem).M ρ = v.mem) (effect : u.mem = mem.M ρ) :
    WriteFrame (evalFootprint ρ (stores mem)) v u :=
  endpointMemoryFrame initial effect

theorem endpointFrame {mem : Tm} {s u : State} (initial : base mem = .mvar 0)
    (effect : u.mem = mem.M (entryEnv s)) : WriteFrame (endpointWrites mem s) s u :=
  endpointFrame_over (by rw [initial]; rfl) effect

/-- Turn the checker's address separation evidence into the concrete frame
    side condition. The ordinary region representation uses modular addresses. -/
theorem disjoint_regions_of_disjP {dec : Path → Tm → Option Bool} (sound : DecSound dec)
    {p : Path} {ρ : Env} (facts : p.Holds ρ) {a b : Tm} {readWidth writeWidth : Nat}
    (check : disjP dec p a readWidth b writeWidth = true) :
    NoCompiler.Machine.Footprint.Disjoint [⟨a.W ρ, readWidth⟩] [⟨b.W ρ, writeWidth⟩] := by
  intro x hx hw
  obtain ⟨r, hr, hitRead⟩ := hx
  obtain ⟨w, hw, hitWrite⟩ := hw
  rw [List.mem_singleton] at hr hw
  subst r
  subst w
  let i := (x - a.W ρ).toNat
  have eq : a.W ρ + BitVec.ofNat 64 i = x := by
    change a.W ρ + BitVec.ofNat 64 ((x - a.W ρ).toNat) = x
    rw [BitVec.ofNat_toNat]
    bv_omega
  have miss := disjP_sound sound facts check i hitRead
  rw [eq] at miss
  exact (Nat.not_lt_of_ge miss) hitWrite

/-- Check every read/write region pair using the selected path decider. -/
def disjointFootprints (dec : Path → Tm → Option Bool) (path : Path)
    (reads writes : List (Tm × Nat)) : Bool :=
  reads.all fun (a, aw) => writes.all fun (b, bw) => disjP dec path a aw b bw

theorem disjointFootprints_sound {dec : Path → Tm → Option Bool} (sound : DecSound dec)
    {p : Path} {ρ : Env} (facts : p.Holds ρ) {reads writes : List (Tm × Nat)}
    (check : disjointFootprints dec p reads writes = true) :
    NoCompiler.Machine.Footprint.Disjoint (evalFootprint ρ reads) (evalFootprint ρ writes) := by
  intro x hx hw
  obtain ⟨r, hr, read⟩ := hx
  obtain ⟨w, hw, write⟩ := hw
  obtain ⟨⟨a, aw⟩, ha, rfl⟩ := List.mem_map.mp hr
  obtain ⟨⟨b, bw⟩, hb, rfl⟩ := List.mem_map.mp hw
  have pair := List.all_eq_true.mp (List.all_eq_true.mp check _ ha) _ hb
  exact disjoint_regions_of_disjP sound facts pair x
    ⟨_, List.mem_singleton_self _, read⟩ ⟨_, List.mem_singleton_self _, write⟩

/-- Logical projections of an observation. These are ordinary conjunctions,
    evaluated by the tactic into named hypotheses. -/
def RegFacts (s u : State) : List (Reg × Tm) → Prop
  | [] => True
  | (r, t) :: tail => u.reg r = t.W (entryEnv s) ∧ RegFacts s u tail

/-- Equality branches have a direct concrete proposition. Other branch
    conditions retain their evaluated Boolean meaning. -/
def BranchFact (s : State) : Tm → Bool → Prop
  | .br .beq a b, true => a.W (entryEnv s) = b.W (entryEnv s)
  | .br .beq a b, false => a.W (entryEnv s) ≠ b.W (entryEnv s)
  | t, taken => t.B (entryEnv s) = taken

private theorem branchFact_of (s : State) (t : Tm) (taken : Bool)
    (h : t.B (entryEnv s) = taken) : BranchFact s t taken := by
  cases t <;> try exact h
  case br op a b =>
    cases op <;> try exact h
    case beq =>
      cases taken
      · exact beq_eq_false_iff_ne.mp h
      · exact beq_iff_eq.mp h

def BranchFacts (s : State) : Path → Prop
  | [] => True
  | (t, b) :: tail => BranchFact s t b ∧ BranchFacts s tail

theorem regFacts_of {s u : State} : ∀ rs, (∀ r t, (r, t) ∈ rs → u.reg r = t.W (entryEnv s)) →
    RegFacts s u rs
  | [], _ => trivial
  | (r,t) :: tail, values =>
    ⟨values r t List.mem_cons_self, regFacts_of tail
      (fun r t h => values r t (List.mem_cons_of_mem _ h))⟩

theorem branchFacts_of {s : State} : ∀ path, path.Holds (entryEnv s) → BranchFacts s path
  | [], _ => trivial
  | (t,b) :: tail, facts =>
    ⟨branchFact_of s t b (facts (t,b) List.mem_cons_self), branchFacts_of tail
      (fun t h => facts t (List.mem_cons_of_mem _ h))⟩

def ObservationVC (o : SegmentObservation) (s : State) (Post : State → Prop) : Prop :=
  ∀ u, (match o.pc with | some pc => u.pc = pc | none => u.pc = s.reg 1) →
    u.exit = none → u.trace = s.trace →
    u.mem = o.mem.M (entryEnv s) →
    NoCompiler.Machine.MemoryFrame (endpointWrites o.mem s) ((base o.mem).M (entryEnv s)) u.mem →
    RegFacts s u o.regs → BranchFacts s o.path → Post u

def ObservationVCs (s : State) (Post : State → Prop) : List SegmentObservation → Prop
  | [] => True
  | o :: tail => ObservationVC o s Post ∧ ObservationVCs s Post tail

theorem ObservationVCs.sound {s : State} {Post : State → Prop} :
    ∀ {os}, ObservationVCs s Post os → ∀ o ∈ os, ∀ u, o.Holds s u → Post u
  | [], _, _, member, _, _ => nomatch member
  | head :: tail, h, o, member, u, rep => by
    rcases List.mem_cons.mp member with eq | later
    · subst o
      exact h.1 u rep.pc rep.live rep.trace rep.mem (endpointMemoryFrame rfl rep.mem)
        (regFacts_of _ rep.reg) (branchFacts_of _ rep.path)
    · exact sound h.2 o later u rep

def SegmentVC (regs : List Reg) (outs : List (Side × Path)) (s : State) (Post : State → Prop) : Prop :=
  ObservationVCs s Post (outs.map (SegmentObservation.project regs))

theorem SegmentVC.of_eq (regs : List Reg) (outs : List (Side × Path)) (s : State)
    (Post : State → Prop) (expected : List SegmentObservation)
    (checked : outs.map (SegmentObservation.project regs) = expected)
    (vc : ObservationVCs s Post expected) : SegmentVC regs outs s Post := by
  unfold SegmentVC
  rw [checked]
  exact vc

theorem ObservationVCs.mono {s : State} {P Q : State → Prop} (imp : ∀ u, P u → Q u) :
    ∀ os, ObservationVCs s P os → ObservationVCs s Q os
  | [], _ => trivial
  | _ :: tail, h => ⟨fun u pc live trace mem frame regs branches =>
      imp u (h.1 u pc live trace mem frame regs branches), mono imp tail h.2⟩

theorem SegmentVC.mono {s : State} {regs : List Reg} {outs : List (Side × Path)}
    {P Q : State → Prop} (vc : SegmentVC regs outs s P) (imp : ∀ u, P u → Q u) :
    SegmentVC regs outs s Q :=
  ObservationVCs.mono imp _ vc

theorem consume_seededWith {c : Code} {D : Dom} {cuts : List (Word × Nat)} {fuel : Nat}
    {pc : Word} {seed : Path} {s sf : State} {n : Nat} {Post : State → Prop}
    {dec : Path → Tm → Option Bool} {loads : Path → LdOp → Tm → Tm → Tm}
    (decSound : DecSound dec) (loadSound : LdSound loads) (regs : List Reg)
    (ok : (exploreSeededWith dec loads c D cuts fuel pc seed).isSome)
    (atPC : s.pc = pc) (live : s.exit = none) (alignedRA : aligned (s.reg 1) 4)
    (seedSound : seed.Holds (entryEnv s))
    (run : Gen.RunN (M := traceMach s.trace) c D n s sf)
    (vc : SegmentVC regs ((exploreSeededWith dec loads c D cuts fuel pc seed).getD []) s Post) :
    ∃ u m, Post u ∧ Steps c D s u ∧ m < n ∧
      Gen.RunN (M := traceMach u.trace) c D m u sf := by
  have rep : Gen.Rep (traceMach s.trace) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra (entryEnv s) (entrySide pc) s :=
    ⟨atPC, live, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), rfl, trivial, rfl⟩
  have segment := Gen.consumeSegment (traceSym s.trace)
    { segmentCfg c D cuts with dec := dec, ldf := loads } rfl decSound loadSound
    (Gen.callsOk_nil rfl) (show aligned ((entryEnv s).w 1) 4 from alignedRA) rfl
    (fuel := fuel) (σ := entrySide pc) (seed := seed) (post := fun u => Post u ∧ u.trace = s.trace)
    ok rep seedSound rfl run
  have ends := segment (by
    intro o ho path u repr
    have exitRep := sideRep_of_rep repr
    exact ⟨ObservationVCs.sound vc _ (List.mem_map_of_mem ho) u
      (SegmentObservation.of_rep path exitRep), exitRep.2.2.1⟩)
  obtain ⟨u, m, ⟨post, trace⟩, taken, progress, rest⟩ := ends
  exact ⟨u, m, post, steps_of_gen taken, progress, trace ▸ rest⟩

theorem consume_seeded {c : Code} {D : Dom} {cuts : List (Word × Nat)} {fuel : Nat}
    {pc : Word} {seed : Path} {s sf : State} {n : Nat} {Post : State → Prop}
    (regs : List Reg) (ok : (exploreSeeded c D cuts fuel pc seed).isSome)
    (atPC : s.pc = pc) (live : s.exit = none) (alignedRA : aligned (s.reg 1) 4)
    (seedSound : seed.Holds (entryEnv s))
    (run : Gen.RunN (M := traceMach s.trace) c D n s sf)
    (vc : SegmentVC regs ((exploreSeeded c D cuts fuel pc seed).getD []) s Post) :
    ∃ u m, Post u ∧ Steps c D s u ∧ m < n ∧
      Gen.RunN (M := traceMach u.trace) c D m u sf :=
  consume_seededWith lookup_sound (fun ρ _ op mem addr _ => nf_eval ρ (.ld op mem addr))
    regs ok atPC live alignedRA seedSound run vc

theorem consume_segment {c : Code} {D : Dom} {cuts : List (Word × Nat)} {fuel : Nat}
    {pc : Word} {s sf : State} {n : Nat} {Post : State → Prop}
    (regs : List Reg) (ok : (exploreSegment c D cuts fuel pc).isSome)
    (atPC : s.pc = pc) (live : s.exit = none) (alignedRA : aligned (s.reg 1) 4)
    (run : Gen.RunN (M := traceMach s.trace) c D n s sf)
    (vc : SegmentVC regs ((exploreSegment c D cuts fuel pc).getD []) s Post) :
    ∃ u m, Post u ∧ Steps c D s u ∧ m < n ∧
      Gen.RunN (M := traceMach u.trace) c D m u sf :=
  consume_seeded (seed := []) regs ok atPC live alignedRA (by simp [Path.Holds]) run vc

/-- Compose two certified segments, with independently chosen cut schedules.
    The right VC can refer to the concrete left endpoint and its Lean facts. -/
theorem consume_pair {cL cR : Code} {DL DR : Dom} {cutsL cutsR : List (Word × Nat)}
    {fuelL fuelR : Nat} {pcL pcR : Word} {l r lf rf : State} {nL nR : Nat}
    {LeftPost : State → Prop} {Relation : State → State → Prop}
    (regsL regsR : List Reg)
    (okL : (exploreSegment cL DL cutsL fuelL pcL).isSome)
    (okR : (exploreSegment cR DR cutsR fuelR pcR).isSome)
    (atL : l.pc = pcL) (atR : r.pc = pcR)
    (liveL : l.exit = none) (liveR : r.exit = none)
    (raL : aligned (l.reg 1) 4) (raR : aligned (r.reg 1) 4)
    (runL : Gen.RunN (M := traceMach l.trace) cL DL nL l lf)
    (runR : Gen.RunN (M := traceMach r.trace) cR DR nR r rf)
    (vcL : SegmentVC regsL ((exploreSegment cL DL cutsL fuelL pcL).getD []) l LeftPost)
    (vcR : ∀ l', LeftPost l' →
      SegmentVC regsR ((exploreSegment cR DR cutsR fuelR pcR).getD []) r (Relation l')) :
    ∃ l' r' mL mR, Relation l' r' ∧ Steps cL DL l l' ∧ Steps cR DR r r' ∧ mL < nL ∧ mR < nR ∧
      Gen.RunN (M := traceMach l'.trace) cL DL mL l' lf ∧
      Gen.RunN (M := traceMach r'.trace) cR DR mR r' rf := by
  obtain ⟨l', mL, post, pathL, progressL, tailL⟩ :=
    consume_segment regsL okL atL liveL raL runL vcL
  obtain ⟨r', mR, rel, pathR, progressR, tailR⟩ :=
    consume_segment regsR okR atR liveR raR runR (vcR l' post)
  exact ⟨l', r', mL, mR, rel, pathL, pathR, progressL, progressR, tailL, tailR⟩

end NoCompiler.ISA.RV64.Rel

namespace NoCompiler.ISA.RV64.Exec

open NoCompiler.Rel NoCompiler.ISA.RV64.Rel

/-- Generate a proof from a checked execution and a Lean cutpoint invariant.
    Each iteration either proves the final postcondition or supplies a smaller
    concrete suffix with the invariant re-established. -/
theorem refine_cutpoints {c : Code} {P : Perm} {D : Dom} {Q Post Inv : State → Prop} {s : State}
    (checked : Exec c P D Q s) (entry : Inv s)
    (next : ∀ u sf n, Steps c D s u → Inv u →
      Gen.RunN (M := traceMach u.trace) c D n u sf →
      Post sf ∨ ∃ v m, Steps c D u v ∧ Inv v ∧ m < n ∧
        Gen.RunN (M := traceMach v.trace) c D m v sf) :
    Exec c P D (fun t => Q t ∧ Post t) s := by
  apply checked.refine_of_run
  intro sf run
  obtain ⟨len, counted⟩ := (run_gen (tr := s.trace) run).toN
  have go : ∀ n u, Steps c D s u → Inv u →
      Gen.RunN (M := traceMach u.trace) c D n u sf → Post sf := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro u history inv suffix
      rcases next u sf n history inv suffix with done | ⟨v, m, path, cut, progress, rest⟩
      · exact done
      · exact ih m progress v (history.trans path) cut rest
  exact go len s (.refl s) entry counted

end NoCompiler.ISA.RV64.Exec
