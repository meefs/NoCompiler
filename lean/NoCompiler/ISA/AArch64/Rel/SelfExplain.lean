import NoCompiler.ISA.AArch64.Rel.SelfCall
import NoCompiler.ISA.AArch64.Rel.Infer

/-!
# Why `checkS` rejects (Stage 1's report, no soundness role)

`explainS` follows `checkSegC` (Gen/SameCall.lean): from the entry and each cut, both sides'
paths, two ends at a listed callee continued after the call, and every other pair of ends checked
as `checkPair` does; the failing ones in words.
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.Rel

/-- A failing pair of ends, in words. -/
def whyPairS (I : NoCompiler.Rel.Gen.Isa) (dec : Path → Tm → Option Bool) (X : Cert)
    (cr : List (Nat × Tm)) (L R : Side) (P : Path) : String :=
  match L.pc, R.pc with
  | none, none =>
    let bad := (X.outs ++ preservedRegs).filter fun (r : Reg) =>
      !eqUnder dec 4 P (NoCompiler.Rel.Gen.get L r) (NoCompiler.Rel.Gen.get R r)
    let mem := NoCompiler.Rel.Gen.memEq I (eqUnder dec 4 P) (some X.zone) L.mem R.mem
    s!"both return; differing registers {bad.map (fun (r : Reg) => r.val)}; memory equal: {mem}"
  | some pL, some pR =>
    if pL == pR && NoCompiler.Rel.Gen.isCallee X pL then
      let bad := (List.range 32).filter fun r =>
        r != I.ra && NoCompiler.Rel.Gen.callIn X preservedRegs I.ra I.sp pL r && !eqUnder dec 4 P (NoCompiler.Rel.Gen.get L r) (NoCompiler.Rel.Gen.get R r)
      let mem := NoCompiler.Rel.Gen.memEq I (eqUnder dec 4 P) none L.mem R.mem
      s!"call of {showPc (some pL)}: differing registers {bad}; memory equal: {mem}; return addresses {tmLean (NoCompiler.Rel.Gen.get L I.ra)} / {tmLean (NoCompiler.Rel.Gen.get R I.ra)}"
    else
    match X.cuts.find? (fun (C : Cut) => C.pcL == pL && C.pcR == pR) with
    | none => "the two sides stop at points that are not a cut pair"
    | some C =>
      let θ := NoCompiler.Rel.Gen.pin C cr L R
      let μ := C.memories L R
      let bl := C.regsL.filter fun (q : Reg × Tm) =>
        !eqUnder dec 4 P (substUsing θ μ q.2) (NoCompiler.Rel.Gen.get L q.1)
      let br := C.regsR.filter fun (q : Reg × Tm) =>
        !eqUnder dec 4 P (substUsing θ μ q.2) (NoCompiler.Rel.Gen.get R q.1)
      let bf := C.facts.filter fun (f : Tm) => dec P (norm (substUsing θ μ f)) != some true
      s!"invariant fails: left regs {bl.map (fun (q : Reg × Tm) => q.1.val)}, right regs {br.map (fun (q : Reg × Tm) => q.1.val)}, facts {bf.length} (slots and memory not itemized)"
  | _, _ => "one side returns while the other stops at a point"

/-- One segment's failures, continued after calls (`checkSegC`). -/
partial def explainSegS (I : NoCompiler.Rel.Gen.Isa) (dec : Path → Tm → Option Bool) (X : Cert)
    (cL : Code) (DL : Dom) (cR : Code) (DR : Dom) (nm : String) :
    Nat → Bool → Bool → List (Nat × Tm) → Side → Side → Path → List String
  | d, stL, stR, cr, σL, σR, P =>
    match NoCompiler.Rel.Gen.sideRun I (NoCompiler.Rel.Gen.cfgC (NoCompiler.Rel.Gen.cfgL I dec X cL DL false) X)
        X.fuel stL σL P with
    | none =>
      let why := explorationFailure I (Gen.cfgC (Gen.cfgL I dec X cL DL false) X) X.fuel σL P
      [s!"{nm}: left exploration failed from {showPc σL.pc}: {why}"]
    | some outsL => outsL.flatMap fun oL =>
      match NoCompiler.Rel.Gen.sideRun I (NoCompiler.Rel.Gen.cfgC (NoCompiler.Rel.Gen.cfgR I dec X cR DR false) X)
          X.fuel stR σR oL.2 with
      | none =>
        let why := explorationFailure I (Gen.cfgC (Gen.cfgR I dec X cR DR false) X) X.fuel σR oL.2
        [s!"{nm}: right exploration failed after left end {showPc oL.1.pc}: {why}"]
      | some outsR => outsR.flatMap fun oR =>
        match NoCompiler.Rel.Gen.callNext I dec preservedRegs X oL.1 oR.1 oR.2 with
        | some (σL', σR') =>
          match d with
          | d' + 1 => explainSegS I dec X cL DL cR DR s!"{nm} > {showPc oL.1.pc}" d' true true [] σL' σR' oR.2
          | 0 => [s!"{nm}: more calls in a row than callDepth"]
        | none =>
          if NoCompiler.Rel.Gen.checkPair I dec preservedRegs X cr oL.1 oR.1 oR.2 then []
          else [s!"{nm}: left end {showPc oL.1.pc}, right end {showPc oR.1.pc}: {whyPairS I dec X cr oL.1 oR.1 oR.2}"]

/-- Why `checkS F` rejects: the failing segments' pairs of ends (the first `limit`). -/
def explainS (F : Option Nat) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) (limit : Nat := 40) : List String :=
  let I := isaS X.same X.self X.pre F
  let dec := decLem X.lemmas (decArithWith (refutesT X.table X.search))
  let entry := explainSegS I dec X cL DL cR DR "entry" NoCompiler.Rel.Gen.callDepth true true []
    (NoCompiler.Rel.Gen.leftS eL) (NoCompiler.Rel.Gen.rightS (NoCompiler.Rel.Gen.selfIn X preservedRegs 30 31) eR) (factsPath X.pre)
  let cuts := X.cuts.flatMap fun C =>
    explainSegS I dec X cL DL cR DR s!"cut {showPc (some C.pcL)}" NoCompiler.Rel.Gen.callDepth C.stepL C.stepR C.carry
      (cutSide false C.pcLo C.regsL C.slotsL C.mem C.xregsL)
      (cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory C.xregsR) (factsPath C.facts)
  (entry ++ cuts).take limit

/-- Why the segment of cut `i` of `checkS F` fails (`checkSCut`), on its own. -/
def explainSCut (F : Option Nat) (cL : Code) (DL : Dom) (cR : Code) (DR : Dom) (X : Cert) (i : Nat)
    (limit : Nat := 40) : List String :=
  let I := isaS X.same X.self X.pre F
  let dec := decLem X.lemmas (decArithWith (refutesT X.table X.search))
  match X.cuts[i]? with
  | none => []
  | some C =>
    (explainSegS I dec X cL DL cR DR s!"cut {showPc (some C.pcL)}" NoCompiler.Rel.Gen.callDepth C.stepL
      C.stepR C.carry (cutSide false C.pcLo C.regsL C.slotsL C.mem C.xregsL)
      (cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory C.xregsR) (factsPath C.facts)).take limit

end NoCompiler.ISA.AArch64.Rel
