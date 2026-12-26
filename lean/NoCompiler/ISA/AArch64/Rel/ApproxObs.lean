import NoCompiler.ISA.AArch64.Rel.Approx
import NoCompiler.Rel.Checker.Gen.Observe

/-!
The approximate checker's first failure (untrusted, for reporting only): which conjunct of
`checkWithF` fails, and in the segment traversal (`Gen.Obs.checkStatsFrom`) the first pair that
fails, with the parts of the loop's cut check (`initOk`, `memInitOk`, `stepOk`) that do not hold.
Printed as `REL stats` / `REL fail` like the exact checker's.
-/

namespace NoCompiler.ISA.AArch64.Rel.Approx
open NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Approx NoCompiler.FP Arm64
open NoCompiler.ISA.AArch64.Rel (isa)

/-- Why `memStepOk` fails: the output pointers, the store chains, or the first element whose
    stores do not match (its address, or its two values after `fixLd`). -/
def memStepWhy (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut)
    (θ μ : Nat → Option Tm) (P : Path) : String :=
  match S.aout, L.po, C.memRight with
  | none, _, _ => "a reduction's memory changed"
  | some _, some po, some mR =>
    if !(eqUnder dec 4 P (substUsing θ μ po.1) (.rop .add po.1 (.lit (BitVec.ofNat 64 (S.w * L.u)))) &&
        eqUnder dec 4 P (substUsing θ μ po.2) (.rop .add po.2 (.lit (BitVec.ofNat 64 (S.w * L.u))))) then
      "output pointers not up by u elements"
    else
    match μ C.mem, μ mR with
    | some ML, some MR =>
      match chain S C.mem L.u ML, chain S mR L.u MR with
      | some cl, some cr =>
        match (List.range L.u).find? (fun j =>
            match cl[j]?, cr[j]? with
            | some (_, aL, vL), some (_, aR, vR) =>
              !(eqUnder dec 4 P aL (addrAt S po.1 j) && eqUnder dec 4 P aR (addrAt S po.2 j) &&
                approxOk (loopRng S L C) S.dbl S.eps (ldRw (fixLd dec S L C P (·.2.2.1) cl) vL)
                  (ldRw (fixLd dec S L C P (·.2.2.2) cr) vR))
            | _, _ => true) with
        | some j =>
          match cl[j]?, cr[j]? with
          | some (_, aL, vL), some (_, aR, vR) =>
            let vL' := ldRw (fixLd dec S L C P (·.2.2.1) cl) vL
            let vR' := ldRw (fixLd dec S L C P (·.2.2.2) cr) vR
            s!"element {j}: address L {eqUnder dec 4 P aL (addrAt S po.1 j)}, R {eqUnder dec 4 P aR (addrAt S po.2 j)}; values {tmLean (norm vL')} vs {tmLean (norm vR')}"
          | _, _ => s!"element {j}: no store"
        | none => "?"
      | l, r => s!"store chains of {L.u} stores: left {l.isSome}, right {r.isSome} (left memory {tmLean ML}, right {tmLean MR})"
    | _, _ => "memories unbound"
  | _, _, _ => "output pointer or right memory missing"

/-- The names of the parts of the loop's cut check that do not hold, for the first arrival
    (`init:`) and for an iteration (`step:`; with a remainder also one element, `step1:`). -/
def approxCutWhy (dec : Path → Tm → Option Bool) (S : AFull) (C : Cut) (cr : List (Nat × Tm))
    (σL σR : Side) (P : Path) : List String :=
  match S.loop with
  | none => ["no loop in the specification"]
  | some L0 =>
    let θ := pin C cr σL σR
    let μ := C.memories σL σR
    let base := C.base σL σR
    let tag := fun (n : String) (b : Bool) => if b then [] else [n]
    let initW : List String :=
      match θ L0.c with
      | none => ["init: counter unbound"]
      | some tc =>
        tag "init: counter = n" (eqUnder dec 4 P tc L0.n) ++ tag "init: base memory" (base == .mvar 0) ++
        ((L0.as ++ L0.bs).filter (fun a => θ a.1 != some (.lit 0) &&
            !(match θ a.1 with
              | some t => S.rng.any (fun r => r.1 == accTOf a t && r.2 == ⟨0, 0⟩)
              | none => false))).map (fun a =>
          s!"init: accumulator {a} not 0: {(θ a.1).map tmLean}") ++
        (L0.arrs.filter fun q => !(eqUnder dec 4 P (substUsing θ μ q.2.2.1) q.1 &&
            eqUnder dec 4 P (substUsing θ μ q.2.2.2) q.1)).map (fun q =>
          s!"init: pointer of array {tmLean q.1}") ++
        tag "init: memory (memInitOk)" (memInitOk dec S L0 C θ μ P)
    let stepW := fun (L : ALoop) (pre : String) =>
      let R := loopRng S L C
      match θ L.c with
      | none => [pre ++ ": counter unbound"]
      | some tc =>
        tag (pre ++ ": live") (proves dec P L.live) ++ tag (pre ++ ": remLive (u <= c)") (remLive dec L P) ++
        tag (pre ++ ": counter (tc + u = c)")
          (eqUnder dec 4 P (.rop .add tc (.lit (BitVec.ofNat 64 L.u))) (.var L.c)) ++
        (if memStepOk dec S L C θ μ base P then [] else
          [pre ++ ": memory (memStepOk): " ++ memStepWhy dec S L C θ μ P]) ++
        (L.arrs.filter fun q => !(eqUnder dec 4 P (substUsing θ μ q.2.2.1)
              (.rop .add q.2.2.1 (.lit (BitVec.ofNat 64 (S.w * L.u)))) &&
            eqUnder dec 4 P (substUsing θ μ q.2.2.2)
              (.rop .add q.2.2.2 (.lit (BitVec.ofNat 64 (S.w * L.u)))))).map (fun q =>
          s!"{pre}: pointer of array {tmLean q.1}") ++
        tag (pre ++ ": lanes after the merge not +0 (zlNew)") (L.zlNew dec C S.dbl θ) ++
        (if soleStep dec S L C θ P then [] else
        match lanesOf S.dbl θ L.as, lanesOf S.dbl θ L.bs with
         | some lA, some lB =>
           match lanesStep32 R S.dbl lA lB with
           | some (A, gA, gB, e) =>
             tag (pre ++ ": growth") (decide (A * (L.M0 + L.xOld dec P L.MX) + gA ≤ L.M0 + L.xNew dec C L.MX + (L.u : Rat) * L.m) &&
               decide (A * (L.M0 + L.xOld dec P L.MX) + gB ≤ L.M0 + L.xNew dec C L.MX + (L.u : Rat) * L.m) &&
               decide (A * (L.D0 + L.xOld dec P L.DX) + e ≤ L.D0 + L.xNew dec C L.DX + (L.u : Rat) * L.d))
           | none => [pre ++ ": accumulator update neither additive (lanesStep) nor one lane (soleStep)"]
         | _, _ => [pre ++ ": accumulator lanes unbound"])
    initW ++ stepW L0 "step" ++ (if L0.rem then stepW L0.one "step1" else [])

/-- Why an output after the loop is not within `ε` (`pairOut1`'s parts, for `L`). -/
def pairWhy (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut) (P : Path)
    (tL tR : Tm) : String :=
  let R := loopRng S L C
  let zs := L.zOld dec P
  s!"live {proves dec P L.live}, remLive {remLive dec L P}, zeros {zs}, rests " ++
    s!"{(restOfL S.dbl ((L.as.filter (fun q => !zs.contains q)).map accT) (L.l0 S.dbl tL)).isSome}/" ++
    s!"{(restOfL S.dbl ((L.bs.filter (fun q => !zs.contains q)).map accT) (L.l0 S.dbl tR)).isSome}, errors " ++
    s!"{(infer R S.dbl (L.l0 S.dbl tL)).map (·.2)}/{(infer R S.dbl (L.l0 S.dbl tR)).map (·.2)}, need {pairNeed1 dec S L C P tL tR}"

/-- Why `approxFinal` fails at two returns. -/
def finalWhy (dec : Path → Tm → Option Bool) (X : Cert) (S : AFull) (σL σR : Side) (P : Path) :
    String :=
  let outs := S.outs.filterMap fun A =>
    let tL := low32 S.dbl (nf (.ld (ldOfWidth S.w) σL.mem A))
    let tR := low32 S.dbl (nf (.ld (ldOfWidth S.w) σR.mem A))
    if ApproxRms.outOkF dec X S P (S.tolM A) tL tR then none else
    some (s!"output {tmLean A}: {tmLean (norm tL)} vs {tmLean (norm tR)}" ++
      match S.loop, X.cuts with
      | some L, C :: _ => s!"; {pairWhy dec S L C P tL tR}" ++
          (if L.rem then s!"; one element: {pairWhy dec S L.one C P tL tR}" else "")
      | _, _ => "")
  let mem := if memOk dec X S P σL.mem σR.mem then [] else ["memories (memOk)"]
  "; ".intercalate (mem ++ outs)

/-- `checkPairUsing` with `approxFinal`'s checks, with a reason. -/
def approxPairR (dec : Path → Tm → Option Bool) (X : Cert) (S : AFull) (cr : List (Nat × Tm))
    (σL σR : Side) (P : Path) : Option Fail :=
  let ch := approxFinal dec X S
  let cutR := fun (C : Cut) =>
    checkCutR isa dec C cr σL σR P <|>
      need (ch.cut C cr σL σR P) (fun _ =>
        { what := "approximate cut check: " ++ "; ".intercalate (approxCutWhy dec S C cr σL σR P) })
  let finR := need (ch.final σL σR P) (fun _ =>
    { what := "approximate final check (approxFinal): " ++ finalWhy dec X S σL σR P })
  let r : Option Fail :=
    match σL.pc, σR.pc with
    | none, none => finR
    | some pL, some pR =>
      match X.cuts.find? (fun C => !C.retL && C.pcL == pL && C.pcR == pR) with
      | some C => cutR C
      | none => need (pL == pR && X.exits.contains pL)
          (fun _ => { what := "the two ends are not a cut pair" }) <|> finR
    | none, some pR =>
      match X.cuts.find? (fun C => C.retL && C.pcR == pR) with
      | some C => cutR C
      | none => some { what := "left returns, right at no cut" }
    | _, _ => some { what := "left at a cut, right returns" }
  r.map fun f => { f with pcL := σL.pc, pcR := σR.pc, path := P }

/-- `checkA`'s traversal, timed, with its first failure: `REL stats`, `REL fail`. -/
def explainA (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X0 : Cert)
    (S0 : ASpec) (H : Option AHint) : IO Unit := do
  let St ← Obs.Stats.new
  let t0 ← IO.monoNanosNow
  match combine S0 H with
  | none => Obs.report St [] (some { what := "the hints do not combine with the specification" }) 0
  | some F =>
    let X := withLoopFacts X0 F
    let dec := decLem X.lemmas (Obs.statDec St (decArithWith (Obs.statRef St (refutesT X.table X.search))))
    let S := F.normed
    let head : List String :=
      (if cutsOk X F then [] else ["cutsOk"]) ++ (if X.entryMemR == 0 then [] else ["entryMemR"]) ++
      (if F.outs.all regOnly then [] else ["outputs not over registers"]) ++
      (match F.aout with
       | none => [] | some p => if regOnly p.1 && regOnly p.2 then [] else ["output array not over registers"])
    if !head.isEmpty then
      Obs.report St [] (some { what := "checkWithF: " ++ ", ".intercalate head }) 0
    else
      let (segs, f) ← Obs.checkStatsFrom isa dec St [] cL DL cR DR X (entrySide eL) (X.rightEntry eR)
        (pairF := some (approxPairR dec X S))
      Obs.report St segs f ((← IO.monoNanosNow) - t0)

end NoCompiler.ISA.AArch64.Rel.Approx
