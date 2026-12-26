import NoCompiler.ISA.AArch64.Rel.ApproxRms
import NoCompiler.ISA.AArch64.Rel.ApproxInfer
import NoCompiler.ISA.AArch64.Rel.Main
import NoCompiler.Rel.Approx.Check

/-!
# Error-bounded equivalence of AArch64 functions

`ApproxEquiv`: like `PartialEquiv` (Spec.lean), except that the declared floating-point outputs
(`ASpec.outs`: a float of `ASpec.dbl`'s precision stored at an address given over the entry
registers) need only be finite floats within `ASpec.eps` of each other, under a precondition on the
declared inputs (`ASpec.rng`: finite floats of bounded magnitude). Every other observation, memory
outside the outputs included, stays bit-exact.

`checkA`: the relational checker with an approximate return check (`approxFinal`): the outputs by
`approxOk` (the ISA-free error analysis, `NoCompiler/Rel/Approx/Infer.lean`; AArch64's
`fpU_ok`, ApproxInfer.lean), the rest of memory by `memEqX` (`memEq` that also lets a store
inside an output differ). `checkA_sound`: an accepted certificate proves `ApproxEquiv`. The
specification (`ASpec`: outputs, `eps`, input ranges, the loop's trip bound and arrays) is apart
from the proof's hints (`AHint`: the loop's cut variables and growths), which `combine` fills in
for the checker (`AFull`); `ASpec.Pre` reads only the specification.
Straight-line code, or one loop (`ALoop`: the trip count assumed at most `N`): a reduction (the
invariant `LInv` bounds the accumulators and their difference by the iterations done) or a map
loop (`AFull.aout`, `MInv`: the memories differ only in the output elements written, each within
`eps`; the memory lemmas are ISA-free, `NoCompiler/Rel/Approx/Mem.lean`); one entry memory. The
checks and the loop's invariant and its preservation are ISA-free (`NoCompiler/Rel/Approx/Check.lean`,
over `Lanes`: the checker instance and how a 32-bit lane of a word is read). This file is the
AArch64 adapter: the statement over AArch64 states, `Lanes` (`cutT 32`), the return check
(`approxFinal`: the AArch64 registers and v8–v15) and the soundness of the whole check.
-/
namespace NoCompiler.ISA.AArch64.Rel.Approx
open NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Approx NoCompiler.FP Arm64
open NoCompiler.ISA.AArch64 (preservedRegs)
open NoCompiler.ISA.AArch64.Rel (mach isa Obs obsOf RelEntry sym_sound)

theorem fpU_zext : Zext32 fpU := by
  intro k a b c hd hk
  unfold fpU
  have hdbl : ((k / 16) % 2 == 1) = false := by simp [hd]
  rcases hk with hk | hk | hk <;> simp only [hk, hdbl] <;>
    simp [BitVec.toNat_setWidth, Nat.mod_lt _ (by decide : 0 < 2 ^ 32)] <;> omega

theorem entry_zero (s : Arm64.State) : ∀ v, 32 ≤ v → v < 64 → (entryEnv (M := mach) s).w v = 0 :=
  fun v h1 h2 => by simp [entryEnv, Gen.regN, show ¬ v < 32 by omega, show ¬ 64 ≤ v by omega]

/-- FNEG and FABS (`fp1Op` 2 and 1) are upstream's `fpNeg` / `fpAbs`, FDIV (`fp2Op` 1) `fpDiv`, FSQRT (`fp1Op` 3) `fpSqrt`, FCVT `fpConvert`. -/
theorem fpU_ok1 : UfOk1 fpU := by
  intro dbl k a b c
  constructor
  · intro h
    cases dbl <;> simp only [negOf, beq_iff_eq] at h <;> subst h <;>
      simp [fpU, Approx.view, fmtOf, evalFp1Op64, evalFp1Op32] <;> (try erw [trunc_zext]) <;> rfl
  constructor
  · intro h
    cases dbl <;> simp only [absOf, beq_iff_eq] at h <;> subst h <;>
      simp [fpU, Approx.view, fmtOf, evalFp1Op64, evalFp1Op32] <;> (try erw [trunc_zext]) <;> rfl
  constructor
  · intro h
    cases dbl <;> simp only [divOf, beq_iff_eq] at h <;> subst h <;>
      simp [fpU, Approx.view, fmtOf, evalFp2Op64, evalFp2Op32] <;> (try erw [trunc_zext]) <;> rfl
  constructor
  · intro h
    cases dbl <;> simp only [sqrtOf, beq_iff_eq] at h <;> subst h <;>
      simp [fpU, Approx.view, fmtOf, evalFp1Op64, evalFp1Op32] <;> (try erw [trunc_zext]) <;> rfl
  constructor
  · intro h
    cases dbl <;> simp only [cvtOf, beq_iff_eq, Bool.false_eq_true, ↓reduceIte] at h <;> subst h <;>
      simp [fpU, Approx.view, fmtOf, evalFpCvt32To64, evalFpCvt64To32] <;> (try erw [trunc_zext]) <;> rfl
  · intro p h
    obtain ⟨j, hj, rfl⟩ := mmOf_k h
    cases dbl <;> rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) only [mmOf, ↓reduceIte, Option.some.injEq, reduceCtorEq, Bool.false_eq_true] at h <;> subst h <;>
      simp [fpU, Approx.view, fmtOf, evalFp2Op64, evalFp2Op32, fp2Op, fpMinMax] <;>
      (try erw [trunc_zext]) <;> rfl

theorem uf1Ok_of {ρ : Env} (hu : ρ.u = fpU) : UfOk1 ρ.u := hu ▸ fpU_ok1

/-- `ucvtf` of a 32-bit count `n ≠ 0` (`fpU 40`: an unsigned 32-bit source to binary32, the
    tool's `cvt_trip` term) is finite and within `u·n + η` of `n`: upstream's `fixedToFp` rounds the
    integer (`roundDyadic_near'`). So for a count from 1 to `N` it lies in the range the
    specification gives it, `[1 - 2^-20, (N + 1)(1 + 2^-20)]` (the report's assumption). -/
theorem ucvtf_near (w : Word) (h0 : w.truncate 32 ≠ 0)
    (hmax : ((w.truncate 32).toNat : Rat) ≤ maxFin (fmtOf false)) :
    ∃ r, valW false (fpU 40 w 0 0) = some r ∧
      (r - ((w.truncate 32).toNat : Rat)).abs ≤
        uR (fmtOf false) * ((w.truncate 32).toNat : Rat) + etaR (fmtOf false) := by
  have h0' : (w.truncate 32 == 0#32) = false := by simpa using h0
  have e : Approx.view false (fpU 40 w 0 0) = BitVec.ofNat 32
      (roundDyadic fpFormat32 .RNE false (w.truncate 32).toNat (-Int.ofNat 0) false).1 := by
    show (fpU 40 w 0 0).truncate 32 = _
    simp [fpU, evalIntToFp32_32, evalFixedToFp32_32, fixedToFp, h0']
    erw [trunc_zext]
    rfl
  have hX : (((w.truncate 32).toNat : Rat)) =
      sgnR false * ((((w.truncate 32).toNat : Rat) + 0) * p2 (-Int.ofNat 0)) := by
    simp [sgnR, p2]
    grind
  have hm : (((w.truncate 32).toNat : Rat)).abs ≤ maxFin fpFormat32 := by
    rw [abs_of_nonneg (by exact_mod_cast Nat.zero_le _)]; exact hmax
  obtain ⟨r, hr, he⟩ := roundDyadic_near' fpFormat32 (fmtOf_ok false) false (w.truncate 32).toNat
    (-Int.ofNat 0) false 0 Rat.le_refl (by decide) (fun _ => rfl) (fun h => by cases h) _ hX hm
  refine ⟨r, ?_, ?_⟩
  · show fpVal _ (Approx.view false (fpU 40 w 0 0)) = some r
    rw [e]; exact hr
  · rw [abs_of_nonneg (show (0 : Rat) ≤ ((w.truncate 32).toNat : Rat) by exact_mod_cast Nat.zero_le _)] at he
    exact he

theorem ufSpec_of {ρ : Env} (hu : ρ.u = fpU) : UfSpec ρ.u := hu ▸ ⟨fpU_ok, fpU_zext, fpU_ok1⟩

/-- A loop's precondition (`ALoop.PreE`) on the entry state. -/
def _root_.NoCompiler.Rel.Approx.ALoop.Pre (L : ALoop) (dbl : Bool) (w : Nat) (s : Arm64.State) : Prop :=
  L.PreE dbl w (entryEnv (M := mach) s)

/-- The input precondition, on the entry state. -/
def _root_.NoCompiler.Rel.Approx.AFull.Pre (S : AFull) (s : Arm64.State) : Prop :=
  (RangesOk (entryEnv (M := mach) s) S.dbl S.rng ∧ ProxOk (entryEnv (M := mach) s) S.dbl S.prox) ∧ (∀ L, S.loop = some L → L.Pre S.dbl S.w s) ∧
    ∀ p L, S.aout = some p → S.loop = some L → ∀ q ∈ L.arrs,
      disjOk S.w (p.2.W (entryEnv (M := mach) s)).toNat (p.1.W (entryEnv (M := mach) s))
        (q.1.W (entryEnv (M := mach) s))

/-- The value an output holds in a final state. -/
def outVal (S : AFull) (s0 s : Arm64.State) (A : Tm) : Option Rat :=
  valW S.dbl (BitVec.ofNat 64 (readLE (NoCompiler.ISA.AArch64.mem s) (A.W (entryEnv (M := mach) s0)) S.w))

/-- The observation: `Obs.Eq` with the memory comparison exempting the outputs, and the outputs
    finite and within `eps`. -/
def ObsEq (o : Obs) (S : AFull) (s0 sL sR : Arm64.State) : Prop :=
  o.withState sL sR <|
    (o.memory s0 sL sR fun x eq =>
      (∀ A ∈ S.outs, S.w ≤ (x - A.W (entryEnv (M := mach) s0)).toNat) →
      (∀ p, S.aout = some p → ¬ inArr S.w (p.2.W (entryEnv (M := mach) s0)).toNat
        (p.1.W (entryEnv (M := mach) s0)) x) →
      eq) ∧
    (∀ A ∈ S.outs, ∃ vL vR, outVal S s0 sL A = some vL ∧ outVal S s0 sR A = some vR ∧
      (S.tolM A).Ok vL vR) ∧
    (∀ q ∈ S.vouts, ∃ vL vR, valW S.dbl (laneN (vreg sL q.1) S.e q.2) = some vL ∧
      valW S.dbl (laneN (vreg sR q.1) S.e q.2) = some vR ∧ (S.tolV q).Ok vL vR) ∧
    (∀ p, S.aout = some p → ∀ i, i < (p.2.W (entryEnv (M := mach) s0)).toNat →
      ∃ vL vR, outVal S s0 sL (.rop .add p.1 (.lit (BitVec.ofNat 64 (S.w * i)))) = some vL ∧
        outVal S s0 sR (.rop .add p.1 (.lit (BitVec.ofNat 64 (S.w * i)))) = some vR ∧
        (vL - vR).abs ≤ S.eps) ∧
    -- the SIMD registers the AAPCS64 has the callee keep: the low 64 bits of v8–v15, exact
    ∀ j, 8 ≤ j → j < 16 → laneN (vreg sL j) 64 0 = laneN (vreg sR j) 64 0

def ApproxEquivF (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (pre : Arm64.State → Prop) (o : Obs) (S : AFull) : Prop :=
  Core.PartialEquiv (NoCompiler.ISA.AArch64.Step cL Perm.top) (NoCompiler.ISA.AArch64.InD DL)
    (NoCompiler.ISA.AArch64.Step cR Perm.top) (NoCompiler.ISA.AArch64.InD DR)
    (fun s => s) (fun s => s.setPC eR) (fun s => s.pc = eL ∧ RelEntry DL DR s ∧ pre s ∧ S.Pre s)
    (ObsEq o S)

def finalWith (dec : Path → Tm → Option Bool) (X : Cert) (S : AFull) (outc : Path → Tol → Tm → Tm → Bool)
    (memc : Path → Tm → Tm → Bool) (L R : Side) (P : Path) : Bool :=
  isa.cutOk L R &&
    ((X.outs ++ preservedRegs).all (fun r => eqUnder dec 4 P (get L r) (get R r)) &&
      (memc P L.mem R.mem &&
        (S.outs.all fun A => outc P (S.tolM A)
          (low32 S.dbl (nf (.ld (ldOfWidth S.w) L.mem A)))
          (low32 S.dbl (nf (.ld (ldOfWidth S.w) R.mem A)))) &&
        (S.vouts.all fun q => decide (q.1 < 32) && decide (q.2 < 128 / S.e) &&
          outc P (S.tolV q) (low32 S.dbl (rdL L q.1 S.e q.2)) (low32 S.dbl (rdL R q.1 S.e q.2))) &&
        (List.range' 8 8).all fun j => eqUnder dec 4 P (rdL L j 64 0) (rdL R j 64 0)))

theorem finalWith_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {X : Cert} {S : AFull}
    {outc : Path → Tol → Tm → Tm → Bool} {memc : Path → Tm → Tm → Bool} {s : Arm64.State} {DL DR : Dom} {mt : Mem} {env : Env}
    {a b : Side} {path : Path} {u v : Arm64.State}
    (hpath : path.Holds env) (checked : finalWith dec X S outc memc a b path = true)
    (ctx : Gen.Ctx (M := mach) isa env s DL DR X.entryMemR mt)
    (left : Gen.Rep mach isa.ra env a u) (right : Gen.Rep mach isa.ra env b v) (hpcab : a.pc = b.pc)
    (hreg : ∀ A ∈ S.outs, regOnly A = true)
    (hO : ∀ t tL tR, outc path t tL tR = true → ∃ vL vR, valW S.dbl (tL.W env) = some vL ∧
      valW S.dbl (tR.W env) = some vR ∧ t.Ok vL vR)
    (hM : memc path a.mem b.mem = true →
      (∀ x, ¬ (Spec.stackRegion s (obsOf X).zone).mem x →
        (∀ A ∈ S.outs, S.w ≤ (x - A.W (entryEnv (M := mach) s)).toNat) →
        (∀ p, S.aout = some p → ¬ inArr S.w (p.2.W (entryEnv (M := mach) s)).toNat
          (p.1.W (entryEnv (M := mach) s)) x) → a.mem.M env x = b.mem.M env x) ∧
      (∀ p, S.aout = some p → ∀ i, i < (p.2.W (entryEnv (M := mach) s)).toNat →
        ElemOk S.dbl S.w S.eps (a.mem.M env) (b.mem.M env)
          (p.1.W (entryEnv (M := mach) s) + BitVec.ofNat 64 (S.w * i)))) :
    ObsEq (obsOf X) S s u v := by
  simp only [finalWith, Bool.and_eq_true, List.all_eq_true] at checked
  obtain ⟨_, hregs, ⟨⟨hmem, hout⟩, hvout⟩, hcs⟩ := checked
  have eqs (x y : Tm) (h : eqUnder dec 4 path x y = true) := eqUnder_sound hdec 4 path x y h hpath
  have hA : ∀ A ∈ S.outs, A.W env = A.W (entryEnv (M := mach) s) := fun A hA =>
    regOnly_W (fun i hi => by rw [ctx.regs i hi]; simp [entryEnv, Gen.regN, hi]) A (hreg A hA)
  obtain ⟨hM1, hM2⟩ := hM hmem
  have m1 := left.2.2.2.2.1
  have m2 := right.2.2.2.2.1
  change NoCompiler.ISA.AArch64.mem u = _ at m1
  change NoCompiler.ISA.AArch64.mem v = _ at m2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have a1 := left.1; have b1 := right.1; rw [hpcab] at a1
    change mach.pc u = mach.pc v
    revert a1 b1; cases b.pc <;> intro a1 b1 <;> simp only at a1 b1 <;> rw [a1, b1]
  · exact left.2.1.trans right.2.1.symm
  · intro r hr
    have e := eqs _ _ (hregs r hr)
    have := (left.get r.isLt).symm.trans (e.trans (right.get r.isLt))
    exact (NoCompiler.ISA.AArch64.Rel.regN_reg (u : Arm64.State) r).symm.trans
      (this.trans (NoCompiler.ISA.AArch64.Rel.regN_reg (v : Arm64.State) r))
  · intro x hx ho hao
    rw [m1, m2]; exact hM1 x hx ho hao
  · intro A hA'
    obtain ⟨vL, vR, h1, h2, h3⟩ := hO _ _ _ (hout A hA')
    change valW S.dbl ((low32 S.dbl _).W env) = _ at h1
    change valW S.dbl ((low32 S.dbl _).W env) = _ at h2
    rw [low32_val, ld_out_W, hA A hA'] at h1
    rw [low32_val, ld_out_W, hA A hA'] at h2
    refine ⟨vL, vR, ?_, ?_, h3⟩
    · unfold outVal; rw [m1]; exact h1
    · unfold outVal; rw [m2]; exact h2
  · intro q hq
    obtain ⟨⟨hj32, hi⟩, ho⟩ := hvout q hq
    have hj32 : q.1 < 32 := of_decide_eq_true hj32
    have hi : q.2 < 128 / S.e := of_decide_eq_true hi
    have he : okE S.e = true := by unfold AFull.e AOut.e; split <;> decide
    obtain ⟨vL, vR, h1, h2, h3⟩ := hO _ _ _ ho
    change valW S.dbl ((low32 S.dbl (rdL a q.1 S.e q.2)).W env) = some vL at h1
    change valW S.dbl ((low32 S.dbl (rdL b q.1 S.e q.2)).W env) = some vR at h2
    rw [low32_val, rdL_W left.2.2.2.2.2 hj32 he hi] at h1
    rw [low32_val, rdL_W right.2.2.2.2.2 hj32 he hi] at h2
    exact ⟨vL, vR, h1, h2, h3⟩
  · intro p hp i hi
    obtain ⟨vL, vR, h1, h2', h3⟩ := hM2 p hp i hi
    refine ⟨vL, vR, ?_, ?_, h3⟩
    · unfold outVal; rw [m1]; exact h1
    · unfold outVal; rw [m2]; exact h2'
  · intro j h8 h16
    have hj : j < 32 := by omega
    have he : okE 64 = true := by decide
    have e := eqs _ _ (hcs j (List.mem_range'_1.mpr ⟨h8, by omega⟩))
    rw [rdL_W left.2.2.2.2.2 hj he (by decide), rdL_W right.2.2.2.2.2 hj he (by decide)] at e
    exact e

/-- The approximate return check. -/
def approxFinal (dec : Path → Tm → Option Bool) (X : Cert) (S : AFull) : SegmentChecks where
  cut := approxCut dec S
  final := finalWith dec X S (ApproxRms.outOkF dec X S) (memOk dec X S)

/-- The checker: straight-line segments or one reduction loop, one entry memory, outputs over
    the entry registers. -/
def checkWithF (dec : Path → Tm → Option Bool) (cL : Code) (DL : Dom) (eL : Word) (cR : Code)
    (DR : Dom) (eR : Word) (X : Cert) (S : AFull) : Bool :=
  cutsOk X S && X.entryMemR == 0 && S.outs.all regOnly &&
    (match S.aout with | none => true | some p => regOnly p.1 && regOnly p.2) &&
    checkWithChecks isa (decLem X.lemmas dec) (approxFinal (decLem X.lemmas dec) X S.normed) (fun _ _ p => p)
      cL DL cR DR X (entrySide eL) (X.rightEntry eR)

/-- What the proof keeps about each segment's valuation. -/
def AInv (X : Cert) (S : AFull) (s : Arm64.State) (env : Env) : Prop :=
  env.u = fpU ∧ RangesOk env S.dbl S.normed.rng ∧ (∀ i, i < 32 → env.w i = mach.reg s i) ∧
    env.m 0 = mach.mem s ∧ (∀ L C, S.loop = some L → C ∈ X.cuts → LInv S L C env) ∧
    (∀ L C, S.loop = some L → C ∈ X.cuts → MInv S L C env) ∧
    (X.cuts = [] → ProxOk env S.dbl S.normed.prox)

theorem checkWithF_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {cL cR : Code}
    {DL DR : Dom} {eL eR : Word} {X : Cert} {S : AFull}
    (h : checkWithF dec cL DL eL cR DR eR X S = true) :
    ApproxEquivF cL DL eL cR DR eR (Rel.Pre X) (obsOf X) S := by
  intro s sL sR ⟨hpc, hent, hpre, hrng⟩ hrL hrR
  unfold checkWithF at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hcuts, hmemR⟩, hreg⟩, hao⟩, hck⟩ := h
  have haoP : ∀ p, S.aout = some p → regOnly p.1 = true ∧ regOnly p.2 = true := by
    intro p hp; rw [hp] at hao; simpa using hao
  have hdec' := decLem_sound (ls := X.lemmas) hdec
  have era : (entryEnv (M := mach) s).w isa.ra = mach.reg s isa.ra := by
    simp [entryEnv, Gen.regN, isa]
  have hctx : Gen.Ctx (M := mach) isa (entryEnv (M := mach) s) s DL DR X.entryMemR
      (mach.mem (mach.setPc s eR)) :=
    ⟨by rw [era]; exact hent.retL, by rw [era]; exact hent.retR, by rw [era]; exact hent.retAligned,
      fun i hi => by simp [entryEnv, Gen.regN, hi], rfl, fun h => absurd hmemR h⟩
  have hR : Gen.Rep mach isa.ra (entryEnv (M := mach) s) (X.rightEntry eR) (mach.setPc s eR) := by
    have e : entryEnv (M := mach) (mach.setPc s eR) = entryEnv (M := mach) s := by
      have : Gen.regN (M := mach) (mach.setPc s eR) = Gen.regN (M := mach) s := by
        funext r; rfl
      rfl
    have := entrySide_rep (M := mach) isa.ra (mach.setPc s eR) eR (mach.setPc_pc s eR trivial)
      ((mach.setPc_live s eR).2 hent.live) ((mach.setPc_xinit s eR).2 trivial)
    rw [e] at this
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, mach.setPc_mem s eR, this.2.2.2.2.2⟩
  have hL := entrySide_rep (M := mach) isa.ra s eL hpc hent.live trivial
  have hck0 := hck
  simp only [checkWithChecks, Bool.and_eq_true, List.all_eq_true] at hck0
  have hwfAll := hck0.1.1.1
  -- the static loop conditions, for each cut (all with the same memories)
  have hloop : ∀ C, C ∈ X.cuts → ∃ L, S.loop = some L ∧ loopStatic S L C = true ∧
      ∀ C' ∈ X.cuts, C'.mem = C.mem ∧ C'.memRight = C.memRight := by
    intro C hC
    unfold cutsOk at hcuts
    split at hcuts
    · rename_i hx; rw [hx] at hC; cases hC
    · rename_i L C0 Cs hl hx
      rw [hx] at hC ⊢
      simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hcuts
      obtain ⟨⟨⟨hs, hm⟩, hmr⟩, -⟩ := hcuts C hC
      refine ⟨L, hl, hs, fun C' hC' => ?_⟩
      obtain ⟨⟨⟨-, hm'⟩, hmr'⟩, -⟩ := hcuts C' hC'
      exact ⟨by rw [hm, hm'], by rw [hmr, hmr']⟩
    · cases hcuts
  -- the inputs' terms, kept by the cut
  have hfix : ∀ L C, S.loop = some L → C ∈ X.cuts → ∀ p ∈ S.normed.rng,
      cutFixed C.vars p.1 = true := by
    intro L C hl hx p hp
    unfold cutsOk at hcuts
    split at hcuts
    · rename_i hx'; rw [hx'] at hx; cases hx
    · rename_i L0 C0 Cs hl0 hx'
      rw [hx'] at hx
      simp only [List.all_eq_true, Bool.and_eq_true] at hcuts
      exact (hcuts C hx).2 p hp
    · cases hcuts
  have hentry : AInv X S s (entryEnv (M := mach) s) := by
    refine ⟨rfl, AFull.normed_ok hrng.1.1, fun i hi => by simp [entryEnv, Gen.regN, hi], rfl,
      fun L C hl hx => ?_, fun L C hl hx => ?_, fun _ => AFull.normed_prox hrng.1.2⟩
    · obtain ⟨L', hl', hs, -⟩ := hloop C hx
      rw [hl] at hl'; cases hl'
      exact LInv_entry hs (hrng.2.1 L hl) (entry_zero s)
    · obtain ⟨L', hl', hs, -⟩ := hloop C hx
      rw [hl] at hl'; cases hl'
      exact MInv_entry hs (entry_zero s)
  -- the invariant at an arrival at the cut
  have hLM : ∀ L C {cr a b path ρ}, S.loop = some L → C ∈ X.cuts → loopStatic S L C = true →
      (approxFinal (decLem X.lemmas dec) X S.normed).cut C cr a b path = true →
      checkCut isa (decLem X.lemmas dec) C cr a b path = true → AInv X S s ρ → path.Holds ρ →
      LInv S L C (ρ.cutUsing (pin C cr a b) (C.memories a b)) ∧
        MInv S L C (ρ.cutUsing (pin C cr a b) (C.memories a b)) := by
    intro L C cr a b path ρ hl hx hs hcut hcheck inv hpath
    obtain ⟨hu, hr0, hw, hm0, hI, hJ, -⟩ := inv
    have hcc := hcheck
    unfold checkCut at hcc
    simp only [Bool.and_eq_true] at hcc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hvarsC⟩, hMb⟩, hMR⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hfacts⟩ := hcc
    -- the cut's facts at the arrival (the generic cut check proves them)
    have hF : ∀ f ∈ C.facts, f.B (ρ.cutUsing (pin C cr a b) (C.memories a b)) = true := by
      intro f hf
      have hfa := List.all_eq_true.1 hfacts f hf
      simp only [beq_iff_eq] at hfa
      have := hdec' ρ path _ true hfa hpath
      rw [norm_B, Tm.B, simpP_eval hdec' hpath,
        substUsing_eval' ρ (pin_isW hvarsC) (cutMemories_isM hMb hMR), ← Tm.B] at this
      exact this
    have hcut3 : (((initOk (decLem X.lemmas dec) S.normed.rng L (pin C cr a b) (C.memories a b) (C.base a b) path &&
          memInitOk (decLem X.lemmas dec) S.normed L C (pin C cr a b) (C.memories a b) path) ||
        stepOk (decLem X.lemmas dec) S.normed L C (pin C cr a b) (C.memories a b) (C.base a b)
          path) ||
        (L.rem && stepOk (decLem X.lemmas dec) S.normed L.one C (pin C cr a b) (C.memories a b)
          (C.base a b) path)) = true := by
      have : S.normed.loop = some L := by simpa [AFull.normed] using hl
      simpa [approxFinal, approxCut, this] using hcut
    have hsN : loopStatic S.normed L C = true := by rw [loopStatic_normed]; exact hs
    have hwE : ∀ i, i < 32 → ρ.w i = (entryEnv (M := mach) s).w i := fun i hi => by
      rw [hw i hi]; simp [entryEnv, Gen.regN, hi]
    rcases Bool.or_eq_true _ _ ▸ hcut3 with hcut' | hone
    · exact loop_preserve (S := S.normed) hdec' hsN (hI L C hl hx)
        (hJ L C hl hx) (ufSpec_of hu) hr0 hwE
        hm0 (hrng.2.1 L hl)
        (fun p hp => hrng.2.2 p L hp hl) hpath (pin_isW hvarsC) (cutMemories_isM hMb hMR) hF hcut'
    · -- a segment of one element (a scalar remainder's)
      simp only [Bool.and_eq_true] at hone
      obtain ⟨hrem, hst⟩ := hone
      have h1 := loop_preserve (S := S.normed) (L := L.one) hdec' (loopStatic_one hsN)
        (LInv_one (hI L C hl hx)) (MInv_one.2 (hJ L C hl hx)) (ufSpec_of hu) hr0 hwE
        hm0 (PreE_one (hrng.2.1 L hl))
        (fun p hp => hrng.2.2 p L hp hl) hpath (pin_isW hvarsC) (cutMemories_isM hMb hMR) hF
        (by rw [hst]; simp)
      exact ⟨LInv_of_one hrem h1.1, MInv_one.1 h1.2⟩
  exact checkWith_sound_with (M := mach) (Inv := AInv X S s)
    (Observation := ObsEq (obsOf X) S s) sym_sound hdec' hck
    (fun _ _ _ _ _ h => h)
    (fun C cr a b path ρ uL uR hC inv hpath hcheck hcut => by
      obtain ⟨L, hl, hs, hsame⟩ := hloop C hC
      have hLM' := hLM L C hl hC hs hcut hcheck inv hpath
      obtain ⟨hu, hr0, hw, hm0, -, -, -⟩ := inv
      have hcc := hcheck
      unfold checkCut at hcc
      simp only [Bool.and_eq_true] at hcc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hvarsC⟩, hMb⟩, hMR⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hcc
      obtain ⟨hwf, hmem, hms, -, -⟩ := loopStatic_parts hs
      have hn32 : ∀ i, i < 32 → i ∉ C.vars := fun i hi hm => by
        simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
        have := hwf.1.1.1.1.1.1.1 i hm; omega
      have hR0 := rangesOk_cut (ρ := ρ)
        (ρ' := Gen.startEnv (M := mach) (ρ.cutUsing (pin C cr a b) (C.memories a b)) uL uR)
        (vs := C.vars) (fun i hi => by simp only [Gen.startEnv, Env.cutUsing, pin_none hi])
        (by simp only [Gen.startEnv, Env.cutUsing, memories_zero (mapStatic_ne hms).2 hmem]) rfl
        (hfix L C hl hC) hr0
      refine ⟨hu, hR0, fun i hi => ?_, ?_, ?_, ?_, fun h0 => absurd hC (by rw [h0]; simp)⟩
      · show (ρ.cutUsing (pin C cr a b) (C.memories a b)).w i = _
        simp only [Env.cutUsing, pin_none (hn32 i hi)]; exact hw i hi
      · show (ρ.cutUsing (pin C cr a b) (C.memories a b)).m 0 = _
        simp only [Env.cutUsing, memories_zero (mapStatic_ne hms).2 hmem]; exact hm0
      · intro L' C' hl' hx'
        rw [hl] at hl'; cases hl'
        exact LInv_mem (hsame C' hx').1 (LInv_h _ (loopStatic_parts hs).2.2.2.2.2.2.2.2.2.1
          (loopStatic_parts hs).2.2.2.2.2.2.2.2.2.2.2 hLM'.1)
      · intro L' C' hl' hx'
        rw [hl] at hl'; cases hl'
        exact MInv_mem (hsame C' hx').1 (hsame C' hx').2 (MInv_h _ hs hLM'.2))
    hctx hL hR rfl rfl (factsPath_holds hpre) hentry
    (fun env a b path u v inv hpath checked ctx left right hpcab _ => by
      obtain ⟨hu, hr, -, -, hI, hJ, hP⟩ := inv
      have eqs (x y : Tm) (h : eqUnder (decLem X.lemmas dec) 4 path x y = true) :=
        eqUnder_sound hdec' 4 path x y h hpath
      have hA : ∀ A ∈ S.outs, A.W env = A.W (entryEnv (M := mach) s) := fun A hA =>
        regOnly_W (fun i hi => by rw [ctx.regs i hi]; simp [entryEnv, Gen.regN, hi]) A (hreg A hA)
      -- an output's two terms, checked by `outOk`: finite and within `eps`
      have hO0 : ∀ (P' : Path), P'.Holds env → ∀ t tL tR,
          ApproxRms.outOkF0 (decLem X.lemmas dec) X S.normed P' t tL tR = true →
          ∃ vL vR, valW S.dbl (tL.W env) = some vL ∧ valW S.dbl (tR.W env) = some vR ∧
            t.Ok vL vR := by
        intro P' hP' t tL tR ho
        simp only [ApproxRms.outOkF0, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ho
        rcases ho with ho | ⟨⟨hrel, heps⟩, ho⟩
        rotate_left
        · -- the square root of a mean after the loop
          split at ho
          · rename_i L C Cs hl hx
            have hl' : S.loop = some L := by simpa [AFull.normed] using hl
            have hC : C ∈ X.cuts := by rw [hx]; exact List.mem_cons_self
            obtain ⟨L', hl2, hs, -⟩ := hloop C hC
            rw [hl'] at hl2; cases hl2
            obtain ⟨vL, vR, h1, h2, h3⟩ := ApproxRms.rmsOut_sound hdec' (S := S.normed)
              (by rw [loopStatic_normed]; exact hs) (hI L C hl' hC) (ufSpec_of hu)
              hu hr hP' ho
            exact ⟨vL, vR, h1, h2, Tol.ok_of_abs hrel (Rat.le_trans h3 heps)⟩
          · cases ho
        simp only [outOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ho
        rcases ho with (ho | ⟨hx0, ho⟩) | ⟨⟨hrel, heps⟩, ho⟩
        · exact tolOk_sound hr (ufOk_of hu) (uf1Ok_of hu) ho
        · simp only [List.isEmpty_iff] at hx0
          exact tolLip_sound hr (hP hx0) (ufOk_of hu) (uf1Ok_of hu) ho
        · split at ho
          · rename_i L C Cs hl hx
            have hl' : S.loop = some L := by simpa [AFull.normed] using hl
            have hC : C ∈ X.cuts := by rw [hx]; exact List.mem_cons_self
            obtain ⟨L', hl2, hs, -⟩ := hloop C hC
            rw [hl'] at hl2; cases hl2
            obtain ⟨vL, vR, h1, h2, h3⟩ := pairOut_sound hdec' (S := S.normed)
              (by rw [loopStatic_normed]; exact hs) (hI L C hl' hC) (ufSpec_of hu) hr hP' ho
            exact ⟨vL, vR, h1, h2, Tol.ok_of_abs hrel (Rat.le_trans h3 heps)⟩
          · cases ho
      -- an output selected by a condition (`fcsel`): each case on the path extended by it
      have hO : ∀ t tL tR, ApproxRms.outOkF (decLem X.lemmas dec) X S.normed path t tL tR = true →
          ∃ vL vR, valW S.dbl (tL.W env) = some vL ∧ valW S.dbl (tR.W env) = some vR ∧
            t.Ok vL vR := by
        intro t tL tR ho
        simp only [ApproxRms.outOkF, Bool.or_eq_true] at ho
        rcases ho with ho | ho
        · exact hO0 path hpath t tL tR ho
        · exact ApproxRms.iteOut_sound (G := fun x y => ∃ vL vR, valW S.dbl x = some vL ∧
            valW S.dbl y = some vR ∧ t.Ok vL vR)
            (fun P' x y hP' h => by
              obtain ⟨vL, vR, h1, h2, h3⟩ := hO0 P' hP' t _ _ h
              have e : S.normed.dbl = S.dbl := rfl
              rw [e, low32_val, nf_W] at h1 h2
              exact ⟨vL, vR, h1, h2, h3⟩) hpath ho
      have hE : ∀ t, regOnly t = true → t.W env = t.W (entryEnv (M := mach) s) := fun t ht =>
        regOnly_W (fun i hi => by rw [ctx.regs i hi]; simp [entryEnv, Gen.regN, hi]) t ht
      refine (finalWith_sound (S := S.normed) (outc := ApproxRms.outOkF (decLem X.lemmas dec) X S.normed)
        (memc := memOk (decLem X.lemmas dec) X S.normed) hdec' hpath checked ctx left right hpcab hreg hO ?_ :
        ObsEq (obsOf X) S.normed s u v)
      intro hmem
      simp only [memOk, Bool.or_eq_true, Bool.and_eq_true] at hmem
      -- a map loop's last iteration: the memories but for the output array, its elements
      have hlastF : (match S.normed.loop, X.cuts with
          | some L, C :: _ => lastOk (decLem X.lemmas dec) S.normed L C path a.mem b.mem
          | _, _ => false) = true →
          ∃ p, S.aout = some p ∧
            (∀ x, ¬ inArr S.w (p.2.W (entryEnv (M := mach) s)).toNat (p.1.W (entryEnv (M := mach) s)) x →
              a.mem.M env x = b.mem.M env x) ∧
            ∀ i, i < (p.2.W (entryEnv (M := mach) s)).toNat → ElemOk S.dbl S.w S.eps (a.mem.M env)
              (b.mem.M env) (p.1.W (entryEnv (M := mach) s) + BitVec.ofNat 64 (S.w * i)) := by
        intro hl0
        split at hl0
        · rename_i L C Cs hl hx
          have hl' : S.loop = some L := by simpa [AFull.normed] using hl
          have hx : C ∈ X.cuts := by rw [hx]; exact List.mem_cons_self
          obtain ⟨L', hl2, hs, -⟩ := hloop C hx
          rw [hl'] at hl2; cases hl2
          obtain ⟨-, -, hms, -, -, -, -, -, -, hn, harr, -⟩ := loopStatic_parts hs
          cases hpa : S.aout with
          | none => simp [lastOk, AFull.normed, hpa] at hl0
          | some p =>
            obtain ⟨-, -, -, -, hp2, hp1, -⟩ := mapStatic_parts hms hpa
            have hdisE : ∀ q ∈ L.arrs, disjOk S.w (L.n.W env).toNat (p.1.W env) (q.1.W env) := by
              intro q hq
              have := hrng.2.2 p L hpa hl' q hq
              rw [hp2] at this
              rwa [hE _ hn, hE _ hp1, hE _ (harr q hq)]
            have hnN : (L.n.W env).toNat ≤ L.N := by rw [hE _ hn]; exact (hrng.2.1 L hl').1
            obtain ⟨m1, m2⟩ := lastOk_sound hdec' (S := S.normed) (by rw [loopStatic_normed]; exact hs)
              (hI L C hl' hx) (hJ L C hl' hx) (ufSpec_of hu) hr hpath hpa hdisE hnN hl0
            rw [hp2, hE _ hn, hE _ hp1] at m1 m2
            exact ⟨p, rfl, by rw [hp2]; exact m1, by rw [hp2]; exact m2⟩
        · cases hl0
      constructor
      · intro x hx ho hao
        rcases hmem with ⟨hmx, -⟩ | hlast
        · refine memEqX_sound env eqs hmx x ?_ (fun A hA' => by rw [hA A hA']; exact ho A hA')
          have e : env.w Lanes.isa.sp = reg s Reg.sp := by
            change env.w isa.sp = _
            rw [ctx.regs isa.sp (by decide)]; exact regN_reg s Reg.sp
          simp only [zoneRegion, Spec.stackRegion, e] at hx ⊢
          exact hx
        · obtain ⟨p, hp, h1, -⟩ := hlastF hlast
          exact h1 x (hao p hp)
      · intro p hp i hi
        change S.aout = some p at hp
        rcases hmem with ⟨-, hz⟩ | hlast
        · have hz' : proves (decLem X.lemmas dec) path (.br .beq p.2 (.lit 0)) = true := by
            simpa [AFull.normed, hp] using hz
          have h0 := proves_sound hdec' hz' hpath
          have : p.2.W env = 0 := by simpa [Tm.B, Tm.eval, evalBr] using h0
          rw [← hE _ (haoP p hp).2, this] at hi; simp at hi
        · obtain ⟨p', hp', -, h2⟩ := hlastF hlast
          rw [hp] at hp'; cases hp'
          exact h2 i hi)
    hrL hrR

/-! ## The specification, apart from the proof's hints -/

/-- A reduction loop's specification: the trip count (a term over the entry registers), assumed
    at most `N` and a multiple of `mul`, and the arrays the loop reads (base address over the
    entry registers, each of the trip count's elements a finite float of magnitude at most the
    bound). -/
structure ALoopSpec where
  N : Nat
  n : Tm
  arrs : List (Tm × Range) := []
  mul : Nat := 1

/-- What is approximate, and how much: the outputs (addresses over the entry registers) within
    `eps`, when the inputs (`rng`: terms over the entry state, each a finite float of magnitude at
    most its bound) and the loop's arrays are in range. -/
structure ASpec extends AOut where
  loop : Option ALoopSpec := none
  /-- An output array's base over the entry registers (with a loop: as many elements as its
      trip count, each within `eps`). -/
  aout : Option Tm := none

/-- The proof's hints for a loop (inferred, not trusted; `ApproxLoopInfer.lean`): each array's
    left and right pointer at the cut, the counter and accumulator variables, the elements per
    iteration, the per-element growths. -/
structure AHint where
  ptrs : List (Tm × Tm) := []
  c : Nat
  as : List (Nat × Nat)
  bs : List (Nat × Nat)
  u : Nat := 1
  m : Rat
  d : Rat
  m0 : Rat := 0
  d0 : Rat := 0
  /-- A map loop's output pointers at the cut (`ALoop.po`). -/
  po : Option (Tm × Tm) := none
  /-- The trip count need not be a multiple of `u` (`ALoop.rem`). -/
  rem : Bool := false
  /-- A remainder after merged lanes (`ALoop.uX`, `mX`, `dX`). -/
  uX : Nat := 0
  mX : Rat := 0
  dX : Rat := 0

/-- An output's width in bytes. -/
abbrev ASpec.w (S : ASpec) : Nat := S.toAOut.w

def ALoopSpec.Pre (L : ALoopSpec) (dbl : Bool) (w : Nat) (s : Arm64.State) : Prop :=
  (L.n.W (entryEnv (M := mach) s)).toNat ≤ L.N ∧ (L.n.W (entryEnv (M := mach) s)).toNat % L.mul = 0 ∧
    ∀ q ∈ L.arrs, ∀ i, i < (L.n.W (entryEnv (M := mach) s)).toNat →
      finAt dbl w (mach.mem s) (q.1.W (entryEnv (M := mach) s) + BitVec.ofNat 64 (w * i)) q.2

/-- The input precondition, on the entry state: specification fields only. -/
def ASpec.Pre (S : ASpec) (s : Arm64.State) : Prop :=
  (RangesOk (entryEnv (M := mach) s) S.dbl S.rng ∧ ProxOk (entryEnv (M := mach) s) S.dbl S.prox) ∧ (∀ L, S.loop = some L → L.Pre S.dbl S.w s) ∧
    ∀ A L, S.aout = some A → S.loop = some L → ∀ q ∈ L.arrs,
      disjOk S.w (L.n.W (entryEnv (M := mach) s)).toNat (A.W (entryEnv (M := mach) s))
        (q.1.W (entryEnv (M := mach) s))

def ASpec.toF (S : ASpec) : AFull :=
  { toAOut := S.toAOut, aout := S.aout.bind fun A => S.loop.map fun L => (A, L.n) }

/-- Error-bounded equivalence: `PartialEquiv` (Spec.lean) with the declared outputs finite and
    within `S.eps` of each other, under `S.Pre`. -/
def ApproxEquiv (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (pre : Arm64.State → Prop) (o : Obs) (S : ASpec) : Prop :=
  Core.PartialEquiv (NoCompiler.ISA.AArch64.Step cL Perm.top) (NoCompiler.ISA.AArch64.InD DL)
    (NoCompiler.ISA.AArch64.Step cR Perm.top) (NoCompiler.ISA.AArch64.InD DR)
    (fun s => s) (fun s => s.setPC eR) (fun s => s.pc = eL ∧ RelEntry DL DR s ∧ pre s ∧ S.Pre s)
    (ObsEq o S.toF)

/-- The checker's loop: the specification's trip count and arrays with the hints. -/
def ALoopSpec.withHint (sp : ALoopSpec) (h : AHint) : ALoop :=
  { N := sp.N, n := sp.n, arrs := List.zipWith (fun a p => (a.1, a.2, p.1, p.2)) sp.arrs h.ptrs,
    c := h.c, as := h.as, bs := h.bs, u := h.u, m := h.m, d := h.d, m0 := h.m0,
    d0 := h.d0, po := h.po, rem := h.rem, uX := h.uX, mX := h.mX, dX := h.dX }

/-- The specification with the hints: the loop's elements per iteration must divide the
    specified multiple. -/
def combine (S : ASpec) (H : Option AHint) : Option AFull :=
  match S.loop, H with
  | none, none => some S.toF
  | some sp, some h =>
    if sp.mul % h.u == 0 || h.rem then some { S.toF with loop := some (sp.withHint h) } else none
  | _, _ => none

theorem mem_zipWith' {α β γ : Type} {f : α → β → γ} :
    ∀ {l1 : List α} {l2 : List β} {c : γ}, c ∈ List.zipWith f l1 l2 → ∃ a ∈ l1, ∃ b, c = f a b
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l1, b :: l2, c, h => by
    simp only [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self .., b, h⟩
    · obtain ⟨a', ha', b', e⟩ := mem_zipWith' h
      exact ⟨a', List.mem_cons_of_mem _ ha', b', e⟩

theorem combine_pre {S : ASpec} {H : Option AHint} {F : AFull} (hc : combine S H = some F)
    {s : Arm64.State} (h : S.Pre s) : F.Pre s := by
  unfold combine at hc
  cases hs : S.loop <;> cases H <;> simp only [hs, reduceCtorEq] at hc
  · cases hc
    exact ⟨h.1, fun L hl => by simp [ASpec.toF] at hl, fun p L _ hl => by simp [ASpec.toF] at hl⟩
  · rename_i sp hd
    split at hc
    · rename_i hu
      cases hc
      refine ⟨h.1, fun L hl => ?_, fun p L hp hl q hq => ?_⟩
      · simp only [Option.some.injEq] at hl
        subst hl
        obtain ⟨h1, h2, h3⟩ := h.2.1 sp hs
        simp only [Bool.or_eq_true, beq_iff_eq] at hu
        refine ⟨h1, fun hr => ?_, fun q hq i hi => ?_⟩
        · show (sp.n.W (entryEnv (M := mach) s)).toNat % hd.u = 0
          have hr' : hd.rem = false := hr
          rcases hu with hu | hu
          · rw [← Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hu), h2, Nat.zero_mod]
          · rw [hr'] at hu; cases hu
        · obtain ⟨a, ha, b, rfl⟩ := mem_zipWith' hq
          exact h3 a ha i hi
      · simp only [Option.some.injEq] at hl
        subst hl
        cases hA : S.aout with
        | none => simp [ASpec.toF, hA] at hp
        | some A =>
          simp [ASpec.toF, hA, hs] at hp
          subst hp
          obtain ⟨a, ha, b, rfl⟩ := mem_zipWith' hq
          exact h.2.2 A sp hA hs a ha
    · cases hc

theorem combine_obs {S : ASpec} {H : Option AHint} {F : AFull} (hc : combine S H = some F) (o : Obs) :
    ObsEq o F = ObsEq o S.toF := by
  unfold combine at hc
  cases hs : S.loop <;> cases H <;> simp only [hs, reduceCtorEq] at hc
  · cases hc; rfl
  · split at hc
    · cases hc; rfl
    · cases hc

/-- The trip count's bound `n ≤ N` (part of `ALoop.PreE`) as an entry fact for the decision
    procedure (a 32-bit counter, `subs w2, w2, #1`, needs `n < 2^32`). It is not an assumption of
    the statement: `AFull.Pre` implies it (`loopFacts_holds`). -/
def loopFacts (S : AFull) : List Tm :=
  match S.loop with
  | some L => if L.N < 2 ^ 64 then [.bnot (.br .bltu (.lit (BitVec.ofNat 64 L.N)) L.n)] else []
  | none => []

theorem loopFacts_holds {S : AFull} {s : Arm64.State} (h : S.Pre s) :
    ∀ f ∈ loopFacts S, f.B (entryEnv (M := mach) s) = true := by
  unfold loopFacts
  split
  · rename_i L hL
    split
    · rename_i hN
      intro f hf
      simp only [List.mem_singleton] at hf
      subst hf
      rw [ule_B]
      have h1 := (h.2.1 L hL).1
      rw [BitVec.le_def]
      show _ ≤ (BitVec.ofNat 64 L.N).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
      exact h1
    · intro f hf; cases hf
  · intro f hf; cases hf

/-- The certificate with the loop's entry facts. -/
def withLoopFacts (X : Cert) (S : AFull) : Cert := { X with pre := X.pre ++ loopFacts S }

def checkWithA (dec : Path → Tm → Option Bool) (cL : Code) (DL : Dom) (eL : Word) (cR : Code)
    (DR : Dom) (eR : Word) (X : Cert) (S : ASpec) (H : Option AHint) : Bool :=
  match combine S H with
  | some F => checkWithF dec cL DL eL cR DR eR (withLoopFacts X F) F
  | none => false

def checkA (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert)
    (S : ASpec) (H : Option AHint) : Bool :=
  checkWithA (decArithWith (refutesT X.table X.search)) cL DL eL cR DR eR X S H

def checkAV (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert)
    (S : ASpec) (H : Option AHint) : Bool :=
  checkWithA (decArithWith (refutesV X.table)) cL DL eL cR DR eR X S H

/-! ## The least bound (a report, not trusted) -/

/-- The pairs of final states the check compares (`checkPairUsing`'s returns): each segment's
    left paths, then the right paths under their conditions, that end at a return. -/
def finalsA (dec : Path → Tm → Option Bool) (cL : Code) (DL : Dom) (eL : Word) (cR : Code)
    (DR : Dom) (eR : Word) (X : Cert) : List (Side × Side × Path) :=
  let seg := fun (stL stR : Bool) (σL σR : Side) (P : Path) (entry : Bool) =>
    match sideRun isa (cfgL isa dec X cL DL entry) X.fuel stL σL P with
    | none => []
    | some outsL => outsL.flatMap fun oL =>
      match sideRun isa (cfgR isa dec X cR DR entry) X.fuel stR σR oL.2 with
      | none => []
      | some outsR => outsR.filterMap fun oR =>
        let L := isa.atCut oL.1
        let R := isa.atCut oR.1
        match L.pc, R.pc with
        | none, none => some (L, R, oR.2)
        | some pL, some pR =>
          if X.cuts.any (fun C => !C.retL && C.pcL == pL && C.pcR == pR) then none
          else if pL == pR then some (L, R, oR.2) else none
        | _, _ => none
  seg true true (entrySide eL) (X.rightEntry eR) (factsPath X.pre) true ++
    X.cuts.flatMap fun C =>
      seg C.stepL C.stepR (cutSide false C.pcLo C.regsL C.slotsL C.mem C.xregsL)
        (cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory C.xregsR) (factsPath C.facts) false

/-- The least `ε` the outputs' checks accept, over every path (`outNeed`, computed once); `none`
    if an output has no bound, or for a map loop (its elements are checked at the cut). -/
def boundA (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert)
    (S0 : ASpec) (H : Option AHint) : Option Rat :=
  let dec := decLem X.lemmas (decArithWith (refutesT X.table X.search))
  match combine S0 H with
  | none => none
  | some F =>
    if F.aout.isSome then none else
    let S := F.normed
    let needs := (finalsA dec cL DL eL cR DR eR (withLoopFacts X F)).flatMap fun (L, R, P) =>
      let need := fun tL tR => minO (outNeed dec X S P tL tR) (match S.loop, X.cuts with
        | some loop, C :: _ => ApproxRms.rmsNeed dec S loop C P tL tR
        | _, _ => none)
      S.outs.map (fun A => need (low32 S.dbl (nf (.ld (ldOfWidth S.w) L.mem A)))
          (low32 S.dbl (nf (.ld (ldOfWidth S.w) R.mem A)))) ++
        S.vouts.map fun q => need (low32 S.dbl (rdL L q.1 S.e q.2))
          (low32 S.dbl (rdL R q.1 S.e q.2))
    needs.foldl (fun acc n => match acc, n with
      | some a, some b => some (maxR a b)
      | _, _ => none) (some 0)

theorem checkWithA_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {cL cR : Code}
    {DL DR : Dom} {eL eR : Word} {X : Cert} {S : ASpec} {H : Option AHint}
    (h : checkWithA dec cL DL eL cR DR eR X S H = true) :
    ApproxEquiv cL DL eL cR DR eR (Rel.Pre X) (obsOf X) S := by
  unfold checkWithA at h
  split at h
  · rename_i F hF
    intro s sL sR ⟨hpc, hent, hpre, hS⟩ hrL hrR
    rw [← combine_obs hF]
    have hS' := combine_pre hF hS
    have hpre' : Rel.Pre (withLoopFacts X F) s := by
      intro f hf
      rcases List.mem_append.1 hf with hf | hf
      · exact hpre f hf
      · exact loopFacts_holds hS' f hf
    exact checkWithF_sound hdec h s sL sR ⟨hpc, hent, hpre', hS'⟩ hrL hrR
  · cases h

/-- **Soundness**: an accepted certificate proves error-bounded equivalence. -/
theorem checkA_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert} {S : ASpec}
    {H : Option AHint} (h : checkA cL DL eL cR DR eR X S H = true) :
    ApproxEquiv cL DL eL cR DR eR (Rel.Pre X) (obsOf X) S :=
  checkWithA_sound (decArithWith_sound (refutesT_sound X.table X.search)) h

theorem checkAV_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert} {S : ASpec}
    {H : Option AHint} (h : checkAV cL DL eL cR DR eR X S H = true) (ht : TableOk X.table) :
    ApproxEquiv cL DL eL cR DR eR (Rel.Pre X) (obsOf X) S :=
  checkWithA_sound (decArithWith_sound (refutesV_sound ht)) h

end NoCompiler.ISA.AArch64.Rel.Approx
