import NoCompiler.ISA.Armv7EM.Lowering.Memory
import NoCompiler.ISA.Armv7EM.Lowering.Control

/-! Lowerings of the PRIMASK accesses (`MRS rd, PRIMASK`, `MSR PRIMASK, rn`, `CPSID i`,
`CPSIE i`), proved against `exec`. -/

namespace NoCompiler.ISA.Armv7EM

open Machine

namespace Lowering

/-- sp or pc: an unpredictable `MRS`/`MSR` register (no step). -/
def primaskBad (r : Reg4) : Bool :=
  r == NoCompiler.ISA.Armv7EM.Reg4.pc || r == NoCompiler.ISA.Armv7EM.Reg4.sp

def readPrimask (rd : Reg4) : List Op :=
  withIT false 4
    ([.guard (if primaskBad rd then .not .tt else .tt),
      .opaque .readPrimask [some rd] []] ++ fallthrough 4)

def writePrimask (rn : Reg4) : List Op :=
  withIT false 4
    ([.guard (if primaskBad rn then .not .tt else .tt),
      .opaque .setPrimask [] [some rn]] ++ fallthrough 4)

/-- `CPS` has no step in an IT block. -/
def changePrimask (disable : Bool) : List Op :=
  outsideIT ++ withIT false 2 (.opaque (.setPrimaskTo disable) [] [] :: fallthrough 2)

theorem readPrimask_run (prof : Profile) (rd : Reg4) (s : State) :
    MOp.run sem (readPrimask rd) (view s) =
      ((exec prof (.mrsPrimask rd) s).elim .fault (fun s' => .ok (view s')), []) := by
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  by_cases hcond : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
    s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hbad : primaskBad rd = true <;>
  (try (have hb := hbad
        simp only [Bool.not_eq_true, primaskBad, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
          ne_eq] at hb
        obtain ⟨h1, h2⟩ := hb)) <;>
  simp [readPrimask, withIT, fallthrough, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval,
    CExp.eval, BinOp.eval, seqR, MState.setReg, MState.setRegs, sem, view, exec, Instr.feature,
    NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch,
    NoCompiler.ISA.Armv7EM.State.currentCond, NoCompiler.ISA.Armv7EM.State.inITBlock, State.setPc,
    State.setReg, NoCompiler.ISA.Armv7EM.State.advanceIT, spWriteGuard, Instr.width, hzero, hcond,
    hbad, *] <;>
  (try simp_all [primaskBad]) <;>
  try (funext r; cases r <;> simp_all [Option.elim])

theorem writePrimask_run (prof : Profile) (rn : Reg4) (s : State) :
    MOp.run sem (writePrimask rn) (view s) =
      ((exec prof (.msrPrimask rn) s).elim .fault (fun s' => .ok (view s')), []) := by
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  by_cases hcond : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
    s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hbad : primaskBad rn = true <;>
  (try (have hb := hbad
        simp only [Bool.not_eq_true, primaskBad, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
          ne_eq] at hb
        obtain ⟨h1, h2⟩ := hb)) <;>
  simp [writePrimask, withIT, fallthrough, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval,
    CExp.eval, BinOp.eval, seqR, MState.setReg, MState.setRegs, sem, view, exec, Instr.feature,
    NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch,
    NoCompiler.ISA.Armv7EM.State.currentCond, NoCompiler.ISA.Armv7EM.State.inITBlock, State.setPc,
    State.setPrimask, State.reg, NoCompiler.ISA.Armv7EM.State.advanceIT, spWriteGuard, Instr.width,
    hzero, hcond, hbad, *] <;>
  (try simp_all [primaskBad]) <;>
  try (funext r; cases r <;> simp_all [Option.elim])

theorem changePrimask_run (prof : Profile) (disable : Bool) (s : State) :
    MOp.run sem (changePrimask disable) (view s) =
      ((exec prof (.cps disable) s).elim .fault (fun s' => .ok (view s')), []) := by
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  simp [changePrimask, outsideIT, withIT, fallthrough, MOp.run_cons, MOp.exec1, MOp.step,
    VExp.eval, CExp.eval, BinOp.eval,
    seqR, MState.setReg, MState.setRegs, sem, view, exec, Instr.feature,
    NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, NoCompiler.ISA.Armv7EM.State.inITBlock,
    State.setPc, State.setPrimask, NoCompiler.ISA.Armv7EM.State.advanceIT, spWriteGuard,
    Instr.width, hzero] <;>
  funext r <;> cases r <;> simp

end Lowering
end NoCompiler.ISA.Armv7EM
