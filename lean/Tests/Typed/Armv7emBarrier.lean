import NoCompiler.ISA.Armv7EM.Typed.Checker
open NoCompiler.ISA.Armv7EM

/-!
Barriers (`docs/implementation/isa.md`, §3.2): `dsb sy`, `dmb sy` and `isb sy` decode to
`Instr.barrier` and step like `nop.w`; the other options and the neighbouring system encodings
still decode to no step.
-/
namespace Tests.Typed.Armv7emBarrier
open NoCompiler NoCompiler.ISA.Armv7EM

theorem dsb_sy : decodeWide 0xf3bf#16 0x8f4f#16 = some (.barrier .dsb) := by decide +kernel
theorem dmb_sy : decodeWide 0xf3bf#16 0x8f5f#16 = some (.barrier .dmb) := by decide +kernel
theorem isb_sy : decodeWide 0xf3bf#16 0x8f6f#16 = some (.barrier .isb) := by decide +kernel

/-- `dmb ish` (option 0xB) is not modelled. -/
theorem dmb_ish : decodeWide 0xf3bf#16 0x8f5b#16 = some (.sysUnsupported "misc_ctrl" 4) := by
  decide +kernel
/-- `clrex` (`f3bf 8f2f`) clears the local exclusive monitor (`Instr.clrex`). -/
theorem clrex : decodeWide 0xf3bf#16 0x8f2f#16 = some .clrex := by
  decide +kernel

private def s0 : State :=
  { regs := fun r => BitVec.ofNat 32 (r.val * 0x1111), pc := 0x8000000#32,
    flagN := true, flagZ := false, flagC := true, flagV := false, flagQ := false,
    itState := 0, mem := fun a => BitVec.ofNat 8 a.toNat }

/-- A barrier moves the pc past itself and leaves registers, flags and memory alone (for every
    state: `Lowering.barrier_exec`). -/
example (prof : Profile) (k : Barrier) (s : State) :
    exec prof (.barrier k) s = some ((s.setPc (s.pc + 4#32)).advanceIT) :=
  NoCompiler.ISA.Armv7EM.Lowering.barrier_exec prof k s

def obs (t : Option State) : Option (Word32 × BitVec 8 × Word32 × Bool) :=
  t.map fun t => (t.pc, t.itState, t.reg Reg4.r7 + t.reg Reg4.lr + (t.mem 0x20000010#32).zeroExtend 32,
    t.flagN && t.flagC)

theorem barrier_step (k : Barrier) :
    obs (exec .withDsp (.barrier k) s0) = some (0x8000004#32, 0#8, 0x16675#32, true) := by
  cases k <;> decide +kernel

/-- In a false IT slot (`EQ`, Z clear) a barrier is skipped like any other instruction. -/
theorem barrier_skipped :
    obs (exec .base (.barrier .dsb) { s0 with itState := 0x08#8, flagZ := false }) =
      some (0x8000004#32, 0#8, 0x16675#32, true) := by
  decide +kernel

end Tests.Typed.Armv7emBarrier
