import NoCompiler.ISA.Armv7EM.Typed.Checker
open NoCompiler.ISA.Armv7EM

/-!
Exclusives (`docs/implementation/isa.md`, §3.1): `ldrex{b,h}` load and set the local exclusive
monitor; `strex{b,h}` store and write 0 only while it is set, else write 1 and store nothing, and
clear it either way; `clrex` clears it. The unpredictable forms decode to no step.
-/
namespace Tests.Typed.Armv7emExclusive
open NoCompiler NoCompiler.ISA.Armv7EM

/-- `ldrex r1, [r0, #4]` -/
theorem ldrex_word : decodeWide 0xe850#16 0x1f01#16 = some (.ldrex .w Reg4.r1 Reg4.r0 4) := by
  decide +kernel
/-- `strex r2, r1, [r0, #4]` -/
theorem strex_word : decodeWide 0xe840#16 0x1201#16 = some (.strex .w Reg4.r2 Reg4.r1 Reg4.r0 4) := by
  decide +kernel
/-- `strex r1, r1, [r0]`: the status register is the data register (unpredictable). -/
theorem strex_same : decodeWide 0xe840#16 0x1100#16 = none := by decide +kernel
/-- `strex r0, r1, [r0]`: the status register is the base (unpredictable). -/
theorem strex_base : decodeWide 0xe840#16 0x1000#16 = none := by decide +kernel
/-- `ldrexb r1, [r0]` -/
theorem ldrex_byte : decodeWide 0xe8d0#16 0x1f4f#16 = some (.ldrex .b Reg4.r1 Reg4.r0 0) := by
  decide +kernel
/-- `strexh r2, r1, [r0]` -/
theorem strex_half : decodeWide 0xe8c0#16 0x1f52#16 = some (.strex .h Reg4.r2 Reg4.r1 Reg4.r0 0) := by
  decide +kernel
/-- `tbb [r0, r1]` stays refused. -/
theorem tbb : decodeWide 0xe8d0#16 0xf001#16 = some (.sysUnsupported "tb" 4) := by decide +kernel

private def s0 : State :=
  { regs := fun r => if r = Reg4.r0 then 0x20000000#32 else if r = Reg4.r1 then 0xabcd#32 else 0,
    pc := 0x8000000#32, flagN := false, flagZ := false, flagC := false, flagV := false,
    flagQ := false, itState := 0, mem := fun _ => 0 }

private def obs (t : Option State) : Option (Word32 × Word32 × Bool) :=
  t.map fun t => (t.reg Reg4.r2, read32 t.mem 0x20000000#32, t.excl)

/-- `ldrex r3, [r0]; strex r2, r1, [r0]`: the store happens and the status is 0. -/
theorem pair_succeeds :
    obs ((exec .withDsp (.ldrex .w Reg4.r3 Reg4.r0 0) s0).bind
      (exec .withDsp (.strex .w Reg4.r2 Reg4.r1 Reg4.r0 0))) = some (0#32, 0xabcd#32, false) := by
  decide +kernel

/-- `strex` with the monitor clear: no store, status 1. -/
theorem alone_fails :
    obs (exec .withDsp (.strex .w Reg4.r2 Reg4.r1 Reg4.r0 0) s0) = some (1#32, 0#32, false) := by
  decide +kernel

/-- `ldrex; clrex; strex`: no store, status 1. -/
theorem cleared_fails :
    obs (((exec .withDsp (.ldrex .w Reg4.r3 Reg4.r0 0) s0).bind (exec .withDsp .clrex)).bind
      (exec .withDsp (.strex .w Reg4.r2 Reg4.r1 Reg4.r0 0))) = some (1#32, 0#32, false) := by
  decide +kernel

/-- An unaligned `strex` has no step, whatever the monitor. -/
theorem unaligned :
    exec .withDsp (.strex .w Reg4.r2 Reg4.r1 Reg4.r0 2) s0 = none := by
  decide +kernel

end Tests.Typed.Armv7emExclusive
