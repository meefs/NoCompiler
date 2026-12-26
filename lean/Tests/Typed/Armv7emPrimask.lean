import NoCompiler.ISA.Armv7EM.Typed.Checker
open NoCompiler.ISA.Armv7EM

/-!
PRIMASK (`docs/implementation/isa.md`, §3.1): `mrs rd, primask` reads it, `msr primask, rn`,
`cpsid i` and `cpsie i` write it (privileged execution); the other system registers and the
FAULTMASK forms of `cps` still decode to no step. `wfe` and `sev` are hints run as `nop`.
-/
namespace Tests.Typed.Armv7emPrimask
open NoCompiler NoCompiler.ISA.Armv7EM

theorem mrs_r0 : decodeWide 0xf3ef#16 0x8010#16 = some (.mrsPrimask Reg4.r0) := by decide +kernel
theorem msr_r10 : decodeWide 0xf38a#16 0x8810#16 = some (.msrPrimask Reg4.r10) := by decide +kernel
/-- `mrs sp, primask` is unpredictable. -/
theorem mrs_sp : decodeWide 0xf3ef#16 0x8d10#16 = none := by decide +kernel
/-- `msr msplim, r0` (the ARMv8-M stack limit) stays refused. -/
theorem msr_msplim : decodeWide 0xf380#16 0x880a#16 = some (.sysUnsupported "msr" 4) := by
  decide +kernel
/-- `mrs r0, basepri` stays refused. -/
theorem mrs_basepri : decodeWide 0xf3ef#16 0x8011#16 = some (.sysUnsupported "mrs" 4) := by
  decide +kernel
theorem cpsid_i : decodeNarrow16 0xb672#16 = some (.cps true) := by decide +kernel
theorem cpsie_i : decodeNarrow16 0xb662#16 = some (.cps false) := by decide +kernel
/-- `cpsid f` (FAULTMASK) stays refused. -/
theorem cpsid_f : decodeNarrow16 0xb671#16 = some (.sysUnsupported "cps" 2) := by decide +kernel
theorem wfe : decodeNarrow16 0xbf20#16 = some (.nop 2) := by decide +kernel
theorem sev_w : decodeWide 0xf3af#16 0x8004#16 = some (.nop 4) := by decide +kernel

private def s0 : State :=
  { regs := fun r => if r = Reg4.r1 then 0xffff#32 else 0, pc := 0x8000000#32,
    flagN := false, flagZ := false, flagC := false, flagV := false, flagQ := false,
    itState := 0, mem := fun _ => 0 }

/-- `cpsid i; mrs r0, primask` reads 1; `msr primask, r1` with bit 0 set too. -/
theorem masked :
    (((exec .withDsp (.cps true) s0).bind (exec .withDsp (.mrsPrimask Reg4.r0))).map
      (·.reg Reg4.r0)) = some 1#32 := by decide +kernel
theorem msr_bit0 :
    (((exec .withDsp (.msrPrimask Reg4.r1) s0).bind (exec .withDsp (.mrsPrimask Reg4.r0))).map
      (·.reg Reg4.r0)) = some 1#32 := by decide +kernel

/-- `cps` in an IT block has no step. -/
theorem cps_in_it : exec .withDsp (.cps true) { s0 with itState := 0x08#8 } = none := by
  decide +kernel

end Tests.Typed.Armv7emPrimask
