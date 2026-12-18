import NoCompiler.ISA.Armv7EM.Model.Machine
open NoCompiler.ISA.Armv7EM

/-!
Regressions found by the differential test against qemu-arm `-cpu cortex-m4`/`cortex-m7`
(`crates/nocompiler-typed/tests/armv7em_semantics.rs`).

1. `MOVS.W Rd, Rm` (T3) inside an IT block sets N, Z and C. Only the 16-bit `MOVS Rd, Rm` (T2)
   is affected by an IT block, and it is UNPREDICTABLE there (`itIllegal`). The model used to
   drop the flag update of every `movReg` inside an IT block.
2. Instructions outside the model decode to nothing, so no step exists from them and nothing is
   proved about a program that reaches them (the hardware runs them; the encodings are clang's,
   run under qemu): RRX, TEQ, SBC with an immediate. A one-register LDM/STM (T2) is
   UNPREDICTABLE and is refused too.

Found by an independent audit (`docs/audit/thumb2-isa.md` on `audit/thumb2-isa`, C2–C5):

3. SP bits [1:0] are always 0 (B1.4.1). A write of a value with either set has no step
   (`spWriteGuard`; the processor would clear them); aligned writes still step.
4. `B<c>` (T1, T3) anywhere in an IT block is UNPREDICTABLE, the last slot included, also when
   the slot's condition fails.
5. `ThumbExpandImm` with `imm12<11:10> = 00`, `imm12<9:8> ≠ 00`, `imm12<7:0> = 0` is UNPREDICTABLE.
6. 16-bit `ADD (register)` with `Rd = PC`: `ADD PC, PC` is UNPREDICTABLE and `ADD PC, Rm` is not
   in the model; both decode to nothing (they were skipped in a false IT slot).
-/
namespace Tests.Typed.Armv7emModelRegressions
open NoCompiler NoCompiler.ISA.Armv7EM

/-- In an IT block (`ITE HI`, second slot: `LS`) with C = 0, so `LS` holds. -/
def inIT : State :=
  { regs := fun r => if r.val = 12 then 0x7fff#32 else 0, pc := 0x8000000#32,
    flagN := true, flagZ := false, flagC := false, flagV := false, flagQ := false,
    itState := 0x98#8, mem := fun _ => 0 }

/-- `movsls.w r3, r12` (`ea5f 030c`) decodes to a flag-setting `movReg`. -/
theorem movs_w_decodes :
    decodeWide 0xea5f#16 0x030c#16 = some (.movReg NoCompiler.ISA.Armv7EM.Reg4.r3 NoCompiler.ISA.Armv7EM.Reg4.r12 true 4) := by decide +kernel

/-- …and sets N from `r12 = 0x7fff` inside the IT block, as the processor does. -/
theorem movs_w_in_it_sets_flags :
    ((exec NoCompiler.ISA.Armv7EM.Profile.base (.movReg NoCompiler.ISA.Armv7EM.Reg4.r3 NoCompiler.ISA.Armv7EM.Reg4.r12 true 4) inIT).map fun s =>
      (s.reg NoCompiler.ISA.Armv7EM.Reg4.r3, s.flagN, s.flagZ, s.itState)) = some (0x7fff#32, false, false, 0#8) := by
  decide +kernel

/-- `rrxs r12, r7` -/
theorem rrx_none : decodeWide 0xea5f#16 0x0c37#16 = none := by decide +kernel
/-- `sbcs.w r1, r5, r1, rrx` -/
theorem sbc_rrx_none : decodeWide 0xeb75#16 0x0131#16 = none := by decide +kernel
/-- `teq.w r5, #0x2d2d2d2d` -/
theorem teq_imm_none : decodeWide 0xf095#16 0x3f2d#16 = none := by decide +kernel
/-- `teq.w r4, r2, ror #8` -/
theorem teq_reg_none : decodeWide 0xea94#16 0x2f32#16 = none := by decide +kernel
/-- `adcs r0, r4, #0xebebebeb` -/
theorem adc_imm : decodeWide 0xf154#16 0x30eb#16 =
    some (.adcImm Reg4.r0 Reg4.r4 0xebebebeb#32 true) := by decide +kernel

theorem adc_imm_no_flags : decodeWide 0xf143#16 0x0300#16 =
    some (.adcImm Reg4.r3 Reg4.r3 0#32 false) := by decide +kernel
/-- `ldm.w r10, {r4}` (UNPREDICTABLE) -/
theorem ldm_one_none : decodeWide 0xe89a#16 0x0010#16 = none := by decide +kernel
/-- `stm.w r10!, {r7}` (UNPREDICTABLE) -/
theorem stm_one_none : decodeWide 0xe8aa#16 0x0080#16 = none := by decide +kernel


/-! ## Audit findings C2–C5 (code at `0x12000`, `sp = 0x24800`, `r0 = 0x24803`, `r1 = 0x24808`,
    every memory byte `0x03`, `Z = 0`) -/

def mk (hw : Array Halfword) : NoCompiler.ISA.Armv7EM.Code := ⟨0x12000#32, hw⟩
def st : NoCompiler.ISA.Armv7EM.State :=
  { regs := fun r => if r.val = 13 then 0x24800#32 else if r.val = 0 then 0x24803#32
      else if r.val = 1 then 0x24808#32 else 0,
    pc := 0x12000#32, flagN := false, flagZ := false, flagC := false, flagV := false, flagQ := false,
    itState := 0, mem := fun _ => 0x03 }
def run (c : NoCompiler.ISA.Armv7EM.Code) : Nat → NoCompiler.ISA.Armv7EM.State → Option NoCompiler.ISA.Armv7EM.State
  | 0, s => some s
  | n + 1, s => (c.instr s.pc).bind fun i => (exec NoCompiler.ISA.Armv7EM.Profile.base i s).bind (run c n)
def spAfter (c : NoCompiler.ISA.Armv7EM.Code) (n : Nat) : Option Word32 := (run c n st).map (·.regs NoCompiler.ISA.Armv7EM.Reg4.sp)
def pcAfter (c : NoCompiler.ISA.Armv7EM.Code) (n : Nat) : Option Word32 := (run c n st).map (·.pc)

theorem c2_mov_sp_r0 : spAfter (mk #[0x4685]) 1 = none := by decide +kernel
theorem c2_mov_sp_r1 : spAfter (mk #[0x468d]) 1 = some 0x24808#32 := by decide +kernel
theorem c2_add_sp_r0 : spAfter (mk #[0x4485]) 1 = none := by decide +kernel
theorem c2_add_w_sp_1 : spAfter (mk #[0xf10d, 0x0d01]) 1 = none := by decide +kernel
theorem c2_subs_w_sp_1 : spAfter (mk #[0xf1bd, 0x0d01]) 1 = none := by decide +kernel
theorem c2_addw_sp_3 : spAfter (mk #[0xf20d, 0x0d03]) 1 = none := by decide +kernel
theorem c2_sub_sp_8 : spAfter (mk #[0xb082]) 1 = some 0x247f8#32 := by decide +kernel
theorem c2_sub_w_sp_8 : spAfter (mk #[0xf1ad, 0x0d08]) 1 = some 0x247f8#32 := by decide +kernel
theorem c2_ldr_sp : spAfter (mk #[0xf8d6, 0xd084]) 1 = none := by decide +kernel
theorem c2_ldr_post_1 : spAfter (mk #[0xf85d, 0x0b01]) 1 = none := by decide +kernel
theorem c2_ldr_post_4 : spAfter (mk #[0xf85d, 0x0b04]) 1 = some 0x24804#32 := by decide +kernel
theorem c2_str_post_1 : spAfter (mk #[0xf84d, 0x0b01]) 1 = none := by decide +kernel
theorem c3_it_bne_n : pcAfter (mk #[0xbf08, 0xd100]) 2 = none := by decide +kernel
theorem c3_it_bne_w : pcAfter (mk #[0xbf08, 0xf040, 0x8000]) 2 = none := by decide +kernel
theorem c3_bne_n : pcAfter (mk #[0xd100]) 1 = some 0x12004#32 := by decide +kernel
theorem c4_100 : decodeWide 0xf04f#16 0x1000#16 = none := by decide +kernel
theorem c4_200 : decodeWide 0xf05f#16 0x2000#16 = none := by decide +kernel
theorem c4_300 : decodeWide 0xf111#16 0x3000#16 = none := by decide +kernel
theorem c4_101 : (decodeWide 0xf04f#16 0x1001#16).isSome = true := by decide +kernel
theorem c5_add_pc_pc : decodeNarrow16 0x44ff#16 = none := by decide +kernel
theorem c5_add_pc_r0 : decodeNarrow16 0x4487#16 = none := by decide +kernel
theorem c5_it_add_pc : pcAfter (mk #[0xbf04, 0x4487, 0xbf00]) 3 = none := by decide +kernel
theorem c5_add_r0_r1 : (decodeNarrow16 0x4408#16).isSome = true := by decide +kernel

end Tests.Typed.Armv7emModelRegressions
