import NoCompiler.ISA.AArch64.Model.Machine

namespace Tests.ISA.AArch64.FpConvert
open Arm64 NoCompiler.ISA.AArch64

private def state : State :=
  (default : State).writeVReg128 0 0xdeadbeef11223344cafefeed01234567#128
    |>.writeVReg128 16 0xc0000000000000003ff0000000000000#128
    |>.writeVReg128 17 0x40100000000000004008000000000000#128
    |>.writeVReg128 5 0x4080000040400000c00000003f800000#128

private def run (word : BitVec 32) : State :=
  match Arm64.decode word with
  | some instr => exec instr state
  | none => state.setStatus (.Exception "decode failure")

-- FCVTN clears the high half, FCVTN2 preserves the low half.
example : (run 0x0e616a00).readVReg128 0 = 0x0000000000000000c00000003f800000#128 := by decide +kernel
example : (run 0x4e616a20).readVReg128 0 = 0x4080000040400000cafefeed01234567#128 := by decide +kernel

-- FCVTL and FCVTL2 read different halves of the source.
example : (run 0x0e6178b2).readVReg128 18 = 0xc0000000000000003ff0000000000000#128 := by decide +kernel
example : (run 0x4e6178b3).readVReg128 19 = 0x40100000000000004008000000000000#128 := by decide +kernel

-- The opcode with size 0 is the half-precision form, outside the extension.
example : simdFpCvt64Ok false 0#2 0b10110#5 = false := by decide
example : simdFpCvt64Ok true 1#2 0b10110#5 = false := by decide

end Tests.ISA.AArch64.FpConvert
