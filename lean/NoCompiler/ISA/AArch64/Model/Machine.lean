import Arm64.Trusted.ISA.Decode
import Arm64.Trusted.ISA.Eval
import NoCompiler.ISA.AArch64.Ext.Instr
import NoCompiler.Machine.Word64
import NoCompiler.Core.Reach
import NoCompiler.ISA.AArch64.Model.Env

/-
The AArch64 machine as nocompiler's proofs step through it.

The instruction set is upstream's (lean/isa/aarch64/Arm64, vendored unmodified): `Arm64.decode` and
`Arm64.execInstWithSvc` over `Arm64.State`. This file adds what NoCompiler/Step.lean adds for
RISC-V, and nothing else:

* the instruction comes from the code image (`Code`, the `.text` words), not from memory;
* every load and store lies in the permission `P` (`InstrOk`), byte by byte;
* only the instructions `InstrOk` lists step at all: loads and stores of general registers
  (`ldr`/`str` forms, the pairs `ldp`/`stp`/`ldpsw`) and the data-processing and branch
  instructions `access` calls `pure`. Every other instruction (SIMD and FP, atomics,
  exclusives, `ldr` literal, system registers, barriers, hints, BRK, UDF) has no step by `exec`,
  so a run that would reach one is not a run any result is about. The list grows with the
  checker, each addition with its access condition;
* `svc #0` steps by the third constructor of `Step`, as the system-call contract `sysEnv`
  (Env.lean, the Linux AArch64 model) allows, its buffer in the permission; a call that ends
  the process leaves a final state (`InD` needs the process running), and `Spec.Done` has an
  exit branch, as RISC-V's `onExit`. `exec` still hands upstream the fail-closed handler
  `noSyscalls`: `exec` of `svc` is never a step;
* a step that ends in an exception (a permission or alignment fault: upstream sets `status`)
  is not a step: a result proves that no fault happens;
* the machine also has the instructions of nocompiler's extension layer (`A64/Ext`, today dot
  product and integer vector multiply by element), decoded only where upstream's `Arm64.decode` has nothing (`decodeAll`), so no word
  upstream decodes changes meaning. They step by the second constructor of `Step`, under the
  same conditions, with their accesses given by `extAccess`: both families are `pure` (they touch
  no memory; the checker marks the vector register they write, as for upstream's SIMD).

Part of the trusted base of an AArch64 result (docs/trust.md).
-/
namespace NoCompiler.ISA.AArch64

/-- A general-purpose register in the numbering signatures use (`Typed.Lang`'s `Reg`, 32
    values): x0 to x30 are 0 to 30, and 31 is sp. The zero register is not a place. -/
def reg (s : Arm64.State) (r : Reg) : Word :=
  if r.val < 31 then s.regs.read (BitVec.ofNat 5 r.val) else s.sp

namespace Reg
abbrev x30 : Reg := 30
abbrev sp : Reg := 31
end Reg

/-- Memory as bytes, the view the signature's meaning reads (`Typed.Sem`'s `Word → Byte`). -/
def mem (s : Arm64.State) : Word → Byte := fun a => s.mem.read8 a

/-- The instruction at `pc` in the image. -/
def instrAt (c : Code) (pc : Word) : Option Arm64.Instr := (c.fetch pc).bind Arm64.decode

/-- What the machine decodes a word as: upstream's instruction, or, where upstream has none, the
    extension layer's. -/
def decodeAll (w : BitVec 32) : Option (Arm64.Instr ⊕ NoCompiler.ISA.AArch64.Ext.Instr) :=
  match Arm64.decode w with
  | some i => some (.inl i)
  | none => (NoCompiler.ISA.AArch64.Ext.decode w).map .inr

/-- The extension instruction at `pc` in the image (`none` where upstream decodes the word). -/
def extAt (c : Code) (pc : Word) : Option NoCompiler.ISA.AArch64.Ext.Instr :=
  (c.fetch pc).bind fun w =>
    match decodeAll w with
    | some (.inr i) => some i
    | _ => none

/-- The effective address of a load or store. -/
def ea (s : Arm64.State) (addr : Arm64.AddrMode) : Word := (Arm64.evalAddrMode s addr).1

/-- What an instruction of the profile accesses: nothing (`pure`), `n` bytes read or written
    from an address; `none` for an instruction outside the profile. -/
inductive Access
  | none
  | pure
  | rd (a : Word) (n : Nat)
  | wr (a : Word) (n : Nat)

/-- The bytes of a single-lane `ld1`/`st1`, as upstream's element size. -/
def laneBytes (opcode : BitVec 3) (size : BitVec 2) : Nat :=
  let opcHi := opcode.extractLsb' 1 2
  if opcHi == 0#2 then 1
  else if opcHi == 1#2 then 2
  else if size.extractLsb' 0 1 == 0#1 then 4
  else 8

/-- The access of an instruction at state `s`. -/
def access : Arm64.Instr → Arm64.State → Access
  | .ldr _ sz _ _ addr, s => .rd (ea s addr) sz.bytes
  | .str sz _ addr, s => .wr (ea s addr) sz.bytes
  | .ldp w signed _ _ addr, s =>
    .rd (ea s addr) (if signed then 8 else match w with | .W32 => 8 | .W64 => 16)
  | .stp w _ _ addr, s => .wr (ea s addr) (match w with | .W32 => 8 | .W64 => 16)
  -- SIMD/FP loads and stores (audit A-11): upstream checks `[ea, ea + bytes)`, and for a pair
  -- `[ea, ea + bytes)` and `[ea + bytes, ea + 2·bytes)`
  | .ldrSimd sz _ addr, s => .rd (ea s addr) sz.bytes
  | .strSimd sz _ addr, s => .wr (ea s addr) sz.bytes
  | .ldpSimd sz _ _ addr, s => .rd (ea s addr) (2 * sz.bytes)
  | .stpSimd sz _ _ addr, s => .wr (ea s addr) (2 * sz.bytes)
  -- `ld1`/`st1` of 1 to 4 registers: upstream checks `[Xn, Xn + nregs · (8 or 16))`
  | .simdLdSt1Multi isLoad q _ nregs rn _ _ _, s =>
    if isLoad then .rd (s.readReg64 rn) (nregs * (Arm64.SimdMemSize.ofQ q).bytes)
    else .wr (s.readReg64 rn) (nregs * (Arm64.SimdMemSize.ofQ q).bytes)
  | .simdLdStMulti isLoad q size n rn _ _ _, s =>
    if (size == 3#2 && !q) || !(n == 2 || n == 3 || n == 4) then .none
    else if isLoad then .rd (s.readReg64 rn) (n * (Arm64.SimdMemSize.ofQ q).bytes)
    else .wr (s.readReg64 rn) (n * (Arm64.SimdMemSize.ofQ q).bytes)
  | .simdLd1r _ size rn _ _ _, s => .rd (s.readReg64 rn) (Arm64.MemWidth.ofBits size).bytes
  -- `ld1` of one lane: upstream checks `[Xn, Xn + element bytes)` (`st1` of one lane is outside)
  | .simdLdSt1Single true _ _ _ opcode _ size rn _, s => .rd (s.readReg64 rn) (laneBytes opcode size)
  | .adr .., _ | .addSubImm .., _ | .logicalImm .., _ | .moveWide .., _ | .bitfield .., _
  | .extr .., _ | .b _, _ | .bl _, _ | .bCond .., _ | .cbz .., _ | .tbz .., _ | .br _, _
  | .blr _, _ | .ret _, _ | .nop, _ | .logicalShift .., _ | .addSubShift .., _
  | .addSubExt .., _ | .addSubCarry .., _ | .condCompareReg .., _ | .condCompareImm .., _
  | .condSelect .., _ | .dataProc1 .., _ | .dataProc2 .., _ | .dataProc3 .., _ => .pure
  -- CRC32/CRC32C (`FEAT_CRC32`): writes one general register, touches no memory
  | .crc32 .., _ => .pure
  -- SIMD/FP data processing (audit A-11): no memory access in upstream's `execInstWithSvc`
  -- (they write vector registers, at most one general register, FPSR and the flags)
  | .fmovGprVec .., _ | .fpDataProc1 .., _ | .fpDataProc2 .., _ | .fpCompare .., _
  | .fpImm .., _ | .fpCondCompare .., _ | .fpCondSelect .., _ | .fpDataProc3 .., _
  | .fpFixedConv .., _ | .simdInsDup .., _ | .simdThreeSame .., _ | .simdTwoRegMisc .., _
  | .simdAcrossLanes .., _ | .simdPermute .., _ | .simdExt .., _ | .simdTbl .., _
  | .simdAddpScalar .., _ | .simdFaddpScalar .., _ | .simdFpElem .., _ | .simdDupScalar .., _ | .simdPmull .., _
  | .simdThreeDiff .., _ => .pure
  -- upstream's decoder reads two unallocated encodings as `simdImmShift` (modified immediate
  -- with o2 = 1; shift by immediate with opcode 11101): no step for those
  | .simdImmShift _ _ immh _ opc _ _, _ =>
    if (immh = 0 ∧ opc.getLsbD 0 = true) ∨ (immh ≠ 0 ∧ opc = 0b11101) then .none else .pure
  | _, _ => .none

/-- What an instruction at state `s` needs from the permission; `False` for an instruction
    outside the profile. -/
def InstrOk (P : Perm) (i : Arm64.Instr) (s : Arm64.State) : Prop :=
  match access i s with
  | .none => False
  | .pure => True
  | .rd a n => P.canRead a n
  | .wr a n => P.canWrite a n

open Arm64 in
/-- Binary32/binary64 FCVTN{2} and FCVTL{2}. The Q bit selects the high half
    of the destination for narrowing and of the source for widening. -/
def simdFpCvt64Ok (u : Bool) (size : BitVec 2) (opc : BitVec 5) : Bool :=
  !u && (opc == 0b10110#5 || opc == 0b10111#5) && size == 1#2

open Arm64 in
def simdFpCvt64 (q narrow : Bool) (vd vn : BitVec 128) : BitVec 128 × BitVec 32 :=
  if narrow then
    let a := (getSimdLane vn 64 0).truncate 64
    let b := (getSimdLane vn 64 1).truncate 64
    let bits := genSimdLanes q 32 fun i =>
      if q && i < 2 then getSimdLane vd 32 i
      else (evalFpCvt64To32 ((getSimdLane vn 64 (if q then i - 2 else i)).truncate 64)).zeroExtend 128
    (bits, evalFpCvt64To32Flags a ||| evalFpCvt64To32Flags b)
  else
    let base := if q then 2 else 0
    let a := (getSimdLane vn 32 base).truncate 32
    let b := (getSimdLane vn 32 (base + 1)).truncate 32
    (genSimdLanes true 64 fun i =>
      (evalFpCvt32To64 ((getSimdLane vn 32 (base + i)).truncate 32)).zeroExtend 128,
      evalFpCvt32To64Flags a ||| evalFpCvt32To64Flags b)

/-- Execute one instruction. The handler is upstream's fail-closed `noSyscalls`: `svc #0` steps
    by `Step.svc` instead, under the system-call contract. -/
def exec (i : Arm64.Instr) (s : Arm64.State) : Arm64.State :=
  match i with
  | .simdTwoRegMisc q u size opc rn rd =>
    if simdFpCvt64Ok u size opc then
      let (bits, flags) := simdFpCvt64 q (opc == 0b10110#5) (s.readVReg128 rd) (s.readVReg128 rn)
      ((s.writeVReg128 rd bits).orFpsr flags).advancePC
    else Arm64.execInstWithSvc Arm64.noSyscalls i s
  | _ => Arm64.execInstWithSvc Arm64.noSyscalls i s

/-- What an extension instruction accesses. Dot product and multiply by element touch no memory
    (`Ext/Dot.lean`, `Ext/MulElem.lean`: each writes one vector register and the pc), so they are
    `pure`; a family enters the profile with its access condition here. -/
def extAccess : NoCompiler.ISA.AArch64.Ext.Instr → Arm64.State → Access
  | .dot _, _ => .pure
  | .mulElem _, _ => .pure

/-- `InstrOk` for an extension instruction. -/
def ExtOk (P : Perm) (i : NoCompiler.ISA.AArch64.Ext.Instr) (s : Arm64.State) : Prop :=
  match extAccess i s with
  | .none => False
  | .pure => True
  | .rd a n => P.canRead a n
  | .wr a n => P.canWrite a n

/-- What proofs step through: an instruction of the image, its accesses within `P`, and no
    exception. Upstream's instructions (`exec`) and the extension layer's (`ext`). -/
inductive Step (c : Code) (P : Perm) : Arm64.State → Arm64.State → Prop
  | exec {s : Arm64.State} {i : Arm64.Instr} :
      s.status = .Running → instrAt c s.pc = some i → InstrOk P i s →
      (exec i s).status = .Running → Step c P s (exec i s)
  | ext {s : Arm64.State} {i : NoCompiler.ISA.AArch64.Ext.Instr} :
      s.status = .Running → extAt c s.pc = some i → ExtOk P i s →
      (NoCompiler.ISA.AArch64.Ext.exec i s).status = .Running → Step c P s (NoCompiler.ISA.AArch64.Ext.exec i s)
  /-- `svc #0`: what the handler `sysEnv` (Env.lean) may do, for a call of its contract whose
      accesses lie in `P`. A call that ends the process leaves a state that is not running. -/
  | svc {s s' : Arm64.State} :
      s.status = .Running → instrAt c s.pc = some (.system false 0#16) → sysEnv.Ok P s →
      sysEnv.step s s' → Step c P s s'

/-- The code region holds the pc, and the process runs (a state after `exit` is final). -/
def InD (D : Dom) (s : Arm64.State) : Prop := D.mem s.pc ∧ s.status = .Running

abbrev Reach (c : Code) (P : Perm) (D : Dom) (Q : Arm64.State → Prop) :=
  Core.Reach (Step c P) (InD D) Q

abbrev Exec (c : Code) (P : Perm) (D : Dom) (Q : Arm64.State → Prop) :=
  Core.Exec (Step c P) (InD D) Q

abbrev ReachP (c : Code) (P : Perm) (D : Dom) (Q : Arm64.State → Prop) :=
  Core.ReachP (Step c P) (InD D) Q

/-- Without termination: every prefix of every run is safe. -/
abbrev ExecP (c : Code) (P : Perm) (D : Dom) (Q : Arm64.State → Prop) :=
  Core.ExecP (Step c P) (InD D) Q

end NoCompiler.ISA.AArch64
