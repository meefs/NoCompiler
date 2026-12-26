import NoCompiler.ISA.Armv7EM.Model.Machine
import NoCompiler.Machine.Lowering

namespace NoCompiler.ISA.Armv7EM

open Machine

namespace Lowering

/-- ITSTATE, `halted`, the local exclusive monitor, and PRIMASK. -/
abbrev Aux := BitVec 8 × Bool × Bool × Bool
abbrev Reg := Option Reg4

inductive Opaque where
  | advanceIT
  | itDecision (branch : Bool)
  | itActive
  | setIT (bits : BitVec 8)
  | condValue (cond : Cond)
  /-- An ISA-local value computation over explicit operands and the entry flags. -/
  | data (operation : List Word32 → Flags → List Word32 × Flags)
  /-- Multiply two registers into a pair, optionally adding the old pair. -/
  | wideMultiply (signed accumulate : Bool)
  /-- DSP `SMLAL<x><y>`: multiply selected signed halfwords and add to `(rdHi ++ rdLo)`. -/
  | wideHalfMultiply (nTop mTop : Bool)
  /-- DSP `SMLALD{X}`: sum of two signed halfword products added to `(rdHi ++ rdLo)`. -/
  | wideDualMultiply (swap : Bool)
  /-- Set (`true`) or clear the local exclusive monitor. -/
  | setExclusive (on : Bool)
  /-- The status a `STREX` writes: `0` if the local exclusive monitor is set, else `1`. -/
  | exclusiveStatus
  /-- PRIMASK as a word (`0` or `1`). -/
  | readPrimask
  /-- PRIMASK := bit 0 of the one operand. -/
  | setPrimask
  /-- PRIMASK := `on`. -/
  | setPrimaskTo (on : Bool)
  /-- One opaque result with a kernel-checked unsigned bound. -/
  | boundedData (bound : Nat) (operation : List Word32 → Flags → {x : Word32 // x.toNat < bound} × Bool)

def splitWideWord (p : BitVec 64) : List Word32 :=
  [p.extractLsb' 0 32, p.extractLsb' 32 32]

def wideMultiplyWords (signed : Bool) : Bool → List Word32 → List Word32
  | false, [x, y] => splitWideWord (mulWideWord signed x y)
  | true, [x, y, lo, hi] => splitWideWord (mulWideWord signed x y + (hi ++ lo))
  | _, _ => []

def wideHalfMultiplyWords (nTop mTop : Bool) : List Word32 → List Word32
  | [x, y, lo, hi] => splitWideWord (mulHalfWide x y nTop mTop + (hi ++ lo))
  | _ => []

def wideDualMultiplyWords (swap : Bool) : List Word32 → List Word32
  | [x, y, lo, hi] => splitWideWord (mulDualWide x y swap + (hi ++ lo))
  | _ => []

/-- Store the register file verbatim. Pipeline reads of PC can use the separate pc field. -/
def view (s : State) : MState 32 Reg Aux :=
  { reg := fun r => r.elim 0 s.regs, mem := s.mem,
    flags := ⟨s.flagN, s.flagZ, s.flagC, s.flagV, s.flagQ⟩,
    pc := s.pc, aux := (s.itState, s.halted, s.excl, s.primask) }

def unview (s : MState 32 Reg Aux) : State :=
  { regs := fun r => s.reg (some r), mem := s.mem, pc := s.pc, flagN := s.flags.n, flagZ := s.flags.z,
    flagC := s.flags.c, flagV := s.flags.v, flagQ := s.flags.q, itState := s.aux.1,
    halted := s.aux.2.1, excl := s.aux.2.2.1, primask := s.aux.2.2.2 }

theorem unview_view (s : State) : unview (view s) = s := by cases s; rfl

def sem : OpSem 32 Reg Opaque Aux where
  opSem x operands flags aux := match x with
    | .advanceIT =>
      let it := aux.1
      let next := if (it.toNat &&& 0xF) != 0 then NoCompiler.ISA.Armv7EM.State.itAdvance it else it
      ([], flags, (next, aux.2))
    | .itDecision branch =>
      let mask := aux.1.toNat &&& 0xF
      let cond := BitVec.ofNat 4 (aux.1.toNat >>> 4)
      let decision : Word32 :=
        if mask = 0 then 0
        else if branch && mask != 8 then 2
        else if condHolds cond flags.n flags.z flags.c flags.v then 0 else 1
      ([decision], flags, aux)
    | .itActive =>
      ([if aux.1.toNat &&& 0xF = 0 then 0 else 1], flags, aux)
    | .setIT bits => ([], flags, (bits, aux.2))
    | .data operation =>
      let (results, flags') := operation operands flags
      (results, { flags with q := flags'.q }, aux)
    | .wideMultiply signed accumulate =>
      (wideMultiplyWords signed accumulate operands, flags, aux)
    | .wideHalfMultiply nTop mTop =>
      (wideHalfMultiplyWords nTop mTop operands, flags, aux)
    | .wideDualMultiply swap =>
      (wideDualMultiplyWords swap operands, flags, aux)
    | .boundedData _ operation =>
      let (result, q) := operation operands flags
      ([result.val], { flags with q }, aux)
    | .condValue cond =>
      ([if condHolds cond flags.n flags.z flags.c flags.v then 1 else 0], flags, aux)
    | .setExclusive on => ([], flags, (aux.1, aux.2.1, on, aux.2.2.2))
    | .exclusiveStatus => ([if aux.2.2.1 then 0#32 else 1#32], flags, aux)
    | .readPrimask => ([if aux.2.2.2 then 1#32 else 0#32], flags, aux)
    | .setPrimask => ([], flags, (aux.1, aux.2.1, aux.2.2.1, (operands.headD 0).getLsbD 0))
    | .setPrimaskTo on => ([], flags, (aux.1, aux.2.1, aux.2.2.1, on))

@[simp] theorem sem_accessOk (aux : Aux) (write : Bool) (addr : Addr32) (bytes : Nat) :
    sem.accessOk aux write addr bytes = true := rfl

@[simp] theorem sem_storeAux (aux : Aux) (addr : Addr32) (bytes : Nat) :
    sem.storeAux aux addr bytes = aux := rfl

abbrev Op := MOp 32 Reg Opaque

def fallthrough (width : Nat) : List Op :=
  [.setPc (.bin .add .pc (.lit (BitVec.ofNat 32 width))), .opaque .advanceIT [] []]

def withIT (isBranch : Bool) (width : Nat) (body : List Op) : List Op :=
  let scratch : VExp 32 Reg := .reg none
  [.opaque (.itDecision isBranch) [none] [],
   .guard (.not (.eq scratch (.lit 2#32))),
   .ite (.eq scratch (.lit 1#32)) (fallthrough width) body,
   .setReg none (.lit 0#32)]

def readReg (r : Reg4) : VExp 32 Reg :=
  if r = NoCompiler.ISA.Armv7EM.Reg4.pc then .bin .add .pc (.lit 4#32) else .reg (some r)

end Lowering
end NoCompiler.ISA.Armv7EM
