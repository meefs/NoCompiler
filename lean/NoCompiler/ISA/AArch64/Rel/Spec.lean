import NoCompiler.ISA.AArch64.Model.Spec
import NoCompiler.Core.Equiv

/-
Functional equivalence of two AArch64 functions (docs/specification/equivalence.md, "AArch64"):
the AArch64 instance of NoCompiler/Core/Equiv.lean, the counterpart of NoCompiler/Rel/Spec.lean.

Part of the trusted base of an AArch64 equivalence result.

`Run c D s s'`: a finished execution of the image `c` from `s`, inside the code region `D`,
until `s'`, the first state outside it. The steps are `NoCompiler.ISA.AArch64.Step c Perm.top`: every instruction
of the profile, with every access allowed (memory safety is the type checker's business), and
no fault.

`Obs.Eq o s0 sL sR`: what the caller of a function entered in `s0` can tell apart when the two
runs are over: where control went, the execution status, the registers `o.outs` (the results:
x0, x1), AAPCS64's callee-saved general-purpose registers (x19 to x29, sp), and every byte of
memory except the `o.zone` bytes below the entry sp (the functions' stack frames, dead after the
return). The flags, the other registers and the stack below sp are free to differ. SIMD and flags require an explicit observation, as in ExactVec.

`PartialEquiv`: started in the same state (the pc at each entry), any two finished runs are
observably equal. With both functions' `Meets` (they terminate, meet their signatures), this is
total equivalence (`NoCompiler.ISA.AArch64.Rel.equiv_of_meets`).
-/
namespace NoCompiler.ISA.AArch64.Rel

/-- A finished execution inside `D`, every access allowed. -/
abbrev Run (c : Code) (D : Dom) : Arm64.State → Arm64.State → Prop :=
  Core.Run (NoCompiler.ISA.AArch64.Step c Perm.top) (NoCompiler.ISA.AArch64.InD D)

/-- What is compared at the end. -/
structure Obs where
  /-- Registers whose final values must agree besides the callee-saved ones (the results). -/
  outs : List Reg
  /-- Bytes below the entry sp that are not compared (both functions' stack). -/
  zone : Nat
  deriving Repr

/-- The control and register component shared by exact and approximate
    observations. The rest of the observation must hold as well. -/
abbrev Obs.withState (o : Obs) (sL sR : Arm64.State) (rest : Prop) : Prop :=
  sL.pc = sR.pc ∧ sL.status = sR.status ∧
    (∀ r ∈ o.outs ++ preservedRegs, reg sL r = reg sR r) ∧ rest

/-- Compare memory outside the same entry-relative stack zone. A policy
    may exempt a byte from equality when it has a separate FP obligation. -/
abbrev Obs.memory (o : Obs) (s0 sL sR : Arm64.State) (policy : Word → Prop → Prop) : Prop :=
  ∀ x, ¬ (Spec.stackRegion s0 o.zone).mem x → policy x (mem sL x = mem sR x)

/-- The two final states look the same to the caller of the call entered in `s0`. (The status
    conjunct always holds of finished runs: every `NoCompiler.ISA.AArch64.Step` ends `Running`. It is kept so that
    the statement does not depend on that; nothing in the profile writes a trace, so there is no
    trace conjunct as in RISC-V's `Obs.Eq`.) -/
def Obs.Eq (o : Obs) (s0 sL sR : Arm64.State) : Prop :=
  o.withState sL sR (o.memory s0 sL sR (fun _ eq => eq))

/-- The entry conditions shared by both sides: running, the return address (x30) outside both
    code regions and 4-byte aligned (as `Entry` requires of a call). -/
structure RelEntry (DL DR : Dom) (s : Arm64.State) : Prop where
  live : s.status = .Running
  retL : ¬ DL.mem (reg s NoCompiler.ISA.AArch64.Reg.x30)
  retR : ¬ DR.mem (reg s NoCompiler.ISA.AArch64.Reg.x30)
  retAligned : aligned (reg s NoCompiler.ISA.AArch64.Reg.x30) 4

/-- Partial equivalence of the function at `eL` in `cL` and the one at `eR` in `cR` for entry
    states satisfying `pre`: any two finished runs from the same state are observably equal. -/
def PartialEquiv (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (pre : Arm64.State → Prop) (o : Obs) : Prop :=
  Core.PartialEquiv (NoCompiler.ISA.AArch64.Step cL Perm.top) (NoCompiler.ISA.AArch64.InD DL) (NoCompiler.ISA.AArch64.Step cR Perm.top) (NoCompiler.ISA.AArch64.InD DR)
    (fun s => s) (fun s => s.setPC eR) (fun s => s.pc = eL ∧ RelEntry DL DR s ∧ pre s) o.Eq

end NoCompiler.ISA.AArch64.Rel
