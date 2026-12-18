import NoCompiler.ISA.AArch64.Model.Adequacy
import NoCompiler.ISA.AArch64.Rel.Replacement.Context
open NoCompiler.ISA.AArch64

/-!
# Every word of `.text` is an instruction of the profile

The kernel decodes each of the 25 335 words of the domain (`ProfAll.lean`, generated: one theorem
a segment, over the words `W*` only) and checks it is an instruction of the profile
(`NoCompiler.ISA.AArch64.access ≠ none`; so not `svc`). `ProfText`/`ProfSegs` carry that to `cWL`. With it the
machine's step in `.text` is the lowered step wherever it does not fault (`Proc.lean`): the
obligation H-step shrinks to "no fault". Nothing here depends on the certificate.
-/
namespace NoCompiler.Unzip.Prog
open NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Typed

def accNone : Access → Bool
  | .none => true
  | _ => false

/-- `i` is an instruction of the profile (at every state: `access_none_iff`). -/
def profOk (i : Arm64.Instr) : Bool := !accNone (access i default)

set_option maxHeartbeats 4000000 in
theorem access_none_iff (i : Arm64.Instr) (s s' : Arm64.State) :
    accNone (access i s) = accNone (access i s') := by
  cases i
  case simdLdSt1Multi isLoad _ _ _ _ _ _ _ => cases isLoad <;> rfl
  case simdLdSt1Single isLoad q post rm opcode sBit size rn vt =>
    rw [NoCompiler.ISA.AArch64.Adequacy.access_lane, NoCompiler.ISA.AArch64.Adequacy.access_lane]
    cases isLoad <;> rfl
  case simdLdStMulti isLoad q size n rn post rm vt =>
    rw [NoCompiler.ISA.AArch64.Adequacy.access_interleaved, NoCompiler.ISA.AArch64.Adequacy.access_interleaved]
    split <;> cases isLoad <;> rfl
  all_goals rfl

theorem access_ne_of_prof {i : Arm64.Instr} (h : profOk i = true) (s : Arm64.State) :
    access i s ≠ .none := by
  intro e
  have := access_none_iff i s default
  rw [e] at this
  simp only [profOk] at h
  rw [← this] at h
  simp [accNone] at h

/-- The `n` words of `ws` at `b` decode to instructions of the profile. -/
def profW (b : BitVec 64) (ws : Array (BitVec 32)) (n : Nat) : Bool :=
  (List.range n).all fun j => match NoCompiler.ISA.AArch64.instrAt ⟨b, ws⟩ (b + BitVec.ofNat 64 (4 * j)) with
    | some i => profOk i
    | none => false

theorem profW_spec {b : BitVec 64} {ws : Array (BitVec 32)} {n j : Nat} (h : profW b ws n = true)
    (hj : j < n) : ∃ i, NoCompiler.ISA.AArch64.instrAt ⟨b, ws⟩ (b + BitVec.ofNat 64 (4 * j)) = some i ∧ profOk i = true := by
  have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  revert this
  cases NoCompiler.ISA.AArch64.instrAt ⟨b, ws⟩ (b + BitVec.ofNat 64 (4 * j)) with
  | none => intro h; cases h
  | some i => intro h; exact ⟨i, rfl, h⟩

end NoCompiler.Unzip.Prog
