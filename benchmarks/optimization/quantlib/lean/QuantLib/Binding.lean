import NoCompiler.Deployment.ELF.ImageZonesFast
import NoCompiler.Deployment.Binding.AArch64
import NoCompiler.ISA.AArch64.Model.MemoryAgreement
import QuantLib.Code
import QuantLib.ContextCode

/-! Link-time addresses. The library is ET_DYN. Instantiation at a relocated base
requires a separate relocation argument for the fixed-PC region theorems. -/
namespace QuantLib.Binding

open NoCompiler NoCompiler.Deployment.ELF.Image NoCompiler.Deployment.Binding
open NoCompiler.ISA.AArch64 Arm64 QuantLib.Code

def returns : List Code := [sobolJoin, multReturn, tripleReturn, nineReturn, solverReturn]

def originals : List Code :=
  [sobolOrigCode, cacheOrigCode, tbMultOrigCode, tbApplyOrigCode, npApplyOrigCode,
   solveDirectOrigCode, solveIndirectOrigCode, solveIndirectTailCode] ++ returns

def replacements : List Code :=
  [sobolOptCode, cacheHookCode, cacheOptCode, tbMultHookCode, tbMultOptCode,
   tbApplyHookCode, tbApplyOptCode, npApplyHookCode, npApplyOptCode, solveDirectHookCode,
   solveDirectOptCode, solveIndirectHookCode, solveIndirectOptCode, solveIndirectTailCode,
   placedSegmentCode] ++ returns

def noteIndex (L : Image) := L.phdrs.findIdx (·.type == 4)

/-- The first segment maps the program header table at its file offset.
The added PT_LOAD includes zero padding after the last instruction. -/
def ranges (L : Image) : List (Nat × Nat) :=
  let header := phoff L.bytes + 56 * noteIndex L
  [(header, header + 56), (0x9fe69c, 0x9fe6a8), (0x9fe7a0, 0x9fe7a4),
   (0xd2d598, 0xd2d59c), (0xa3af70, 0xa3af74), (0xa3b4b0, 0xa3b4b4),
   (0xa35b3c, 0xa35b40), (0xa3bc84, 0xa3bc88), (0xa3b968, 0xa3b96c),
   (0x1f00000, 0x1f02000)]

def zone (L : Image) (a : Word) : Prop := inZ (ranges L) a.toNat = true

def check (L R : Image) : Bool :=
  L.machine == 183 && R.machine == 183 && L.cls == .elf64 && R.cls == .elf64 &&
  L.kind == .dyn && R.kind == .dyn &&
  L.sameOutsideZFast R (ranges L) (some (noteIndex L)) &&
  originals.all (fun c => rvBind L c.base.toNat c) &&
  replacements.all (fun c => rvBind R c.base.toNat c)

structure Mapped (I : Image) (m : Memory) : Prop where
  bytes : Holds I 0 (Rel.view m)
  exec : HoldsExec I 0 m

theorem loaded {L R : Image} (ok : check L R = true) {l r : Memory}
    (hl : Mapped L l) (hr : Mapped R r) :
    (∀ c ∈ originals, c.LoadedA l) ∧ (∀ c ∈ replacements, c.LoadedA r) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at ok
  exact ⟨fun c hc => a64Bind_loaded (ok.1.2 c hc) hl.bytes hl.exec (by simp),
         fun c hc => a64Bind_loaded (ok.2 c hc) hr.bytes hr.exec (by simp)⟩

/-- Agreement on data is supplied by the caller. Agreement on executable image
bytes outside the edits follows from the ELF check and the loader hypotheses. -/
theorem memZ {L R : Image} (ok : check L R = true) {l r : Memory}
    (hl : Mapped L l) (hr : Mapped R r)
    (data : ∀ a : Word, L.executable a.toNat = false → ¬ zone L a → l.read8 a = r.read8 a) :
    MemZ (zone L) l r := by
  simp only [check, Bool.and_eq_true, Image.sameOutsideZFast_eq] at ok
  intro a ha
  have eq := (Image.sameOutsideZ_sound ok.1.1.2).2 a.toNat (Bool.eq_false_iff.mpr ha)
  cases he : L.executable a.toNat with
  | false => exact data a he ha
  | true =>
    obtain ⟨b, hb⟩ : ∃ b, L.byte a.toNat = some b := by
      unfold Image.executable at he
      unfold Image.byte
      cases hseg : L.segmentAt a.toNat with
      | none => rw [hseg] at he; contradiction
      | some p => exact ⟨_, rfl⟩
    have el := hl.bytes _ b he hb
    have er := hr.bytes _ b (eq.2.2.2 ▸ he) (eq.1 ▸ hb)
    simpa [Rel.view] using el.trans er.symm

end QuantLib.Binding
