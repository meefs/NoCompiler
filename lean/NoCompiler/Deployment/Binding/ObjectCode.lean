import NoCompiler.Deployment.Binding.Relocatable
import NoCompiler.Deployment.Binding.AArch64
import NoCompiler.Deployment.Binding.RV64C
import NoCompiler.Deployment.Binding.ThumbObject

/-! Connect raw relocatable sections to each ISA's existing code-image binding. -/
namespace NoCompiler.Deployment.Binding.ObjectCode

open NoCompiler NoCompiler.Machine

/-- Fixed-width code lookup is relative to the image base. This applies to
    AArch64 and the ordinary RV64 instruction model. -/
theorem fixedWidthFetchAtOffset (base offset : Word) (words : Array (BitVec 32)) :
    (⟨base, words⟩ : Code).fetch (base + offset) = (⟨0, words⟩ : Code).fetch offset := by
  have delta : base + offset - base = offset := by bv_omega
  simp [Code.fetch, delta, -BitVec.toNat_sub]

theorem rv64Loaded {sec : Relocatable.Section} {offset placement : Nat}
    {code : Code} {mem : Word → Byte}
    (checked : Relocatable.check sec offset (rvBytes offset code).bytes = true)
    (placed : Relocatable.Holds sec placement mem)
    (base : code.base = BitVec.ofNat 64 (placement + offset)) :
    code.Loaded mem :=
  rvBytes_loaded (Relocatable.inMem checked placed) base

theorem rv64cLoaded {sec : Relocatable.Section} {offset placement : Nat}
    {code : NoCompiler.ISA.RV64.Mixed.Image} {mem : Word → Byte}
    (checked : Relocatable.check sec offset (rvcBytes offset code).bytes = true)
    (placed : Relocatable.Holds sec placement mem)
    (base : code.base = BitVec.ofNat 64 (placement + offset)) :
    ∀ i (hi : i < code.bytes.size), mem (code.base + BitVec.ofNat 64 i) = code.bytes[i] :=
  fun _ hi => rvcBytes_loaded (Relocatable.inMem checked placed) base hi

theorem aarch64Loaded {sec : Relocatable.Section} {offset placement : Nat}
    {code : Code} {mem : Arm64.Memory}
    (checked : Relocatable.check sec offset (rvBytes offset code).bytes = true)
    (placed : Relocatable.Holds sec placement (NoCompiler.ISA.AArch64.Rel.view mem))
    (execute : ExecMem (rvBytes offset code) placement mem)
    (align : aligned code.base 4)
    (base : code.base = BitVec.ofNat 64 (placement + offset)) :
    code.LoadedA mem :=
  a64Bytes_loaded (Relocatable.inMem checked placed) execute align base

end NoCompiler.Deployment.Binding.ObjectCode

namespace NoCompiler.Deployment.Binding

/-- A relocatable section before static linking or executable segments after linking.
    The base is the section placement or the load bias respectively. -/
inductive CodeSource where
  | reloc (sec : Relocatable.Section)
  | executable (img : NoCompiler.Deployment.ELF.Image.Image)

namespace CodeSource
open NoCompiler.Machine (Byte)

def check (source : CodeSource) (cb : CodeBytes) : Bool :=
  match source with
  | .reloc sec => Relocatable.check sec cb.base cb.bytes
  | .executable img => bindCheck img cb

def loaded (source : CodeSource) (base : Nat) (m : BitVec w → Byte) : Prop :=
  match source with
  | .reloc sec => Relocatable.Holds sec base m
  | .executable img => Holds img base m

theorem inMem {source : CodeSource} {cb : CodeBytes} {base : Nat} {m : BitVec w → Byte}
    (ok : source.check cb = true) (h : source.loaded base m) : InMem cb base m := by
  cases source with
  | reloc sec => exact Relocatable.inMem (offset := cb.base) (code := cb.bytes) ok h
  | executable img => exact bindCheck_sound ok h

end CodeSource
end NoCompiler.Deployment.Binding

namespace NoCompiler.Deployment.Binding.CodeSource
open NoCompiler.Machine (Byte)

/-- Encoding is independent of the original code base. -/
theorem rvLoaded {L lb : Nat} {c : Code} {m : Word → Byte}
    (h : InMem (rvBytes L c) lb m) :
    (⟨BitVec.ofNat 64 (lb+L), c.words⟩ : Code).Loaded m :=
  rvBytes_loaded (L := L) (lb := lb) h rfl

theorem armLoaded {L lb : Nat} {c : Code} {m : Arm64.Memory}
    (h : InMem (rvBytes L c) lb (ISA.AArch64.Rel.view m)) (exec : ExecMem (rvBytes L c) lb m)
    (al : aligned (BitVec.ofNat 64 (lb+L)) 4) :
    (⟨BitVec.ofNat 64 (lb+L), c.words⟩ : Code).LoadedA m :=
  a64Bytes_loaded (L := L) (lb := lb) h exec al rfl

open NoCompiler.ISA.Armv7EM (Addr32)
theorem thumbLoaded {L lb : Nat} {c : ISA.Armv7EM.Code} {m : Addr32 → Byte}
    (h : InMem (thumbBytes L c) lb m) :
    (⟨BitVec.ofNat 32 (lb+L), c.halfwords⟩ : ISA.Armv7EM.Code).Loaded m :=
  thumbBytes_loaded (L := L) (lb := lb) h rfl
end NoCompiler.Deployment.Binding.CodeSource
