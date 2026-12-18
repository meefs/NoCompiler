import Unzip.ElfRead
import Unzip.Equiv

/-!
# The two linked ELF files

The original unzip (`build.sh`, generic) and the in-place patched one (`patch.py`), read by the
kernel from the files in `lean/elf/` (`elf.sh`; sha256 in the README). Each parses as an ELF image
(`NoCompiler.Deployment.ELF.Image.parse`, upstream's L2 reading) and holds the crc32 words the proof is about
(`NoCompiler.Deployment.Binding.rvBind`), so memory holding the image holds the code (`Code.LoadedA`). A different file
fails these `decide`s.
-/
namespace NoCompiler.Unzip.Elf

open NoCompiler NoCompiler.Deployment NoCompiler.Deployment.ELF.RV64

namespace Orig
/-- The original unzip (`elf.sh` copies it to `lean/elf/`), as a tree of 8-byte leaves. -/
noncomputable def tree : PTree 15 := file_tree "repo:benchmarks/optimization/unzip/lean/elf/unzip.orig" 15
theorem size_file : file_size "repo:benchmarks/optimization/unzip/lean/elf/unzip.orig" = 178856 := rfl
noncomputable def bytes : ByteArray := treeBytes 15 178856 tree
theorem bytes_def : bytes = treeBytes 15 178856 tree := rfl
attribute [irreducible] tree bytes

theorem size_eq : bytes.size = 178856 := by
  rewrite [bytes_def]
  exact treeBytes_size 15 178856 tree (by decide)
theorem le_fun : NoCompiler.Deployment.ELF.Image.le bytes = ElfRead.leT 15 178856 tree := by
  funext o n
  rewrite [bytes_def]
  exact ElfRead.le_tree 15 178856 tree n o
theorem data_fun : (fun i => bytes.data[i]?) = fun i => if i < 178856 then getP 15 tree i else none := by
  funext i
  rewrite [bytes_def]
  exact treeBytes_get 15 178856 tree i

/-- The parsed image. -/
noncomputable def image : NoCompiler.Deployment.ELF.Image.Image := NoCompiler.Deployment.ELF.Image.decode bytes
theorem image_eq : image = ElfRead.decodeR (ElfRead.leT 15 178856 tree) bytes := by
  unfold image
  rewrite [ElfRead.decode_eq, le_fun]
  rfl

theorem valid : NoCompiler.Deployment.ELF.Image.valid image = true := by
  unfold image
  rewrite [ElfRead.valid_eq, size_eq, le_fun]
  decide +kernel

/-- **The file parses** (`NoCompiler.Deployment.ELF.Image.parse`, the L2 reading of an ELF file). -/
theorem parsed : NoCompiler.Deployment.ELF.Image.parse bytes = some image := by
  unfold NoCompiler.Deployment.ELF.Image.parse
  show (if NoCompiler.Deployment.ELF.Image.valid image then some image else none) = some image
  rewrite [valid]
  rfl

/-- **The binding**: the file's executable bytes at `0x21cb0c` are `NoCompiler.Unzip.Code.codeL`'s words. -/
theorem binding : NoCompiler.Deployment.Binding.rvBind image 0x21cb0c NoCompiler.Unzip.Code.codeL = true := by
  unfold NoCompiler.Deployment.Binding.rvBind
  rewrite [ElfRead.bindCheck_eq, image_eq, ElfRead.decodeR_bytes, data_fun]
  decide +kernel

/-- Memory holding the image (at load base 0: `ET_EXEC`) holds `NoCompiler.Unzip.Code.codeL`, executable. -/
theorem loaded {m : Arm64.Memory} (h : NoCompiler.Deployment.Binding.Holds image 0 (NoCompiler.ISA.AArch64.Rel.view m))
    (hx : NoCompiler.Deployment.Binding.HoldsExec image 0 m) : NoCompiler.Unzip.Code.codeL.LoadedA m :=
  NoCompiler.Deployment.Binding.a64Bind_loaded binding h hx rfl
end Orig

namespace Patched
/-- The patched unzip (`elf.sh` copies it to `lean/elf/`), as a tree of 8-byte leaves. -/
noncomputable def tree : PTree 15 := file_tree "repo:benchmarks/optimization/unzip/lean/elf/unzip.patched" 15
theorem size_file : file_size "repo:benchmarks/optimization/unzip/lean/elf/unzip.patched" = 178856 := rfl
noncomputable def bytes : ByteArray := treeBytes 15 178856 tree
theorem bytes_def : bytes = treeBytes 15 178856 tree := rfl
attribute [irreducible] tree bytes

theorem size_eq : bytes.size = 178856 := by
  rewrite [bytes_def]
  exact treeBytes_size 15 178856 tree (by decide)
theorem le_fun : NoCompiler.Deployment.ELF.Image.le bytes = ElfRead.leT 15 178856 tree := by
  funext o n
  rewrite [bytes_def]
  exact ElfRead.le_tree 15 178856 tree n o
theorem data_fun : (fun i => bytes.data[i]?) = fun i => if i < 178856 then getP 15 tree i else none := by
  funext i
  rewrite [bytes_def]
  exact treeBytes_get 15 178856 tree i

/-- The parsed image. -/
noncomputable def image : NoCompiler.Deployment.ELF.Image.Image := NoCompiler.Deployment.ELF.Image.decode bytes
theorem image_eq : image = ElfRead.decodeR (ElfRead.leT 15 178856 tree) bytes := by
  unfold image
  rewrite [ElfRead.decode_eq, le_fun]
  rfl

theorem valid : NoCompiler.Deployment.ELF.Image.valid image = true := by
  unfold image
  rewrite [ElfRead.valid_eq, size_eq, le_fun]
  decide +kernel

/-- **The file parses** (`NoCompiler.Deployment.ELF.Image.parse`, the L2 reading of an ELF file). -/
theorem parsed : NoCompiler.Deployment.ELF.Image.parse bytes = some image := by
  unfold NoCompiler.Deployment.ELF.Image.parse
  show (if NoCompiler.Deployment.ELF.Image.valid image then some image else none) = some image
  rewrite [valid]
  rfl

/-- **The binding**: the file's executable bytes at `0x21cb0c` are `NoCompiler.Unzip.Code.codeR`'s words. -/
theorem binding : NoCompiler.Deployment.Binding.rvBind image 0x21cb0c NoCompiler.Unzip.Code.codeR = true := by
  unfold NoCompiler.Deployment.Binding.rvBind
  rewrite [ElfRead.bindCheck_eq, image_eq, ElfRead.decodeR_bytes, data_fun]
  decide +kernel

/-- Memory holding the image (at load base 0: `ET_EXEC`) holds `NoCompiler.Unzip.Code.codeR`, executable. -/
theorem loaded {m : Arm64.Memory} (h : NoCompiler.Deployment.Binding.Holds image 0 (NoCompiler.ISA.AArch64.Rel.view m))
    (hx : NoCompiler.Deployment.Binding.HoldsExec image 0 m) : NoCompiler.Unzip.Code.codeR.LoadedA m :=
  NoCompiler.Deployment.Binding.a64Bind_loaded binding h hx rfl
end Patched

end NoCompiler.Unzip.Elf

/-! ## The patch is in place -/

namespace NoCompiler.Unzip.Elf
open NoCompiler NoCompiler.Deployment.ELF.RV64

/-- The two files' 8-byte leaves agree except leaves `0x1961 ..< 0x1986` (bytes `0xcb08 ..< 0xcc30`,
    which cover crc32's 292 bytes at file offset `0xcb0c`). -/
theorem same_leaves : ElfRead.sameExcept 15 Orig.tree Patched.tree 0 0x1961 0x1986 = true := by
  decide +kernel

theorem same_head : ∀ i, i < 4 → getP 15 Orig.tree (0xcb08 + i) = getP 15 Patched.tree (0xcb08 + i) := by
  decide +kernel

/-- **The patched file is the original outside crc32**: every byte of the file except the 292 at
    file offset `0xcb0c` (`0x21cb0c ..< 0x21cc30` in memory) is the same. -/
theorem same_outside (i : Nat) (out : i < 0xcb0c ∨ 0xcc30 ≤ i) :
    Orig.bytes.data[i]? = Patched.bytes.data[i]? := by
  have h1 : Orig.bytes.data[i]? = if i < 178856 then getP 15 Orig.tree i else none :=
    congrFun Orig.data_fun i
  have h2 : Patched.bytes.data[i]? = if i < 178856 then getP 15 Patched.tree i else none :=
    congrFun Patched.data_fun i
  rewrite [h1, h2]
  by_cases hs : i < 178856
  · simp only [hs, ↓reduceIte]
    by_cases hh : 0xcb08 ≤ i ∧ i < 0xcb0c
    · have := same_head (i - 0xcb08) (by omega)
      rwa [show 0xcb08 + (i - 0xcb08) = i by omega] at this
    · exact ElfRead.sameExcept_get 15 _ _ 0 _ _ same_leaves i (by omega) (by omega)
  · simp only [hs, ↓reduceIte]

end NoCompiler.Unzip.Elf

/-! ## The region in the linked files -/

namespace NoCompiler.Unzip.Elf
open NoCompiler NoCompiler.Deployment NoCompiler.Unzip.Code

/-- The region contract: the same state at the region entry, meeting `Pre`; at the exits the
    observations of `obs` agree. -/
abbrev contract : Core.RegionContract Arm64.State := Code.regionContract

/-- **The patched region refines the original's** (`Core.RegionRefines`): the form a region
    proof takes in a replacement (`Rel/Replacement`). -/
theorem crc32_regionRefines : Core.RegionRefines SL SR (NoCompiler.ISA.AArch64.InD DL) (NoCompiler.ISA.AArch64.InD DR) contract :=
  crc32_region_contract

/-- **In the linked files**: both ELF files parse and hold, at `0x21cb0c`, the two crc32s the
    region theorem is about; they differ only in crc32's bytes; and the patched region refines
    the original's. -/
theorem crc32_elf :
    (NoCompiler.Deployment.ELF.Image.parse Orig.bytes = some Orig.image ∧ NoCompiler.Deployment.Binding.rvBind Orig.image 0x21cb0c codeL = true) ∧
    (NoCompiler.Deployment.ELF.Image.parse Patched.bytes = some Patched.image ∧
      NoCompiler.Deployment.Binding.rvBind Patched.image 0x21cb0c codeR = true) ∧
    (∀ i, (i < 0xcb0c ∨ 0xcc30 ≤ i) → Orig.bytes.data[i]? = Patched.bytes.data[i]?) ∧
    Core.RegionRefines SL SR (NoCompiler.ISA.AArch64.InD DL) (NoCompiler.ISA.AArch64.InD DR) contract :=
  ⟨⟨Orig.parsed, Orig.binding⟩, ⟨Patched.parsed, Patched.binding⟩, same_outside,
    crc32_regionRefines⟩

end NoCompiler.Unzip.Elf
