import Lean
import NoCompiler.Deployment.ELF.FilePath
import NoCompiler.Deployment.Binding.Linux
import NoCompiler.Deployment.Replacement.InPlace.Basic
import NoCompiler.Deployment.Replacement.InPlace.Image
import NoCompiler.Deployment.Replacement.OutOfPlace.Image
import NoCompiler.ISA.AArch64.Rel.Placed
open NoCompiler.Deployment.Binding NoCompiler.Deployment.ELF NoCompiler.Deployment.ELF.Image

/-!
# Level-2 (deployed ELF) statements for `nocompiler equiv prove`

`nocompiler equiv prove LEFT.elf:REGION RIGHT.elf:REGION` proves equivalence of the two code images the
relational checker reads (`codeL`, `codeR`: the `.text` of each file) and adds, in the same module,
that these images are what the ELF files deliver (docs/deployment.md):

* `elf_file "PATH"` embeds the file's bytes as a literal; the kernel checks everything about them
  (`parse`, `rvBind` by `decide +kernel`), the reader is not trusted. The tool records the file's
  SHA-256 next to the theorem.
* `ET_EXEC`: under the Linux loader model the code is loaded with no hypothesis
  (`rvLinux_loaded` / `a64Linux_loaded`).
* `ET_EXEC` or `ET_DYN`, any loader: `Holds img 0 m` is the hypothesis (statement-audit category
  `l2-relocation`): the image's executable bytes are at their link-time addresses, unchanged by
  relocation. A load base other than 0 is not covered (the code image has absolute addresses).
-/
namespace NoCompiler.Deployment.Replacement.InPlace

/-- A decided `isSome` names the value (for results without decidable equality, as `Elf`). -/
theorem eq_some_getD {α} {o : Option α} {d : α} (h : o.isSome = true) : o = some (o.getD d) := by
  cases o <;> simp_all

theorem parse_getD {b : ByteArray} {d : Image} (h : (parse b).isSome = true) :
    parse b = some ((parse b).getD d) := by
  cases e : parse b <;> simp_all


end NoCompiler.Deployment.Replacement.InPlace
