import NoCompiler.Deployment.ELF.RV64.DefBinary
open NoCompiler.Deployment.Binding NoCompiler.Deployment.ELF.Image
open NoCompiler.ISA.RV64
/-!
# Reading a large ELF file in the kernel

`def_binary` binds an AArch64 function through `NoCompiler.Deployment.ELF.Image.parse` and `NoCompiler.Deployment.Binding.rvBind` on the file's bytes
(`treeBytes`, the flattening of a `file_tree`). The kernel cannot evaluate those on unzip's 178 KB
file within 8 GB: every byte access checks the array bound, which computes the length of the
whole flattened list. Here `decode`/`valid`/`bindCheck` are restated over a byte reader (equal to
upstream's for any bytes), so the file's reader can be replaced by a tree lookup
(`getP`, `d` steps a byte) before the kernel evaluates.
-/
namespace NoCompiler.Unzip.ElfRead
open NoCompiler NoCompiler.Deployment NoCompiler.Deployment.ELF.RV64
open NoCompiler.Deployment.ELF.Image (Phdr Class Kind)

def layoutR : Class → Nat × Nat × Nat × Nat × Nat × Nat
  | .elf64 => (24, 32, 52, 54, 56, 8)
  | .elf32 => (24, 28, 40, 42, 44, 4)

def headerClassR (rd : Nat → Nat → Nat) : Class := if rd 4 1 == 1 then .elf32 else .elf64

def phoffR (rd : Nat → Nat → Nat) : Nat :=
  let cls := headerClassR rd
  let (_, po, _, _, _, w) := layoutR cls
  rd po w

def phnumR (rd : Nat → Nat → Nat) : Nat :=
  let (_, _, _, _, pn, _) := layoutR (headerClassR rd)
  rd pn 2

def decodePhdrR (rd : Nat → Nat → Nat) (cls : Class) (at_ : Nat) : Phdr :=
  let f := fun o n => rd (at_ + o) n
  match cls with
  | .elf64 => ⟨f 0 4, f 4 4, f 8 8, f 16 8, f 24 8, f 32 8, f 40 8⟩
  | .elf32 => ⟨f 0 4, f 24 4, f 4 4, f 8 4, f 12 4, f 16 4, f 20 4⟩

def decodeR (rd : Nat → Nat → Nat) (bytes : ByteArray) : NoCompiler.Deployment.ELF.Image.Image :=
  let cls := headerClassR rd
  let (en, _, _, _, _, w) := layoutR cls
  { bytes
    cls
    kind := if rd 16 2 == 3 then .dyn else .exec
    machine := rd 18 2
    entry := rd en w
    phdrs := (List.range (phnumR rd)).map fun i =>
      decodePhdrR rd cls (phoffR rd + i * cls.phentsize) }

theorem decodeR_bytes (rd : Nat → Nat → Nat) (b : ByteArray) : (decodeR rd b).bytes = b := rfl

theorem decode_eq (b : ByteArray) : NoCompiler.Deployment.ELF.Image.decode b = decodeR (NoCompiler.Deployment.ELF.Image.le b) b := rfl

def shapeOkR (rd : Nat → Nat → Nat) (sz : Nat) : Bool :=
  let cls := headerClassR rd
  let (_, _, eh, pe, _, _) := layoutR cls
  decide (64 ≤ sz ∨ (cls = .elf32 ∧ 52 ≤ sz)) &&
  rd 0 4 == 0x464c457f && (rd 4 1 == 1 || rd 4 1 == 2) && rd 5 1 == 1 &&
  rd 6 1 == 1 && rd 20 4 == 1 &&
  rd eh 2 == (if cls = .elf32 then 52 else 64) && rd pe 2 == cls.phentsize &&
  decide (0 < phnumR rd ∧ phoffR rd + phnumR rd * cls.phentsize ≤ sz)

def validR (rd : Nat → Nat → Nat) (sz : Nat) (img : NoCompiler.Deployment.ELF.Image.Image) : Bool :=
  ((rd 16 2 == 2 || rd 16 2 == 3) && shapeOkR rd sz) &&
  img.phdrs.all (fun p =>
    if p.type == NoCompiler.Deployment.ELF.Image.PT_LOAD then p.validLoad sz img.cls.bits
    else NoCompiler.Deployment.ELF.Image.metadataTypes.contains p.type && p.inBytes sz) &&
  (img.phdrs.filter (·.type == NoCompiler.Deployment.ELF.Image.PT_INTERP)).length ≤ 1 &&
  NoCompiler.Deployment.ELF.Image.pairwiseDisjoint img.loads &&
  (img.kind == .dyn && img.entry == 0 || img.loads.any (fun p => p.executable && p.inFile img.entry))

theorem shape_eq (b : ByteArray) : NoCompiler.Deployment.ELF.Image.shapeOk b = shapeOkR (NoCompiler.Deployment.ELF.Image.le b) b.size := rfl

theorem header_eq (b : ByteArray) : NoCompiler.Deployment.ELF.Image.headerOk b =
    ((NoCompiler.Deployment.ELF.Image.le b 16 2 == 2 || NoCompiler.Deployment.ELF.Image.le b 16 2 == 3) && shapeOkR (NoCompiler.Deployment.ELF.Image.le b) b.size) := by
  unfold NoCompiler.Deployment.ELF.Image.headerOk NoCompiler.Deployment.ELF.Image.typeOk
  rw [shape_eq]

theorem valid_eq (b : ByteArray) :
    NoCompiler.Deployment.ELF.Image.valid (NoCompiler.Deployment.ELF.Image.decode b) = validR (NoCompiler.Deployment.ELF.Image.le b) b.size (decodeR (NoCompiler.Deployment.ELF.Image.le b) b) := by
  unfold NoCompiler.Deployment.ELF.Image.valid validR
  rw [decode_eq, decodeR_bytes, header_eq]

def byteR (rd8 : Nat → Option UInt8) (img : NoCompiler.Deployment.ELF.Image.Image) (a : Nat) : Option UInt8 :=
  (img.segmentAt a).map fun p =>
    if a < p.vaddr + p.filesz then (rd8 (p.offset + (a - p.vaddr))).getD 0 else 0

def bindCheckR (rd8 : Nat → Option UInt8) (img : NoCompiler.Deployment.ELF.Image.Image) (cb : NoCompiler.Deployment.Binding.CodeBytes) : Bool :=
  (List.range cb.bytes.size).all fun i =>
    img.executable (cb.base + i) && byteR rd8 img (cb.base + i) == cb.bytes[i]?

theorem bindCheck_eq (img : NoCompiler.Deployment.ELF.Image.Image) (cb : NoCompiler.Deployment.Binding.CodeBytes) :
    NoCompiler.Deployment.Binding.bindCheck img cb = bindCheckR (fun i => img.bytes.data[i]?) img cb := by
  simp only [bindCheck, bindCheckR, byteR, Image.byte, NoCompiler.Deployment.ELF.byteAt_eq]

/-- `NoCompiler.Deployment.ELF.Image.le` on a file's bytes, reading through the tree. -/
def leT (d sz : Nat) (t : PTree d) (o : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ((if o < sz then getP d t o else none).getD 0).toNat + 256 * leT d sz t (o + 1) n

theorem le_tree (d sz : Nat) (t : PTree d) : ∀ n o, NoCompiler.Deployment.ELF.Image.le (treeBytes d sz t) o n = leT d sz t o n
  | 0, _ => rfl
  | n + 1, o => by
    simp only [NoCompiler.Deployment.ELF.Image.le, leT, NoCompiler.Deployment.ELF.byteAt_eq,
      treeBytes_get, le_tree d sz t n (o + 1)]

/-- Leaves `k ..` of `a` and `b` agree, except leaves in `[lo, hi)`. -/
def sameExcept : (d : Nat) → PTree d → PTree d → Nat → Nat → Nat → Bool
  | 0, a, b, k, lo, hi => decide (lo ≤ k ∧ k < hi) || Nat.beq a b
  | d + 1, a, b, k, lo, hi => sameExcept d a.1 b.1 k lo hi && sameExcept d a.2 b.2 (k + 2 ^ d) lo hi

/-- **Bytes outside the excepted leaves agree.** -/
theorem sameExcept_get : ∀ (d : Nat) (a b : PTree d) (k lo hi : Nat), sameExcept d a b k lo hi = true →
    ∀ i, i < 8 * 2 ^ d → (k + i / 8 < lo ∨ hi ≤ k + i / 8) → getP d a i = getP d b i
  | 0, a, b, k, lo, hi, h, i, hi', out => by
    have hk : i / 8 = 0 := by omega
    simp only [sameExcept, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · omega
    · have e : a = b := Nat.eq_of_beq_eq_true h
      subst e; rfl
  | d + 1, a, b, k, lo, hi, h, i, hi', out => by
    simp only [sameExcept, Bool.and_eq_true] at h
    simp only [getP]
    have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
    split
    · exact sameExcept_get d a.1 b.1 k lo hi h.1 i (by omega) out
    · refine sameExcept_get d a.2 b.2 (k + 2 ^ d) lo hi h.2 (i - 8 * 2 ^ d) (by omega) ?_
      have : (i - 8 * 2 ^ d) / 8 = i / 8 - 2 ^ d := by omega
      omega

end NoCompiler.Unzip.ElfRead
