import Unzip.Elf

/-!
# Binding `.text`'s words to the two files

`rvBind` on a whole 256-word segment does not fit the kernel in 8 GB (each byte resolves the
image's segment through the decoded headers). Here the executable load segment of each file is
computed once (`loads`), and a segment's words are compared with the file's bytes directly
(`wordsOk`, a tree lookup a byte); `rvBind_of` turns that into upstream's `NoCompiler.Deployment.Binding.rvBind`.
Nothing here depends on the certificate: `Bind0`–`Bind9` import only this and the words (`W*`).
-/
namespace NoCompiler.Unzip.Prog
open NoCompiler NoCompiler.Deployment NoCompiler.Deployment.ELF.RV64 NoCompiler.Unzip.Elf

/-- The bytes of `words` (little-endian) are the file's at offset `off`. -/
def wordsOk (t : PTree 15) (off : Nat) (words : Array (BitVec 32)) : Bool :=
  (List.range (4 * words.size)).all fun i =>
    getP 15 t (off + i) == some (UInt8.ofNat ((words[i / 4]?.getD 0).toNat / 256 ^ (i % 4)))

/-- The executable load segment of both files: `.text .init .fini .plt`. -/
def textPh : NoCompiler.Deployment.ELF.Image.Phdr := ⟨1, 5, 0xb300, 0x21b300, 0x21b300, 0x191a0, 0x191a0⟩

/-- A file whose loads start with the read-only segment below `.text`, then `textPh`. -/
theorem text_byte {img : NoCompiler.Deployment.ELF.Image.Image} {t : PTree 15} {sz : Nat} {p0 : NoCompiler.Deployment.ELF.Image.Phdr} {rest : List NoCompiler.Deployment.ELF.Image.Phdr}
    (hl : img.loads = p0 :: textPh :: rest) (h0 : p0.vaddr + p0.memsz ≤ 0x21b300)
    (hd : (fun i => img.bytes.data[i]?) = fun i => if i < sz then getP 15 t i else none)
    (hsz : 0xb300 + 0x191a0 ≤ sz) {a : Nat} (lo : 0x21b300 ≤ a) (hi : a < 0x21b300 + 0x191a0) :
    img.executable a = true ∧ img.byte a = some ((getP 15 t (a - 0x210000)).getD 0) := by
  have hs : img.segmentAt a = some textPh := by
    unfold NoCompiler.Deployment.ELF.Image.Image.segmentAt
    rw [hl]
    have c0 : p0.contains a = false := by
      unfold NoCompiler.Deployment.ELF.Image.Phdr.contains; simp only [decide_eq_false_iff_not]; omega
    have c1 : textPh.contains a = true := by
      unfold NoCompiler.Deployment.ELF.Image.Phdr.contains textPh; simp only [decide_eq_true_eq]; omega
    simp [List.find?, c0, c1]
  refine ⟨by simp [NoCompiler.Deployment.ELF.Image.Image.executable, hs, textPh, NoCompiler.Deployment.ELF.Image.Phdr.executable], ?_⟩
  have e := congrFun hd (0xb300 + (a - 0x21b300))
  simp only [NoCompiler.Deployment.ELF.Image.Image.byte, hs, textPh, show a < 0x21b300 + 0x191a0 from hi, ↓reduceIte, NoCompiler.Deployment.ELF.byteAt_eq, e,
    show 0xb300 + (a - 0x21b300) < sz by omega, Option.map_some]
  rw [show 0xb300 + (a - 0x21b300) = a - 0x210000 by omega]

theorem rvBind_of {img : NoCompiler.Deployment.ELF.Image.Image} {t : PTree 15} {sz : Nat} {p0 : NoCompiler.Deployment.ELF.Image.Phdr} {rest : List NoCompiler.Deployment.ELF.Image.Phdr}
    (hl : img.loads = p0 :: textPh :: rest) (h0 : p0.vaddr + p0.memsz ≤ 0x21b300)
    (hd : (fun i => img.bytes.data[i]?) = fun i => if i < sz then getP 15 t i else none)
    (hsz : 0xb300 + 0x191a0 ≤ sz) (L : Nat) (words : Array (BitVec 32))
    (hr : 0x21b300 ≤ L ∧ L + 4 * words.size ≤ 0x21b300 + 0x191a0 ∧ L % 4 = 0)
    (ok : wordsOk t (L - 0x210000) words = true) :
    NoCompiler.Deployment.Binding.rvBind img L ⟨BitVec.ofNat 64 L, words⟩ = true := by
  unfold NoCompiler.Deployment.Binding.rvBind
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · show (BitVec.ofNat 64 L).toNat % 4 = 0
    rw [BitVec.toNat_ofNat]; omega
  · unfold NoCompiler.Deployment.Binding.bindCheck
    apply List.all_eq_true.mpr
    intro i hi
    have hi : i < 4 * words.size := by simpa [NoCompiler.Deployment.Binding.rvBytes] using hi
    have w := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
    simp only [beq_iff_eq] at w
    have ⟨ex, by_⟩ := text_byte hl h0 hd hsz (a := L + i) (by omega) (by omega)
    simp only [NoCompiler.Deployment.Binding.rvBytes, ex, by_, Bool.true_and, beq_iff_eq]
    rw [show L + i - 0x210000 = L - 0x210000 + i by omega, w]
    simp [hi]

theorem loadsL : Orig.image.loads = ⟨1, 4, 0, 0x200000, 0x200000, 0xb2cc, 0xb2cc⟩ :: textPh ::
    [⟨1, 6, 0x244a0, 0x2444a0, 0x2444a0, 0x388, 0x388⟩,
     ⟨1, 6, 0x24828, 0x254828, 0x254828, 0x298, 0xf27c0⟩] := by
  rw [Orig.image_eq]
  decide +kernel
theorem bytesL : (fun i => Orig.image.bytes.data[i]?) = fun i => if i < 178856 then getP 15 Orig.tree i else none := by
  have e : Orig.image.bytes = Orig.bytes := by
    unfold Orig.image
    rw [ElfRead.decode_eq, ElfRead.decodeR_bytes]
  rw [e]
  exact Orig.data_fun
theorem loadsR : Patched.image.loads = ⟨1, 4, 0, 0x200000, 0x200000, 0xb2cc, 0xb2cc⟩ :: textPh ::
    [⟨1, 6, 0x244a0, 0x2444a0, 0x2444a0, 0x388, 0x388⟩,
     ⟨1, 6, 0x24828, 0x254828, 0x254828, 0x298, 0xf27c0⟩] := by
  rw [Patched.image_eq]
  decide +kernel
theorem bytesR : (fun i => Patched.image.bytes.data[i]?) = fun i => if i < 178856 then getP 15 Patched.tree i else none := by
  have e : Patched.image.bytes = Patched.bytes := by
    unfold Patched.image
    rw [ElfRead.decode_eq, ElfRead.decodeR_bytes]
  rw [e]
  exact Patched.data_fun
theorem bindL (b : BitVec 64) (words : Array (BitVec 32))
    (hr : 0x21b300 ≤ b.toNat ∧ b.toNat + 4 * words.size ≤ 0x21b300 + 0x191a0 ∧ b.toNat % 4 = 0)
    (ok : wordsOk Orig.tree (b.toNat - 0x210000) words = true) :
    NoCompiler.Deployment.Binding.rvBind Orig.image b.toNat ⟨b, words⟩ = true := by
  have := rvBind_of loadsL (by decide) bytesL (by decide) b.toNat words hr ok
  simpa using this

theorem bindR (b : BitVec 64) (words : Array (BitVec 32))
    (hr : 0x21b300 ≤ b.toNat ∧ b.toNat + 4 * words.size ≤ 0x21b300 + 0x191a0 ∧ b.toNat % 4 = 0)
    (ok : wordsOk Patched.tree (b.toNat - 0x210000) words = true) :
    NoCompiler.Deployment.Binding.rvBind Patched.image b.toNat ⟨b, words⟩ = true := by
  have := rvBind_of loadsR (by decide) bytesR (by decide) b.toNat words hr ok
  simpa using this

end NoCompiler.Unzip.Prog
