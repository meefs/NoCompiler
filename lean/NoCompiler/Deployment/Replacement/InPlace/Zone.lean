import NoCompiler.Deployment.Replacement.InPlace.Basic
import NoCompiler.Deployment.Replacement.OutOfPlace.Image
open NoCompiler.Deployment.ELF.Image

/-!
# In place over several regions

A file with several functions replaced in place differs from the original only in the union `Z`
of the replaced regions (`inZ`, `OutOfPlace/Image.lean`). Both checks below are the one-region
checks with `inRegion lo hi` replaced by `inZ Z`:

* `Elf.sameOutsideZ` (`ET_EXEC`, the Linux loader model): as `Elf.sameOutside`, the same page
  rules, segments, entry, program header table and file size, and the same file bytes behind every
  mapped page outside `Z`. `Elf.sameOutsideZ_sound`.
* `ET_DYN`: `Image.sameOutsideZ L R Z none` (the file images, all program headers the same).
  `Image.sameOutsideZ_inPlace` adds the equal program headers to `Image.sameOutsideZ_sound`.
-/
namespace NoCompiler.Deployment.Replacement.InPlace
open NoCompiler.Deployment.ELF NoCompiler.Machine

/-- The two Linux images agree outside the ranges `Z`: page rules, segments, entry, program
    headers, file size, and the file bytes behind every address of the mapped pages. -/
def _root_.NoCompiler.Deployment.ELF.Elf.sameOutsideZ (L R : Elf) (Z : List (Nat × Nat)) : Bool :=
  L.page.size == R.page.size && L.page.userLimit == R.page.userLimit &&
  L.segments.map Segment.key == R.segments.map Segment.key &&
  L.entry == R.entry && L.phdr == R.phdr && L.phnum == R.phnum &&
  L.bytes.size == R.bytes.size &&
  L.segments.all fun s =>
    agreeFromZ Z (L.bytes.data.toList.drop (s.fileBase L.page))
      (R.bytes.data.toList.drop (s.fileBase L.page)) (s.pageStart L.page)
      (s.pageEnd L.page - s.pageStart L.page)

theorem _root_.NoCompiler.Deployment.ELF.Elf.sameOutsideZ_layout {L R : Elf} {Z : List (Nat × Nat)}
    (ok : L.sameOutsideZ R Z = true) : L.page = R.page ∧ L.segments = R.segments := by
  simp only [Elf.sameOutsideZ, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, hu⟩, hseg⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := ok
  refine ⟨?_, Segment.map_key_inj hseg⟩
  cases hL : L.page
  cases hR : R.page
  rw [hL, hR] at hs hu
  simp_all

/-- **In place over `Z` (`ET_EXEC`)**: outside the ranges `Z` the two loaded images give the same
    byte and page permissions, and they have the same entry and program header table. -/
theorem _root_.NoCompiler.Deployment.ELF.Elf.sameOutsideZ_sound {L R : Elf} {Z : List (Nat × Nat)}
    (ok : L.sameOutsideZ R Z = true) :
    L.entry = R.entry ∧ L.phdr = R.phdr ∧ L.phnum = R.phnum ∧
    ∀ x : Word, inZ Z x.toNat = false →
      L.byte x = R.byte x ∧ L.readable x = R.readable x ∧ L.writable x = R.writable x ∧
        L.executable x = R.executable x := by
  obtain ⟨hpage, hsegs⟩ := Elf.sameOutsideZ_layout ok
  simp only [Elf.sameOutsideZ, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨_, he⟩, hp⟩, hn⟩, -⟩, hall⟩ := ok
  have hat : ∀ x, L.segmentAt x = R.segmentAt x := by
    intro x; simp only [Elf.segmentAt, hpage, hsegs]
  refine ⟨he, hp, hn, fun x hx => ⟨?_, ?_, ?_, ?_⟩⟩
  · cases hsx : L.segmentAt x with
    | none =>
      have hr : R.segmentAt x = none := (hat x) ▸ hsx
      simp only [Elf.byte, hsx, hr]
    | some s =>
      have hr : R.segmentAt x = some s := (hat x) ▸ hsx
      have hs' : s ∈ L.segments := List.mem_reverse.mp (List.mem_of_find?_eq_some hsx)
      have hc := List.find?_some hsx
      simp only [Segment.pagesContain, decide_eq_true_eq] at hc
      have k := agreeFromZ_sound (hall s hs') (x.toNat - s.pageStart L.page) (by omega)
      have ha : s.pageStart L.page + (x.toNat - s.pageStart L.page) = x.toNat := by omega
      rw [ha, hx] at k
      have hd : L.bytes.data[s.fileBase L.page + (x.toNat - s.pageStart L.page)]? =
          R.bytes.data[s.fileBase L.page + (x.toNat - s.pageStart L.page)]? := by
        rcases k with k | k
        · exact absurd k (by decide)
        · simpa [← Array.getElem?_toList, List.getElem?_drop] using k
      simp only [Elf.byte, hsx, hr, ← hpage, byteAt_eq]
      simp only [Segment.fileBase] at hd
      rw [hd]
  · simp only [Elf.readable, hat x]
  · simp only [Elf.writable, hat x]
  · simp only [Elf.executable, hat x]

end NoCompiler.Deployment.Replacement.InPlace
