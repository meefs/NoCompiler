import NoCompiler.Deployment.ELF.Image
open NoCompiler.Deployment.ELF.Image

/-!
# Out-of-place replacement (L2) on parsed ELF images, `ET_DYN` included

A candidate placed out of place changes the file in a set `Z` of link-time address ranges (the
entry jump, the placed code; for a new segment also the 56 bytes of the program header turned
into a `PT_LOAD`) and, for a new segment, one program header: the file's `PT_NOTE` (index `k`)
becomes a `PT_LOAD` whose memory image lies inside `Z`, its bytes appended to the file.

`Image.sameOutsideZ L R Z k` checks, on the file images:

* the same ELF header (its first 64 bytes) and entry,
* the same program headers, but for `k`: `L`'s header `k` is a `PT_NOTE`, `R`'s is a `PT_LOAD`
  inside `Z` (`k = none`: all program headers the same),
* the same file byte behind every link-time address of every `PT_LOAD` of `L` outside `Z`.

`Image.sameOutsideZ_sound`: outside `Z` the two images give the same byte and the same
permissions at every link-time address. A note maps no memory, so outside `Z` the two files map the
same segments. What the dynamic loader does with the new `PT_LOAD` (the same load bias as every
other segment) is the binding's `Holds` hypothesis, as for in-place replacement.
-/
namespace NoCompiler.Deployment.ELF.Image

/-- `a` is in one of the ranges `[lo, hi)` of `Z`. -/
def inZ (Z : List (Nat × Nat)) (a : Nat) : Bool := Z.any fun r => decide (r.1 ≤ a ∧ a < r.2)

/-- `l` and `r` agree at each of their first `n` positions whose address (`a` onward) is outside
    `Z`. -/
def agreeFromZ (Z : List (Nat × Nat)) : List UInt8 → List UInt8 → Nat → Nat → Bool
  | _, _, _, 0 => true
  | l, r, a, n+1 => (inZ Z a || l.head? == r.head?) && agreeFromZ Z l.tail r.tail (a+1) n

theorem agreeFromZ_sound {Z : List (Nat × Nat)} : ∀ {n : Nat} {l r : List UInt8} {a : Nat},
    agreeFromZ Z l r a n = true → ∀ k, k < n → inZ Z (a+k) = true ∨ l[k]? = r[k]?
  | 0, _, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n+1, l, r, a, h, k, hk => by
    simp only [agreeFromZ, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    cases k with
    | zero =>
      rcases h.1 with h1 | h1
      · exact .inl (by simpa using h1)
      · right; cases l <;> cases r <;> simp_all
    | succ k =>
      rcases agreeFromZ_sound h.2 k (by omega) with h2 | h2
      · exact .inl (by rw [show a + (k+1) = a + 1 + k by omega]; exact h2)
      · right; cases l <;> cases r <;> simp_all

/-- The memory image `[vaddr, vaddr + memsz)` of `q` is inside one range of `Z`. -/
def Phdr.insideZ (q : Phdr) (Z : List (Nat × Nat)) : Bool :=
  Z.any fun r => decide (r.1 ≤ q.vaddr ∧ q.vaddr + q.memsz ≤ r.2)

/-- The program headers are the same, but for `k`: a `PT_NOTE` in `L`, a `PT_LOAD` inside `Z`
    in `R`. -/
def phdrsOk (L R : List Phdr) (Z : List (Nat × Nat)) : Option Nat → Bool
  | none => L == R
  | some k =>
    match L[k]?, R[k]? with
    | some p, some q => p.type == 4 && q.type == PT_LOAD && q.insideZ Z && R == L.set k q
    | _, _ => false

def Image.sameOutsideZ (L R : Image) (Z : List (Nat × Nat)) (k : Option Nat) : Bool :=
  L.bytes.data.toList.take 64 == R.bytes.data.toList.take 64 &&
  L.entry == R.entry && phdrsOk L.phdrs R.phdrs Z k &&
  L.loads.all fun p =>
    agreeFromZ Z (L.bytes.data.toList.drop p.offset) (R.bytes.data.toList.drop p.offset)
      p.vaddr p.filesz

private theorem find_set {α} {g : α → Bool} {q : α} (hq : g q = false) :
    ∀ {l : List α} {k : Nat}, (∀ x, l[k]? = some x → g x = false) → (l.set k q).find? g = l.find? g
  | [], _, _ => rfl
  | x :: xs, 0, hk => by
    have hx : g x = false := hk x rfl
    simp [hx, hq]
  | x :: xs, k+1, hk => by
    simp only [List.set_cons_succ, List.find?_cons]
    rw [find_set hq (l := xs) (k := k) (fun y hy => hk y (by simpa using hy))]

private theorem insideZ_not {q : Phdr} {Z : List (Nat × Nat)} {a : Nat} (hq : q.insideZ Z = true)
    (ha : inZ Z a = false) : q.contains a = false := by
  simp only [Phdr.insideZ, List.any_eq_true, decide_eq_true_eq] at hq
  obtain ⟨r, hr, h1, h2⟩ := hq
  simp only [inZ, List.any_eq_false, decide_eq_true_eq, not_and, Nat.not_lt] at ha
  have := ha r hr
  simp only [Phdr.contains, decide_eq_false_iff_not, not_and, Nat.not_lt]
  intro h; have := this (by omega); omega

/-- Outside `Z`, the two images map `a` by the same program header. -/
theorem phdrsOk_segmentAt {L R : Image} {Z : List (Nat × Nat)} {k : Option Nat}
    (ok : phdrsOk L.phdrs R.phdrs Z k = true) {a : Nat} (ha : inZ Z a = false) :
    R.segmentAt a = L.segmentAt a := by
  cases k with
  | none =>
    simp only [phdrsOk, beq_iff_eq] at ok
    simp only [Image.segmentAt, Image.loads, ok]
  | some k =>
    simp only [phdrsOk] at ok
    split at ok
    · rename_i p q hp hq
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨⟨⟨hpt, _⟩, hin⟩, hR⟩ := ok
      simp only [Image.segmentAt, Image.loads, List.find?_filter, hR]
      apply find_set
      · simp [insideZ_not hin ha]
      · intro x hx
        rw [hp] at hx; cases hx
        simp [hpt, PT_LOAD]
    · cases ok

theorem Image.sameOutsideZ_sound {L R : Image} {Z : List (Nat × Nat)} {k : Option Nat}
    (ok : L.sameOutsideZ R Z k = true) :
    L.entry = R.entry ∧
    ∀ a : Nat, inZ Z a = false →
      L.byte a = R.byte a ∧ L.readable a = R.readable a ∧ L.writable a = R.writable a ∧
        L.executable a = R.executable a := by
  simp only [Image.sameOutsideZ, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨-, he⟩, hp⟩, hall⟩ := ok
  refine ⟨he, fun a ha => ?_⟩
  have hat : R.segmentAt a = L.segmentAt a := phdrsOk_segmentAt hp ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases hs : L.segmentAt a with
    | none =>
      have hr : R.segmentAt a = none := hat ▸ hs
      simp only [Image.byte, hs, hr, Option.map_none]
    | some p =>
      have hr : R.segmentAt a = some p := hat ▸ hs
      have hmem : p ∈ L.loads := List.mem_of_find?_eq_some hs
      have hc := List.find?_some hs
      simp only [Phdr.contains, decide_eq_true_eq] at hc
      simp only [Image.byte, hs, hr, Option.map_some]
      by_cases hf : a < p.vaddr + p.filesz
      · simp only [hf, ↓reduceIte]
        have k := agreeFromZ_sound (hall p hmem) (a - p.vaddr) (by omega)
        have hx : p.vaddr + (a - p.vaddr) = a := by omega
        rw [hx, ha] at k
        rcases k with k | k
        · exact absurd k (by decide)
        · have hd : L.bytes.data[p.offset + (a - p.vaddr)]? = R.bytes.data[p.offset + (a - p.vaddr)]? := by
            simpa [← Array.getElem?_toList, List.getElem?_drop] using k
          rw [byteAt_eq, byteAt_eq, hd]
      · simp only [hf, ↓reduceIte]
  · simp only [Image.readable, hat]
  · simp only [Image.writable, hat]
  · simp only [Image.executable, hat]

/-- **In place over `Z` (`ET_DYN`, the file images)**: outside the ranges `Z` the two images give
    the same byte and permissions at every link-time address, and they have the same entry and
    program headers. -/
theorem Image.sameOutsideZ_inPlace {L R : Image}
    {Z : List (Nat × Nat)} (ok : L.sameOutsideZ R Z none = true) :
    L.entry = R.entry ∧ L.phdrs = R.phdrs ∧
    ∀ a : Nat, inZ Z a = false →
      L.byte a = R.byte a ∧ L.readable a = R.readable a ∧ L.writable a = R.writable a ∧
        L.executable a = R.executable a := by
  obtain ⟨he, hb⟩ := Image.sameOutsideZ_sound ok
  have hp : L.phdrs = R.phdrs := by
    simp only [Image.sameOutsideZ, Bool.and_eq_true, phdrsOk, beq_iff_eq] at ok
    exact ok.1.2
  exact ⟨he, hp, hb⟩

end NoCompiler.Deployment.ELF.Image
