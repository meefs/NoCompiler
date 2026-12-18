import NoCompiler.Deployment.Binding.Basic
import NoCompiler.ISA.Armv7EM.Model.Machine
open NoCompiler.Deployment.ELF.Image
open NoCompiler.ISA.Armv7EM

/-!
# Thumb-2 code-image binding (16-bit halfwords, 32-bit addresses) to an ELF image

`thumbBytes L c` is the ARMv7E-M code image `c` (halfwords, little-endian) as bytes at link-time
base `L`. Thumb-2 instructions are one or two halfwords; `Code.Loaded` is stated per halfword, so a
32-bit instruction is bound by its two halfwords (`NoCompiler.ISA.Armv7EM.Code.fetchRaw` reads both through `fetch16`).
Alignment is Thumb's: an even base (the Thumb bit of an ELF entry is the ISA's, not an address bit).
-/
namespace NoCompiler.Deployment.Binding

open NoCompiler.ISA.Armv7EM

/-- The halfwords of `c`, little-endian, at link-time base `L`. -/
def thumbBytes (L : Nat) (c : Code) : CodeBytes :=
  ⟨L, Array.ofFn (n := 2 * c.halfwords.size) fun k =>
    UInt8.ofNat ((c.halfwords[k.val / 2]?.getD 0).toNat / 256 ^ (k.val % 2))⟩

/-- The Thumb binding check: the bytes are the image's executable bytes, the base is even. -/
def thumbBind (img : Image) (L : Nat) (c : Code) : Bool :=
  !c.base.getLsbD 0 && bindCheck img (thumbBytes L c)

theorem fetch16_index {c : Code} {pc : Addr32} {hw : Halfword} (h : c.fetch16 pc = some hw) :
    ∃ i, i < c.halfwords.size ∧ pc = c.base + BitVec.ofNat 32 (2 * i) ∧
      c.halfwords[i]?.getD 0 = hw := by
  unfold NoCompiler.ISA.Armv7EM.Code.fetch16 at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · rename_i hm
      have hi : (pc - c.base).toNat / 2 < c.halfwords.size := by
        rcases Nat.lt_or_ge ((pc - c.base).toNat / 2) c.halfwords.size with h' | h'
        · exact h'
        · rw [Array.getElem?_eq_none h'] at h
          cases h
      refine ⟨_, hi, ?_, by rw [h]; rfl⟩
      have e : 2 * ((pc - c.base).toNat / 2) = (pc - c.base).toNat := by omega
      rw [e, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    · cases h

theorem addr32_eq (base : Nat) (i j : Nat) :
    BitVec.ofNat 32 base + BitVec.ofNat 32 (2 * i) + BitVec.ofNat 32 j =
      BitVec.ofNat 32 (base + (2 * i + j)) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc]

/-- The halfwords of `c` are in memory when its bytes are. -/
theorem thumbBytes_loaded {L lb : Nat} {c : Code} {m : Addr32 → Byte}
    (hin : InMem (thumbBytes L c) lb m) (hb : c.base = BitVec.ofNat 32 (lb + L)) : c.Loaded m := by
  intro pc hw fetch
  obtain ⟨i, hi, rfl, hw'⟩ := fetch16_index fetch
  have hv : (c.halfwords[i]?.getD 0).toNat < 256 ^ 2 := (c.halfwords[i]?.getD 0).isLt
  have read : Machine.readLE m (c.base + BitVec.ofNat 32 (2 * i)) 2 =
      (c.halfwords[i]?.getD 0).toNat := by
    apply readLE_unitBytes hv
    intro j hj
    have hk : 2 * i + j < (thumbBytes L c).bytes.size := by simp [thumbBytes]; omega
    have := hin _ hk
    simp only [thumbBytes, Array.getElem_ofFn] at this
    rw [hb, addr32_eq]
    rw [show (2 * i + j) / 2 = i by omega, show (2 * i + j) % 2 = j by omega] at this
    exact this
  unfold readHalf
  rw [read, ← hw']
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **Thumb-2 code-image binding.** -/
theorem thumbBind_loaded {img : Image} {L lb : Nat} {c : Code} {m : Addr32 → Byte}
    (ok : thumbBind img L c = true) (h : Holds img lb m) (hb : c.base = BitVec.ofNat 32 (lb + L)) :
    c.Loaded m ∧ c.base.getLsbD 0 = false := by
  simp only [thumbBind, Bool.and_eq_true, Bool.not_eq_true'] at ok
  exact ⟨thumbBytes_loaded (bindCheck_sound ok.2 h) hb, ok.1⟩

/-- Binding checks the bytes at the ELF virtual address once. A different
runtime base changes the fetch address, leaving those halfwords unchanged. -/
theorem thumbBind_rebase {img : Image} {L lb : Nat} {c dst : Code} {m : Addr32 → Byte}
    (ok : thumbBind img L c = true) (h : Holds img lb m)
    (same : dst.halfwords = c.halfwords)
    (base : dst.base = BitVec.ofNat 32 (lb + L)) (even : dst.base.getLsbD 0 = false) :
    dst.Loaded m := by
  have bytes : thumbBytes L dst = thumbBytes L c := by
    unfold thumbBytes
    rw [same]
  have bound : thumbBind img L dst = true := by
    simp only [thumbBind, Bool.and_eq_true] at ok ⊢
    exact ⟨by rw [even]; rfl, bytes.symm ▸ ok.2⟩
  exact (thumbBind_loaded bound h base).1

end NoCompiler.Deployment.Binding
