import NoCompiler.Deployment.ELF.ImageZones

/-! Check large shared libraries without allocating two lists of every byte per segment. -/
namespace NoCompiler.Deployment.ELF.Image

/-- Check the zone only at bytes which differ. -/
def agreeBytes (Z : List (Nat × Nat)) (l r : Array UInt8) (i a : Nat) : Nat → Bool
  | 0 => true
  | n+1 => (l[i]? == r[i]? || inZ Z a) && agreeBytes Z l r (i+1) (a+1) n

theorem agreeBytes_eq (Z : List (Nat × Nat)) (l r : Array UInt8) (i a n : Nat) :
    agreeBytes Z l r i a n = agreeFromZ Z (l.toList.drop i) (r.toList.drop i) a n := by
  induction n generalizing i a with
  | zero => rfl
  | succ n ih =>
    simp only [agreeBytes, agreeFromZ, ih, List.head?_drop, Array.getElem?_toList,
      List.tail_drop, Bool.or_comm]

def Image.sameOutsideZFast (L R : Image) (Z : List (Nat × Nat)) (k : Option Nat) : Bool :=
  (L.bytes.data.extract 0 64).toList == (R.bytes.data.extract 0 64).toList &&
  L.entry == R.entry && phdrsOk L.phdrs R.phdrs Z k &&
  L.loads.all fun p => agreeBytes Z L.bytes.data R.bytes.data p.offset p.vaddr p.filesz

theorem Image.sameOutsideZFast_eq (L R : Image) (Z : List (Nat × Nat)) (k : Option Nat) :
    L.sameOutsideZFast R Z k = L.sameOutsideZ R Z k := by
  simp [Image.sameOutsideZFast, Image.sameOutsideZ, agreeBytes_eq, Array.toList_extract]

end NoCompiler.Deployment.ELF.Image
