import Stage2
import NoCompiler.Deployment.ELF.FilePath
import Std.Tactic.BVDecide

/- Non-vacuity regression for the same-address fixture. This only
   instantiates the imported checker theorem. No instruction is simulated here. -/
namespace DotWitness

open NoCompiler.ISA.Armv7EM NoCompiler.ISA.Armv7EM.Typed
open NoCompiler.ISA.Armv7EM.Rel NoCompiler.Logic NoCompiler.Deployment.Binding
open NoCompiler.Deployment.Binding.ThumbCanonical

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

def placement : Nat := 0x8000878
def base : Addr32 := BitVec.ofNat 32 placement
def leftCode : Code := ⟨base, RelCheck.codeL.halfwords⟩
def rightCode : Code := ⟨base, RelCheck.codeR.halfwords⟩

def data (x : Addr32) : Byte :=
  if 0x30000 ≤ x.toNat ∧ x.toNat < 0x3000a then
    BitVec.ofNat 8 ((x.toNat - 0x30000 + 1) % 2)
  else if 0x30100 ≤ x.toNat ∧ x.toNat < 0x3010a then
    BitVec.ofNat 8 (2 * ((x.toNat - 0x30100 + 1) % 2))
  else 0

open NoCompiler.Deployment.ELF.Image
def parsedL := NoCompiler.Deployment.ELF.Image.parse (elf_file @LEFT@)
def parsedR := NoCompiler.Deployment.ELF.Image.parse (elf_file @RIGHT@)
theorem parseLeft : parsedL.isSome = true := by native_decide
def imgL := parsedL.get parseLeft
theorem parseRight : parsedR.isSome = true := by native_decide
def imgR := parsedR.get parseRight

def image (img : Image) (x : Addr32) : Byte :=
  if img.executable x.toNat then ((img.byte x.toNat).getD 0).toBitVec else data x

def bounded (img : Image) := img.loads.all fun p =>
  !p.executable || decide (0x8000000 ≤ p.vaddr ∧ p.vaddr + p.memsz ≤ 2^32)

private theorem execRange {img : Image} (ok : bounded img = true)
    {a : Nat} (h : img.executable a = true) : 0x8000000 ≤ a ∧ a < 2^32 := by
  unfold Image.executable Image.segmentAt at h
  cases he : img.loads.find? (·.contains a) with
  | none => simp [he] at h
  | some p =>
    simp [he] at h
    have bound := List.all_eq_true.mp ok p (List.mem_of_find?_eq_some he)
    have inside := List.find?_some he
    simp [h] at bound
    simp [Phdr.contains] at inside
    omega

private theorem holdsImage {img : Image} (ok : bounded img = true) :
    Holds img 0 (image img) := by
  intro a b ex byte
  simp [image, Nat.mod_eq_of_lt (execRange ok ex).2, ex, byte]

theorem boundsL : bounded imgL = true := by native_decide
theorem boundsR : bounded imgR = true := by native_decide

def regs (r : Reg4) : Word32 :=
  match r.val with
  | 0 => 0x30000
  | 1 => 0x30100
  | 2 => 5
  | 3 => 0x30200
  | 13 => 0x40000
  | 14 => 0x50001
  | _ => 0

def initial : State :=
  ⟨regs, RelCheck.eL, false, false, false, false, false, 0, image imgL, false⟩

def values : Val := fun
  | 0 => 0x30000
  | 1 => 0x30100
  | 2 => 5
  | 3 => 0x30200
  | _ => 0

def tok : TokEnv32 := fun _ => ⟨fun _ _ => True, fun _ _ _ _ _ => trivial, fun _ _ => False⟩
def footprints : TokFp32 := fun _ => []
def args : Val × TokFp32 := (values, footprints)

abbrev leftSpec := Sig32.spec RelCheck.fnL.sig tok
abbrev rightSpec := Sig32.spec RelCheck.fnR.sig tok

theorem leftLoaded : leftCode.Loaded initial.mem :=
  (thumbBind_loaded (L := placement) (c := leftCode) (by native_decide) (holdsImage boundsL) rfl).1
theorem rightLoaded : rightCode.Loaded (image imgR) :=
  (thumbBind_loaded (L := placement) (c := rightCode) (by native_decide) (holdsImage boundsR) rfl).1

-- The result points at an 8-byte capability. A larger span or a bound
-- on an unrelated argument must not be inferred from it.
example : entryBound RelCheck.fnL.sig (.bnot (.br .bltu (.lit 0xfffffff8) (.var 3))) = true := by decide
example : entryBound RelCheck.fnL.sig (.bnot (.br .bltu (.lit 0xfffffff7) (.var 3))) = false := by decide
example : entryBound RelCheck.fnL.sig (.bnot (.br .bltu (.lit 0xfffffff8) (.var 2))) = false := by decide

theorem originalPre : leftSpec.pre args initial := by
  change Sig32.Pre RelCheck.fnL.sig tok values footprints initial
  constructor
  · intro p hp
    simp [RelCheck.fnL, NoCompiler.ISA.Armv7EM.Export.left_annotations_L.fn_arm_dot_prod_q15,
      NoCompiler.ISA.Armv7EM.Export.left_annotations_L.sig_arm_dot_prod_q15] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> rfl
  · constructor
    · rfl
    · constructor
      · intro c hc
        simp [RelCheck.fnL, NoCompiler.ISA.Armv7EM.Export.left_annotations_L.fn_arm_dot_prod_q15,
          NoCompiler.ISA.Armv7EM.Export.left_annotations_L.sig_arm_dot_prod_q15,
          NoCompiler.Typed.Sig.entryCaps] at hc
        rcases hc with rfl | rfl | rfl <;>
          simp [capValid32, Constr.holds, Constr.eval, values, IExpr.eval]
      · constructor
        · unfold NoCompiler.Typed.CapW.Separated
          intro i j hi hj hne hex x hx
          have hi' : i < 3 := hi
          have hj' : j < 3 := hj
          have hoi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          have hoj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases hoi with rfl | rfl | rfl <;> rcases hoj with rfl | rfl | rfl <;>
            try contradiction
          all_goals
            simp [RelCheck.fnL, NoCompiler.ISA.Armv7EM.Export.left_annotations_L.fn_arm_dot_prod_q15,
              NoCompiler.ISA.Armv7EM.Export.left_annotations_L.sig_arm_dot_prod_q15,
              NoCompiler.Typed.Sig.entryCaps, NoCompiler.Typed.CapW.fp, NoCompiler.Typed.CapW.regions,
              NoCompiler.Typed.CapW.bytesRegion, NoCompiler.Typed.Cap.exclusive,
              Constr.eval, IExpr.eval, values] at hex hx ⊢
            intro bad
            simp [NoCompiler.Machine.Region.mem, NoCompiler.Machine.Region.ofInt,
              BitVec.toNat_sub] at hx bad
            omega
        · constructor
          · have stackPos : Spec.stackRegion initial RelCheck.fnL.sig.stack = ⟨0x3fff0, 16⟩ := rfl
            rw [stackPos]
            intro c hc x hx
            simp [RelCheck.fnL, NoCompiler.ISA.Armv7EM.Export.left_annotations_L.fn_arm_dot_prod_q15,
              NoCompiler.ISA.Armv7EM.Export.left_annotations_L.sig_arm_dot_prod_q15,
              NoCompiler.Typed.Sig.entryCaps] at hc
            rcases hc with rfl | rfl | rfl <;>
              simp [NoCompiler.Typed.CapW.fp, NoCompiler.Typed.CapW.regions,
                NoCompiler.Typed.CapW.bytesRegion, Constr.eval, IExpr.eval, values,
                NoCompiler.Machine.Region.mem, NoCompiler.Machine.Region.ofInt,
                BitVec.toNat_sub] at hx ⊢ <;>
              omega
          · decide

theorem leftEntry : Entry RelCheck.DL RelCheck.eL initial := by
  constructor <;> decide

theorem rightEntry : Entry RelCheck.DR RelCheck.eR (initial.setPc RelCheck.eR) := by
  constructor <;> decide


def allowed : Perm32 :=
  { rd := [⟨0x30000, 10⟩, ⟨0x30100, 10⟩], wr := [⟨0x30200, 8⟩, ⟨0x3fff0, 16⟩] }

private theorem leftPerm : leftSpec.perm args initial = allowed := rfl
private theorem rightPerm : rightSpec.perm args (initial.setPc RelCheck.eR) = allowed := rfl

private theorem unreadableText (x : Addr32)
    (hx : 0x8000000 ≤ x.toNat) : ¬ allowed.readable x := by
  intro h
  simp [allowed, NoCompiler.Machine.Perm.readable, NoCompiler.Machine.Region.mem,
    BitVec.toNat_sub] at h hx
  rcases h with h | h | h | h <;> omega

theorem compatible : AgreeOnInputs (leftSpec.perm args initial)
    (rightSpec.perm args (initial.setPc RelCheck.eR)) initial.mem (image imgR) := by
  intro x h
  have high : 0x8000000 ≤ x.toNat := by
    by_cases l : imgL.executable x.toNat = true
    · exact (execRange boundsL l).1
    by_cases r : imgR.executable x.toNat = true
    · exact (execRange boundsR r).1
    exact False.elim (h (by change image imgL x = image imgR x; simp [image, l, r]))
  rw [leftPerm, rightPerm]
  exact ⟨unreadableText x high, unreadableText x high⟩

private theorem protectAt (c : Code) (hc : c.base = 0 ∨ c.base = base)
    (hs : c.halfwords.size = 54) : Protected c allowed := by
  intro x h hx
  simp [allowed, NoCompiler.Machine.Perm.writable, NoCompiler.Machine.Region.mem,
    BitVec.toNat_sub] at h
  change (x - c.base).toNat < 2 * c.halfwords.size at hx
  rw [hs] at hx
  rcases hc with hc | hc <;> rw [hc] at hx <;>
    simp [base, placement, BitVec.toNat_sub] at hx <;>
    rcases h with h | h <;> omega

theorem leftProtected : Protected leftCode (leftSpec.perm args initial) := by
  rw [leftPerm]; exact protectAt _ (Or.inr rfl) (by decide)

theorem rightProtected : Protected rightCode (rightSpec.perm args (initial.setPc RelCheck.eR)) := by
  rw [rightPerm]; exact protectAt _ (Or.inr rfl) (by decide)

theorem leftPlacedEntry : Entry (dom base leftCode.halfwords) base (shiftPc base initial) := by
  constructor <;> decide

theorem rightPlacedEntry : Entry (dom base rightCode.halfwords) base
    (shiftPc base (initial.setPc RelCheck.eR)) := by
  constructor <;> decide

theorem differentText : initial.mem (base + 12) ≠ image imgR (base + 12) := by native_decide

theorem nonzeroInput : initial.reg .r2 = 5 ∧
    readHalf initial.mem 0x30000 = 1 ∧ readHalf initial.mem 0x30100 = 2 := by native_decide

/-- Instantiate the audited theorem with nonzero data and distinct code at one address. -/
theorem checked :
    Holds imgL 0 initial.mem ∧ Holds imgR 0 (image imgR) ∧
    ((List.range 512).any fun i => decide (108 ≤ i ∧
      initial.mem (base + BitVec.ofNat 32 i) ≠ image imgR (base + BitVec.ofNat 32 i))) = true ∧
    (initial.reg .r2 = 5 ∧ readHalf initial.mem 0x30000 = 1 ∧ readHalf initial.mem 0x30100 = 2) ∧
    initial.mem (base + 12) ≠ image imgR (base + 12) ∧
    leftSpec.pre args initial ∧
    AgreeOnInputs (leftSpec.perm args initial) (rightSpec.perm args (initial.setPc RelCheck.eR))
      initial.mem (image imgR) ∧
    leftCode.Loaded initial.mem ∧ rightCode.Loaded (image imgR) ∧
    Protected leftCode (leftSpec.perm args initial) ∧
    Protected rightCode (rightSpec.perm args (initial.setPc RelCheck.eR)) ∧
    Entry (dom base leftCode.halfwords) base (shiftPc base initial) ∧
    Entry (dom base rightCode.halfwords) base (shiftPc base (initial.setPc RelCheck.eR)) ∧
    NoCompiler.Core.TotalRefine (HwStep RelCheck.prof) (HwStep RelCheck.prof)
      (InD (dom base leftCode.halfwords)) (InD (dom base rightCode.halfwords))
      ((obsOf RelCheck.cert).framedData (leftSpec.perm args initial)
        (rightSpec.perm args (initial.setPc RelCheck.eR)) initial.mem (image imgR) initial)
      (shiftPc base initial) ((shiftPc base (initial.setPc RelCheck.eR)).setMem (image imgR)) := by
  refine ⟨holdsImage boundsL, holdsImage boundsR, by native_decide, nonzeroInput, differentText, originalPre, compatible, leftLoaded, rightLoaded,
    leftProtected, rightProtected, leftPlacedEntry, rightPlacedEntry, ?_⟩
  have hl : Protected RelCheck.codeL (leftSpec.perm args initial) := by
    rw [leftPerm]; exact protectAt _ (Or.inl rfl) (by decide)
  have hr : Protected RelCheck.codeR (rightSpec.perm args (initial.setPc RelCheck.eR)) := by
    rw [rightPerm]; exact protectAt _ (Or.inl rfl) (by decide)
  have placed := RelCheck.placed_refinement tok args initial leftEntry rightEntry originalPre
    hl hr base base (by decide) (by decide) leftProtected rightProtected
    leftPlacedEntry.retOutside rightPlacedEntry.retOutside
  exact placed.2.2.2 (image imgR) compatible leftLoaded rightLoaded

end DotWitness
