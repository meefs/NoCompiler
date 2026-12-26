import NoCompiler.ISA.Armv7EM.Model.Spec
import NoCompiler.Typed.Language.Basic
import NoCompiler.Typed.Semantics.CapabilityW

/-
The 32-bit meaning ⟦σ⟧ of a typed signature (`NoCompiler.Typed.Sig`) on ARMv7E-M under AAPCS32.

Reuses `Logic.IExpr`, `Logic.Constr`, `NoCompiler.Typed.Cap`, `NoCompiler.Typed.Borrow`, `NoCompiler.Typed.Sig` directly, while
interpreting register values modulo `2^32` (`HasInt32`) and capabilities over 32-bit byte regions
(`Region32`, `base + len ≤ 2^32`, 4-byte word fields / 1-byte fields): `NoCompiler.Typed.CapW` at
`w = 32`, `k = 4`, the same definitions as RV64 and AArch64 at 64 bits.

Part of the trusted base of an ARMv7E-M typed proof.
-/
namespace NoCompiler.ISA.Armv7EM.Typed
open NoCompiler.Typed NoCompiler.Logic

/-- `w : int32(e)`: the 32-bit word equals `e` modulo `2^32`. -/
def HasInt32 (ι : Val) (w : Word32) (e : IExpr) : Prop :=
  (w.toNat : Int) % 2 ^ 32 = e.eval ι % 2 ^ 32

/-- Token meaning over 32-bit memory. -/
abbrev TokDef32 := NoCompiler.Typed.TokDefW 32
abbrev TokEnv32 := NoCompiler.Typed.TokEnvW 32
abbrev TokFp32 := NoCompiler.Typed.TokFpW 32

def regOfTyped (r : NoCompiler.Reg) : Reg4 :=
  ⟨r.val % 16, Nat.mod_lt _ (by decide)⟩

/-- Kept by name for `Sound/Main` (which unfolds it); `capValid32_eq` is `NoCompiler.Typed.CapW.valid 4`. -/
def capValid32 (T : TokEnv32) (ι : Val) (F : TokFp32) (m : Addr32 → Byte) (c : Cap) : Prop :=
  c.guard.holds ι →
    match c.kind with
    | .bytes b =>
      0 ≤ b.base.eval ι ∧ 0 ≤ b.len.eval ι ∧ b.base.eval ι + b.len.eval ι ≤ 2 ^ 32 ∧
        (∀ f ∈ b.fields, NoCompiler.Typed.CapW.fieldHolds 4 ι m b f) ∧
        (b.heap = true → (T NoCompiler.Typed.heapTok).unit (F NoCompiler.Typed.heapTok) (NoCompiler.Typed.CapW.bytesRegion 32 ι b))
    | .token t => (T t).inv (F t) m

theorem capValid32_eq (T : TokEnv32) (ι : Val) (F : TokFp32) (m : Addr32 → Byte) (c : Cap) :
    capValid32 T ι F m c = NoCompiler.Typed.CapW.valid 4 T ι F m c := rfl

namespace Sig32
variable (σ : NoCompiler.Typed.Sig)

def RegsHave (ι : Val) (s : State) (rs : List (NoCompiler.Reg × IExpr)) : Prop :=
  ∀ p ∈ rs, HasInt32 ι (s.reg (regOfTyped p.1)) p.2

def Pre (T : TokEnv32) (ι : Val) (F : TokFp32) (s : State) : Prop :=
  RegsHave ι s σ.inRegs ∧ σ.pre.holds ι ∧
    (∀ c ∈ σ.entryCaps, capValid32 T ι F s.mem c) ∧ NoCompiler.Typed.CapW.Separated ι F (σ.entryCaps) ∧
    (∀ c ∈ σ.entryCaps, ∀ x, NoCompiler.Typed.CapW.fp ι F c x → ¬ (Spec.stackRegion s σ.stack).mem x) ∧
    σ.stack ≤ (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat

def Post (T : TokEnv32) (ι : Val) (F : TokFp32) (s s' : State) : Prop :=
  ∃ ι' : Val, ∃ F' : TokFp32, (∀ x, x ∉ σ.outVars → ι' x = ι x) ∧
    RegsHave ι' s' σ.outRegs ∧ σ.post.holds ι' ∧
    (∀ c ∈ σ.exitCaps, capValid32 T ι' F' s'.mem c) ∧ NoCompiler.Typed.CapW.Separated ι' F' (σ.exitCaps) ∧
    (∀ c ∈ σ.fresh, ∀ x, NoCompiler.Typed.CapW.fp ι' F' c x → NoCompiler.Typed.SigW.pool σ ι F x) ∧
    (∀ r, (T NoCompiler.Typed.heapTok).unit (F NoCompiler.Typed.heapTok) r → (∀ x, r.mem x → ¬ NoCompiler.Typed.SigW.pool σ ι F x ∧
      ¬ (Spec.stackRegion s σ.stack).mem x) → (T NoCompiler.Typed.heapTok).unit (F' NoCompiler.Typed.heapTok) r)

def spec (T : TokEnv32) : Spec (Val × TokFp32) where
  pre a s := Pre σ T a.1 a.2 s
  post a s s' := Post σ T a.1 a.2 s s'
  reads a _ := NoCompiler.Typed.SigW.readRegions σ a.1 a.2
  writes a _ := NoCompiler.Typed.SigW.writeRegions σ a.1 a.2
  stack := σ.stack

end Sig32

/-- ⟦σ⟧, total, on ARMv7E-M under profile `prof`. -/
def Meets (prof : Profile) (c : Code) (D : Dom32) (entry : Addr32) (T : TokEnv32)
    (σ : NoCompiler.Typed.Sig) : Prop :=
  VerifiedImg prof c D entry (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec σ T)

/-- ⟦σ⟧ with memory frame (`VerifiedImgF`). -/
def MeetsF (prof : Profile) (c : Code) (D : Dom32) (entry : Addr32) (T : TokEnv32)
    (σ : NoCompiler.Typed.Sig) : Prop :=
  VerifiedImgF prof c D entry (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec σ T)

/-- ⟦σ⟧ with frame, without termination (`partial`). -/
def MeetsFP (prof : Profile) (c : Code) (D : Dom32) (entry : Addr32) (T : TokEnv32)
    (σ : NoCompiler.Typed.Sig) : Prop :=
  VerifiedImgFP prof c D entry (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec σ T)

def MeetsFA (prof : Profile) (c : Code) (D : Dom32) (entry : Addr32) (T : TokEnv32)
    (σ : NoCompiler.Typed.Sig) : Prop :=
  if σ.isPartial then MeetsFP prof c D entry T σ else MeetsF prof c D entry T σ

theorem MeetsF.meets {prof c D entry T σ} (h : MeetsF prof c D entry T σ) :
    Meets prof c D entry T σ := VerifiedImgF.verified h

theorem MeetsF.partial {prof c D entry T σ} (h : MeetsF prof c D entry T σ) :
    MeetsFP prof c D entry T σ := VerifiedImgF.partial h

theorem MeetsF.toA {prof c D entry T σ} (h : MeetsF prof c D entry T σ) :
    MeetsFA prof c D entry T σ := by
  unfold MeetsFA; split
  · exact h.partial
  · exact h

theorem MeetsFA.total {prof c D entry T σ} (h : MeetsFA prof c D entry T σ)
    (hp : σ.isPartial = false) : MeetsF prof c D entry T σ := by
  unfold MeetsFA at h; simpa only [hp, Bool.false_eq_true, ↓reduceIte] using h

theorem MeetsFA.partial {prof c D entry T σ} (h : MeetsFA prof c D entry T σ) :
    MeetsFP prof c D entry T σ := by
  unfold MeetsFA at h; split at h
  · exact h
  · exact h.partial

end NoCompiler.ISA.Armv7EM.Typed
