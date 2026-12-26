import NoCompiler.Logic.Integer.Operations
import NoCompiler.ISA.Armv7EM.Typed.Api

/-!
# Residual obligations on ARMv7E-M, and the check by parts

The queries `qs` are proved outside the checker and become lemmas of the function (`Fn.lemmas`):
facts of every point (`Lemma.fact`, in `NoCompiler.ISA.Armv7EM.Typed.Fn.baseFacts`) that the entailment uses by `byImp`.
`Fn.check_sound*_assuming` hold for every proof of the queries, so the check is evaluated
before they are proved (`nocompiler_safe … assuming qs`).

`Fn.check_of_parts_n`: `Fn.check` from the structure and entry check and one check per point
(as RV64's and AArch64's), for the tactics' per-point kernel checks.
-/
namespace NoCompiler.ISA.Armv7EM.Typed
open NoCompiler.Typed (Lemma)
open NoCompiler.Logic (Query)

/-- `f` with the lemmas `ls`. Signature, entry, offsets, callees and record are `f`'s. -/
def Fn.assuming (f : Fn) (ls : List Lemma) : Fn := { f with lemmas := f.lemmas ++ ls }

/-- The entry check of `Fn.check`: the entry type is a subtype of the record's at point 0. -/
def Fn.entryOk (f : Fn) : Bool :=
  match f.tyAt 0 with
  | some S0 => f.sub (f.entryTy) S0 (f.inferSubst (f.entryTy) S0)
  | none => false

/-- `check` from its parts, each its own (smaller) kernel computation, with the size given as
    a literal. -/
theorem Fn.check_of_parts_n (prof : Profile) (f : Fn) (c : Code) {n : Nat} (hn : f.size = n)
    (hs : (f.structOk && f.entryOk) = true)
    (hi : (List.range n).all (f.instrOk prof c) = true) : f.check prof c = true := by
  subst hn
  unfold Fn.check
  simp only [Bool.and_eq_true] at hs ⊢
  exact ⟨⟨hs.1, hs.2⟩, hi⟩

/-- `Fn.check_sound` (a leaf, `Meets`) with residual obligations. -/
theorem Fn.check_sound_assuming {prof : Profile} (f : Fn) (c : Code) (T : TokEnv32)
    (qs : List Query)
    (h : ∀ hv : Query.AllValid qs, (f.assuming (Lemma.ofValid qs hv)).check prof c = true)
    (hv : Query.AllValid qs) (hn : f.callees = []) (hf : f.sig.isPartial = false := by rfl) :
    Meets prof c [(f.entry, f.byteSize)] f.entry T f.sig :=
  Fn.check_sound (f.assuming (Lemma.ofValid qs hv)) c T (h hv) hn hf

/-- `Fn.check_soundF` (a leaf, `MeetsF` = `ISA.Armv7EM.Typed.MeetsTotal`) with residual
    obligations. -/
theorem Fn.check_soundF_assuming {prof : Profile} (f : Fn) (c : Code) (T : TokEnv32)
    (qs : List Query)
    (h : ∀ hv : Query.AllValid qs, (f.assuming (Lemma.ofValid qs hv)).check prof c = true)
    (hv : Query.AllValid qs) (hn : f.callees = []) (hf : f.sig.isPartial = false := by rfl) :
    MeetsF prof c [(f.entry, f.byteSize)] f.entry T f.sig :=
  Fn.check_soundF (f.assuming (Lemma.ofValid qs hv)) c T (h hv) hn hf

/-- `Fn.check_soundIn` (with callees, `MeetsF`) with residual obligations. -/
theorem Fn.check_soundIn_assuming {prof : Profile} (f : Fn) (c : Code) (T : TokEnv32)
    (qs : List Query)
    (h : ∀ hv : Query.AllValid qs, (f.assuming (Lemma.ofValid qs hv)).check prof c = true)
    (hv : Query.AllValid qs) {D : Dom32} (hD : Machine.Dom.sub [(f.entry, f.byteSize)] D)
    (hcall : f.CalleesOk prof c D T) (hf : f.sig.isPartial = false := by rfl) :
    MeetsF prof c D f.entry T f.sig :=
  Fn.check_soundIn (f.assuming (Lemma.ofValid qs hv)) c T hD hcall (h hv) hf

end NoCompiler.ISA.Armv7EM.Typed
