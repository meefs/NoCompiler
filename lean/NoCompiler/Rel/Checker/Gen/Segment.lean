import NoCompiler.Rel.Checker.Gen.Sound

namespace NoCompiler.Rel.Gen

/-- A cutpoint obligation for every feasible symbolic endpoint. The client
    chooses an observation or invariant. No completed prefix is assumed. -/
def SegmentVC {Img DomT : Type} (M : Mach Img DomT) (ra : Nat) (ρ : Env)
    (outs : List (Side × Path)) (post : M.S → Prop) : Prop :=
  ∀ o ∈ outs, o.2.Holds ρ → ∀ u, Rep M ra ρ o.1 u → post u

/-- Consume one checked segment. The same rule handles seeded and empty
    paths, with or without summaries. Progress and the residual run come
    from the existing explorer soundness theorem. -/
theorem consumeSegment {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT}
    (sym : Sym M I) (K : Cfg Img DomT) (dom : K.inDom = I.inDom)
    (dec : DecSound K.dec) (ld : LdSound K.ldf) (calls : CallsOk M I.ra K)
    {ρ : Env} (ra : M.retOk (ρ.w I.ra)) (uf : ρ.u = M.uf)
    {fuel n : Nat} {σ : Side} {seed : Path} {s sf : M.S} {post : M.S → Prop}
    (ok : (explore I K fuel [] σ seed).isSome)
    (rep : Rep M I.ra ρ σ s) (holds : seed.Holds ρ) (live : σ.pc.isSome)
    (run : RunN (M := M) K.c K.D n s sf)
    (vc : SegmentVC M I.ra ρ ((explore I K fuel [] σ seed).getD []) post) :
    ∃ u m, post u ∧ Core.Steps (M.step K.c) (M.inD K.D) s u ∧ m < n ∧
      RunN (M := M) K.c K.D m u sf := by
  cases h : explore I K fuel [] σ seed with
  | none => simp [h] at ok
  | some outs =>
    rw [h] at vc
    obtain ⟨o, mem, path, u, m, repr, rest, progress, taken⟩ :=
      explore_sound sym K dom dec ld calls ra uf _ _ _ _ _ h s n rep holds live run
    exact ⟨u, m, vc o mem path u repr, taken, progress, rest⟩

end NoCompiler.Rel.Gen
