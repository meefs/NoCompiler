import NoCompiler.ISA.AArch64.Rel.Leaf
import NoCompiler.ISA.AArch64.Rel.Approx
import NoCompiler.ISA.AArch64.Rel.ApproxSig

namespace NoCompiler.ISA.AArch64.Rel.Approx
open NoCompiler.Rel NoCompiler.Rel.Approx
/-- Finite byte enumeration for a concrete signature witness. The index is
the modular distance from the base, so this also covers wrapped regions. -/
def allBytes (rs : List (Machine.Region 64)) (p : Word → Bool) : Bool :=
  rs.all fun r => (List.range r.size).all fun n => p (r.base + BitVec.ofNat 64 n)

theorem allBytes_sound {rs : List (Machine.Region 64)} {p : Word → Bool}
    (ok : allBytes rs p = true) (x : Word) (hx : ∃ r ∈ rs, r.mem x) : p x = true := by
  obtain ⟨r, hr, hx⟩ := hx
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok r hr) _ (List.mem_range.mpr hx)
  rw [show r.base + BitVec.ofNat 64 (x - r.base).toNat = x by bv_omega] at h; exact h

theorem mappedAt (P : Perm) (m : Arm64.Memory)
    (a : allBytes (P.rd ++ P.wr) (fun x => m.canRead x 1) = true)
    (b : allBytes P.wr (fun x => m.canWrite x 1) = true) : Mapped P m :=
  ⟨allBytes_sound a, allBytes_sound b⟩

theorem protectedAt (c : Code) (P : Perm)
    (h : allBytes P.wr (fun x => decide (4 * c.words.size ≤ (x - c.base).toNat)) = true) :
    ISA.AArch64.Protected c P := fun x hx => Nat.not_lt.mpr (of_decide_eq_true (allBytes_sound h x hx))

def misses (rs : List (Machine.Region 64)) (x : Word) : Bool :=
  rs.all fun r => decide (r.size ≤ (x - r.base).toNat)

theorem misses_sound {rs : List (Machine.Region 64)} {x : Word}
    (h : misses rs x = true) : ¬ ∃ r ∈ rs, r.mem x := by
  rintro ⟨r, hr, inside⟩
  exact Nat.not_lt.mpr (of_decide_eq_true (List.all_eq_true.mp h r hr)) inside

theorem separateCaps (v : Logic.Val) (F : Typed.TokFp) (cs : List Typed.Cap)
    (h : cs.zipIdx.all (fun i => cs.zipIdx.all fun j =>
        i.2 == j.2 || !i.1.exclusive ||
          allBytes (i.1.regions v F) (misses (j.1.regions v F))) = true) :
    Typed.Separated v F cs := by
  intro i j hi hj ne ex x hx
  have pair := List.all_eq_true.mp (List.all_eq_true.mp h _ (List.getElem_mem (l := cs.zipIdx) (n := i) (by simpa))) _
    (List.getElem_mem (l := cs.zipIdx) (n := j) (by simpa))
  simp [List.getElem_zipIdx, ne, ex] at pair
  exact misses_sound (allBytes_sound pair x hx)

theorem awayStack (v : Logic.Val) (F : Typed.TokFp) (cs : List Typed.Cap) (r : Machine.Region 64)
    (h : cs.all (fun c => allBytes (c.regions v F) (misses [r])) = true) :
    ∀ c ∈ cs, ∀ x, c.fp v F x → ¬ r.mem x := by
  intro c hc x hx hr
  exact misses_sound (allBytes_sound (List.all_eq_true.mp h c hc) x hx) ⟨r, by simp, hr⟩

theorem hasRange (x : Option Rat) (r : Range)
    (h : x = some (x.getD 0) ∧ r.lo ≤ x.getD 0 ∧ x.getD 0 ≤ r.hi) :
    ∃ v, x = some v ∧ r.Mem v := ⟨_, h⟩
/-- Check a concrete input range list without expanding membership into disjunctions. -/
theorem rangesAt (ρ : Env) (dbl : Bool) (rng : List (Tm × Range))
    (h : rng.all (fun p =>
      let x := valW dbl (p.1.W ρ)
      decide (x = some (x.getD 0) ∧ p.2.lo ≤ x.getD 0 ∧ x.getD 0 ≤ p.2.hi)) = true) :
    RangesOk ρ dbl rng := by
  intro p hp
  apply hasRange
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem hasGap (x y : Option Rat) (d : Rat)
    (h : x = some (x.getD 0) ∧ y = some (y.getD 0) ∧ (x.getD 0 - y.getD 0).abs ≤ d) :
    ∃ v w, x = some v ∧ y = some w ∧ (v - w).abs ≤ d := ⟨_, _, h⟩
theorem allFinite (n : Nat) (dbl : Bool) (w : Nat) (m : Mem)
    (a : Word) (r : Range)
    (h : (List.range n).all (fun i =>
      let x := valW dbl (BitVec.ofNat 64 (readLE m (a + BitVec.ofNat 64 (w * i)) w))
      decide (x = some (x.getD 0) ∧ r.lo ≤ x.getD 0 ∧ x.getD 0 ≤ r.hi)) = true) :
    ∀ i, i < n → finAt dbl w m (a + BitVec.ofNat 64 (w * i)) r := by
  intro i hi
  apply hasRange
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem separated (w n : Nat) (a b : Word)
    (h : (List.range n).all (fun j => (List.range w).all fun i =>
      decide (w * n ≤ (b + BitVec.ofNat 64 (w * j) + BitVec.ofNat 64 i - a).toNat)) = true) :
    disjOk w n a b := by
  right
  intro j hj i hi
  exact Nat.not_lt.mpr (of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h j (List.mem_range.mpr hj)) i (List.mem_range.mpr hi)))

end NoCompiler.ISA.AArch64.Rel.Approx

namespace NoCompiler.ISA.AArch64.Rel.Approx

def Refinement (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (pre : Arm64.State → Prop) (o : Obs) (S : ASpec) : Prop :=
  ∀ s : Arm64.State, s.pc = eL ∧ RelEntry DL DR s ∧ pre s ∧ S.Pre s →
    Core.CondTotalRefine (Step cL Perm.top) (Step cR Perm.top) (InD DL) (InD DR)
      (ObsEq o S.toF s) s (s.setPC eR)

theorem refine_of_return {cL : Code} {DL : Dom} {eL : Word} {cR : Code} {DR : Dom}
    {eR : Word} {pre : Arm64.State → Prop} {o : Obs} {S : ASpec}
    (checked : ApproxEquiv cL DL eL cR DR eR pre o S)
    (returns : ExactVec.Leaf cR DR eR false) :
    Refinement cL DL eL cR DR eR pre o S := by
  intro s h left
  obtain ⟨l, hl, _⟩ := left.run
  obtain ⟨r, hr, _, _, _, total⟩ := returns (s.setPC eR) rfl h.2.1.live h.2.1.retR
  exact total.mono (fun u eq => ⟨l, hl, eq.symm ▸ checked s l r h hl hr⟩)

end NoCompiler.ISA.AArch64.Rel.Approx
