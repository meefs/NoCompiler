import QuantLib.Code
import NoCompiler.ISA.AArch64.Rel.Main

/-! A bounded path-checker experiment. The original and vector loops leave at
different PCs. We discharge each endpoint with sideRun_sound and compare the
resulting byte memories with memEq_sound. The caller supplies both runs. -/

namespace QuantLib.TbMultHybrid
open NoCompiler NoCompiler.Rel NoCompiler.ISA.AArch64.Rel QuantLib.Code
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def entry (pc : Word) : Side :=
  ⟨some pc, fun r =>
    if r == 8 then .lit 4
    else if r == 9 || r == 0 then .lit 0
    else if r == 1 then .lit 32
    else if 10 ≤ r ∧ r ≤ 16 then .rop .add (.var 10) (.lit (BitVec.ofNat 64 ((r - 10) * 32)))
    else .var r, .mvar 0⟩

def cfg (c : Code) (start stop : Word) : Gen.Cfg Code Dom :=
  ⟨c, [(start, (stop - start).toNat)], isa.inDom, [], decArith, resolveP decArith, [], [stop], []⟩

def left := cfg tbMultOrigCode 0xa3af74 0xa3afac
def right := cfg tbMultOptCode 0x1f002e4 0x1f00318

def execute (K : Gen.Cfg Code Dom) (pc : Word) :=
  Gen.sideRun isa K 64 true (entry pc) []

def pairOK (a b : Side) : Bool :=
  a.pc == some 0xa3afac && b.pc == some 0x1f00318 &&
  (List.range 32).all (fun r => r < 18 || Gen.get a r == Gen.get b r) &&
  Gen.memEq isa (eqUnder decArith 4 []) none a.mem b.mem

def checked : Bool :=
  match execute left 0xa3af74, execute right 0x1f002e4 with
  | some [a], some [b] => pairOK a.1 b.1
  | _, _ => false

private theorem checked_ok : checked = true := by decide +kernel

private theorem endpoint {c : Code} {p e : Word} {ρ : Env} {s f : Arm64.State} {n : Nat}
    {a : Side × Path} (ra : mach.retOk (ρ.w isa.ra)) (uf : ρ.u = mach.uf)
    (rep : Rep ρ (entry p) s)
    (run : Gen.RunN (M := mach) c (cfg c p e).D n s f)
    (ok : execute (cfg c p e) p = some [a]) (pc : a.1.pc = some e)
    (outside : ¬ mach.inDom (cfg c p e).D e) :
    f.pc = e ∧ Rep ρ a.1 f := by
  obtain ⟨o, ho, _, u, m, hu, rest, _⟩ :=
    Gen.sideRun_sound sym_sound (cfg c p e) rfl decArith_sound (resolveP_ld decArith_sound)
      (Gen.callsOk_nil rfl) ra uf (fuel := 64) (step := true) (P := []) ok rep
      (by simp [Path.Holds]) (fun _ => rfl) run
  have h := List.mem_singleton.mp ho
  subst o
  have hp := hu.1
  rw [pc] at hp
  change mach.pc u = e at hp
  cases rest with
  | done => exact ⟨hp, hu⟩
  | step h _ _ => exact (outside (hp ▸ h.1)).elim

private theorem fromRep {ρ : Env} {l r f g : Arm64.State} {n m : Nat}
    (ra : mach.retOk (ρ.w isa.ra)) (uf : ρ.u = mach.uf)
    (hl : Rep ρ (entry 0xa3af74) l) (hr : Rep ρ (entry 0x1f002e4) r)
    (rl : Gen.RunN (M := mach) tbMultOrigCode left.D n l f)
    (rr : Gen.RunN (M := mach) tbMultOptCode right.D m r g) :
    f.pc = 0xa3afac ∧ g.pc = 0x1f00318 ∧ f.status = .Running ∧ g.status = .Running ∧
    (∀ j, 18 ≤ j → j < 32 → mach.reg f j = mach.reg g j) ∧ mach.mem f = mach.mem g := by
  have h := checked_ok
  unfold checked at h
  split at h
  · rename_i a b ha hb
    simp only [pairOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨pa, pb⟩, regs⟩, mem⟩ := h
    obtain ⟨pf, hf⟩ := endpoint (e := 0xa3afac) ra uf hl rl ha pa (by change ¬ left.D.mem 0xa3afac; decide)
    obtain ⟨pg, hg⟩ := endpoint (e := 0x1f00318) ra uf hr rr hb pb (by change ¬ right.D.mem 0x1f00318; decide)
    refine ⟨pf, pg, hf.2.1, hg.2.1, ?_, ?_⟩
    · intro j lo hi
      have eq := regs j (List.mem_range.mpr hi)
      simp [Nat.not_lt.mpr lo] at eq
      rw [← Gen.Rep.get hf hi, ← Gen.Rep.get hg hi, eq]
    · rw [hf.2.2.2.2.1, hg.2.2.2.2.1]
      funext x
      exact Gen.memEq_sound isa ρ
        (fun a b h => eqUnder_sound decArith_sound 4 [] a b h (by simp [Path.Holds]))
        mem x (by simp)
  · contradiction

/-- Seven consecutive four-double arrays starting at x10. -/
structure Layout (s : Arm64.State) : Prop where
  count : regN s 8 = 4
  index : regN s 9 = 0
  offset : regN s 0 = 0
  limit : regN s 1 = 32
  bases : ∀ r, 10 ≤ r → r ≤ 16 →
    regN s r = regN s 10 + BitVec.ofNat 64 ((r - 10) * 32)

private theorem initRep {s : Arm64.State} (layout : Layout s) (live : s.status = .Running)
    (pc : Word) : Rep (Gen.entryEnv (M := mach) s) (entry pc) (s.setPC pc) := by
  refine ⟨rfl, live, ?_, ?_, rfl, ?_⟩
  · intro r hr
    change regN s r = _
    simp only [Gen.get, entry]
    split
    · rename_i h
      rw [beq_iff_eq.mp h]
      exact layout.count
    · split
      · rename_i h
        simp at h
        rcases h with rfl | rfl
        · exact layout.index
        · exact layout.offset
      · split
        · rename_i h
          rw [beq_iff_eq.mp h]
          exact layout.limit
        · split
          · rename_i h
            exact layout.bases r h.1 h.2
          · simp [Tm.W, Tm.eval, Gen.entryEnv, Gen.regN, hr, mach]
  · intro k _ hb
    simp [Gen.get, entry, Tm.isB, show ¬ 32 + k ≤ 16 by omega,
      show 32 + k ≠ 8 by omega, show 32 + k ≠ 9 by omega, show 32 + k ≠ 1 by omega] at hb
  · apply VRep.init
    intro r hr
    simp [entry, show r ≠ 8 by omega, show r ≠ 9 by omega, show r ≠ 0 by omega,
      show r ≠ 1 by omega, show ¬ r ≤ 16 by omega, Tm.W, Tm.eval, Gen.entryEnv,
      Gen.regN, hr, show ¬ r < 32 by omega, mach]
    rfl

/-- Four scalar iterations versus two NEON iterations from a shared state. -/
theorem hybrid {s f g : Arm64.State} {n m : Nat}
    (layout : Layout s) (live : s.status = .Running) (ra : aligned (regN s 30) 4)
    (rl : Gen.RunN (M := mach) tbMultOrigCode left.D n (s.setPC 0xa3af74) f)
    (rr : Gen.RunN (M := mach) tbMultOptCode right.D m (s.setPC 0x1f002e4) g) :
    f.pc = 0xa3afac ∧ g.pc = 0x1f00318 ∧ f.status = .Running ∧ g.status = .Running ∧
    (∀ j, 18 ≤ j → j < 32 → regN f j = regN g j) ∧ mach.mem f = mach.mem g :=
  fromRep (ρ := Gen.entryEnv (M := mach) s) ra rfl (initRep layout live _) (initRep layout live _) rl rr

#print axioms hybrid
end QuantLib.TbMultHybrid
