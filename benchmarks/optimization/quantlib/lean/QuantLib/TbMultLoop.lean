import QuantLib.TbMultMemory
import QuantLib.Code
import NoCompiler.ISA.AArch64.Rel.Main

/-!
# Checking the scalar and NEON TbMult loops

The AArch64 path checker explores one iteration up to either the backedge
or fall-through. Its load function retains the exact memory at each read.
This avoids asking the arithmetic solver to decide aliasing at every load.
We use the 15 runtime separation checks once, via Stencils.tbMult_full_equiv,
after interpreting the two sequences of stores.

Here v = true selects NEON. All element counts are in doubles. The scalar
index counts doubles, while the vector index counts bytes. These results
use Step with Perm.top and assume completed runs of the indicated slices.
-/
namespace QuantLib.TbMultLoop
open NoCompiler NoCompiler.Rel NoCompiler.ISA.AArch64.Rel QuantLib.Code QuantLib.Stencils Arm64
set_option maxRecDepth 32768
set_option maxHeartbeats 500000

/-! ## One iteration, with symbolic pointers and index -/

/-- These segments have no RET. Slot 30 in the symbolic environment is
the checker's aligned return sentinel. Carry the actual x30 in unused slot
60 so that no new alignment hypothesis is needed at a loop head. -/
def slot (r : Nat) := if r = 30 then 60 else r
def startSide (pc : Word) : Side := ⟨some pc, fun r => .var (slot r), .mvar 0⟩
def env (s : State) : Env :=
  let base := Gen.entryEnv (M := mach) s
  { base with w := fun r => if r = 30 then 0 else if r = 60 then regN s 30 else base.w r }

private theorem slot_read (s : State) {r : Nat} (hr : r < 32) :
    (env s).w (slot r) = regN s r := by
  by_cases h : r = 30
  · subst r; rfl
  simp [slot, h, env, show r ≠ 60 by omega, Gen.entryEnv, Gen.regN, hr, mach]

private theorem start_rep {s : State} {pc : Word} (hp : s.pc = pc) (live : s.status = .Running) :
    Rep (env s) (startSide pc) s := by
  refine ⟨hp, live, fun r hr => (slot_read s hr).symm, ?_, rfl, ?_⟩
  · intro k _ hb; cases hb
  · apply VRep.init
    intro r hr
    simp [startSide, slot, env, show r ≠ 30 by omega, show r ≠ 60 by omega,
      Tm.W, Tm.eval, Gen.entryEnv, Gen.regN, hr, show ¬ r < 32 by omega, mach]

private theorem sentinel (s : State) : mach.retOk ((env s).w isa.ra) := by
  change aligned 0 4
  decide

def cfg (c : Code) (p e : Word) : Gen.Cfg Code Dom :=
  ⟨c, [(p, (e - p).toNat)], isa.inDom, [], decArith, fun _ => .ld, [], [p, e], []⟩
def go (c : Code) (p e : Word) :=
  Gen.sideRun isa (cfg c p e) 16 true (startSide p) []
def code (v : Bool) := if v then tbMultOptCode else tbMultOrigCode
def headPC (v : Bool) : Word := if v then 0x1f002e4 else 0xa3af74
def exitPC (v : Bool) : Word := if v then 0x1f00318 else 0xa3afac
def idx (v : Bool) : Nat := if v then 0 else 9
def bound (v : Bool) : Nat := if v then 1 else 8
def inc (v : Bool) : Tm :=
  if v then .rop .add (.var 0) (.lit 16)
  else .rop .and (.lit 0xffffffff) (.rop .add (.var 9) (.lit 1))
def addr (v : Bool) (r : Nat) : Tm :=
  .rop .add (if v then .var 0 else .rop .mul (.lit 8) (.var 9)) (.var r)
def high (t : Tm) : Tm := .rop .add t (.lit 8)
/-- The first operand is cached across the three products. The second
operand comes from the memory after all preceding stores. Tag 17 denotes
double-precision binary FP with opcode 0 (FMUL). -/
def product (m a b : Tm) : Tm := .uf 17 (.ld .ld (.mvar 0) a) (.ld .ld m b) (.lit 0)
def put (v : Bool) (m : Tm) (b d : Nat) : Tm :=
  let a := addr v 10
  let y := addr v b
  let z := addr v d
  let lo := Tm.st 8 m z (product m a y)
  if v then .st 8 lo (high z) (product m (high a) (high y)) else lo
def storesT (v : Bool) := put v (put v (put v (.mvar 0) 11 13) 12 14) 15 16
def test (v : Bool) (o : Side × Path) : Bool :=
  let cond := Tm.br .bltu (inc v) (.var (bound v))
  let side := o.1
  (o.2 == [(cond, true)] && side.pc == some (headPC v) ||
   o.2 == [(cond, false)] && side.pc == some (exitPC v)) &&
  side.mem == storesT v && Gen.get side (idx v) == inc v &&
  (List.range 32).all fun r => r == idx v || r == 17 || Gen.get side r == .var (slot r)
def checked (v : Bool) (c : Code) := ((go c (headPC v) (exitPC v)).map (·.all (test v))) == some true

theorem checked_ok (v : Bool) : checked v (code v) = true := by cases v <;> decide +kernel

-- Changing the first vector multiply to FADD must invalidate the certificate.
example : (let ⟨base, words⟩ := tbMultOptCode
           checked true ⟨base, words.set! ((0x1f002ec - 0x1f000e0) / 4) 0x4e61d401⟩) = false := by
  decide +kernel

/-! ## Interpret the symbolic stores using the existing stencil semantics -/

def stride (v : Bool) : Nat := if v then 2 else 1
def pos (v : Bool) (i : Nat) : Word := if v then off8 i else BitVec.ofNat 64 i
def store (v : Bool) (m₀ m : Memory) (a b d : Word) :=
  if v then m.write128 d (neonFmul2d (m₀.read128 a) (m.read128 b))
  else m.write64 d (fpMul64 (m₀.read64 a) (m.read64 b))

private theorem mul_eval {ρ : Env} {m₀ m : Memory} {t : Tm}
    (mm : ρ.m 0 = view m₀) (uf : ρ.u = fpU) (mt : t.M ρ = view m) (a b : Tm) :
    (product t a b).W ρ = fpMul64 (m₀.read64 (a.W ρ)) (m.read64 (b.W ρ)) := by
  change ρ.u 17 (NoCompiler.read64 (ρ.m 0) (a.W ρ)) (NoCompiler.read64 (t.M ρ) (b.W ρ)) 0 = _
  rw [uf, mm, mt]
  simp only [NoCompiler.read64, readLE_view8, BitVec.ofNat_toNat]
  rfl

private theorem put_eval {ρ : Env} {m₀ m : Memory} {t : Tm} {v : Bool}
    (mm : ρ.m 0 = view m₀) (uf : ρ.u = fpU) (mt : t.M ρ = view m) (b d : Nat) :
    (put v t b d).M ρ = view (store v m₀ m ((addr v 10).W ρ) ((addr v b).W ρ) ((addr v d).W ρ)) := by
  have hi (a : Tm) : (high a).W ρ = a.W ρ + 8#64 := rfl
  cases v
  · simp only [put, store, Bool.false_eq_true, ↓reduceIte, Tm.M_st, mul_eval mm uf mt, mt, view_write64]
  · have lanes (a b : BitVec 128) :
        (neonFmul2d a b).extractLsb' 0 64 = fpMul64 (a.extractLsb' 0 64) (b.extractLsb' 0 64) ∧
        (neonFmul2d a b).extractLsb' 64 64 = fpMul64 (a.extractLsb' 64 64) (b.extractLsb' 64 64) :=
      IEEE.simd_fmul2d_exact a b
    simp only [put, store, ↓reduceIte, Tm.M_st, mul_eval mm uf mt, mt, hi, Guards.write128_eq,
      lanes, Guards.read128_lanes, view_write64]

def ptrs (s : State) : MultPtrs :=
  ⟨regN s 10, regN s 11, regN s 12, regN s 15, regN s 13, regN s 14, regN s 16⟩

def trans (v : Bool) := if v then tbMultVecStep else tbMultScalarStep

private theorem stores_eval {s : State} {m : Memory} {i : Nat} {v : Bool}
    (hi : regN s (idx v) = pos v i) (hm : mach.mem s = view m) :
    (storesT v).M (env s) = view (trans v (ptrs s) m i) := by
  have he (r : Nat) (hr : r < 32) (hne : r ≠ 30) : (addr v r).W (env s) = regN s r + off8 i := by
    rw [BitVec.add_comm]
    have er : (env s).w r = regN s r := by simpa [slot, hne] using slot_read s hr
    cases v
    · change (8#64 * regN s 9) + (env s).w r = _
      change regN s 9 = BitVec.ofNat 64 i at hi
      rw [er, hi, off8, BitVec.ofNat_mul]
    · change regN s 0 + (env s).w r = _
      rw [er, show regN s 0 = off8 i from hi]
  have mm : (env s).m 0 = view m := hm
  have h0 : (Tm.mvar 0).M (env s) = view m := mm
  have put' := @put_eval (env s) m
  have h1 := @put' _ _ v mm rfl h0 11 13
  have h2 := @put' _ _ v mm rfl h1 12 14
  have h3 := @put' _ _ v mm rfl h2 15 16
  simp only [he 10 (by decide) (by decide), he 11 (by decide) (by decide), he 12 (by decide) (by decide), he 13 (by decide) (by decide),
    he 14 (by decide) (by decide), he 15 (by decide) (by decide), he 16 (by decide) (by decide)] at h3
  cases v <;> simp only [trans, ptrs, store, tbMultVecStep, tbMultScalarStep, storesT,
    Bool.false_eq_true, ↓reduceIte] at h3 ⊢ <;> exact h3

private theorem inc_eval {s : State} {v : Bool} {i : Nat}
    (hi : regN s (idx v) = pos v i) (small : i + stride v < 2 ^ 32) :
    (inc v).W (env s) = pos v (i + stride v) := by
  cases v
  · change i + 1 < 2 ^ 32 at small
    change regN s 9 = BitVec.ofNat 64 i at hi
    change (0xffffffff#64 &&& (regN s 9 + 1#64)) = BitVec.ofNat 64 (i + 1)
    rw [hi, BitVec.and_comm, show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) by
      rw [BitVec.ofNat_add]]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 32) (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact small)
  · change regN s 0 = off8 i at hi
    change regN s 0 + 16#64 = off8 (i + 2)
    rw [hi, off8, off8, Nat.mul_add, BitVec.ofNat_add]

private theorem cond_eval {s : State} {v : Bool} {i n : Nat}
    (hi : regN s (idx v) = pos v i) (hn : regN s (bound v) = pos v n)
    (le : i + stride v ≤ n) (small : n < 2 ^ 32) :
    (Tm.br .bltu (inc v) (.var (bound v))).B (env s) = decide (i + stride v < n) := by
  have hb : (env s).w (bound v) = pos v n := by cases v <;> exact hn
  rw [Tm.B_br, Tm.W_var, hb, inc_eval hi (by omega)]
  apply Bool.eq_iff_iff.mpr
  simp only [evalBr, BitVec.ult_iff_lt, BitVec.lt_def, decide_eq_true_eq]
  cases v <;> simp only [pos, off8, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat] <;> omega

/-! ## Carry the invariant across arbitrary numbers of backedges -/

abbrev domain (v : Bool) := (cfg (code v) (headPC v) (exitPC v)).D
abbrev Run (v : Bool) (c : Code) (s f : State) := Core.Run (mach.step c) (mach.inD (domain v)) s f
def Keeps (v : Bool) (s t : State) : Prop :=
  ∀ j, j < 32 → j ≠ idx v → j ≠ 17 → regN t j = regN s j

structure Inv (v : Bool) (p : MultPtrs) (n i : Nat) (m : Memory) (s : State) : Prop where
  pc : s.pc = headPC v
  live : s.status = .Running
  ix : regN s (idx v) = pos v i
  lim : regN s (bound v) = pos v n
  bases : ptrs s = p
  mem : mach.mem s = view m

private theorem one {c : Code} {v : Bool} {s f : State} {n i : Nat} {m : Memory} {p : MultPtrs}
    (inv : Inv v p n i m s) (le : i + stride v ≤ n) (small : n < 2 ^ 32)
    (cert : checked v c = true) (run : Run v c s f) :
    ∃ t, Run v c t f ∧ Keeps v s t ∧ t.status = .Running ∧
      t.pc = (if i + stride v < n then headPC v else exitPC v) ∧
      regN t (idx v) = pos v (i + stride v) ∧ mach.mem t = view (trans v p m i) := by
  have ok := cert
  unfold checked at ok
  rw [beq_iff_eq] at ok
  cases eq : go c (headPC v) (exitPC v) with
  | none => simp [eq] at ok
  | some os =>
    rw [eq, Option.map_some, Option.some.injEq] at ok
    have rep := start_rep inv.pc inv.live
    obtain ⟨k, hk⟩ := run.toN
    obtain ⟨o, ho, path, t, j, ht, tail, _⟩ :=
      Gen.sideRun_sound sym_sound (cfg c (headPC v) (exitPC v)) rfl decArith_sound
        (by intro; intros; rfl) (Gen.callsOk_nil rfl) (ρ := env s) (sentinel s) rfl
        (fuel := 16) (step := true) (P := []) eq rep (by simp [Path.Holds]) (fun _ => rfl) hk
    have hit := List.all_eq_true.mp ok o ho
    simp only [test, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hit
    obtain ⟨⟨⟨br, mem⟩, ix⟩, keep⟩ := hit
    refine ⟨t, Core.Run.ofN tail, ?_, ht.2.1, ?_, ?_, ?_⟩
    · intro r hr ne ne'
      have e := keep r (List.mem_range.mpr hr)
      simp [ne, ne'] at e
      change mach.reg t r = regN s r
      rw [← Gen.Rep.get ht hr, e, Tm.W_var]
      exact slot_read s hr
    · have tp := ht.1
      rcases br with ⟨hp, hpc⟩ | ⟨hp, hpc⟩ <;> rw [hp] at path <;> rw [hpc] at tp
      · have h := path _ (List.mem_singleton_self _)
        rw [cond_eval inv.ix inv.lim le small] at h
        rw [ite_eq_left (of_decide_eq_true h)]
        exact tp
      · have h := path _ (List.mem_singleton_self _)
        rw [cond_eval inv.ix inv.lim le small] at h
        rw [ite_eq_right (of_decide_eq_false h)]
        exact tp
    · change mach.reg t (idx v) = _
      rw [← Gen.Rep.get ht (show idx v < 32 by cases v <;> decide), ix]
      exact inc_eval inv.ix (by omega)
    · rw [ht.2.2.2.2.1, mem, ← inv.bases]
      exact stores_eval inv.ix inv.mem

private theorem Keeps.bases {v : Bool} {s t : State} (k : Keeps v s t) : ptrs t = ptrs s := by
  unfold ptrs
  congr 1 <;> apply k <;> cases v <;> decide

def transform (v : Bool) := if v then tbMultVecLoop else tbMultScalarLoop
private theorem transform_succ (v : Bool) (p : MultPtrs) (i k : Nat) (m : Memory) :
    transform v p i (k + 1) m = transform v p (i + stride v) k (trans v p m i) := by
  cases v <;> rfl

/-- The remaining k iterations consume exactly n - i elements. -/
theorem loop {c : Code} {v : Bool} {s f : State} {n i k : Nat} {m : Memory} {p : MultPtrs}
    (inv : Inv v p n i m s) (len : i + stride v * k = n) (posk : 0 < k) (small : n < 2 ^ 32)
    (cert : checked v c = true) (run : Run v c s f) :
    f.pc = exitPC v ∧ f.status = .Running ∧ Keeps v s f ∧
    regN f (idx v) = pos v n ∧ mach.mem f = view (transform v p i k m) := by
  induction k generalizing s i m with
  | zero => omega
  | succ k ih =>
    rw [Nat.mul_succ] at len
    obtain ⟨t, tail, same, live, pc, ix, mem⟩ := one inv (by omega) small cert run
    rw [transform_succ]
    by_cases h : k = 0
    · subst k
      simp only [Nat.mul_zero, Nat.zero_add] at len
      rw [len, ite_eq_right (Nat.lt_irrefl n)] at pc
      rw [len] at ix
      have out : ¬ mach.inD (domain v) t := by
        intro h
        have d : (domain v).mem t.pc := h.1
        rw [pc] at d
        exact (show ¬ (domain v).mem (exitPC v) by cases v <;> decide) d
      cases tail with
      | done =>
        refine ⟨pc, live, same, ix, ?_⟩
        cases v <;> exact mem
      | step st _ _ => exact (out st).elim
    · have lt : i + stride v < n := by cases v <;> simp [stride] at * <;> omega
      rw [ite_eq_left lt] at pc
      have next : Inv v p n (i + stride v) (trans v p m i) t :=
        ⟨pc, live,
          ix, (same _ (by cases v <;> decide) (by cases v <;> decide) (by cases v <;> decide)).trans inv.lim,
          same.bases.trans inv.bases, mem⟩
      obtain ⟨pf, lf, kf, xf, mf⟩ := ih next (by omega) (by omega) tail
      exact ⟨pf, lf, fun j a b c => (kf j a b c).trans (same j a b c), xf, mf⟩

/-! ## Dispatch to the shared scalar tail or directly to the exit -/

def endCfg : Gen.Cfg Code Dom :=
  ⟨tbMultOptCode, [(0x1f00318, 20)], isa.inDom, [], decArith, fun _ => .ld, [],
    [0xa3af74, 0xa3afac], []⟩
def lastPaths := Gen.sideRun isa endCfg 5 true (startSide 0x1f00318) []

def lastIndex : Tm := .sh .srli (.var 0) 3
def lastTest (o : Side × Path) : Bool :=
  let cond := Tm.br .bltu lastIndex (.var 8)
  (o.2 == [(cond, true)] && o.1.pc == some (headPC false) ||
   o.2 == [(cond, false)] && o.1.pc == some (exitPC false)) &&
  o.1.mem == .mvar 0 && Gen.get o.1 9 == lastIndex &&
  (List.range 32).all fun r => r == 9 || Gen.get o.1 r == .var (slot r)
theorem last_ok : lastPaths.map (·.all lastTest) = some true := by decide +kernel
theorem hook_ok : checked false tbMultHookCode = true := by decide +kernel
abbrev Finish (s f : State) := Core.Run (mach.step tbMultOptCode) (mach.inD endCfg.D) s f

private theorem finish {s f : State} {n i : Nat}
    (pc : s.pc = exitPC true) (live : s.status = .Running)
    (ix : regN s 0 = off8 i) (lim : regN s 8 = BitVec.ofNat 64 n)
    (le : i ≤ n) (small : n < 2 ^ 32) (run : Finish s f) :
    f.pc = (if i < n then headPC false else exitPC false) ∧ f.status = .Running ∧
    Keeps false s f ∧ regN f 9 = BitVec.ofNat 64 i ∧ mach.mem f = mach.mem s := by
  have value : lastIndex.W (env s) = BitVec.ofNat 64 i := by
    change regN s 0 >>> 3 = _
    rw [ix]
    apply BitVec.eq_of_toNat_eq
    simp only [off8, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  have cond : (Tm.br .bltu lastIndex (.var 8)).B (env s) = decide (i < n) := by
    rw [Tm.B_br, value, show (Tm.var 8).W (env s) = BitVec.ofNat 64 n from lim]
    apply Bool.eq_iff_iff.mpr
    simp only [evalBr, BitVec.ult_iff_lt, BitVec.lt_def, decide_eq_true_eq, BitVec.toNat_ofNat]
    omega
  have ok := last_ok
  cases eq : lastPaths with
  | none => simp [eq] at ok
  | some os =>
    rw [eq, Option.map_some, Option.some.injEq] at ok
    have rep := start_rep pc live
    obtain ⟨k, hk⟩ := run.toN
    obtain ⟨o, ho, path, t, j, ht, tail, _⟩ :=
      Gen.sideRun_sound sym_sound endCfg rfl decArith_sound (by intro; intros; rfl)
        (Gen.callsOk_nil rfl) (ρ := env s) (sentinel s) rfl (fuel := 5) (step := true) (P := []) eq rep
        (by simp [Path.Holds]) (fun _ => rfl) hk
    have hit := List.all_eq_true.mp ok o ho
    simp only [lastTest, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hit
    obtain ⟨⟨⟨br, mem⟩, ix'⟩, keep⟩ := hit
    have tp := ht.1
    have ep : t.pc = (if i < n then headPC false else exitPC false) := by
      rcases br with ⟨hp, hpc⟩ | ⟨hp, hpc⟩ <;> rw [hp] at path <;> rw [hpc] at tp
      · have h := path _ (List.mem_singleton_self _)
        rw [cond] at h
        rw [ite_eq_left (of_decide_eq_true h)]
        exact tp
      · have h := path _ (List.mem_singleton_self _)
        rw [cond] at h
        rw [ite_eq_right (of_decide_eq_false h)]
        exact tp
    have out : ¬ mach.inD endCfg.D t := by
      intro h
      have d : endCfg.D.mem t.pc := h.1
      rw [ep] at d
      split at d
      · exact (show ¬ endCfg.D.mem (headPC false) by decide) d
      · exact (show ¬ endCfg.D.mem (exitPC false) by decide) d
    cases tail with
    | step h _ _ => exact (out h).elim
    | done =>
      refine ⟨ep, ht.2.1, ?_, ?_, ?_⟩
      · intro r hr ne _
        have e := keep r (List.mem_range.mpr hr)
        change r ≠ 9 at ne
        simp [ne] at e
        change mach.reg f r = regN s r
        rw [← Gen.Rep.get ht hr, e, Tm.W_var]
        exact slot_read s hr
      · change mach.reg f 9 = _
        rw [← Gen.Rep.get ht (by decide : 9 < 32), ix', value]
      · rw [ht.2.2.2.2.1, mem]
        rfl

/-- The loop, the dispatch region and, on an
odd length, the scalar suffix in the patched image. -/
def FastRun (s f : State) : Prop :=
  ∃ t u, Run true tbMultOptCode s t ∧ Finish t u ∧
    (if u.pc = headPC false then Run false tbMultHookCode u f else u = f)

def Preserved (s f : State) : Prop :=
  ∀ j, 18 ≤ j → j < 32 → regN f j = regN s j

private theorem Keeps.pres {v : Bool} {s t : State} (k : Keeps v s t) : Preserved s t := by
  intro j lo hi
  exact k j hi (by cases v <;> simp [idx] <;> omega) (by omega)

private theorem fast {s f : State} {n : Nat} {p : MultPtrs} {m : Memory}
    (inv : Inv true p (2 * (n / 2)) 0 m s) (count : regN s 8 = BitVec.ofNat 64 n)
    (lo : 2 ≤ n) (small : n < 2 ^ 32) (guards : tbMultGuards p n = true)
    (run : FastRun s f) :
    f.pc = exitPC false ∧ f.status = .Running ∧ Preserved s f ∧
      mach.mem f = view (tbMultOpt p n m) := by
  obtain ⟨t, u, vec, dispatch, tail⟩ := run
  obtain ⟨pt, lt, kt, ix, mt⟩ := loop (k := n / 2) inv (by simp [stride]) (by omega)
    (by omega) (checked_ok true) vec
  have nt := (kt 8 (by decide) (by decide) (by decide)).trans count
  obtain ⟨pu, lu, ku, xu, mu⟩ := finish (i := 2 * (n / 2)) pt lt ix nt (by omega) small dispatch
  have pres : Preserved s u := fun j a b => (ku.pres j a b).trans (kt.pres j a b)
  unfold tbMultOpt
  simp only [ge_iff_le, decide_eq_true lo, decide_eq_true small, guards, Bool.and_self, ↓reduceIte]
  by_cases odd : n % 2 = 1
  · rw [ite_eq_left (by omega : 2 * (n / 2) < n)] at pu
    rw [ite_eq_left pu] at tail
    have last : Inv false p n (2 * (n / 2)) (tbMultVecLoop p 0 (n / 2) m) u :=
      ⟨pu, lu, xu,
        (ku 8 (by decide) (by decide) (by decide)).trans nt,
        ku.bases.trans (kt.bases.trans inv.bases), mu.trans mt⟩
    obtain ⟨pf, lf, kf, _, mf⟩ := loop (k := 1) last (by simp [stride]; omega) (by decide)
      small hook_ok tail
    refine ⟨pf, lf, fun j a b => (kf.pres j a b).trans (pres j a b), ?_⟩
    simp only [odd, ↓reduceIte, beq_self_eq_true]
    exact mf
  · rw [ite_eq_right (by omega : ¬ 2 * (n / 2) < n)] at pu
    rw [ite_eq_right (by rw [pu]; decide)] at tail
    subst f
    refine ⟨pu, lu, pres, ?_⟩
    simp [odd]
    exact mu.trans mt

/-- Fast path from the two loop heads. Both start with the same byte view
and pointers. Scratch registers and vector registers may differ. -/
theorem hybrid {l r f g : State} {n : Nat} {p : MultPtrs} {m : Memory}
    (scalar : Inv false p n 0 m l) (vector : Inv true p (2 * (n / 2)) 0 m r)
    (count : regN r 8 = BitVec.ofNat 64 n) (regs : Preserved l r)
    (lo : 2 ≤ n) (small : n < 2 ^ 32) (guards : tbMultGuards p n = true)
    (left : Run false tbMultOrigCode l f) (right : FastRun r g) :
    f.pc = 0xa3afac ∧ g.pc = 0xa3afac ∧ f.status = .Running ∧ g.status = .Running ∧
    Preserved f g ∧ mach.mem f = mach.mem g := by
  obtain ⟨pf, lf, kf, _, mf⟩ := loop (k := n) scalar (by simp [stride]) (by omega)
    small (checked_ok false) left
  obtain ⟨pg, lg, kg, mg⟩ := fast vector count lo small guards right
  rw [tbMult_full_equiv] at mg
  exact ⟨pf, pg, lf, lg, fun j a b => (kg j a b).trans ((regs j a b).trans (kf.pres j a b).symm),
    mf.trans mg.symm⟩

/-- Distinct images can disagree in Z. The existing MemOk witness on the
original side keeps all input reads outside Z. -/
theorem hybridZ {Z : Word → Prop} {l r f g : State} {n : Nat} {p : MultPtrs}
    (scalar : Inv false p n 0 l.mem l) (vector : Inv true p (2 * (n / 2)) 0 r.mem r)
    (count : regN r 8 = BitVec.ofNat 64 n) (regs : Preserved l r)
    (lo : 2 ≤ n) (small : n < 2 ^ 32) (guards : tbMultGuards p n = true)
    (agree : ISA.AArch64.MemZ Z l.mem r.mem) (ok : TbMultEquiv.MemOk Z p (regN l 19) n l.mem)
    (left : Run false tbMultOrigCode l f) (right : FastRun r g) :
    f.pc = 0xa3afac ∧ g.pc = 0xa3afac ∧ f.status = .Running ∧ g.status = .Running ∧
    Preserved f g ∧ ISA.AArch64.MemZ Z f.mem g.mem := by
  obtain ⟨pf, lf, kf, _, mf⟩ := loop (k := n) scalar (by simp [stride]) (by omega)
    small (checked_ok false) left
  obtain ⟨pg, lg, kg, mg⟩ := fast vector count lo small guards right
  rw [tbMult_full_equiv] at mg
  refine ⟨pf, pg, lf, lg, fun j a b => (kg j a b).trans ((regs j a b).trans (kf.pres j a b).symm), ?_⟩
  have same := TbMultEquiv.memZ_tbMultScalarLoop n 0 l.mem r.mem (by omega) agree ok
  intro x outside
  exact (congrFun mf x).trans ((same x outside).trans (congrFun mg x).symm)

#print axioms checked_ok
#print axioms last_ok
#print axioms hook_ok
#print axioms hybrid
#print axioms hybridZ
end QuantLib.TbMultLoop
