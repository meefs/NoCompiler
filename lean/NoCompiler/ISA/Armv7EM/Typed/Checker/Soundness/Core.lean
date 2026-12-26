import NoCompiler.Machine.Memory.Access
import NoCompiler.Typed.Point.Slots
import NoCompiler.Logic.BitVec
import NoCompiler.ISA.Arm.Flags
import NoCompiler.ISA.Armv7EM.Typed.Checker
import NoCompiler.ISA.Armv7EM.Model.ImageStep
import NoCompiler.Typed.Soundness.State

/-
Soundness of the ARMv7E-M typed checker, Part 1:
modular 32-bit arithmetic, flags/condition soundness, runtime invariant `Holds`,
subtyping, edges, return check, memory permission & alignment, and stack-slot lemmas.
-/
namespace NoCompiler.ISA.Armv7EM.Typed
open NoCompiler.Typed NoCompiler.Logic

/-! ## Arithmetic & modular congruence helpers -/

theorem entD_sound {hyps : List Constr} {goal : Constr} (h : entD hyps goal = true) (ι : Val)
    (hh : ∀ p ∈ hyps, p.holds ι) : goal.holds ι := by
  unfold entD at h
  cases goal with
  | tt => rfl
  | eq a b =>
    dsimp only at h
    split at h
    · rename_i hs; simp [Constr.holds, Constr.eval, IExpr.eval_of_same hs ι]
    · exact Query.decide_sound h ι hh
  | dvd c e =>
    dsimp only at h
    split at h
    · rename_i hs
      have he := IExpr.eval_of_same hs ι
      simp [Constr.holds, Constr.eval, he]
    · exact Query.decide_sound h ι hh
  | _ =>
    dsimp only at h
    split at h
    · rename_i hany
      obtain ⟨p, hp, hpeq⟩ := List.any_eq_true.1 hany
      have : p = _ := eq_of_beq hpeq
      exact this ▸ hh p hp
    · exact Query.decide_sound h ι hh

theorem entFew_sound {hyps : List Constr} {goal : Constr} (h : entFew hyps goal = true) (ι : Val)
    (hh : ∀ p ∈ hyps, p.holds ι) : goal.holds ι := by
  have hcs : ∀ c ∈ hyps.flatMap Constr.conjuncts, c.holds ι := fun c hc => by
    obtain ⟨p, hp, hcp⟩ := List.mem_flatMap.1 hc
    exact Constr.eval_of_conjunct hcp (hh p hp)
  unfold entFew at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · rcases Bool.or_eq_true _ _ ▸ h with h | h
    · exact entD_sound h ι fun c hc => hcs c (List.mem_filter.1 hc).1
    · exact entD_sound h ι fun c hc => hcs c (List.mem_filter.1 hc).1
  · rcases Bool.and_eq_true _ _ ▸ h with ⟨-, h⟩
    unfold splitOne at h
    obtain ⟨d, hd, hdd⟩ := List.any_eq_true.1 h
    have hbase : ∀ c ∈ (hyps.flatMap Constr.conjuncts).filter
        (fun p => match p with | .or .. => false | _ => true), c.holds ι :=
      fun c hc => hcs c (List.mem_filter.1 hc).1
    cases d with
    | or a b =>
      rcases Bool.and_eq_true _ _ ▸ hdd with ⟨ha, hb⟩
      have hab : (Constr.or a b).holds ι := hcs _ hd
      simp only [Constr.holds, Constr.eval, Bool.or_eq_true] at hab
      rcases hab with hab | hab
      · exact entD_sound ha ι fun c hc => by
          rcases List.mem_cons.1 hc with rfl | hc
          · exact hab
          · exact hbase c hc
      · exact entD_sound hb ι fun c hc => by
          rcases List.mem_cons.1 hc with rfl | hc
          · exact hab
          · exact hbase c hc
    | _ => simp at hdd

theorem ent_sound {hyps : List Constr} {goal : Constr} (h : ent hyps goal = true) (ι : Val)
    (hh : ∀ p ∈ hyps, p.holds ι) : goal.holds ι := by
  unfold ent at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · rcases Bool.or_eq_true _ _ ▸ h with h | h
    · exact entD_sound h ι hh
    · exact byImp_sound h hh
  · rcases Bool.and_eq_true _ _ ▸ h with ⟨-, h⟩
    exact Constr.conjuncts_holds fun c hc => entFew_sound (List.all_eq_true.1 h c hc) ι hh

theorem hasInt32_iff {ι : Val} {w : Word32} {e : IExpr} :
    HasInt32 ι w e ↔ (w.toNat : Int) = e.eval ι % 2 ^ 32 :=
  Logic.HasIntW.iff_emod

theorem hasInt32_of_eqMod32 {ι : Val} {w : Word32} {a b : IExpr}
    (h : HasInt32 ι w a) (heq : (eqMod32 a b).holds ι) : HasInt32 ι w b := by
  simp only [eqMod32, Constr.holds, Constr.eval, IExpr.eval_sub, decide_eq_true_eq] at heq
  unfold HasInt32 at h ⊢
  omega

theorem hasInt32_eq {ι : Val} {w₁ w₂ : Word32} {e : IExpr}
    (h1 : HasInt32 ι w₁ e) (h2 : HasInt32 ι w₂ e) : w₁ = w₂ :=
  Logic.HasIntW.word_eq h1 h2

theorem hasInt32_toNat_eq {ι : Val} {w : Word32} {e : IExpr}
    (h : HasInt32 ι w e) (hlo : 0 ≤ e.eval ι) (hhi : e.eval ι < 2 ^ 32) :
    (w.toNat : Int) = e.eval ι :=
  Logic.HasIntW.toNat_eq h hlo hhi

theorem hasInt32_add {ι : Val} {w₁ w₂ : Word32} {e₁ e₂ : IExpr}
    (h1 : HasInt32 ι w₁ e₁) (h2 : HasInt32 ι w₂ e₂) :
    HasInt32 ι (w₁ + w₂) (e₁.add e₂) :=
  Logic.HasIntW.add h1 h2

theorem hasInt32_add_int {ι : Val} {w : Word32} {e : IExpr} (k : Int)
    (h : HasInt32 ι w e) : HasInt32 ι (w + BitVec.ofInt 32 k) (e.add (.lit k)) := by
  have hk : HasInt32 ι (BitVec.ofInt 32 k) (.lit k) := Logic.HasIntW.ofInt k
  exact hasInt32_add h hk

theorem hasInt32_of_toNat {ι : Val} {w : Word32} {x : Var} (h : ι x = Int.ofNat w.toNat) :
    HasInt32 ι w (.var x) :=
  Logic.HasIntW.of_var h

/-! ## Flags soundness -/

def FlagsHold (fl : Flags32) (s : State) (ι : Val) : Prop :=
  ∃ va vb : Word32, HasInt32 ι va fl.a ∧ HasInt32 ι vb fl.b ∧
    let r := if fl.sub then addWithCarry va (~~~vb) true else addWithCarry va vb false
    (fl.sub = true → s.flagN = r.1.msb) ∧ s.flagZ = (r.1 == 0#32) ∧
      (fl.sub = true → s.flagC = r.2.1) ∧ (fl.sub = true → s.flagV = r.2.2)

/-- ARMv7E-M's `addWithCarry` has `AddWithCarry`'s result and carry (`NoCompiler.ISA.Arm.awc` at 32 bits). -/
theorem addWithCarry_res (x y : Word32) (c : Bool) :
    (addWithCarry x y c).1 = (NoCompiler.ISA.Arm.awc 32 x y c).1 := by
  apply BitVec.eq_of_toNat_eq
  rw [NoCompiler.ISA.Arm.awc_toNat]
  cases c <;> simp [addWithCarry]

theorem addWithCarry_c (x y : Word32) (c : Bool) :
    (addWithCarry x y c).2.1 = (NoCompiler.ISA.Arm.awc 32 x y c).2.c := by
  rw [NoCompiler.ISA.Arm.awc_c]
  cases c <;> simp [addWithCarry]

theorem isNonnegS32_sound {H : List Constr} {ι : Val} {n : IExpr}
    (hh : ∀ p ∈ H, p.holds ι) (h : Fn.isNonnegS32 H n = true) :
    0 ≤ n.eval ι ∧ n.eval ι < 2 ^ 31 := by
  simp only [Fn.isNonnegS32, Bool.and_eq_true] at h
  have lo := ent_sound h.1 ι hh
  have hi := ent_sound h.2 ι hh
  simp [Constr.holds, Constr.eval, Constr.lt] at lo hi
  exact ⟨lo, by omega⟩

theorem nonnegS32_word {ι : Val} {n : IExpr} {v : Word32}
    (hv : HasInt32 ι v n) (hn : 0 ≤ n.eval ι ∧ n.eval ι < 2 ^ 31) :
    v.toInt = n.eval ι := by
  have he := hasInt32_toNat_eq hv hn.1 (by omega)
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), he]

private theorem sub_nv (x y : Word32) :
    ((addWithCarry x (~~~y) true).1.msb != (addWithCarry x (~~~y) true).2.2) =
      decide (x.toInt < y.toInt) := by
  have hv := NoCompiler.ISA.Arm.awc_v 32 (by decide) x (~~~y) true
  have hnv := NoCompiler.ISA.Arm.sub_nv 32 (by decide) x y
  change ((NoCompiler.ISA.Arm.awc 32 x (~~~y) true).1.msb != _) = _ at hnv
  rw [← addWithCarry_res] at hv hnv
  rw [hv] at hnv
  exact hnv

private theorem condHolds_xor1 (c : Cond) (hc : c.toNat < 14) (n z cv v : Bool) :
    condHolds (c ^^^ 1#4) n z cv v = !condHolds c n z cv v := by
  revert c hc n z cv v; decide

theorem condFact_sound {H : List Constr} {fl : Flags32} {cond : Cond} {taken : Bool}
    {φ : Constr} {s : State} {ι : Val}
    (hH : ∀ p ∈ H, p.holds ι)
    (hfl : FlagsHold fl s ι)
    (hcf : NoCompiler.ISA.Armv7EM.Typed.Fn.condFact H fl cond taken = some φ)
    (hc : condHolds cond s.flagN s.flagZ s.flagC s.flagV = taken) :
    φ.holds ι := by
  obtain ⟨va, vb, hva, hvb, hN, hZ, hC, hV⟩ := hfl
  unfold NoCompiler.ISA.Armv7EM.Typed.Fn.condFact at hcf
  cases hsub : fl.sub with
  | false =>
    by_cases hb : fl.b = .lit 0 <;> simp only [hsub, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hb] at hcf
    · have hvb0 : vb = 0#32 := HasIntW.word_eq (hb ▸ hvb) (HasIntW.ofInt 0)
      have hz0 : s.flagZ = (va == 0#32) := by
        simpa [hsub, hvb0, addWithCarry] using hZ
      have hholds : ∀ c : Cond, c.toNat < 2 →
          (if taken then cond else cond ^^^ 1#4) = c →
          condHolds c s.flagN s.flagZ s.flagC s.flagV = true := by
        intro c hy he
        subst c
        cases taken
        · simp only [Bool.false_eq_true, ↓reduceIte] at hy ⊢
          have hd : cond.toNat < 14 :=
            (show ∀ c : Cond, (c ^^^ 1#4).toNat < 2 → c.toNat < 14 by decide) cond hy
          rw [condHolds_xor1 cond hd, hc]; rfl
        · simpa using hc
      generalize he : (if taken then cond else cond ^^^ 1#4) = c at hcf
      by_cases h0 : c.toNat = 0
      · simp only [h0, Option.some.injEq] at hcf
        subst φ
        have hz : s.flagZ = true := by simpa [condHolds, h0] using hholds c (by omega) he
        have heq : va = 0#32 := by simpa [hz0] using hz
        subst va
        split
        · rename_i hu
          simp only [Bool.and_eq_true] at hu
          have h1 := ent_sound hu.1 ι hH
          have h2 := ent_sound hu.2 ι hH
          simp [Constr.holds, Constr.eval, Constr.lt] at h1 h2
          have hx := hasInt32_toNat_eq hva h1 (by omega)
          simpa [Constr.holds, Constr.eval] using hx.symm
        · rw [hasInt32_iff] at hva
          simpa [eqMod32, Constr.holds, Constr.eval, IExpr.eval_sub] using hva.symm
      · by_cases h1 : c.toNat = 1
        · simp only [h1, Option.some.injEq] at hcf
          subst φ
          have hz : s.flagZ = false := by simpa [condHolds, h1] using hholds c (by omega) he
          have hne : va ≠ 0#32 := by simpa [hz0] using hz
          split
          · rename_i hu
            simp only [Bool.and_eq_true] at hu
            have h1 := ent_sound hu.1 ι hH
            have h2 := ent_sound hu.2 ι hH
            simp [Constr.holds, Constr.eval, Constr.lt] at h1 h2
            have hx := hasInt32_toNat_eq hva h1 (by omega)
            simp [Constr.holds, Constr.eval]
            intro heq
            exact hne (BitVec.eq_of_toNat_eq (by simp; omega))
          · rw [hasInt32_iff] at hva
            simp [eqMod32, Constr.holds, Constr.eval, IExpr.eval_sub]
            intro heq
            exact hne (BitVec.eq_of_toNat_eq (by simp; omega))
        · cases hn : c.toNat with
          | zero => omega
          | succ k => cases k <;> simp_all
    · contradiction
  | true =>
    simp only [hsub, ↓reduceIte, true_implies] at hcf hN hZ hC hV
    have hres : (addWithCarry va (~~~vb) true).1 = va - vb := by
      rw [addWithCarry_res]; exact NoCompiler.ISA.Arm.awc_sub 32 va vb
    have hcout : (addWithCarry va (~~~vb) true).2.1 = decide (vb.toNat ≤ va.toNat) := by
      rw [addWithCarry_c]; exact NoCompiler.ISA.Arm.sub_c 32 va vb
    have hZeq : s.flagZ = decide (va = vb) := by
      rw [hZ, hres, ← NoCompiler.ISA.Arm.awc_sub 32, ← NoCompiler.ISA.Arm.awc_z]; exact NoCompiler.ISA.Arm.sub_z 32 va vb
    have hCeq : s.flagC = decide (vb.toNat ≤ va.toNat) := by rw [hC, hcout]
    have hU : ∀ (ha : (ent H (.le (.lit 0) fl.a) && ent H (.lt fl.a (.lit (2 ^ 32)))) = true),
        (va.toNat : Int) = fl.a.eval ι := fun ha => by
      simp only [Bool.and_eq_true] at ha
      have h1 := ent_sound ha.1 ι hH
      have h2 := ent_sound ha.2 ι hH
      simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_lit, IExpr.eval_add,
        decide_eq_true_eq] at h1 h2
      exact hasInt32_toNat_eq hva h1 (by omega)
    have hUb : ∀ (hb : (ent H (.le (.lit 0) fl.b) && ent H (.lt fl.b (.lit (2 ^ 32)))) = true),
        (vb.toNat : Int) = fl.b.eval ι := fun hb => by
      simp only [Bool.and_eq_true] at hb
      have h1 := ent_sound hb.1 ι hH
      have h2 := ent_sound hb.2 ι hH
      simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_lit, IExpr.eval_add,
        decide_eq_true_eq] at h1 h2
      exact hasInt32_toNat_eq hvb h1 (by omega)
    have hcondC : ∀ (hvalid : (if taken = true then cond else cond ^^^ 1#4).toNat < 14),
        condHolds (if taken = true then cond else cond ^^^ 1#4) s.flagN s.flagZ s.flagC s.flagV = true := by
      intro hvalid
      cases taken
      · simp only [Bool.false_eq_true, ↓reduceIte] at hvalid ⊢
        have hlt14 : cond.toNat < 14 :=
          (show ∀ c : Cond, (c ^^^ 1#4).toNat < 14 → c.toNat < 14 by decide) cond hvalid
        rw [condHolds_xor1 cond hlt14, hc]; rfl
      · simpa using hc
    generalize hcdef : (if taken = true then cond else cond ^^^ 1#4) = c at hcf hcondC
    cases hcn : c.toNat with
    | zero =>
      rw [hcn] at hcf
      have hcc := hcondC (by omega)
      have hz : s.flagZ = true := by simpa [condHolds, hcn] using hcc
      have heq : va = vb := by rw [hZeq] at hz; exact of_decide_eq_true hz
      cases hcf
      split
      · rename_i hu
        rw [Bool.and_eq_true] at hu
        have ea := hU hu.1; have eb := hUb hu.2
        have hnat : va.toNat = vb.toNat := congrArg BitVec.toNat heq
        simp [Constr.holds, Constr.eval]; omega
      · rw [hasInt32_iff] at hva hvb
        have hnat : va.toNat = vb.toNat := congrArg BitVec.toNat heq
        simp [eqMod32, Constr.holds, Constr.eval, IExpr.eval_sub]; omega
    | succ n =>
      match n, hcn with
      | 0, hcn =>
        rw [hcn] at hcf
        have hcc := hcondC (by omega)
        have hz : s.flagZ = false := by
          have : (!s.flagZ) = true := by simpa [condHolds, hcn] using hcc
          simpa using this
        have hne : va ≠ vb := by rw [hZeq] at hz; exact of_decide_eq_false hz
        cases hcf
        split
        · rename_i hu
          rw [Bool.and_eq_true] at hu
          have ea := hU hu.1; have eb := hUb hu.2
          simp only [Constr.holds, Constr.eval, Bool.not_eq_true', decide_eq_false_iff_not]
          intro heq; apply hne; apply BitVec.eq_of_toNat_eq; omega
        · rw [hasInt32_iff] at hva hvb
          simp only [eqMod32, Constr.holds, Constr.eval, IExpr.eval_sub, Bool.not_eq_true',
            decide_eq_false_iff_not]
          intro hmod; apply hne; apply BitVec.eq_of_toNat_eq; omega
      | 1, hcn =>
        simp only [hcn] at hcf
        have hcc := hcondC (by omega)
        have hcT : s.flagC = true := by simpa [condHolds, hcn] using hcc
        have hle : vb.toNat ≤ va.toNat := by rw [hCeq] at hcT; exact of_decide_eq_true hcT
        split at hcf
        · rename_i hu; cases hcf
          rw [Bool.and_eq_true] at hu
          have ea := hU hu.1; have eb := hUb hu.2
          simp [Constr.holds, Constr.eval]; omega
        · cases hcf
      | 2, hcn =>
        simp only [hcn] at hcf
        have hcc := hcondC (by omega)
        have hcF : s.flagC = false := by
          have : (!s.flagC) = true := by simpa [condHolds, hcn] using hcc
          simpa using this
        have hlt : va.toNat < vb.toNat := by
          rw [hCeq] at hcF; have := of_decide_eq_false hcF; omega
        split at hcf
        · rename_i hu; cases hcf
          rw [Bool.and_eq_true] at hu
          have ea := hU hu.1; have eb := hUb hu.2
          simp [Constr.holds, Constr.eval, Constr.lt]; omega
        · cases hcf
      | 7, hcn =>
        simp only [hcn] at hcf
        have hcc := hcondC (by omega)
        have hcz : s.flagC = true ∧ s.flagZ = false := by
          have : (s.flagC && !s.flagZ) = true := by simpa [condHolds, hcn] using hcc
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at this; exact this
        have hle : vb.toNat ≤ va.toNat := by rw [hCeq] at hcz; exact of_decide_eq_true hcz.1
        have hne : va ≠ vb := by rw [hZeq] at hcz; exact of_decide_eq_false hcz.2
        have hlt : vb.toNat < va.toNat := by
          have : va.toNat ≠ vb.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
          omega
        split at hcf
        · rename_i hu; cases hcf
          rw [Bool.and_eq_true] at hu
          have ea := hU hu.1; have eb := hUb hu.2
          simp [Constr.holds, Constr.eval, Constr.lt]; omega
        · cases hcf
      | 8, hcn =>
        simp only [hcn] at hcf
        have hcc := hcondC (by omega)
        have hcz : s.flagC = false ∨ s.flagZ = true := by
          have : (!s.flagC || s.flagZ) = true := by simpa [condHolds, hcn] using hcc
          simp only [Bool.or_eq_true, Bool.not_eq_true'] at this; exact this
        have hle : va.toNat ≤ vb.toNat := by
          rcases hcz with hcF | hzT
          · rw [hCeq] at hcF; have := of_decide_eq_false hcF; omega
          · rw [hZeq] at hzT; have := of_decide_eq_true hzT; subst this; omega
        split at hcf
        · rename_i hu; cases hcf
          rw [Bool.and_eq_true] at hu
          have ea := hU hu.1; have eb := hUb hu.2
          simp [Constr.holds, Constr.eval]; omega
        · cases hcf
      | 9, hcn =>
        simp only [hcn] at hcf
        split at hcf
        · rename_i hu; cases hcf
          rw [Bool.and_eq_true] at hu
          have ea := nonnegS32_word hva (isNonnegS32_sound hH hu.1)
          have eb := nonnegS32_word hvb (isNonnegS32_sound hH hu.2)
          have hnv := sub_nv va vb
          rw [← hN, ← hV, ea, eb] at hnv
          have hge : (s.flagN != s.flagV) = false := by
            simpa [condHolds, hcn] using hcondC (by omega)
          rw [hnv, decide_eq_false_iff_not] at hge
          simpa [Constr.holds, Constr.eval] using hge
        · cases hcf
      | 10, hcn =>
        simp only [hcn] at hcf
        split at hcf
        · rename_i hu; cases hcf
          rw [Bool.and_eq_true] at hu
          have ea := nonnegS32_word hva (isNonnegS32_sound hH hu.1)
          have eb := nonnegS32_word hvb (isNonnegS32_sound hH hu.2)
          have hnv := sub_nv va vb
          rw [← hN, ← hV, ea, eb] at hnv
          have hlt : (s.flagN != s.flagV) = true := by
            simpa [condHolds, hcn] using hcondC (by omega)
          rw [hnv, decide_eq_true_eq] at hlt
          simp [Constr.holds, Constr.eval, Constr.lt]; omega
        · cases hcf
      | 3, hcn | 4, hcn | 5, hcn | 6, hcn | 11, hcn | 12, hcn | 13, hcn | 14, hcn | _ + 15, hcn =>
        simp only [hcn] at hcf; cases hcf

/-! ## Runtime invariant (`Holds`) and structural unpacking -/

structure Env32 where
  T : TokEnv32
  ιp : Val
  F : TokFp32
  s0 : State

def entryVal (f : Fn) (ιp : Val) (s0 : State) : Val := fun x =>
  match f.regVar.find? (fun p => p.2 == x) with
  | some p => Int.ofNat (s0.reg p.1).toNat
  | none => ιp x

/-- A field fact holds: the field of the signature's borrow `g.cap` (`NoCompiler.Typed.CapW.fieldHolds`,
    4-byte words) in memory `m`. -/
def FieldOk (σ : NoCompiler.Typed.Sig) (ι : Val) (m : Addr32 → Byte) (g : FieldFact) : Prop :=
  ∃ b bc, σ.borrow[g.cap]? = some b ∧ b.cap.kind = .bytes bc ∧ b.cap.guard = .tt ∧ 0 ≤ g.off ∧
    NoCompiler.Typed.CapW.fieldHolds 4 ι m bc ⟨g.off.toNat, g.val, g.byte, false⟩

structure Holds (f : Fn) (E : Env32) (S : Ty) (s : State) (ι : Val) : Prop where
  live : s.halted = false
  it : s.itState = S.it
  prot : ∀ x ∈ f.protectedVars, ι x = entryVal f E.ιp E.s0 x
  regs : NoCompiler.Typed.RegsHold S.regs s.reg ι
  facts : NoCompiler.Typed.FactsHold S.facts ι
  flags : ∀ fl, S.flags = some fl → FlagsHold fl s ι
  slots4 : NoCompiler.Typed.SlotsHold 32 4 4 f.sig.stack (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp) s.mem S.slots4 ι
  frame : Frame ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) E.s0.mem s.mem
  fld : ∀ g ∈ S.fld, FieldOk f.sig ι s.mem g

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α} {v : β}
    (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons p t ih =>
    unfold List.lookup at h
    cases heq : (k == p.1) with
    | true =>
      rw [heq] at h; cases h
      have : k = p.1 := eq_of_beq heq
      cases p; simp only at this; subst this; exact List.mem_cons_self ..
    | false =>
      rw [heq] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem find_regVar_unique {l : List (Reg4 × Var)} (hnd : (l.map (·.2)).Nodup)
    {r : Reg4} {v : Var} (hm : (r, v) ∈ l) :
    l.find? (fun p => p.2 == v) = some (r, v) := by
  induction l with
  | nil => cases hm
  | cons p t ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hm with rfl | ht
    · simp [List.find?]
    · have hne : (p.2 == v) = false := by
        cases h : (p.2 == v)
        · rfl
        · have heq : p.2 = v := eq_of_beq h
          exact absurd (heq ▸ List.mem_map.2 ⟨(r, v), ht, rfl⟩) hnd.1
      simp only [List.find?, hne]
      exact ih hnd.2 ht

theorem entryVal_reg {f : Fn} (hnd : (f.regVar.map (·.2)).Nodup) (ιp : Val) (s0 : State)
    {r : Reg4} {v : Var} (hm : (r, v) ∈ f.regVar) :
    entryVal f ιp s0 v = Int.ofNat (s0.reg r).toNat := by
  unfold entryVal
  rw [find_regVar_unique hnd hm]

theorem entryVal_param {f : Fn} (hdisj : ∀ v ∈ f.regVar.map (·.2), v ∉ f.sig.params)
    (ιp : Val) (s0 : State) {y : Var} (hy : y ∈ f.sig.params) :
    entryVal f ιp s0 y = ιp y := by
  unfold entryVal
  cases hf : f.regVar.find? (fun p => p.2 == y) with
  | none => rfl
  | some p =>
    have hm := List.mem_of_find?_eq_some hf
    have heq : p.2 = y := by simpa using List.find?_some hf
    exact absurd (heq ▸ hy) (hdisj p.2 (List.mem_map.2 ⟨p, hm, rfl⟩))

theorem IExpr.eval_congr_vars (e : IExpr) {ι₁ ι₂ : Val} (h : ∀ x ∈ e.vars, ι₁ x = ι₂ x) :
    e.eval ι₁ = e.eval ι₂ := by
  unfold IExpr.eval
  congr 1
  have go : ∀ ts : List (Int × Var), (∀ x ∈ ts.map (·.2), ι₁ x = ι₂ x) →
      (ts.map fun t => t.1 * ι₁ t.2).sum = (ts.map fun t => t.1 * ι₂ t.2).sum := by
    intro ts
    induction ts with
    | nil => intro _; rfl
    | cons t r ih =>
      intro hts
      simp only [List.map_cons, List.sum_cons]
      have h1 : ι₁ t.2 = ι₂ t.2 := hts t.2 (List.mem_cons_self ..)
      have h2 := ih (fun x hx => hts x (List.mem_cons_of_mem _ hx))
      rw [h1, h2]
  exact go e.terms h

theorem Constr.eval_congr_vars (p : Constr) {ι₁ ι₂ : Val} (h : ∀ x ∈ p.vars, ι₁ x = ι₂ x) :
    p.eval ι₁ = p.eval ι₂ := by
  induction p with
  | tt | ff => rfl
  | le a b | eq a b =>
    simp only [Constr.vars, List.mem_append] at h
    simp only [Constr.eval,
      IExpr.eval_congr_vars a (fun x hx => h x (.inl hx)),
      IExpr.eval_congr_vars b (fun x hx => h x (.inr hx))]
  | dvd c e =>
    simp only [Constr.eval, IExpr.eval_congr_vars e h]
  | and p q ihp ihq | or p q ihp ihq =>
    simp only [Constr.vars, List.mem_append] at h
    simp only [Constr.eval, ihp (fun x hx => h x (.inl hx)), ihq (fun x hx => h x (.inr hx))]
  | not p ih =>
    simp only [Constr.eval, ih h]
  | mul z x y =>
    simp only [Constr.vars, List.mem_append] at h
    simp only [Constr.eval,
      IExpr.eval_congr_vars z (fun v hv => h v (.inl (.inl hv))),
      IExpr.eval_congr_vars x (fun v hv => h v (.inl (.inr hv))),
      IExpr.eval_congr_vars y (fun v hv => h v (.inr hv))]

/-- A field fact carries over to another valuation that agrees on the borrows' variables and
    gives the (other) value the same meaning. -/
theorem FieldOk.transfer {σ : NoCompiler.Typed.Sig} {ι ι' : Val} {m : Addr32 → Byte} {g g' : FieldFact}
    (hbase : ∀ b ∈ σ.borrow, ∀ x ∈ capVars b.cap, ι' x = ι x)
    (hcap : g'.cap = g.cap) (hoff : g'.off = g.off) (hbyte : g'.byte = g.byte)
    (hval : if g.byte = true then g'.val.eval ι' = g.val.eval ι
      else g'.val.eval ι' % 2 ^ 32 = g.val.eval ι % 2 ^ 32)
    (h : FieldOk σ ι m g) : FieldOk σ ι' m g' := by
  obtain ⟨b, bc, hb, hk, hgd, ho, hf⟩ := h
  have hbm : b ∈ σ.borrow := List.mem_of_getElem? hb
  have hB : bc.base.eval ι' = bc.base.eval ι :=
    IExpr.eval_congr_vars _ fun x hx => hbase b hbm x (by simp [capVars, hk, hx])
  have hL : bc.len.eval ι' = bc.len.eval ι :=
    IExpr.eval_congr_vars _ fun x hx => hbase b hbm x (by simp [capVars, hk, hx])
  refine ⟨b, bc, hcap ▸ hb, hk, hgd, hoff ▸ ho, ?_⟩
  unfold NoCompiler.Typed.CapW.fieldHolds at hf ⊢
  rw [hoff, hbyte]
  cases hgb : g.byte
  · simp only [hgb, Bool.false_eq_true, ↓reduceIte] at hf hval ⊢
    obtain ⟨h1, h2, h3⟩ := hf
    refine ⟨by rw [hL]; exact h1, by rw [hB]; exact h2, ?_⟩
    unfold Logic.HasIntW at h3 ⊢
    rw [hB, hval]; exact h3
  · simp only [hgb, ↓reduceIte] at hf hval ⊢
    obtain ⟨h1, h2⟩ := hf
    exact ⟨by rw [hL]; exact h1, by rw [hB, hval]; exact h2⟩

structure SigFacts (σ : NoCompiler.Typed.Sig) : Prop where
  noTake : σ.take = []
  noGive : σ.give = []
  borrowOk : ∀ b ∈ σ.borrow, b.outFields = [] ∧
    ∃ bc, b.cap.kind = .bytes bc ∧ (∀ g ∈ bc.fields, g.w4 = true ∧ g.byte = false) ∧
      bc.heap = false ∧ b.cap.guard = .tt
  inRegsLt : ∀ p ∈ σ.inRegs, p.1.val < 14
  outRegsLt : ∀ p ∈ σ.outRegs, p.1.val < 15
  outRegsVars : ∀ p ∈ σ.outRegs, ∀ v ∈ p.2.vars, v ∈ σ.params ∨ v ∈ σ.outVars
  postVars : ∀ v ∈ σ.post.vars, v ∈ σ.params ∨ v ∈ σ.outVars
  inRegsVars : ∀ p ∈ σ.inRegs, ∀ v ∈ p.2.vars, v ∈ σ.params
  preVars : ∀ v ∈ σ.pre.vars, v ∈ σ.params
  borrowVars : ∀ b ∈ σ.borrow, ∀ v ∈ capVars b.cap, v ∈ σ.params

/-- The checked function's own signature (`sigOkWith true`): borrows may carry fields and
    `outFields`. -/
structure SigFactsF (σ : NoCompiler.Typed.Sig) : Prop where
  noTake : σ.take = []
  noGive : σ.give = []
  borrowOk : ∀ b ∈ σ.borrow, ∃ bc, b.cap.kind = .bytes bc ∧ bc.heap = false
  inRegsLt : ∀ p ∈ σ.inRegs, p.1.val < 14
  outRegsLt : ∀ p ∈ σ.outRegs, p.1.val < 15
  outRegsVars : ∀ p ∈ σ.outRegs, ∀ v ∈ p.2.vars, v ∈ σ.params ∨ v ∈ σ.outVars
  postVars : ∀ v ∈ σ.post.vars, v ∈ σ.params ∨ v ∈ σ.outVars
  inRegsVars : ∀ p ∈ σ.inRegs, ∀ v ∈ p.2.vars, v ∈ σ.params
  preVars : ∀ v ∈ σ.pre.vars, v ∈ σ.params
  borrowVars : ∀ b ∈ σ.borrow, ∀ v ∈ capVars b.cap, v ∈ σ.params
  outFieldsVars : ∀ b ∈ σ.borrow, ∀ g ∈ b.outFields, ∀ v ∈ g.ty.vars, v ∈ σ.params ∨ v ∈ σ.outVars

theorem sigOkF_spec {σ : NoCompiler.Typed.Sig} (h : NoCompiler.ISA.Armv7EM.Typed.Fn.sigOkWith true σ = true) : SigFactsF σ := by
  unfold NoCompiler.ISA.Armv7EM.Typed.Fn.sigOkWith at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, Bool.true_or, true_and] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht, hg⟩, hb⟩, hir⟩, hor⟩, horv⟩, hpv⟩, hirv⟩, hprv⟩, hbv⟩, hofv⟩ := h
  refine ⟨ht, hg, ?_, hir, hor, horv, hpv, hirv, hprv, hbv, hofv⟩
  intro b hbm
  have hkind := hb b hbm
  cases hk : b.cap.kind with
  | token _ => rw [hk] at hkind; cases hkind
  | bytes bc =>
    rw [hk] at hkind
    simp only [Bool.and_eq_true, Bool.true_or, true_and, Bool.not_eq_true', beq_iff_eq] at hkind
    exact ⟨bc, rfl, hkind.1⟩

theorem sigOk_spec {σ : NoCompiler.Typed.Sig} (h : Fn.sigOk σ = true) : SigFacts σ := by
  unfold Fn.sigOk NoCompiler.ISA.Armv7EM.Typed.Fn.sigOkWith at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, Bool.false_or, Bool.false_eq_true, false_or] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht, hg⟩, hb⟩, hir⟩, hor⟩, horv⟩, hpv⟩, hirv⟩, hprv⟩, hbv⟩, -⟩ := h
  refine ⟨ht, hg, ?_, hir, hor, horv, hpv, hirv, hprv, hbv⟩
  intro b hbm
  obtain ⟨hof, hkind⟩ := hb b hbm
  cases hk : b.cap.kind with
  | token _ => rw [hk] at hkind; cases hkind
  | bytes bc =>
    rw [hk] at hkind
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.false_or]
      at hkind
    exact ⟨hof, bc, rfl, hkind.1.1, hkind.1.2, hkind.2⟩

structure StructFacts (f : Fn) : Prop where
  sigF : SigFactsF f.sig
  entryEven : f.entry.getLsbD 0 = false
  offsetsLen : f.offsets.length ≥ 2
  offsetsHead : f.offsets.head? = some 0
  offsetsOk : NoCompiler.ISA.Armv7EM.Typed.Fn.offsetsOk f.offsets = true
  noWrap : f.entry.toNat + f.byteSize < 0xF0000000
  hasRegs : ∀ r ∈ NoCompiler.ISA.Armv7EM.Reg4.lr :: preservedRegs, (f.regVar.lookup r).isSome = true
  noPc : ∀ p ∈ f.regVar, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc
  tysNoPc : ∀ p ∈ f.types, ∀ q ∈ p.2.regs, q.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc
  regVarNodup : (f.regVar.map (·.2)).Nodup
  paramsNodup : f.sig.params.Nodup
  regVarDisj : ∀ v ∈ f.regVar.map (·.2), v ∉ f.sig.params ∧ v < f.fresh
  paramsFresh : ∀ v ∈ f.sig.params, v < f.fresh
  outVarsOk : ∀ v ∈ f.sig.outVars, v ∉ f.protectedVars ∧ v < f.fresh
  loopsOk : ∀ L ∈ f.loops, L.head ≤ L.last ∧ L.last < f.size ∧
    (∀ v ∈ L.vars, v < f.fresh) ∧ (∀ v ∈ L.meas.vars, v < f.fresh)
  loopsOrd : NoCompiler.ISA.Armv7EM.Typed.Fn.loopsOrdered f.loops = true
  calleesOk : ∀ p ∈ f.callees, p.1.getLsbD 0 = false ∧ p.1.toNat < 0xF0000000 ∧
    SigFacts p.2 ∧ (!p.2.isPartial || f.sig.isPartial) = true ∧ p.2.params.Nodup ∧ p.2.outVars.Nodup ∧
    ∀ v ∈ p.2.outVars, v ∉ p.2.params
  itWf : f.itTypesWf = true

theorem structOk_spec {f : Fn} (h : f.structOk = true) : StructFacts f := by
  unfold Fn.structOk at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, he⟩, hlen⟩, hhd⟩, hoff⟩, hnw⟩, hregs⟩, hnpc⟩, htys⟩, hnd⟩, hpnd⟩, hrvd⟩,
    hpf⟩, hov⟩, hlok⟩, hlo⟩, hcok⟩, hitwf⟩ := h
  refine ⟨sigOkF_spec hs, he, hlen, eq_of_beq hhd, hoff, hnw, hregs, hnpc, htys, hnd, hpnd,
    fun v hv => ⟨(hrvd v hv).1, (hrvd v hv).2⟩, hpf,
    fun v hv => ⟨(hov v hv).1, (hov v hv).2⟩,
    fun L hL => ⟨(hlok L hL).1.1.1, (hlok L hL).1.1.2, (hlok L hL).1.2, (hlok L hL).2⟩,
    hlo, fun p hp =>
      ⟨(hcok p hp).1.1.1.1.1.1, (hcok p hp).1.1.1.1.1.2, sigOk_spec (hcok p hp).1.1.1.1.2,
       (hcok p hp).1.1.1.2, (hcok p hp).1.1.2, (hcok p hp).1.2, (hcok p hp).2⟩, hitwf⟩

theorem offsetsOk_mono : ∀ (l : List Nat) (k : Nat),
    NoCompiler.ISA.Armv7EM.Typed.Fn.offsetsOk l = true → k < l.length - 1 → l.getD k 0 < l.getD (l.length - 1) 0
  | [], _, h, _ => by cases h
  | [_], _, _, hk => by simp at hk
  | a :: b :: rest, 0, h, _ => by
    unfold NoCompiler.ISA.Armv7EM.Typed.Fn.offsetsOk at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    have hab : a < b := by rcases h.1 with rfl | rfl <;> omega
    cases rest with
    | nil => simpa using hab
    | cons c cs =>
      have ih := offsetsOk_mono (b :: c :: cs) 0 h.2 (by simp)
      simp only [List.getD_eq_getElem?_getD, List.length_cons] at ih ⊢
      have : (a :: b :: c :: cs)[(c :: cs).length + 1]? = (b :: c :: cs)[(c :: cs).length]? := rfl
      simpa [this] using Nat.lt_trans hab ih
  | a :: b :: rest, k + 1, h, hk => by
    unfold NoCompiler.ISA.Armv7EM.Typed.Fn.offsetsOk at h
    simp only [Bool.and_eq_true] at h
    have ih := offsetsOk_mono (b :: rest) k h.2 (by simp at hk ⊢; omega)
    simpa [List.getD_eq_getElem?_getD] using ih

theorem pcOf_mem {f : Fn} (sf : StructFacts f) {k : Nat} (hk : k < f.size) :
    Machine.Dom.mem [(f.entry, f.byteSize)] (f.pcOf k) := by
  have hlt : f.offOf k < f.byteSize := offsetsOk_mono f.offsets k sf.offsetsOk hk
  have hnw := sf.noWrap
  have hsub : f.pcOf k - f.entry = BitVec.ofNat 32 (f.offOf k) := by
    unfold Fn.pcOf; bv_omega
  simp only [Machine.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq, hsub,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  exact hlt

theorem loopsOrdered_pairwise : ∀ (ls : List NoCompiler.Typed.Loop),
    NoCompiler.ISA.Armv7EM.Typed.Fn.loopsOrdered ls = true →
    (ls.map fun L => ({ head := L.head, last := L.last, meas := fun ι => L.meas.eval ι } : Core.Span Val)).Pairwise Core.Span.Before
  | [], _ => .nil
  | L :: rest, h => by
    unfold NoCompiler.ISA.Armv7EM.Typed.Fn.loopsOrdered at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    refine .cons ?_ (loopsOrdered_pairwise rest h.2)
    intro K hK
    obtain ⟨L', hL', rfl⟩ := List.mem_map.1 hK
    exact h.1 L' hL'

theorem baseFacts_hold {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val} {D : Dom32}
    (sf : StructFacts f) (he : Entry D f.entry s0_alias)
    (heq : s0_alias = E.s0)
    (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0) (h : Holds f E S s ι) :
    ∀ p ∈ f.hypsOf S, p.holds ι := by
  subst heq
  intro p hp
  rcases List.mem_append.1 hp with hf | hb
  · exact h.facts p hf
  · unfold NoCompiler.ISA.Armv7EM.Typed.Fn.baseFacts at hb
    rcases List.mem_append.1 hb with hb | hkept
    case inr =>
      -- `in` bindings of kept registers (`in sp: int(e)`): congruent to the entry variable
      unfold NoCompiler.ISA.Armv7EM.Typed.Fn.inKept at hkept
      obtain ⟨⟨r', e'⟩, hmi, hfilt⟩ := List.mem_filterMap.1 hkept
      cases hlook : f.regVar.lookup (regOfTyped r') with
      | none => rw [hlook] at hfilt; cases hfilt
      | some v =>
        rw [hlook] at hfilt; cases hfilt
        have hreg := hpre.1 (r', e') hmi
        have hm : (regOfTyped r', v) ∈ f.regVar := lookup_mem hlook
        have hv : ι v = Int.ofNat (E.s0.reg (regOfTyped r')).toNat := by
          rw [h.prot v (List.mem_append_right _ (List.mem_map.2 ⟨_, hm, rfl⟩))]
          exact entryVal_reg sf.regVarNodup E.ιp E.s0 hm
        have hιp : ∀ x ∈ f.sig.params, ι x = E.ιp x := fun x hx => by
          rw [h.prot x (List.mem_append_left _ hx)]
          exact entryVal_param (fun v hv => (sf.regVarDisj v hv).1) E.ιp E.s0 hx
        have hvars := sf.sigF.inRegsVars (r', e') hmi
        have heq : e'.eval ι = e'.eval E.ιp :=
          IExpr.eval_congr_vars e' (fun x hx => hιp x (hvars x hx))
        simp only [eqMod32, Constr.holds, Constr.eval, IExpr.eval_sub, IExpr.eval_var,
          decide_eq_true_eq, hv, heq, Int.ofNat_eq_natCast]
        unfold HasInt32 at hreg
        dsimp only at hreg
        omega
    rcases List.mem_append.1 hb with hb | hlem
    case inr =>
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hlem
      exact Lemma.fact_holds l ι
    rcases List.mem_append.1 hb with hsp_lr | hcap
    · rcases List.mem_append.1 hsp_lr with hsp | hlr
      · cases hspv : f.spVar with
        | none => simp [NoCompiler.ISA.Armv7EM.Typed.Fn.spExpr, hspv] at hsp
        | some v =>
          have hm : (NoCompiler.ISA.Armv7EM.Reg4.sp, v) ∈ f.regVar := lookup_mem hspv
          have hv : ι v = Int.ofNat (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat := by
            rw [h.prot v (List.mem_append_right _ (List.mem_map.2 ⟨_, hm, rfl⟩))]
            exact entryVal_reg sf.regVarNodup E.ιp E.s0 hm
          simp only [NoCompiler.ISA.Armv7EM.Typed.Fn.spExpr, hspv, Option.map_some, List.mem_cons, List.not_mem_nil, or_false] at hsp
          rcases hsp with rfl | rfl | rfl
          · have hst := hpre.2.2.2.2.2
            simp [Constr.holds, Constr.eval, hv]; omega
          · have hlt := (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp).isLt
            simp [Constr.holds, Constr.eval, Constr.lt, hv]; omega
          · have hal := he.spAligned
            unfold aligned32 at hal
            simp [Constr.holds, Constr.eval, hv]; omega
      · cases hlrv : f.lrVar with
        | none => simp [NoCompiler.ISA.Armv7EM.Typed.Fn.lrExpr, hlrv] at hlr
        | some v =>
          have hm : (NoCompiler.ISA.Armv7EM.Reg4.lr, v) ∈ f.regVar := lookup_mem hlrv
          have hv : ι v = Int.ofNat (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.lr).toNat := by
            rw [h.prot v (List.mem_append_right _ (List.mem_map.2 ⟨_, hm, rfl⟩))]
            exact entryVal_reg sf.regVarNodup E.ιp E.s0 hm
          simp only [NoCompiler.ISA.Armv7EM.Typed.Fn.lrExpr, hlrv, Option.map_some, List.mem_cons, List.not_mem_nil, or_false] at hlr
          rcases hlr with rfl | rfl
          · simp [Constr.holds, Constr.eval, hv]
          · have hlt := (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.lr).isLt
            simp [Constr.holds, Constr.eval, Constr.lt, hv]; omega
    · unfold NoCompiler.ISA.Armv7EM.Typed.Fn.capFacts at hcap
      obtain ⟨b, hbm, hbp⟩ := List.mem_flatMap.1 hcap
      obtain ⟨bc, hkind, _⟩ := sf.sigF.borrowOk b hbm
      rw [hkind] at hbp
      by_cases hguard : b.cap.guard = .tt
      case neg => simp [hguard] at hbp
      simp only [hguard, beq_self_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hbp
      have hvalid := hpre.2.2.1 b.cap (List.mem_append_left _ (List.mem_map.2 ⟨b, hbm, rfl⟩))
      unfold capValid32 at hvalid
      rw [hkind, hguard] at hvalid
      obtain ⟨hb0, hl0, hsum, _, _⟩ := hvalid rfl
      have hιp : ∀ x ∈ f.sig.params, ι x = E.ιp x := fun x hx => by
        rw [h.prot x (List.mem_append_left _ hx)]
        exact entryVal_param (fun v hv => (sf.regVarDisj v hv).1) E.ιp E.s0 hx
      have hvars := sf.sigF.borrowVars b hbm
      have hbe : bc.base.eval ι = bc.base.eval E.ιp :=
        IExpr.eval_congr_vars bc.base fun x hx => hιp x (hvars x (by simp [capVars, hkind, hx]))
      have hle : bc.len.eval ι = bc.len.eval E.ιp :=
        IExpr.eval_congr_vars bc.len fun x hx => hιp x (hvars x (by simp [capVars, hkind, hx]))
      rcases hbp with rfl | rfl | rfl
      · simp [Constr.holds, Constr.eval, hbe]; omega
      · simp [Constr.holds, Constr.eval, hle]; omega
      · simp [Constr.holds, Constr.eval, hbe, hle]; omega

/-! ## Subtyping, entry, and return soundness -/

theorem sub_sound {f : Fn} {E : Env32} {S S' : Ty} {θ : Subst} {s : State} {ι : Val} {D : Dom32}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S s ι) (hsub : f.sub S S' θ = true) :
    Holds f E S' s (IExpr.upd ι θ) := by
  have hH := baseFacts_hold sf he rfl hpre h
  unfold Fn.sub at hsub
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hsub
  obtain ⟨⟨⟨⟨⟨⟨hprot, hit⟩, hregs⟩, hslots⟩, hfl⟩, hfacts⟩, hfld⟩ := hsub
  have hupd_prot : ∀ x ∈ f.protectedVars, IExpr.upd ι θ x = entryVal f E.ιp E.s0 x := by
    intro x hx
    unfold IExpr.upd
    cases hl : θ.lookup x with
    | none => exact h.prot x hx
    | some e =>
      have hm := lookup_mem hl
      have hnp := hprot (x, e) hm
      simp only [decide_eq_true_eq] at hnp
      exact absurd hx hnp
  refine ⟨h.live, h.it.trans hit, hupd_prot, ?_, ?_, ?_, ?_, h.frame, ?_⟩
  · intro ⟨r, e'⟩ hm
    have hr := hregs (r, e') hm
    cases hlook : S.reg r with
    | none => rw [hlook] at hr; cases hr
    | some e =>
      rw [hlook] at hr
      have he1 := h.regs (r, e) (lookup_mem hlook)
      have heq := ent_sound hr ι hH
      have he2 := hasInt32_of_eqMod32 he1 heq
      simp only [HasInt32, Logic.HasIntW] at he2 ⊢
      simpa [IExpr.eval_subst] using he2
  · intro p hp
    have hf := ent_sound (hfacts p hp) ι hH
    unfold Constr.holds at hf ⊢
    simpa [Constr.eval_subst] using hf
  · intro fl' hfl'
    rw [hfl'] at hfl
    cases hsf : S.flags with
    | none => rw [hsf] at hfl; cases hfl
    | some fl =>
      rw [hsf] at hfl
      simp only [Bool.and_eq_true, beq_iff_eq] at hfl
      obtain ⟨⟨hsubeq, ha⟩, hb⟩ := hfl
      obtain ⟨va, vb, hva, hvb, hN, hZ, hC, hV⟩ := h.flags fl hsf
      have hva' := hasInt32_of_eqMod32 hva (ent_sound ha ι hH)
      have hvb' := hasInt32_of_eqMod32 hvb (ent_sound hb ι hH)
      refine ⟨va, vb, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold HasInt32 at hva' ⊢; simpa [IExpr.eval_subst] using hva'
      · unfold HasInt32 at hvb' ⊢; simpa [IExpr.eval_subst] using hvb'
      · simpa [hsubeq] using hN
      · simpa [hsubeq] using hZ
      · simpa [hsubeq] using hC
      · simpa [hsubeq] using hV
  · intro ⟨c, e'⟩ hm
    have hs := hslots (c, e') hm
    cases hlook : S.getSlot4 c with
    | none => rw [hlook] at hs; cases hs
    | some e =>
      rw [hlook] at hs
      obtain ⟨h1, h2, h3, h4⟩ := h.slots4 (c, e) (lookup_mem hlook)
      have h4' := hasInt32_of_eqMod32 (h4.hasIntW (by decide)) (ent_sound hs ι hH)
      refine ⟨h1, h2, h3, NoCompiler.Typed.SlotVal.of_hasIntW (by decide) ?_⟩
      unfold HasInt32 at h4'
      unfold Logic.HasIntW
      simpa [IExpr.eval_subst] using h4'
  · intro g' hg'
    obtain ⟨g, hg, hgm⟩ := List.any_eq_true.1 (hfld g' hg')
    simp only [Bool.and_eq_true, beq_iff_eq] at hgm
    obtain ⟨⟨⟨hc, ho⟩, hb⟩, hent⟩ := hgm
    have hv := ent_sound hent ι hH
    refine FieldOk.transfer (g := g) (fun b hb x hx => ?_) hc.symm ho.symm hb.symm ?_ (h.fld g hg)
    · have hxp : x ∈ f.protectedVars := List.mem_append_left _ (sf.sigF.borrowVars b hb x hx)
      rw [hupd_prot x hxp, h.prot x hxp]
    · cases hgb : g.byte
      · simp only [hgb, Bool.false_eq_true, ↓reduceIte] at hv ⊢
        simp only [eqMod32, Constr.holds, Constr.eval, IExpr.eval_sub, IExpr.eval_subst,
          decide_eq_true_eq] at hv
        omega
      · simp only [hgb, ↓reduceIte] at hv ⊢
        simp only [Constr.holds, Constr.eval, IExpr.eval_subst, decide_eq_true_eq] at hv
        omega

theorem entryTy_holds {f : Fn} {T : TokEnv32} {ιp : Val} {F : TokFp32} {s0 : State} {D : Dom32}
    (sf : StructFacts f) (he : Entry D f.entry s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig T ιp F s0) :
    Holds f ⟨T, ιp, F, s0⟩ f.entryTy s0 (entryVal f ιp s0) := by
  have hιp : ∀ x ∈ f.sig.params, entryVal f ιp s0 x = ιp x := fun x hx =>
    entryVal_param (fun v hv => (sf.regVarDisj v hv).1) ιp s0 hx
  refine ⟨he.live, he.itClear, (fun _ _ => rfl), ?_, ?_, (fun _ h => nomatch h), (fun _ h => nomatch h),
    (fun _ _ => rfl), ?_⟩
  · intro ⟨r, e⟩ hm
    unfold NoCompiler.ISA.Armv7EM.Typed.Fn.entryTy at hm
    dsimp only at hm
    rcases List.mem_append.1 hm with hk | hi
    · obtain ⟨⟨r', v⟩, hmv, heq⟩ := List.mem_map.1 hk
      cases heq
      exact hasInt32_of_toNat (entryVal_reg sf.regVarNodup ιp s0 hmv)
    · have hf := (List.mem_filter.1 hi).1
      obtain ⟨⟨r', e'⟩, hmi, heq⟩ := List.mem_map.1 hf
      cases heq
      have hreg := hpre.1 (r', e') hmi
      have hvars := sf.sigF.inRegsVars (r', e') hmi
      simp only [HasInt32, Logic.HasIntW] at hreg ⊢
      rwa [IExpr.eval_congr_vars e' (fun x hx => hιp x (hvars x hx))]
  · intro p hp
    unfold NoCompiler.ISA.Armv7EM.Typed.Fn.entryTy at hp
    dsimp only at hp
    rcases List.mem_cons.1 hp with rfl | hex
    · have hp0 := hpre.2.1
      unfold Constr.holds at hp0 ⊢
      rwa [Constr.eval_congr_vars f.sig.pre (fun x hx => hιp x (sf.sigF.preVars x hx))]
    · obtain ⟨⟨r', e'⟩, hmi, hfilt⟩ := List.mem_filterMap.1 hex
      cases hlook : f.regVar.lookup (regOfTyped r') with
      | none => rw [hlook] at hfilt; cases hfilt
      | some v =>
        rw [hlook] at hfilt; cases hfilt
        have hreg := hpre.1 (r', e') hmi
        have hv := entryVal_reg sf.regVarNodup ιp s0 (lookup_mem hlook)
        have hvars := sf.sigF.inRegsVars (r', e') hmi
        have heq := IExpr.eval_congr_vars e' (fun x hx => hιp x (hvars x hx))
        simp only [eqMod32, Constr.holds, Constr.eval, IExpr.eval_sub, IExpr.eval_var,
          decide_eq_true_eq, hv, heq, Int.ofNat_eq_natCast]
        unfold HasInt32 at hreg
        dsimp only at hreg
        omega
  · intro g hg
    have hg : g ∈ f.entryFields := hg
    unfold NoCompiler.ISA.Armv7EM.Typed.Fn.entryFields at hg
    obtain ⟨⟨b, i⟩, hbi, hg⟩ := List.mem_flatMap.1 hg
    have hbget : f.sig.borrow[i]? = some b := List.mem_zipIdx_iff_getElem?.1 hbi
    have hbm : b ∈ f.sig.borrow := List.mem_of_getElem? hbget
    obtain ⟨bc, hk, _⟩ := sf.sigF.borrowOk b hbm
    by_cases hguard : b.cap.guard = .tt
    case neg => simp [hk, hguard] at hg
    simp only [hk, hguard, beq_self_eq_true, ↓reduceIte, List.mem_map] at hg
    obtain ⟨gf, hgf, rfl⟩ := hg
    have hvalid := hpre.2.2.1 b.cap (List.mem_append_left _ (List.mem_map.2 ⟨b, hbm, rfl⟩))
    unfold capValid32 at hvalid
    rw [hk, hguard] at hvalid
    obtain ⟨_, _, _, hfs, _⟩ := hvalid rfl
    have h0 : FieldOk f.sig ιp s0.mem ⟨i, Int.ofNat gf.off, gf.ty, gf.byte⟩ :=
      ⟨b, bc, hbget, hk, hguard, Int.natCast_nonneg _, by
        have := hfs gf hgf
        obtain ⟨o, t, by', w⟩ := gf
        cases by'
        · cases w
          · simpa using this
          · -- an `i32` field: the aligned word there is its value modulo 2^32
            unfold NoCompiler.Typed.CapW.fieldHolds at this ⊢
            simp only [Bool.false_eq_true, ↓reduceIte] at this ⊢
            obtain ⟨hlen, hal, _, _, hval⟩ := this
            refine ⟨by simpa using hlen, by simpa using hal, ?_⟩
            unfold HasIntW NoCompiler.Typed.readW
            rw [BitVec.toNat_ofNat]
            simp only [Int.ofNat_eq_natCast, Int.toNat_natCast] at hval ⊢
            generalize readLE _ _ 4 = n at hval ⊢
            omega
        · unfold NoCompiler.Typed.CapW.fieldHolds at this ⊢
          simpa using this⟩
    refine FieldOk.transfer (fun b' hb' x hx => hιp x (sf.sigF.borrowVars b' hb' x hx)) rfl rfl rfl
      ?_ h0
    have hty : gf.ty.eval (entryVal f ιp s0) = gf.ty.eval ιp :=
      IExpr.eval_congr_vars _ fun x hx => hιp x (sf.sigF.borrowVars b hbm x
        (by simp only [capVars, hk, List.mem_append, List.mem_flatMap]; exact .inr (.inr ⟨gf, hgf, hx⟩)))
    split <;> simp [hty]


theorem retOk_sound {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val} {D : Dom32}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S s ι) (hret : f.retOk S = true) :
    Preserved E.s0 s ∧ NoCompiler.ISA.Armv7EM.Typed.Sig32.Post f.sig E.T E.ιp E.F E.s0 s := by
  have hH := baseFacts_hold sf he rfl hpre h
  unfold Fn.retOk at hret
  dsimp only at hret
  split at hret
  · cases hret
  · rename_i hpres_not_false
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at hpres_not_false
    have hpres := hpres_not_false
    simp only [Bool.and_eq_true, List.all_eq_true] at hret
    have hPres : Preserved E.s0 s := by
      intro r hr
      have h1 := hpres r hr
      cases hsr : S.reg r with
      | none => rw [hsr] at h1; cases h1
      | some e =>
        rw [hsr] at h1
        cases hrv : f.regVar.lookup r with
        | none => rw [hrv] at h1; cases h1
        | some v =>
          rw [hrv] at h1
          have he1 := h.regs (r, e) (lookup_mem hsr)
          have he2 := hasInt32_of_eqMod32 he1 (ent_sound h1 ι hH)
          have hv : ι v = Int.ofNat (E.s0.reg r).toNat := by
            rw [h.prot v (List.mem_append_right _ (List.mem_map.2 ⟨_, lookup_mem hrv, rfl⟩))]
            exact entryVal_reg sf.regVarNodup E.ιp E.s0 (lookup_mem hrv)
          exact hasInt32_eq he2 (hasInt32_of_toNat hv)
    -- Build exit valuation ι' agreeing with E.ιp outside outVars and with IExpr.upd ι θout on outVars
    let θout : Subst :=
      f.sig.outRegs.filterMap fun (r, e') =>
        match e'.asVar, S.reg (regOfTyped r) with
        | some x, some e => if x ∈ f.sig.outVars then some (x, e) else none
        | _, _ => none
    let ι' : Val := fun x => if x ∈ f.sig.outVars then IExpr.upd ι θout x else E.ιp x
    have hι'_eq : ∀ x, (x ∈ f.sig.params ∨ x ∈ f.sig.outVars) → ι' x = IExpr.upd ι θout x := by
      intro x hx
      by_cases ho : x ∈ f.sig.outVars
      · simp [ι', ho]
      · simp only [ι', ho, ↓reduceIte]
        have hp : x ∈ f.sig.params := hx.resolve_right ho
        have hnone : θout.lookup x = none := by
          cases hl : θout.lookup x with
          | none => rfl
          | some e =>
            have hm := lookup_mem hl
            obtain ⟨⟨r', e'⟩, _, hf⟩ := List.mem_filterMap.1 hm
            cases h1 : e'.asVar with
            | none => simp [h1] at hf
            | some x' =>
              cases h2 : S.reg (regOfTyped r') with
              | none => simp [h1, h2] at hf
              | some e0 =>
                simp only [h1, h2] at hf
                split at hf
                · rename_i hxo; cases hf; exact absurd hxo ho
                · cases hf
        simp only [IExpr.upd, hnone]
        rw [h.prot x (List.mem_append_left _ hp)]
        exact (entryVal_param (fun v hv => (sf.regVarDisj v hv).1) E.ιp E.s0 hp).symm
    refine ⟨hPres, ι', E.F, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; simp [ι', hx]
    · intro ⟨r, e'⟩ hm
      have hr := hret.1.1 (r, e') hm
      cases hsr : S.reg (regOfTyped r) with
      | none => rw [hsr] at hr; cases hr
      | some e =>
        rw [hsr] at hr
        have he1 := hasInt32_of_eqMod32 (h.regs (_, e) (lookup_mem hsr)) (ent_sound hr ι hH)
        unfold HasInt32 at he1 ⊢
        rw [IExpr.eval_congr_vars e' (fun x hx => hι'_eq x (sf.sigF.outRegsVars (r, e') hm x hx))]
        change ((s.reg (regOfTyped r)).toNat : Int) % 2 ^ 32 = (e'.subst θout).eval ι % 2 ^ 32 at he1
        simpa [IExpr.eval_subst] using he1
    · have hp := ent_sound hret.1.2 ι hH
      unfold Constr.holds at hp ⊢
      rw [Constr.eval_congr_vars f.sig.post (fun x hx => hι'_eq x (sf.sigF.postVars x hx))]
      change (f.sig.post.subst θout).eval ι = true at hp
      simpa [Constr.eval_subst] using hp
    · -- Exit caps: same as entry borrows (no outFields, no give, no take)
      intro c hc
      unfold NoCompiler.Typed.Sig.exitCaps at hc
      rw [sf.sigF.noGive, List.append_nil] at hc
      obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hc
      obtain ⟨bc, hkind, hbh⟩ := sf.sigF.borrowOk b hbm
      have hvalid := hpre.2.2.1 b.cap (List.mem_append_left _ (List.mem_map.2 ⟨b, hbm, rfl⟩))
      unfold capValid32 at hvalid ⊢
      unfold Borrow.exitCap
      rw [hkind] at hvalid ⊢
      dsimp only
      intro hgx
      have hιp : ∀ x ∈ f.sig.params, ι' x = E.ιp x := fun x hx => by
        have hno : x ∉ f.sig.outVars := fun ho =>
          (sf.outVarsOk x ho).1 (List.mem_append_left _ hx)
        simp [ι', hno]
      have hvars := sf.sigF.borrowVars b hbm
      have hgE : b.cap.guard.holds E.ιp := by
        unfold Constr.holds at hgx ⊢
        rwa [Constr.eval_congr_vars b.cap.guard (ι₁ := E.ιp) (ι₂ := ι')
          (fun x hx => (hιp x (hvars x (by simp [capVars, hx]))).symm)]
      obtain ⟨hb0, hl0, hsum, _, _⟩ := hvalid hgE
      have hbe : bc.base.eval ι' = bc.base.eval E.ιp :=
        IExpr.eval_congr_vars bc.base fun x hx => hιp x (hvars x (by simp [capVars, hkind, hx]))
      have hle : bc.len.eval ι' = bc.len.eval E.ιp :=
        IExpr.eval_congr_vars bc.len fun x hx => hιp x (hvars x (by simp [capVars, hkind, hx]))
      refine ⟨hbe.symm ▸ hb0, hle.symm ▸ hl0, by omega, ?_, ?_⟩
      · intro g hg
        obtain ⟨i, hbi⟩ : ∃ i, f.sig.borrow[i]? = some b := List.mem_iff_getElem?.1 hbm
        have hany := hret.2 (b, i) (List.mem_zipIdx_iff_getElem?.2 hbi) g hg
        simp only [Bool.not_eq_true'] at hany
        obtain ⟨hgw, hany⟩ := hany
        obtain ⟨h', hh', hm⟩ := List.any_eq_true.1 hany
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        obtain ⟨⟨⟨hc, ho⟩, hby⟩, hent⟩ := hm
        have hv := ent_sound hent ι hH
        have hιι : ∀ x ∈ f.sig.params, ι' x = ι x := fun x hx => by
          rw [hιp x hx, h.prot x (List.mem_append_left _ hx)]
          exact (entryVal_param (fun v hv => (sf.regVarDisj v hv).1) E.ιp E.s0 hx).symm
        have hty : g.ty.eval ι' = (g.ty.subst θout).eval ι := by
          rw [IExpr.eval_subst]
          exact IExpr.eval_congr_vars _ fun x hx => hι'_eq x (sf.sigF.outFieldsVars b hbm g hg x hx)
        have hfo := FieldOk.transfer (ι' := ι') (g' := ⟨i, Int.ofNat g.off, g.ty, g.byte⟩)
          (fun b' hb' x hx => hιι x (sf.sigF.borrowVars b' hb' x hx)) hc.symm ho.symm hby.symm
          (by
            have hv0 : (if g.byte then Constr.eq h'.val (g.ty.subst θout)
                else eqMod32 h'.val (g.ty.subst θout)).holds ι := hv
            rw [hby]
            cases hgb : g.byte
            · simp only [hgb, Bool.false_eq_true, ↓reduceIte, eqMod32, Constr.holds, Constr.eval,
                IExpr.eval_sub, decide_eq_true_eq] at hv0 ⊢
              rw [hty]; omega
            · simp only [hgb, ↓reduceIte, Constr.holds, Constr.eval, decide_eq_true_eq] at hv0 ⊢
              rw [hty]; omega)
          (h.fld h' hh')
        obtain ⟨b', bc', hb', hk', _, _, hfh⟩ := hfo
        rw [hbi] at hb'; cases hb'
        rw [hkind] at hk'; cases hk'
        obtain ⟨o, t, by', w⟩ := g
        simp only at hgw; subst hgw
        unfold NoCompiler.Typed.CapW.fieldHolds at hfh ⊢
        simpa using hfh
      · intro hhp; rw [hbh] at hhp; cases hhp
    · -- NoCompiler.Typed.CapW.Separated exitCaps: same ranges and modes as the entry borrows
      have hsep := hpre.2.2.2.1
      unfold NoCompiler.Typed.Sig.entryCaps at hsep
      unfold NoCompiler.Typed.Sig.exitCaps
      rw [sf.sigF.noTake, List.append_nil] at hsep
      rw [sf.sigF.noGive, List.append_nil]
      have hιp : ∀ x ∈ f.sig.params, ι' x = E.ιp x := fun x hx => by
        have hno : x ∉ f.sig.outVars := fun ho =>
          (sf.outVarsOk x ho).1 (List.mem_append_left _ hx)
        simp [ι', hno]
      have hex' : ∀ b : Borrow, (Borrow.exitCap b).exclusive = b.cap.exclusive ∧
          ∀ x, NoCompiler.Typed.CapW.fp ι' E.F (Borrow.exitCap b) x ↔ NoCompiler.Typed.CapW.fp ι' E.F b.cap x := by
        intro b
        unfold Borrow.exitCap
        cases hk : b.cap.kind with
        | bytes x =>
          simp [Cap.exclusive, hk, NoCompiler.Typed.CapW.fp, NoCompiler.Typed.CapW.regions,
            NoCompiler.Typed.CapW.bytesRegion]
        | token _ => exact ⟨rfl, fun _ => Iff.rfl⟩
      suffices hsep' : NoCompiler.Typed.CapW.Separated ι' E.F (f.sig.borrow.map (·.cap)) by
        intro i j hi hj hne hexc x hxi hxj
        have hi' : i < (f.sig.borrow.map (·.cap)).length := by simpa using hi
        have hj' : j < (f.sig.borrow.map (·.cap)).length := by simpa using hj
        simp only [List.getElem_map] at hexc hxi hxj
        refine hsep' i j hi' hj' hne ?_ x ?_ ?_
        · simpa [(hex' _).1] using hexc
        · simpa using ((hex' _).2 x).1 hxi
        · simpa using ((hex' _).2 x).1 hxj
      intro i j hi hj hne hex x hxi hxj
      have hfpEq : ∀ (k : Nat) (hk : k < (f.sig.borrow.map (·.cap)).length),
          NoCompiler.Typed.CapW.fp ι' E.F (f.sig.borrow.map (·.cap))[k] x ↔
          NoCompiler.Typed.CapW.fp E.ιp E.F (f.sig.borrow.map (·.cap))[k] x := by
        intro k hk
        have hkb : k < f.sig.borrow.length := by simpa using hk
        have hbm : f.sig.borrow[k] ∈ f.sig.borrow := List.getElem_mem hkb
        obtain ⟨bc, hkind, _⟩ := sf.sigF.borrowOk f.sig.borrow[k] hbm
        have hvars := sf.sigF.borrowVars f.sig.borrow[k] hbm
        have hbg : f.sig.borrow[k].cap.guard.eval ι' = f.sig.borrow[k].cap.guard.eval E.ιp :=
          Constr.eval_congr_vars _ fun y hy => hιp y (hvars y (by simp [capVars, hy]))
        have hbe : bc.base.eval ι' = bc.base.eval E.ιp :=
          IExpr.eval_congr_vars bc.base fun y hy => hιp y (hvars y (by simp [capVars, hkind, hy]))
        have hle : bc.len.eval ι' = bc.len.eval E.ιp :=
          IExpr.eval_congr_vars bc.len fun y hy => hιp y (hvars y (by simp [capVars, hkind, hy]))
        simp [NoCompiler.Typed.CapW.fp, NoCompiler.Typed.CapW.regions, NoCompiler.Typed.CapW.bytesRegion, Machine.Region.ofInt, hkind, hbg, hbe, hle, Constr.eval]
      exact hsep i j hi hj hne hex x ((hfpEq i hi).1 hxi) ((hfpEq j hj).1 hxj)
    · -- fresh is empty (no tokens, no give)
      intro c hc
      unfold NoCompiler.Typed.Sig.fresh at hc
      rw [sf.sigF.noGive, List.append_nil] at hc
      have ⟨hm, htok⟩ := List.mem_filter.1 hc
      obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hm
      obtain ⟨_, hkind, _⟩ := sf.sigF.borrowOk b hbm
      rw [hkind] at htok; cases htok
    · intro r hr _; exact hr

/-! ## Memory permission, alignment, and stack-slot lemmas -/

theorem stackCovers_sound {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val} {D : Dom32}
    {ea : IExpr} {a : Addr32} {width align : Nat}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S s ι) (ha : HasInt32 ι a ea) (halign : align ≥ 1)
    (hc : f.stackCovers S ea width align = true) :
    aligned32 a align ∧ ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).canWrite a width := by
  have hH := baseFacts_hold sf he rfl hpre h
  unfold NoCompiler.ISA.Armv7EM.Typed.Fn.stackCovers at hc
  cases hspv : f.spVar with
  | none => simp [NoCompiler.ISA.Armv7EM.Typed.Fn.spExpr, hspv] at hc
  | some v =>
    simp only [NoCompiler.ISA.Armv7EM.Typed.Fn.spExpr, hspv, Option.map_some, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hc
    obtain ⟨⟨hal, hlo⟩, hhi⟩ := hc
    have hm : (NoCompiler.ISA.Armv7EM.Reg4.sp, v) ∈ f.regVar := lookup_mem hspv
    have hv : ι v = Int.ofNat (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat := by
      rw [h.prot v (List.mem_append_right _ (List.mem_map.2 ⟨_, hm, rfl⟩))]
      exact entryVal_reg sf.regVarNodup E.ιp E.s0 hm
    have hlo' := ent_sound hlo ι hH
    have hhi' := ent_sound hhi ι hH
    simp only [Constr.holds, Constr.eval, IExpr.eval_sub, IExpr.eval_add, IExpr.eval_var,
      IExpr.eval_lit, decide_eq_true_eq, hv, Int.ofNat_eq_natCast] at hlo' hhi'
    have hst := hpre.2.2.2.2.2
    have hspLt := (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp).isLt
    have hea : (a.toNat : Int) = ea.eval ι := hasInt32_toNat_eq ha (by omega) (by omega)
    have hAlign : aligned32 a align :=
      NoCompiler.Typed.alignCheck_sound (fun p hp => ent_sound hp ι hH) halign hea hal
    refine ⟨hAlign, fun i hi => ?_⟩
    refine ⟨Spec.stackRegion E.s0 f.sig.stack, ?_, ?_⟩
    · simp [Spec.perm, NoCompiler.ISA.Armv7EM.Typed.Sig32.spec]
    · apply Machine.Region.covers_mem_add (n := width) _ i hi
      exact Machine.Region.below_covers (top := E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp) hst (by omega) (by omega)

/-- A usable borrow's guard holds, at entry and now. -/
theorem guardOk_sound {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val} {D : Dom32}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S s ι) {b : Borrow} (hbm : b ∈ f.sig.borrow)
    (hg : NoCompiler.ISA.Armv7EM.Typed.Fn.guardOk (f.hypsOf S) b = true) : b.cap.guard.holds E.ιp ∧ b.cap.guard.holds ι := by
  have hH := baseFacts_hold sf he rfl hpre h
  have hι : b.cap.guard.holds ι := by
    unfold NoCompiler.ISA.Armv7EM.Typed.Fn.guardOk at hg
    simp only [Bool.or_eq_true, beq_iff_eq] at hg
    rcases hg with ht | he'
    · rw [ht]; rfl
    · exact ent_sound he' ι hH
  refine ⟨?_, hι⟩
  have hιp : ∀ x ∈ f.sig.params, ι x = E.ιp x := fun x hx => by
    rw [h.prot x (List.mem_append_left _ hx)]
    exact entryVal_param (fun v hv => (sf.regVarDisj v hv).1) E.ιp E.s0 hx
  have hvars := sf.sigF.borrowVars b hbm
  unfold Constr.holds at hι ⊢
  rwa [Constr.eval_congr_vars b.cap.guard (ι₁ := E.ιp) (ι₂ := ι)
    (fun x hx => (hιp x (hvars x (by simp [capVars, hx]))).symm)]

theorem capCovers_sound {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val} {D : Dom32}
    {ea : IExpr} {a : Addr32} {width align : Nat} {needWrite : Bool}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S s ι) (ha : HasInt32 ι a ea) (hwidth : width ≥ 1) (halign : align ≥ 1)
    (hc : f.capCovers S ea width align needWrite = true) :
    aligned32 a align ∧
    (∃ b ∈ f.sig.borrow,
      (∀ i, i < width → NoCompiler.Typed.CapW.fp E.ιp E.F b.cap (a + BitVec.ofNat 32 i)) ∧
      (needWrite = true → NoCompiler.Typed.Cap.exclusive b.cap = true)) ∧
    (if needWrite then ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).canWrite a width
     else ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).canRead a width) := by
  have hH := baseFacts_hold sf he rfl hpre h
  have hent : ∀ p, ent (f.hypsOf S) p = true → p.holds ι := fun p hp => ent_sound hp ι hH
  unfold NoCompiler.ISA.Armv7EM.Typed.Fn.capCovers at hc
  dsimp only at hc
  split at hc
  · cases hc
  rename_i hal'
  have hal : NoCompiler.Typed.alignCheck (ent (f.hypsOf S)) align ea = true := by simpa using hal'
  obtain ⟨b, hbm, hbc⟩ := List.any_eq_true.1 hc
  obtain ⟨bc, hkind, _⟩ := sf.sigF.borrowOk b hbm
  rw [hkind] at hbc
  simp only [Bool.and_eq_true] at hbc
  obtain ⟨hgok, hbc⟩ := hbc
  have hgE := (guardOk_sound sf he hpre h hbm hgok).1
  have hbg : b.cap.guard.eval E.ιp = true := hgE
  have hιp : ∀ x ∈ f.sig.params, ι x = E.ιp x := fun x hx => by
    rw [h.prot x (List.mem_append_left _ hx)]
    exact entryVal_param (fun v hv => (sf.regVarDisj v hv).1) E.ιp E.s0 hx
  have hvars := sf.sigF.borrowVars b hbm
  have hbe : bc.base.eval ι = bc.base.eval E.ιp :=
    IExpr.eval_congr_vars bc.base fun x hx => hιp x (hvars x (by simp [capVars, hkind, hx]))
  have hle : bc.len.eval ι = bc.len.eval E.ιp :=
    IExpr.eval_congr_vars bc.len fun x hx => hιp x (hvars x (by simp [capVars, hkind, hx]))
  have hcm : b.cap ∈ f.sig.entryCaps := List.mem_append_left _ (List.mem_map.2 ⟨b, hbm, rfl⟩)
  have hvalid := hpre.2.2.1 b.cap hcm
  unfold capValid32 at hvalid; rw [hkind] at hvalid
  obtain ⟨hb0, hl0, hsum, _, _⟩ := hvalid hgE
  obtain ⟨hmode, hea, hcov⟩ := NoCompiler.Typed.byteAccessCheck_covers hent hwidth
    (by rw [hbe]; exact hb0) (by rw [hle]; exact hl0) (by rw [hbe, hle]; exact hsum) ha hbc
  have hAlign : aligned32 a align := NoCompiler.Typed.alignCheck_sound hent halign hea hal
  have hreg : NoCompiler.Typed.CapW.bytesRegion 32 ι bc = NoCompiler.Typed.CapW.bytesRegion 32 E.ιp bc := by
    simp [NoCompiler.Typed.CapW.bytesRegion, hbe, hle]
  rw [hreg] at hcov
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hmode
  have hmemR := NoCompiler.Typed.entryCap_region_mem (F := E.F) hcm hkind hbg
  have hfp : ∀ i, i < width → NoCompiler.Typed.CapW.fp E.ιp E.F b.cap (a + BitVec.ofNat 32 i) := fun i hi => by
    refine ⟨NoCompiler.Typed.CapW.bytesRegion 32 E.ιp bc, ?_, Machine.Region.covers_mem_add hcov i hi⟩
    simp [NoCompiler.Typed.CapW.regions, hbg, hkind, Constr.eval]
  have hperm : if needWrite then ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).canWrite a width
      else ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).canRead a width := by
    cases needWrite with
    | true =>
      have hrw : bc.mode = .rw := hmode.resolve_left (by simp)
      have hex : b.cap.exclusive = true := by simp [NoCompiler.Typed.Cap.exclusive, hkind, hrw]
      rw [if_pos hex] at hmemR
      intro i hi
      refine ⟨NoCompiler.Typed.CapW.bytesRegion 32 E.ιp bc, ?_, Machine.Region.covers_mem_add hcov i hi⟩
      simp only [Spec.perm, NoCompiler.ISA.Armv7EM.Typed.Sig32.spec, List.mem_append]
      left; exact hmemR
    | false =>
      intro i hi
      refine ⟨NoCompiler.Typed.CapW.bytesRegion 32 E.ιp bc, ?_, Machine.Region.covers_mem_add hcov i hi⟩
      simp only [Spec.perm, NoCompiler.ISA.Armv7EM.Typed.Sig32.spec, List.mem_append]
      cases hcmode : bc.mode with
      | ro =>
        have hex : b.cap.exclusive = false := by simp [NoCompiler.Typed.Cap.exclusive, hkind, hcmode]
        rw [if_neg (by simp [hex])] at hmemR
        left; exact hmemR
      | rw =>
        have hex : b.cap.exclusive = true := by simp [NoCompiler.Typed.Cap.exclusive, hkind, hcmode]
        rw [if_pos hex] at hmemR
        right; left; exact hmemR
  have hexcl : needWrite = true → NoCompiler.Typed.Cap.exclusive b.cap = true := by
    intro hnw
    have hrw : bc.mode = .rw := hmode.resolve_left (by simp [hnw])
    simp [NoCompiler.Typed.Cap.exclusive, hkind, hrw]
  exact ⟨hAlign, ⟨b, hbm, hfp, hexcl⟩, hperm⟩

theorem memAccessOk_sound {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val} {D : Dom32}
    {ea : IExpr} {a : Addr32} {width align : Nat} {needWrite : Bool}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S s ι) (ha : HasInt32 ι a ea) (hwidth : width ≥ 1) (halign : align ≥ 1)
    (hm : f.memAccessOk S ea width align needWrite = true) :
    aligned32 a align ∧
    (if needWrite then ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).canWrite a width
     else ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).canRead a width) := by
  unfold NoCompiler.ISA.Armv7EM.Typed.Fn.memAccessOk at hm
  rcases Bool.or_eq_true_iff.1 hm with hst | hcap
  · obtain ⟨hal, hwr⟩ := stackCovers_sound sf he hpre h ha halign hst
    refine ⟨hal, ?_⟩
    cases needWrite
    · exact Machine.Perm.canRead_of_canWrite hwr
    · exact hwr
  · obtain ⟨hal, _, hperm⟩ := capCovers_sound sf he hpre h ha hwidth halign hcap
    exact ⟨hal, hperm⟩

theorem stackOffset_sound {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    {ea : IExpr} {a : Addr32} {width align : Nat} {c : Int}
    (sf : StructFacts f) (h : Holds f E S s ι) (ha : HasInt32 ι a ea)
    (hs : f.stackOffset? S ea width align = some c) :
    a = E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp + BitVec.ofInt 32 c ∧
    -(Int.ofNat f.sig.stack) ≤ c ∧ c + Int.ofNat width ≤ 0 ∧ c % Int.ofNat align = 0 := by
  unfold NoCompiler.ISA.Armv7EM.Typed.Fn.stackOffset? at hs
  cases hspv : f.spVar with
  | none => simp [NoCompiler.ISA.Armv7EM.Typed.Fn.spExpr, hspv] at hs
  | some v =>
    simp only [NoCompiler.ISA.Armv7EM.Typed.Fn.spExpr, hspv, Option.map_some] at hs
    split at hs
    · rename_i hemp
      split at hs
      · rename_i hcond
        cases hs
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        have hm : (NoCompiler.ISA.Armv7EM.Reg4.sp, v) ∈ f.regVar := lookup_mem hspv
        have hv : ι v = Int.ofNat (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat := by
          rw [h.prot v (List.mem_append_right _ (List.mem_map.2 ⟨_, hm, rfl⟩))]
          exact entryVal_reg sf.regVarNodup E.ιp E.s0 hm
        have hlin : (ea.sub (.var v)).eval ι = (ea.sub (.var v)).toLin.c := by
          rw [← IExpr.eval_toLin]
          unfold Lin.eval
          have hnil : (ea.sub (.var v)).toLin.t = [] := List.isEmpty_iff.1 hemp
          simp [hnil, Lin.evalT]
        simp only [IExpr.eval_sub, IExpr.eval_var, hv] at hlin
        have ha2 : HasInt32 ι (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp + BitVec.ofInt 32 (ea.sub (.var v)).toLin.c) ea := by
          have h1 := hasInt32_add_int (ea.sub (.var v)).toLin.c (hasInt32_of_toNat (ι := ι) (w := E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp) (x := v) hv)
          unfold HasInt32 at h1 ⊢
          simp only [IExpr.eval_add, IExpr.eval_var, IExpr.eval_lit, hv] at h1
          omega
        exact ⟨hasInt32_eq ha ha2, hcond.1.1, hcond.1.2, hcond.2⟩
      · cases hs
    · cases hs

/-! ## Memory read/write roundtrip and slot preservation lemmas -/

theorem cap_write_disj_slot {f : Fn} {E : Env32} {a : Addr32} {w : Nat} {c : Int}
    (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (hb : ∃ b ∈ f.sig.borrow, ∀ j < w, NoCompiler.Typed.CapW.fp E.ιp E.F b.cap (a + BitVec.ofNat 32 j))
    (hc1 : -(Int.ofNat f.sig.stack) ≤ c) (hc2 : c + 4 ≤ 0) :
    ∀ i < 4, ∀ j < w, (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp + BitVec.ofInt 32 c) + BitVec.ofNat 32 i ≠ a + BitVec.ofNat 32 j := by
  obtain ⟨b, hbm, hfp⟩ := hb
  intro i hi j hj heq
  have hmemStack : (Spec.stackRegion E.s0 f.sig.stack).mem ((E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.sp + BitVec.ofInt 32 c) + BitVec.ofNat 32 i) :=
    NoCompiler.Typed.frame_byte_mem hpre.2.2.2.2.2 hc1 (by omega)
  have hdisj := hpre.2.2.2.2.1 b.cap (List.mem_append_left _ (List.mem_map.2 ⟨b, hbm, rfl⟩))
    (a + BitVec.ofNat 32 j) (hfp j hj)
  exact hdisj (heq ▸ hmemStack)

/-! ## Edge + rank soundness -/

def Fn.rk (f : Fn) (a : Nat × Val) : List Nat :=
  Core.rank f.spans f.size a.1 a.2

theorem edgeOk_sound {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val} {D : Dom32} {k k' : Nat}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (hk : k < f.size) (h : Holds f E S s ι) (hedge : f.edgeOk k k' S = true) :
    k' < f.size ∧ ∃ S' ι', f.tyAt k' = some S' ∧ Holds f E S' s ι' ∧
      (f.sig.isPartial = true ∨ Core.RankLt (f.rk (k', ι')) (f.rk (k, ι))) := by
  have hH := baseFacts_hold sf he rfl hpre h
  unfold Fn.edgeOk at hedge
  split at hedge
  · cases hedge
  · rename_i hlt_k'
    have hk' : k' < f.size := Nat.lt_of_not_le hlt_k'
    cases hty : f.tyAt k' with
    | none => rw [hty] at hedge; cases hedge
    | some S' =>
      rw [hty] at hedge
      dsimp only at hedge
      split at hedge
      · cases hedge
      · rename_i hsub_not_false
        have hsub : f.sub S S' (f.inferSubst S S') = true := by
          simpa using hsub_not_false
        let θ := f.inferSubst S S'
        let ι' := IExpr.upd ι θ
        have hholds' : Holds f E S' s ι' := sub_sound sf he hpre h hsub
        refine ⟨hk', S', ι', rfl, hholds', ?_⟩
        cases hpart : f.sig.isPartial
        case true => exact .inl rfl
        rw [hpart] at hedge
        simp only [Bool.false_eq_true, ↓reduceIte] at hedge
        refine .inr ?_
        unfold Fn.rk
        apply Core.rank_lt (loopsOrdered_pairwise f.loops sf.loopsOrd) hk hk'
        · intro K hK hin hin' hor
          obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hK
          by_cases hkk' : k < k'
          · rw [if_pos hkk'] at hedge
            rw [List.all_eq_true] at hedge
            have hL_eq := hedge L hL
            have hcond : (decide (L.head ≤ k) && decide (k ≤ L.last) && decide (L.head ≤ k') && decide (k' ≤ L.last)) = true := by
              simp [hin.1, hin.2, hin'.1, hin'.2]
            simp only [hcond, ↓reduceIte] at hL_eq
            have heq := ent_sound hL_eq ι hH
            simp only [Constr.holds, Constr.eval, IExpr.eval_subst, decide_eq_true_eq] at heq
            exact heq
          · have hne : L.head ≠ k' := hor.resolve_left hkk'
            rw [if_neg hkk'] at hedge
            cases hfind : f.loops.find? (fun L => L.head == k' && L.head ≤ k && k ≤ L.last) with
            | none => rw [hfind] at hedge; cases hedge
            | some L0 =>
              rw [hfind] at hedge
              simp only [Bool.and_eq_true, List.all_eq_true] at hedge
              have hL0p := List.find?_some hfind
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL0p
              have hltHead : L.head < L0.head := by
                have : L.head ≤ k' := hin'.1
                omega
              have hLeq := hedge.2 L hL
              have h1 : L.head < L0.head := hltHead
              have h2 : L.head ≤ k := hin.1
              have h3 : k ≤ L.last := hin.2
              simp only [h1, h2, h3, decide_true, and_self, ↓reduceIte] at hLeq
              have heq := ent_sound hLeq ι hH
              simp only [Constr.holds, Constr.eval, IExpr.eval_subst, decide_eq_true_eq] at heq
              exact heq
        · intro hle
          have hnotlt : ¬ (k < k') := Nat.not_lt.2 hle
          rw [if_neg hnotlt] at hedge
          cases hfind : f.loops.find? (fun L => L.head == k' && L.head ≤ k && k ≤ L.last) with
          | none => rw [hfind] at hedge; cases hedge
          | some L =>
            rw [hfind] at hedge
            simp only [Bool.and_eq_true, List.all_eq_true] at hedge
            have hLm : L ∈ f.loops := List.mem_of_find?_eq_some hfind
            have hLprop := List.find?_some hfind
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hLprop
            have hge0 := ent_sound hedge.1.1 ι hH
            have hdec := ent_sound hedge.1.2 ι hH
            simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_lit, IExpr.eval_add,
              IExpr.eval_subst, decide_eq_true_eq] at hge0 hdec
            exact ⟨{ head := L.head, last := L.last, meas := fun ι => L.meas.eval ι },
              List.mem_map.2 ⟨L, hLm, rfl⟩, hLprop.1.1, ⟨hLprop.1.2, hLprop.2⟩, hge0, by dsimp only [ι', θ]; omega⟩

end NoCompiler.ISA.Armv7EM.Typed
