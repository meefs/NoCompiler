import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness.Step
import NoCompiler.Typed.Point.Affine
import NoCompiler.Machine.MOp.Transfer

namespace NoCompiler.ISA.Armv7EM.Typed

open NoCompiler.Machine NoCompiler.Typed NoCompiler.Logic

end NoCompiler.ISA.Armv7EM.Typed

namespace NoCompiler.ISA.Armv7EM.Lowering
open NoCompiler.Machine NoCompiler.Typed NoCompiler.Logic NoCompiler.ISA.Armv7EM.Typed

private theorem typedOperand_sound {f : Fn} {E : Env32} {S : Typed.Ty} {ι : Val}
    {m : MState 32 Reg Aux} (h : Holds f E S (unview m) ι) {scratch : Option IExpr}
    (hs : ∀ x, scratch = some x → HasInt32 ι (m.reg none) x) :
    ∀ r x, typedOperand S scratch r = some x → HasInt32 ι (m.reg r) x := by
  intro r x hx
  cases r with
  | none => exact hs _ hx
  | some r =>
    by_cases hn : r = NoCompiler.ISA.Armv7EM.Reg4.pc
    · simp [typedOperand, typedReg, hn] at hx
    · simp [typedOperand, typedReg, hn] at hx
      simpa [unview, State.reg, hn, HasInt32, HasIntW] using h.regs (r, x) (Typed.lookup_mem hx)

theorem constantWord_sound {ι : Val} {e : IExpr} {word v : Word32}
    (he : HasInt32 ι word e) (hv : constantWord e = some v) : word = v := by
  rcases e with ⟨c, terms⟩
  cases terms <;> simp [constantWord] at hv
  subst v
  exact HasIntW.word_eq (e := .lit c) he (HasIntW.ofInt c)

private theorem foldOperands_sound {m : MState 32 Reg Aux} {reg : Reg → Option Word32}
    {pc : Addr32} (hr : ∀ r v, reg r = some v → m.reg r = v) (hp : m.pc = pc)
    (e : VExp 32 Reg) : (foldOperands reg pc e).eval m = e.eval m := by
  have fold (a : VExp 32 Reg) : (foldKnown reg pc a).eval m = a.eval m := by
    unfold foldKnown
    split
    · rename_i h
      exact (Machine.Known.eval_sound hr hp (by simp) h).symm
    · rfl
  induction e <;> simp_all [foldOperands, VExp.eval, fold]

theorem affineWith_sound {f : Fn} {E : Env32} {S : Typed.Ty} {ι : Val} {pc : Addr32}
    {m : MState 32 Reg Aux} {e : VExp 32 Reg} {v : IExpr} {scratch : Option IExpr}
    (h : Holds f E S (unview m) ι) (hpc : m.pc = pc) (hev : affine S pc e scratch = some v)
    (hs : ∀ x, scratch = some x → HasInt32 ι (m.reg none) x) :
    HasInt32 ι (e.eval m) v := by
  have hr := typedOperand_sound h hs
  have hk : ∀ r v, knownTypedReg S scratch r = some v → m.reg r = v := by
    intro r v hv
    cases hx : typedOperand S scratch r with
    | none => simp [knownTypedReg, hx] at hv
    | some x =>
      simp [knownTypedReg, hx] at hv
      exact constantWord_sound (hr r x hx) hv
  have hpc' : HasInt32 ι m.pc (.lit (Int.ofNat pc.toNat)) := by
    rw [hpc]; exact HasIntW.lit_toNat pc
  cases hknown : Machine.Known.eval (knownTypedReg S scratch) pc (fun _ => none) e with
  | some word =>
    simp [affine, hknown] at hev
    subst v
    rw [Machine.Known.eval_sound (s := m) hk hpc (by simp) hknown]
    exact HasIntW.lit_toNat word
  | none =>
    simp only [affine, hknown] at hev
    cases ha : NoCompiler.Typed.Affine.eval (fun x : Word32 => .lit x.toInt)
        (typedOperand S scratch) (.lit (Int.ofNat pc.toNat)) e with
    | none =>
      simp only [ha, Option.orElse_none, Option.orElse_some, Option.some.injEq] at hev
      rw [← foldOperands_sound hk hpc e]
      exact NoCompiler.Typed.Affine.eval_sound NoCompiler.Typed.Affine.signedLiteral_sound hr hpc' hev
    | some u =>
      simp only [ha, Option.orElse_none, Option.orElse_some, Option.some.injEq] at hev
      subst v
      exact NoCompiler.Typed.Affine.eval_sound NoCompiler.Typed.Affine.signedLiteral_sound hr hpc' ha

theorem affine_sound {f : Fn} {E : Env32} {S : Typed.Ty} {ι : Val} {pc : Addr32}
    {m : MState 32 Reg Aux} {e : VExp 32 Reg} {v : IExpr}
    (h : Holds f E S (unview m) ι) (hpc : m.pc = pc) (hev : affine S pc e = some v) :
    HasInt32 ι (e.eval m) v :=
  affineWith_sound h hpc hev (by simp)

private theorem isU32_sound {H : List Constr} {n : IExpr} {ι : Val}
    (hh : ∀ p ∈ H, p.holds ι) (h : Fn.isU32 H n = true) :
    0 ≤ n.eval ι ∧ n.eval ι < 2 ^ 32 := by
  simp only [Fn.isU32, Bool.and_eq_true] at h
  have lo := ent_sound h.1 ι hh
  have hi := ent_sound h.2 ι hh
  simp [Constr.holds, Constr.eval, Constr.lt] at lo hi
  exact ⟨lo, by omega⟩

private def Fn.UnsignedOp.result (op : Fn.UnsignedOp) (n : Int) : Int :=
  match op with
  | .quotient k | .signedQuotient k => n / (↑(2 ^ k : Nat) : Int)
  | .remainder k => n % (↑(2 ^ k : Nat) : Int)
  | .clearLow k | .signedClearLow k => n - n % (↑(2 ^ k : Nat) : Int)

private theorem lowMaskBits_eq {m : Word32} {k : Nat} (h : Fn.lowMaskBits m = some k) :
    m.toNat = 2 ^ k - 1 := by
  simp only [Fn.lowMaskBits] at h
  split at h
  · cases h; assumption
  · contradiction

private theorem clearLow_toNat (v m : Word32) {k : Nat} (hm : m.toNat = 2 ^ k - 1) :
    (v &&& ~~~m).toNat = (v.toNat >>> k) <<< k := by
  rw [BitVec.toNat_and]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, BitVec.testBit_toNat (~~~m), BitVec.getLsbD_not,
    ← BitVec.testBit_toNat m, hm, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : i < k
  · simp [hi, show ¬k ≤ i by omega]
  · have he : k + (i - k) = i := by omega
    by_cases hw : i < 32
    · simp [hi, hw, show k ≤ i by omega, he]
    · have hz : v.toNat.testBit i = false := by
        rw [BitVec.testBit_toNat]; exact BitVec.getLsbD_of_ge v i (by omega)
      simp [hi, hw, show k ≤ i by omega, he, hz]

private theorem clearLow_eval (v m : Word32) {k : Nat} (hm : m.toNat = 2 ^ k - 1) :
    (Int.ofNat (v &&& ~~~m).toNat) = Int.ofNat v.toNat - (Int.ofNat v.toNat) % Int.ofNat (2 ^ k) := by
  rw [clearLow_toNat _ _ hm, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  let n := v.toNat
  let d := 2 ^ k
  change (↑(n / d * d) : Int) = (↑n : Int) - (↑n : Int) % ↑d
  rw [Int.natCast_mul, Int.natCast_ediv]
  have he := Int.ediv_mul_add_emod (↑n : Int) (↑d : Int)
  omega

private theorem and_set_sign (v m : Word32) (h : v.msb = false) :
    v &&& m = v &&& (m ||| 0x80000000#32) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  have bit : ∀ j : Fin 32, (0x80000000#32).getLsbD j.val = decide (j.val = 31) := by
    decide +kernel
  rw [bit ⟨i, hi⟩]
  by_cases e : i = 31
  · subst i
    rw [BitVec.msb_eq_getLsbD_last] at h
    change v.getLsbD 31 = false at h
    simp only [h, Bool.false_and]
  · simp [e]

private theorem unsignedShape_eval {m : MState 32 Reg Aux} {e input : VExp 32 Reg}
    {op : Fn.UnsignedOp} (h : Fn.unsignedShape e = some (op, input))
    (hsign : ∀ k, op = .signedQuotient k ∨ op = .signedClearLow k → (input.eval m).msb = false) :
    (Int.ofNat (e.eval m).toNat) = Fn.UnsignedOp.result op (Int.ofNat (input.eval m).toNat) := by
  cases e <;> simp [Fn.unsignedShape] at h
  case zext k a =>
    obtain ⟨hk, rfl, rfl⟩ := h
    have hlt : (a.eval m).toNat % 2 ^ k < 4294967296 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k))
        (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    have he : (a.eval m).toNat % 2 ^ k % 2 ^ 32 = (a.eval m).toNat % 2 ^ k :=
      Nat.mod_eq_of_lt hlt
    simp only [VExp.eval, Fn.UnsignedOp.result, BitVec.toNat_setWidth]
    rw [he]; rfl
  rename_i bin l r
  cases bin <;> cases r <;> try simp [Fn.unsignedShape] at h
  case and.lit mask =>
    cases hm : Fn.lowMaskBits mask with
    | some k =>
      simp [hm] at h
      obtain ⟨rfl, rfl⟩ := h
      have hmask := congrArg (fun x : Nat => Int.ofNat ((l.eval m).toNat &&& x)) (lowMaskBits_eq hm)
      simpa [VExp.eval, BinOp.eval, BitVec.toNat_and, Fn.UnsignedOp.result,
        Nat.and_two_pow_sub_one_eq_mod] using hmask
    | none =>
      cases hs : mask.msb <;> simp [hm, hs] at h
      · cases hk : Fn.lowMaskBits (~~~(mask ||| 0x80000000#32)) <;> simp [hk] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [VExp.eval, BinOp.eval, Fn.UnsignedOp.result]
        rw [and_set_sign _ _ (hsign _ (Or.inr rfl))]
        simpa using clearLow_eval (l.eval m) (~~~(mask ||| 0x80000000#32)) (lowMaskBits_eq hk)
      · cases hk : Fn.lowMaskBits (~~~mask) <;> simp [hk] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [VExp.eval, BinOp.eval, Fn.UnsignedOp.result]
        simpa using clearLow_eval (l.eval m) (~~~mask) (lowMaskBits_eq hk)
  case and.not a =>
    cases a <;> try simp [Fn.unsignedShape] at h
    rename_i mask
    cases hm : Fn.lowMaskBits mask with
    | none => simp [hm] at h
    | some k =>
      simp [hm] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa [VExp.eval, BinOp.eval, Fn.UnsignedOp.result] using
        clearLow_eval (l.eval m) mask (lowMaskBits_eq hm)
  case lshr.lit k =>
    obtain ⟨_, rfl, rfl⟩ := h
    simp [VExp.eval, BinOp.eval, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Fn.UnsignedOp.result]
  case ashr.lit k =>
    obtain ⟨_, rfl, rfl⟩ := h
    simp [VExp.eval, BinOp.eval, BitVec.toNat_sshiftRight_of_msb_false (hsign _ (Or.inl rfl)),
      Nat.shiftRight_eq_div_pow, Fn.UnsignedOp.result]

private theorem unsignedInput_sound {f : Fn} {E : Env32} {S : Ty} {ι : Val}
    {m : MState 32 Reg Aux} {pc : Addr32} {value : VExp 32 Reg}
    {scratch : Option IExpr} {reserve : Nat} {op : Fn.UnsignedOp} {n : IExpr}
    (hh : ∀ p ∈ f.hypsOf S, p.holds ι) (h : Holds f E S (unview m) ι) (hpc : m.pc = pc)
    (hs : ∀ x, scratch = some x → HasInt32 ι (m.reg none) x)
    (hi : f.unsignedInput S pc value scratch reserve = some (op, n)) :
    n.maxVar < f.transferFresh S reserve ∧
      (Int.ofNat (value.eval m).toNat) = Fn.UnsignedOp.result op (n.eval ι) ∧
      (op.isZero = true → value.eval m = 0#32) := by
  unfold Fn.unsignedInput at hi
  let folded := if (Fn.unsignedShape value).isSome then value else
    foldOperands (knownTypedReg S scratch) pc value
  have hk : ∀ r v, knownTypedReg S scratch r = some v → m.reg r = v := by
    intro r v hv
    cases hx : typedOperand S scratch r with
    | none => simp [knownTypedReg, hx] at hv
    | some x =>
      simp [knownTypedReg, hx] at hv
      exact constantWord_sound (typedOperand_sound h hs r x hx) hv
  have hfold : folded.eval m = value.eval m := by
    dsimp [folded]
    split
    · rfl
    · exact foldOperands_sound hk hpc value
  change (do
    let (o, input) ← Fn.unsignedShape folded
    let n ← affine S pc input scratch
    if n.maxVar < f.transferFresh S reserve && o.inputOk (f.hypsOf S) n
      then some (o, n) else none) = some (op, n) at hi
  cases shape : Fn.unsignedShape folded with
  | none => simp [shape] at hi
  | some p =>
    rcases p with ⟨o, input⟩
    cases ha : affine S pc input scratch <;> simp [shape, ha] at hi
    rename_i val
    obtain ⟨hu, rfl, rfl⟩ := hi
    have signed (k : Nat) (hk : o = .signedQuotient k ∨ o = .signedClearLow k) :
        0 ≤ val.eval ι ∧ val.eval ι < 2 ^ 31 := by
      rcases hk with rfl | rfl <;> exact isNonnegS32_sound hh hu.2
    have hn : 0 ≤ val.eval ι ∧ val.eval ι < (2 ^ 32 : Int) := by
      cases o with
      | signedQuotient k | signedClearLow k =>
        have hb := isNonnegS32_sound hh hu.2
        exact ⟨hb.1, by omega⟩
      | quotient _ | remainder _ | clearLow _ => exact isU32_sound hh hu.2
    have hv := hasInt32_toNat_eq (affineWith_sound h hpc ha hs) hn.1 hn.2
    have he := unsignedShape_eval (m := m) shape (fun k hk => by
      have hb := signed k hk
      rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]
      omega)
    have he' : Int.ofNat (value.eval m).toNat = Fn.UnsignedOp.result o (val.eval ι) :=
      (congrArg (fun w : Word32 => Int.ofNat w.toNat) hfold.symm).trans
        (he.trans (congrArg _ hv))
    refine ⟨hu.1, he', ?_⟩
    intro hz
    cases o <;> simp [Fn.UnsignedOp.isZero] at hz
    rename_i k
    have hb := isNonnegS32_sound hh hu.2
    have pow : (2 ^ 31 : Nat) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hz
    apply BitVec.eq_of_toNat_eq
    have hzero : Fn.UnsignedOp.result (.signedQuotient k) (val.eval ι) = 0 := by
      exact ((Int.ediv_emod_unique (r := val.eval ι) (q := 0)
        (Int.ofNat_lt.mpr (Nat.two_pow_pos k))).mpr
        ⟨by simp, hb.1, by omega⟩).1
    rw [hzero] at he'
    simpa using he'

private theorem unsignedFacts_value {op : Fn.UnsignedOp} {n q : IExpr} {ι : Val}
    (hq : q.eval ι = Fn.UnsignedOp.result op (n.eval ι)) :
    ∀ p ∈ op.facts n q, p.holds ι := by
  cases op with
  | quotient k | signedQuotient k =>
    let d : Int := ↑(2 ^ k : Nat)
    have hd : 0 < d := Int.ofNat_lt.mpr (Nat.two_pow_pos k)
    have hm := Int.mul_ediv_add_emod (n.eval ι) d
    have hlo := Int.emod_nonneg (n.eval ι) (Int.ne_of_gt hd)
    have hhi := Int.emod_lt_of_pos (n.eval ι) hd
    intro p hp
    simp only [Fn.UnsignedOp.facts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;>
      simp only [Constr.holds, Constr.lt, Constr.eval, IExpr.eval_smul, IExpr.eval_add,
        IExpr.eval_lit, decide_eq_true_eq]
    · change d * q.eval ι ≤ n.eval ι
      rw [hq]
      change d * (n.eval ι / d) ≤ n.eval ι
      omega
    · change n.eval ι + 1 ≤ d * q.eval ι + d
      rw [hq]
      change n.eval ι + 1 ≤ d * (n.eval ι / d) + d
      omega
  | remainder k =>
    let d : Int := ↑(2 ^ k : Nat)
    have hd : 0 < d := Int.ofNat_lt.mpr (Nat.two_pow_pos k)
    change q.eval ι = n.eval ι % d at hq
    intro p hp
    simp only [Fn.UnsignedOp.facts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [Constr.holds, Constr.lt, Constr.eval, IExpr.eval_add, IExpr.eval_lit,
        decide_eq_true_eq, hq]
      change n.eval ι % d + 1 ≤ d
      have := Int.emod_lt_of_pos (n.eval ι) hd
      omega
    · simp only [Constr.holds, Constr.eval, IExpr.eval_sub, decide_eq_true_eq, hq]
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
        (Int.emod_eq_of_lt (Int.emod_nonneg _ (Int.ne_of_gt hd)) (Int.emod_lt_of_pos _ hd)).symm

  | clearLow k | signedClearLow k =>
    let d : Int := ↑(2 ^ k : Nat)
    have hd : 0 < d := Int.ofNat_lt.mpr (Nat.two_pow_pos k)
    change q.eval ι = n.eval ι - n.eval ι % d at hq
    have hm := Int.mul_ediv_add_emod (n.eval ι) d
    have hlo := Int.emod_nonneg (n.eval ι) (Int.ne_of_gt hd)
    have hhi := Int.emod_lt_of_pos (n.eval ι) hd
    intro p hp
    simp only [Fn.UnsignedOp.facts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_add, IExpr.eval_lit,
        decide_eq_true_eq]
    · change q.eval ι % d = 0
      rw [show q.eval ι = d * (n.eval ι / d) by omega, Int.mul_emod_right]
    · omega
    · change n.eval ι + 1 ≤ q.eval ι + d
      omega

private theorem unsignedFacts_unique {op : Fn.UnsignedOp} {n q : IExpr} {ι : Val}
    (hlo : 0 ≤ q.eval ι) (hf : ∀ p ∈ op.facts n q, p.holds ι) :
    q.eval ι = Fn.UnsignedOp.result op (n.eval ι) := by
  cases op with
  | quotient k | signedQuotient k =>
    let d : Int := ↑(2 ^ k : Nat)
    have hd : 0 < d := Int.ofNat_lt.mpr (Nat.two_pow_pos k)
    have h₁ := hf (.le (q.smul d) n) (by simp [Fn.UnsignedOp.facts, d])
    have h₂ := hf (.lt n ((q.smul d).add (.lit d))) (by simp [Fn.UnsignedOp.facts, d])
    simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_smul, IExpr.eval_add,
      IExpr.eval_lit, decide_eq_true_eq] at h₁ h₂
    change q.eval ι = n.eval ι / d
    exact ((Int.ediv_emod_unique (a := n.eval ι) (q := q.eval ι)
      (r := n.eval ι - d * q.eval ι) hd).mpr ⟨by omega, by omega, by omega⟩).1.symm
  | remainder k =>
    have h₁ := hf (.lt q (.lit (Int.ofNat (2 ^ k)))) (by simp [Fn.UnsignedOp.facts])
    have h₂ := hf (.dvd (2 ^ k) (n.sub q)) (by simp [Fn.UnsignedOp.facts])
    simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_add,
      IExpr.eval_lit, IExpr.eval_sub, decide_eq_true_eq] at h₁ h₂
    change q.eval ι = n.eval ι % (Int.ofNat (2 ^ k))
    exact (Int.emod_eq_of_lt hlo (Int.lt_of_add_one_le h₁)).symm.trans
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h₂).symm

  | clearLow k | signedClearLow k =>
    let d : Int := ↑(2 ^ k : Nat)
    have hd : 0 < d := Int.ofNat_lt.mpr (Nat.two_pow_pos k)
    have h₁ := hf (.dvd (2 ^ k) q) (by simp [Fn.UnsignedOp.facts])
    have h₂ := hf (.le q n) (by simp [Fn.UnsignedOp.facts])
    have h₃ := hf (.lt n (q.add (.lit d))) (by simp [Fn.UnsignedOp.facts, d])
    simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_add,
      IExpr.eval_lit, decide_eq_true_eq] at h₁ h₂ h₃
    have hm : d * (q.eval ι / d) = q.eval ι := Int.mul_ediv_cancel_of_emod_eq_zero h₁
    have hrem := ((Int.ediv_emod_unique (a := n.eval ι) (q := q.eval ι / d)
      (r := n.eval ι - q.eval ι) hd).mpr ⟨by omega, by omega, by omega⟩).2
    change q.eval ι = n.eval ι - n.eval ι % d
    omega

theorem assignTransfer_sound {f : Fn} {E : Env32} {S S' : Typed.Ty} {ι : Val}
    {m : MState 32 Reg Aux} {pc : Addr32} {dest : Reg4} {reserve : Nat} {scratch : Option IExpr} {value : VExp 32 Reg}
    (sf : StructFacts f) (h : Holds f E S (unview m) ι) (hpc : m.pc = pc)
    (hs : ∀ x, scratch = some x → HasInt32 ι (m.reg none) x)
    (hc : f.assignTransfer S pc dest value scratch reserve = some S')
    (hh : ∀ p ∈ f.hypsOf S, p.holds ι) :
    ∃ m' ι', MOp.step sem m (.setReg (some dest) value) = (.ok m', []) ∧
      Holds f E S' (unview m') ι' ∧ (∀ x < f.transferFresh S reserve, ι' x = ι x) := by
  by_cases hd : dest = NoCompiler.ISA.Armv7EM.Reg4.pc
  · simp [NoCompiler.ISA.Armv7EM.Typed.Fn.assignTransfer, hd] at hc
  let word := value.eval m
  let m' := m.setReg (some dest) word
  have hm' : unview m' = (unview m).setReg dest word := by
    simp [m', unview, MState.setReg, State.setReg, hd]
  cases hv : affine S pc value scratch with
  | none =>
    simp [NoCompiler.ISA.Armv7EM.Typed.Fn.assignTransfer, hd, hv] at hc
    subst S'
    let x := f.transferFresh S reserve
    let ι' : Val := fun y => if y == x then Int.ofNat word.toNat else ι y
    have ⟨hnext, hlow⟩ := h.writeFresh_sound sf (x := x) hd (Nat.le_max_left ..)
      (NoCompiler.Machine.eval_lt_wordBound m value)
    cases hi : f.unsignedInput S pc value scratch reserve with
    | none =>
      exact ⟨m', ι', rfl, hm'.symm ▸ (by simpa only [Fn.assignUnsigned, hi] using hnext), hlow⟩
    | some p =>
      rcases p with ⟨op, n⟩
      have ⟨hmax, heval, hz⟩ := unsignedInput_sound hh h hpc hs hi
      by_cases hzero : op.isZero = true
      · have hw : HasInt32 ι word (.lit 0) := by
          have hv : word = 0#32 := hz hzero
          rw [hv]; exact HasIntW.ofInt 0
        exact ⟨m', ι, rfl, hm'.symm ▸ (by
          simpa only [Fn.assignUnsigned, hi, hzero, ↓reduceIte] using h.setReg_expr hd hw),
          fun _ _ => rfl⟩
      simp only [Fn.assignUnsigned, hi, hzero, Bool.false_eq_true, ↓reduceIte]
      cases hr : f.unsignedResult S op n with
      | none =>
        have hcongr : n.eval ι' = n.eval ι := by
          apply IExpr.eval_congr_vars
          intro y hy
          exact hlow y (Nat.lt_of_le_of_lt (IExpr.var_le_maxVar n hy) hmax)
        have hf := unsignedFacts_value (op := op) (n := n) (q := .var x) (ι := ι') (by
          rw [hcongr, ← heval]
          simp [ι', IExpr.eval_var, word])
        exact ⟨m', ι', rfl,
          hm'.symm ▸ (by simpa only [hr] using hnext.withFacts hf), hlow⟩
      | some q =>
        have hr' := hr
        unfold Fn.unsignedResult at hr'
        cases hfl : S.flags with
        | none => simp [hfl] at hr'
        | some fl =>
          simp [hfl] at hr'
          obtain ⟨hok, rfl⟩ := hr'
          have hq := unsignedFacts_unique (isU32_sound hh hok.1.2).1
            (fun p hp => ent_sound (hok.2 p hp) ι hh)
          have hw : HasInt32 ι word fl.a := by
            apply HasIntW.of_eq (HasIntW.lit_toNat (ι := ι) word)
            simpa [IExpr.eval_lit, word, hq] using heval
          exact ⟨m', ι, rfl, hm'.symm ▸ (by
            simpa only [hr] using h.setReg_expr hd hw), fun _ _ => rfl⟩
  | some x =>
    simp [NoCompiler.ISA.Armv7EM.Typed.Fn.assignTransfer, hd, hv] at hc
    subst S'
    exact ⟨m', ι, rfl, hm'.symm ▸ h.setReg_expr hd (affineWith_sound h hpc hv hs), fun _ _ => rfl⟩

theorem storeTransfer_sound {f : Fn} {E : Env32} {D : Dom32} {S S' : Typed.Ty} {ι : Val}
    {m : MState 32 Reg Aux} {pc : Addr32} {scratch : Option IExpr}
    {acc : Machine.Access} {addr value : VExp 32 Reg}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S (unview m) ι) (hpc : m.pc = pc)
    (hw : 1 ≤ acc.bytes) (hal : 1 ≤ acc.align)
    (hs : ∀ x, scratch = some x → HasInt32 ι (m.reg none) x)
    (hc : f.storeTransfer S pc acc addr value scratch = some S') :
    ∃ m' trace, MOp.step sem m (.store acc addr value) = (.ok m', trace) ∧
      Holds f E S' (unview m') ι ∧
      (∀ e ∈ trace, e.allowedBy ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0)) := by
  cases hea : affine S pc addr scratch with
  | none => simp [NoCompiler.ISA.Armv7EM.Typed.Fn.storeTransfer, hea] at hc
  | some ea =>
    by_cases hck : f.memAccessOk S ea acc.bytes acc.align true = true
    · simp [NoCompiler.ISA.Armv7EM.Typed.Fn.storeTransfer, NoCompiler.ISA.Armv7EM.Typed.Fn.storeAt, hea, hck] at hc
      subst S'
      have ha := affineWith_sound h hpc hea hs
      have ⟨halign, hwritable⟩ := memAccessOk_sound sf he hpre h ha hw hal hck
      have ⟨hnext, _, _⟩ := storeUpdate_sound (word := value.eval m) (value := affine S pc value scratch)
        sf he hpre h ha
        (fun _ hv => affineWith_sound h hpc hv hs) hw hal hck
      let a := addr.eval m
      let v := value.eval m
      refine ⟨{ m with mem := writeLE m.mem a v.toNat acc.bytes }, [.wr a acc.bytes],
        ?_, hnext, ?_⟩
      · simp [MOp.step, a, v, show (addr.eval m).toNat % acc.align = 0 from halign]
      · simpa [Ev.allowedBy] using hwritable
    · simp [NoCompiler.ISA.Armv7EM.Typed.Fn.storeTransfer, NoCompiler.ISA.Armv7EM.Typed.Fn.storeAt, hea, hck] at hc

theorem loadSlot_sound {f : Fn} {E : Env32} {S : Typed.Ty} {ι : Val}
    {m : MState 32 Reg Aux} {ea : IExpr} {a : Addr32} {acc : Machine.Access} {e : IExpr}
    (sf : StructFacts f) (h : Holds f E S (unview m) ι) (ha : HasInt32 ι a ea)
    (hc : f.loadSlot S ea acc.bytes = some e) :
    HasInt32 ι (Machine.loadVal m.mem acc a) e := by
  by_cases hw : acc.bytes = 4
  · cases hs : f.stackOffset? S ea 4 4 with
    | none => simp [NoCompiler.ISA.Armv7EM.Typed.Fn.loadSlot, hw, hs] at hc
    | some c =>
      simp [NoCompiler.ISA.Armv7EM.Typed.Fn.loadSlot, hw, hs] at hc
      have heq := (stackOffset_sound sf h ha hs).1
      rw [heq]
      exact NoCompiler.Typed.SlotsHold.load (by decide) h.slots4 (Typed.lookup_mem hc) hw
  · simp [NoCompiler.ISA.Armv7EM.Typed.Fn.loadSlot, hw] at hc

/-- A field-backed load reads the tracked field value. -/
theorem loadField_sound {f : Fn} {E : Env32} {S : Typed.Ty} {ι : Val}
    {m : MState 32 Reg Aux} {ea : IExpr} {a : Addr32} {acc : Machine.Access} {e : IExpr}
    (hH : ∀ p ∈ f.hypsOf S, p.holds ι)
    (h : Holds f E S (unview m) ι) (ha : HasInt32 ι a ea)
    (hc : f.loadField S ea acc = some e) :
    HasInt32 ι (Machine.loadVal m.mem acc a) e := by
  unfold NoCompiler.ISA.Armv7EM.Typed.Fn.loadField at hc
  split at hc
  case isFalse => cases hc
  rename_i hacc
  cases hfa : f.fieldAddr? (f.hypsOf S) ea with
  | none => rw [hfa] at hc; cases hc
  | some ic =>
  obtain ⟨i, c⟩ := ic
  rw [hfa] at hc
  simp only [Option.bind_some, Option.map_eq_some_iff] at hc
  obtain ⟨g, hfind, rfl⟩ := hc
  have hgm := List.mem_of_find?_eq_some hfind
  have hgp := List.find?_some hfind
  simp only [Bool.and_eq_true, beq_iff_eq] at hgp
  obtain ⟨⟨hgc, hgo⟩, hgb⟩ := hgp
  obtain ⟨b0, bc0, hb0, hk0, _, hea⟩ := fieldAddr?_spec hfa
  obtain ⟨b, bc, hb, hk, _, ho, hf⟩ := h.fld g hgm
  rw [hgc, hb0] at hb; cases hb; rw [hk0] at hk; injection hk with hk; subst hk
  have hoff : ((g.off.toNat : Nat) : Int) = g.off := Int.toNat_of_nonneg ho
  have haddr : a = BitVec.ofInt 32 (bc0.base.eval ι + g.off) := by
    apply BitVec.eq_of_toNat_eq
    have := hasInt32_iff.1 ha
    rw [BitVec.toNat_ofInt, hgo, ← hea ι hH]
    have h0 := Int.emod_nonneg (ea.eval ι) (show (2 ^ 32 : Int) ≠ 0 by decide)
    omega
  have hf' : NoCompiler.Typed.CapW.fieldHolds 4 ι m.mem bc0 ⟨g.off.toNat, g.val, g.byte, false⟩ := by
    simpa [unview] using hf
  obtain ⟨n, al, sign⟩ := acc
  simp only at hacc hgb
  refine NoCompiler.Typed.fieldHolds_load (w := 32) (k := 4) (by decide) (by decide) hf'
    (by rw [hoff]; exact haddr) ?_ ?_ (fun h => by cases h)
  · rcases hacc with rfl | ⟨rfl, rfl⟩ <;> simp_all [NoCompiler.Typed.fieldWidth]
  · rcases hacc with rfl | ⟨rfl, rfl⟩
    · right; simpa using hgb
    · left; rfl

theorem loadTransfer_sound {f : Fn} {E : Env32} {D : Dom32} {S S' : Typed.Ty} {ι : Val}
    {m : MState 32 Reg Aux} {pc : Addr32} {dest : Reg4} {reserve : Nat} {scratch : Option IExpr}
    {acc : Machine.Access} {addr : VExp 32 Reg}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S (unview m) ι) (hpc : m.pc = pc)
    (hw : 1 ≤ acc.bytes) (hal : 1 ≤ acc.align)
    (hscr : ∀ x, scratch = some x → HasInt32 ι (m.reg none) x)
    (hc : f.loadTransfer S pc dest acc addr scratch reserve = some S') :
    ∃ m' trace ι', MOp.step sem m (.load (some dest) acc addr) = (.ok m', trace) ∧
      Holds f E S' (unview m') ι' ∧ (∀ x < f.transferFresh S reserve, ι' x = ι x) ∧
      (∀ e ∈ trace, e.allowedBy ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0)) := by
  cases hea : affine S pc addr scratch with
  | none => simp [NoCompiler.ISA.Armv7EM.Typed.Fn.loadTransfer, hea] at hc
  | some ea =>
    by_cases hd : dest = NoCompiler.ISA.Armv7EM.Reg4.pc ∨ dest = NoCompiler.ISA.Armv7EM.Reg4.sp
    · simp [NoCompiler.ISA.Armv7EM.Typed.Fn.loadTransfer, NoCompiler.ISA.Armv7EM.Typed.Fn.loadAt, hea, hd] at hc
    by_cases hck : f.memAccessOk S ea acc.bytes acc.align false = true
    · have ha := affineWith_sound h hpc hea hscr
      have ⟨halign, hperm⟩ := memAccessOk_sound sf he hpre h ha hw hal hck
      let a := addr.eval m
      let v := Machine.loadVal m.mem acc a
      have hdest : dest ≠ NoCompiler.ISA.Armv7EM.Reg4.pc := fun e => hd (.inl e)
      have hs : unview (m.setReg (some dest) v) = (unview m).setReg dest v := by
        simp [unview, MState.setReg, State.setReg, hdest]
      have hrun : MOp.step sem m (.load (some dest) acc addr) =
          (.ok (m.setReg (some dest) v), [.rd a acc.bytes]) := by
        simp [MOp.step, a, v, show (addr.eval m).toNat % acc.align = 0 from halign]
      have hp : ∀ e ∈ [.rd a acc.bytes],
          Ev.allowedBy ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) e := by
        simpa [Ev.allowedBy] using hperm
      cases hslot : f.loadSlot S ea acc.bytes with
      | none =>
        cases hfld : f.loadField S ea acc with
        | none =>
          simp [NoCompiler.ISA.Armv7EM.Typed.Fn.loadTransfer, NoCompiler.ISA.Armv7EM.Typed.Fn.loadAt, hea, hd, hck, hslot, hfld] at hc
          subst S'
          obtain ⟨hnext, hlow⟩ := h.writeFresh_sound sf hdest (Nat.le_max_left ..)
            (NoCompiler.Machine.loadVal_bound m.mem a acc)
          exact ⟨_, _, _, hrun, hs.symm ▸ hnext,
            hlow, hp⟩
        | some e =>
          simp [NoCompiler.ISA.Armv7EM.Typed.Fn.loadTransfer, NoCompiler.ISA.Armv7EM.Typed.Fn.loadAt, hea, hd, hck, hslot, hfld] at hc
          subst S'
          have hv : HasInt32 ι v e := loadField_sound (baseFacts_hold sf he rfl hpre h) h ha hfld
          exact ⟨_, _, ι, hrun, hs.symm ▸ h.setReg_expr hdest hv, fun _ _ => rfl, hp⟩
      | some e =>
        simp [NoCompiler.ISA.Armv7EM.Typed.Fn.loadTransfer, NoCompiler.ISA.Armv7EM.Typed.Fn.loadAt, hea, hd, hck, hslot] at hc
        subst S'
        have hv : HasInt32 ι v e := loadSlot_sound sf h ha hslot
        exact ⟨_, _, ι, hrun, hs.symm ▸ h.setReg_expr hdest hv, fun _ _ => rfl, hp⟩
    · simp [NoCompiler.ISA.Armv7EM.Typed.Fn.loadTransfer, NoCompiler.ISA.Armv7EM.Typed.Fn.loadAt, hea, hd, hck] at hc

private def skipsInIT (width : Nat) (allowBranch : Bool) : List Op → Bool
  | [.ite _ yes no] => skipsInIT width allowBranch yes && skipsInIT width allowBranch no
  | ops =>
    match ops with
    | [.setPc (.bin .add .pc (.lit w)), .opaque .advanceIT [] []] => w == BitVec.ofNat 32 width
    | _ => (linearBody width allowBranch ops).isSome

private theorem skipsInIT_run {width : Nat} {allowBranch : Bool} {ops : List Op} {s : State}
    (h : skipsInIT width allowBranch ops = true)
    (hsIn : s.inITBlock = true)
    (hch : condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = false)
    (hbranch : allowBranch = true → s.lastInITBlock = true) :
    MOp.run sem ops (view s) =
      (.ok (view ((s.setPc (s.pc + BitVec.ofNat 32 width)).advanceIT)), []) := by
  unfold skipsInIT at h
  split at h
  next cond yes no =>
    obtain ⟨hy, hn⟩ := Bool.and_eq_true_iff.mp h
    rw [runSingleCond]
    split
    · exact skipsInIT_run hy hsIn hch hbranch
    · exact skipsInIT_run hn hsIn hch hbranch
  next =>
    split at h
    next w _ =>
      have hw : w = BitVec.ofNat 32 width := eq_of_beq h
      subst hw
      exact nop_run width s
    next =>
      obtain ⟨body, hlin⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨branch, rfl, hb⟩ := linearBody_sound hlin
      have hl : (s.inITBlock && branch && !s.lastInITBlock) = false := by
        cases branch
        · simp
        · simp [hbranch (hb rfl)]
      rw [withIT_branch_run, hl]
      simp [hsIn, hch]
termination_by sizeOf ops

private theorem lower_skipsInIT {i : Instr} {ops : List Op} {s : State}
    (hl : lower i = some ops) (hsIn : s.inITBlock = true) (hill : itIllegal i s = false) :
    skipsInIT i.width s.lastInITBlock ops = true := by
  have hlin : ∀ (branch : Bool) (width : Nat) (body : List Op),
      (branch = true → s.lastInITBlock = true) →
      skipsInIT width s.lastInITBlock (withIT branch width body) = true := by
    intro branch width body hb
    cases branch
    · simp [skipsInIT, linearBody, withIT, fallthrough]
    · simp [skipsInIT, linearBody, withIT, fallthrough, hb rfl]
  cases i <;> simp only [lower] at hl
  case nop width =>
    cases hl
    simp [skipsInIT, fallthrough, Instr.width]
  case barrier kind =>
    cases hl
    simp [skipsInIT, fallthrough, Instr.width]
  case it | bCond | cbz | cps =>
    simp [itIllegal, hsIn] at hill
  case b | bl | bx | blx =>
    cases hl
    have hlast : s.lastInITBlock = true := by
      simp [itIllegal, hsIn, Instr.isBranch] at hill; exact hill
    exact hlin true _ _ (fun _ => hlast)
  case movReg rd rm sf width =>
    cases hl
    have hno16 : (sf && width == 2) = false := by
      cases sf
      · rfl
      · match width with
        | 2 => simp [itIllegal, hsIn] at hill
        | 0 | 1 | n + 3 => rfl
    have hbr : (rd == NoCompiler.ISA.Armv7EM.Reg4.pc) = true → s.lastInITBlock = true := by
      intro hpc
      have hrd : rd.val = 15 := by
        have : rd = NoCompiler.ISA.Armv7EM.Reg4.pc := eq_of_beq hpc
        rw [this]
      cases sf
      · simp [itIllegal, hsIn, Instr.isBranch, hrd] at hill; exact hill
      · match width with
        | 2 => simp [itIllegal, hsIn] at hill
        | 0 | 1 | n + 3 => simp [itIllegal, hsIn, Instr.isBranch, hrd] at hill; exact hill
    simp only [registerMove, hno16, Bool.false_eq_true, ↓reduceIte, List.nil_append, Instr.width]
    exact hlin (rd == NoCompiler.ISA.Armv7EM.Reg4.pc) width _ hbr
  case pop rl width =>
    cases hl
    have hbr : rl.getLsbD 15 = true → s.lastInITBlock = true := by
      intro h15
      simp [itIllegal, hsIn, Instr.isBranch, h15] at hill; exact hill
    exact hlin (rl.getLsbD 15) width _ hbr
  case ldm rn rl wb width =>
    cases hl
    have hbr : rl.getLsbD 15 = true → s.lastInITBlock = true := by
      intro h15
      simp [itIllegal, hsIn, Instr.isBranch, h15] at hill; exact hill
    exact hlin (rl.getLsbD 15) width _ hbr
  case shiftReg st rd rn rm sf sup width =>
    cases hl
    cases st <;> simp [registerShift, writeWithCarry, skipsInIT, linearBody, withIT, fallthrough, Instr.width]
  case adcImm =>
    cases hl
    simp [immediateCarry, arithmeticImmediate, skipsInIT, linearBody, withIT, fallthrough, Instr.width]
  case adcReg | sbcReg =>
    cases hl
    simp [shiftedCarry, arithmeticImmediate, skipsInIT, linearBody, withIT, fallthrough, Instr.width]
  case ldrLit | ldr =>
    split at hl <;> cases hl
    simp only [loadLiteral, loadReg, Instr.width]
    exact hlin false _ _ (by simp)
  case fpUnsupported | sysUnsupported => cases hl
  all_goals
    cases hl
    simp only [Instr.width, loadExclusive, storeExclusive, clearExclusive, readPrimask, writePrimask, moveImmediate, writeValue, arithmeticImmediate, adr,
      moveTop, shiftedWrite, shiftedNot, shiftedLog, divide, countLeadingZeros, reverse,
      extendData, saturating, multiplyHalfAccumulate, multiplyHalves, multiplyDual,
      multiplyDualAccumulate, saturatingAddSub, parallelAdd, multiplyWide, multiplyWideAccumulate,
      clearBits, insertBits, extractBits, shiftedAdd, shiftedSub, shiftedRsb,
      compareShifted, testShifted, compareImmediate, testImmediate, store, push, stm,
      storeDual, loadDual, writeWithCarry, flagsOnly, writeChecked]
    exact hlin false _ _ (by simp)

/-- A skipped IT-block instruction satisfies `InstrOk` and advances PC and IT state via the
    shared lowering (`Lowering.isa`), without unfolding `exec` or `access`. -/
theorem skipped_sound {prof : Profile} {P : Perm32} {i : Instr} {ops : List Op} {s : State}
    (hl : lowerFor prof i = some ops) (hsIn : s.inITBlock = true)
    (hch : condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = false)
    (hill : itIllegal i s = false) :
    InstrOk prof P i s ∧
      exec prof i s =
        some { s with pc := s.pc + BitVec.ofNat 32 i.width, itState := NoCompiler.ISA.Armv7EM.State.itAdvance s.itState } := by
  have hl' := (lowerFor_some hl).2
  have hrun := skipsInIT_run (lower_skipsInIT hl' hsIn hill) hsIn hch id
  have hex := (isa prof).exec_of_run_ok (i := i) (s := s) hl (congrArg Prod.fst hrun)
  have hok := ((isa prof).lower_access_ok P hl (congrArg Prod.fst hrun)).mpr (by
    change ∀ e ∈ (MOp.run sem ops (view s)).2, e.allowedBy P
    simp [hrun])
  refine ⟨hok, ?_⟩
  change exec prof i s = some (unview (view ((s.setPc (s.pc + BitVec.ofNat 32 i.width)).advanceIT))) at hex
  rw [unview_view] at hex
  have hnz : s.itState.toNat &&& 15 ≠ 0 := by simpa [NoCompiler.ISA.Armv7EM.State.inITBlock] using hsIn
  simpa [State.setPc, NoCompiler.ISA.Armv7EM.State.advanceIT, NoCompiler.ISA.Armv7EM.State.inITBlock, hnz] using hex

/-- A taken `bl`/`blx` sets LR and preserves memory and all other non-PC registers, derived
    directly from the shared lowering (`Lowering.isa`) rather than unfolding `exec`. -/
theorem link_effects_lowered {prof : Profile} {i : Instr} {s t : State}
    (hi : (∃ imm, i = .bl imm) ∨ (∃ rm, i = .blx rm))
    (hill : itIllegal i s = false)
    (htake : s.inITBlock = true → condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = true)
    (hex : exec prof i s = some t) :
    t.reg NoCompiler.ISA.Armv7EM.Reg4.lr = ((s.pc + BitVec.ofNat 32 i.width) ||| 1#32) ∧
      t.mem = s.mem ∧ ∀ r, r ≠ NoCompiler.ISA.Armv7EM.Reg4.lr → r ≠ NoCompiler.ISA.Armv7EM.Reg4.pc → t.reg r = s.reg r := by
  have hskip : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = false := by
    cases hs : s.inITBlock
    · rfl
    · simp [htake hs]
  rcases hi with ⟨imm, rfl⟩ | ⟨rm, rfl⟩
  · have hlast : (s.inITBlock && true && !s.lastInITBlock) = false := by
      cases hs : s.inITBlock
      · simp
      · simp [itIllegal, hs, Instr.isBranch] at hill; simp [hill]
    have hrun := (isa prof).run_ok_of_exec (i := .bl imm) (ops := branchLink imm) (s := s)
      (by simp [isa, lowerFor, lower, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]) hex
    change (MOp.run sem (branchLink imm) (view s)).1 = .ok (view t) at hrun
    simp only [branchLink, withIT_branch_run, hlast, hskip, Bool.false_eq_true, ↓reduceIte] at hrun
    by_cases hodd : (((s.pc + 4#32) + BitVec.ofInt 32 imm) &&& 1#32 == 1#32) = true <;>
      simp [MOp.run, MOp.exec1, MOp.step, VExp.eval, CExp.eval, BinOp.eval,
        thumbBit, seqR, MState.setReg, MState.setRegs, sem, view, hodd] at hrun
    obtain ⟨hreg, hmem, -⟩ := hrun
    refine ⟨?_, hmem.symm, fun r hlr hpc => ?_⟩
    · have := congrFun hreg (some NoCompiler.ISA.Armv7EM.Reg4.lr)
      simpa [State.reg, Instr.width] using this.symm
    · have := congrFun hreg (some r)
      simpa [State.reg, hlr, hpc] using this.symm
  · have hlast : (s.inITBlock && true && !s.lastInITBlock) = false := by
      cases hs : s.inITBlock
      · simp
      · simp [itIllegal, hs, Instr.isBranch] at hill; simp [hill]
    have hrun := (isa prof).run_ok_of_exec (i := .blx rm) (ops := branchLinkExchange rm) (s := s)
      (by simp [isa, lowerFor, lower, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature]) hex
    change (MOp.run sem (branchLinkExchange rm) (view s)).1 = .ok (view t) at hrun
    simp only [branchLinkExchange, withIT_branch_run, hlast, hskip, Bool.false_eq_true, ↓reduceIte] at hrun
    by_cases hodd : ((readReg rm).eval (view s) &&& 1#32 == 1#32) = true <;>
      simp [MOp.run, MOp.exec1, MOp.step, VExp.eval, CExp.eval, BinOp.eval,
        thumbBit, maskThumb, seqR, MState.setReg, MState.setRegs, sem, hodd] at hrun
    simp only [view, MState.mk.injEq] at hrun
    obtain ⟨hreg, hmem, -⟩ := hrun
    refine ⟨?_, hmem.symm, fun r hlr hpc => ?_⟩
    · have := congrFun hreg (some NoCompiler.ISA.Armv7EM.Reg4.lr)
      simpa [State.reg, Instr.width] using this.symm
    · have := congrFun hreg (some r)
      simpa [State.reg, hlr, hpc] using this.symm

end NoCompiler.ISA.Armv7EM.Lowering

namespace NoCompiler.ISA.Armv7EM.Typed
open NoCompiler.Machine NoCompiler.Typed NoCompiler.Logic
namespace Fn.ValueFlow

def HoldsFrom (f : Fn) (E : Env32) (entryVal : Val) (q : ValueFlow)
    (m : MState 32 Lowering.Reg Lowering.Aux) : Prop :=
  m.pc = (if q.returning then returnPc (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.lr) else q.pc) ∧ (∀ p ∈ q.ty.regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) ∧
  q.scratch.maxVar ≤ q.reserve ∧
  ∃ ι, Holds f E q.ty (Lowering.unview m) ι ∧ HasInt32 ι (m.reg none) q.scratch ∧
    ∀ x < f.fresh, ι x = entryVal x

private theorem known_reg {m : MState 32 Lowering.Reg Lowering.Aux} {q : ValueFlow} {ι : Val}
    (hs : HasInt32 ι (m.reg none) q.scratch) :
    ∀ r v, q.reg r = some v → m.reg r = v := by
  intro r v hv
  cases r with
  | none => exact NoCompiler.ISA.Armv7EM.Lowering.constantWord_sound hs hv
  | some r => simp [reg] at hv

private theorem scratch_arg {m : MState 32 Lowering.Reg Lowering.Aux} {e : IExpr} {ι : Val}
    (hs : HasInt32 ι (m.reg none) e) :
    ∀ x, some e = some x → HasInt32 ι (m.reg none) x := by
  intro x hx
  cases hx
  exact hs

private theorem scratch_congr {f : Fn} {S : Ty} {reserve : Nat} {e : IExpr} {ι ι' : Val} {word : Word32}
    (hs : HasInt32 ι word e) (he : e.maxVar ≤ reserve)
    (hlo : ∀ x < f.transferFresh S reserve, ι' x = ι x) :
    HasInt32 ι' word e := by
  apply HasIntW.of_eq hs
  apply IExpr.eval_congr
  intro x hx
  have hx' : x < f.transferFresh S reserve :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_trans (IExpr.var_le_maxVar e hx) he)) (Nat.le_max_right ..)
  exact (hlo x hx').symm

private theorem below_transferFresh (f : Fn) (S : Ty) (reserve : Nat) {x : Nat}
    (hx : x < f.fresh) : x < f.transferFresh S reserve := by
  unfold NoCompiler.ISA.Armv7EM.Typed.Fn.transferFresh
  omega

private theorem assign_noPc {f : Fn} {S S' : Ty} {pc : Addr32} {dest : Reg4}
    {e : VExp 32 Lowering.Reg} {scratch : Option IExpr} {reserve : Nat} (hn : ∀ p ∈ S.regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc)
    (hc : f.assignTransfer S pc dest e scratch reserve = some S') :
    ∀ p ∈ S'.regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc := by
  by_cases hd : dest = NoCompiler.ISA.Armv7EM.Reg4.pc
  · simp [NoCompiler.ISA.Armv7EM.Typed.Fn.assignTransfer, hd] at hc
  cases hv : NoCompiler.ISA.Armv7EM.Lowering.affine S pc e scratch <;> simp [NoCompiler.ISA.Armv7EM.Typed.Fn.assignTransfer, hd, hv] at hc <;> subst S'
  · unfold Fn.assignUnsigned
    split
    · exact Ty.writeFresh_noPc hn hd
    · split
      · exact Ty.setReg_noPc hn hd
      · split
        · exact Ty.setReg_noPc hn hd
        · exact Ty.writeFresh_noPc (b := wordBound e) hn hd
  · exact Ty.setReg_noPc hn hd

private theorem assignFreshWord {f : Fn} {E : Env32} {entryVal : Val} {q : ValueFlow}
    {m : MState 32 Lowering.Reg Lowering.Aux} {bound : Nat} (sf : StructFacts f)
    (h : HoldsFrom f E entryVal q m) (r : Reg4) (v : Word32) (hr : r ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) (hv : v.toNat < bound) :
    HoldsFrom f E entryVal { q with ty := NoCompiler.ISA.Armv7EM.Typed.Fn.writeFresh q.ty r (f.transferFresh q.ty q.reserve) bound }
      (m.setReg (some r) v) := by
  obtain ⟨hpc, hn, hsMax, ι, h, hs, hl⟩ := h
  obtain ⟨hv, hlow⟩ := h.writeFresh_sound sf (x := f.transferFresh q.ty q.reserve) hr (Nat.le_max_left ..) hv
  let ι' : Val := fun y => if y == f.transferFresh q.ty q.reserve then Int.ofNat v.toNat else ι y
  refine ⟨hpc, Ty.writeFresh_noPc hn hr, hsMax, ι', ?_, ?_, ?_⟩
  · simpa [Lowering.unview, MState.setReg, State.setReg, hr, ι', NoCompiler.ISA.Armv7EM.Typed.Fn.transferFresh] using hv
  · simpa [MState.setReg, ι'] using scratch_congr hs hsMax hlow
  · intro x hx
    exact (hlow x (below_transferFresh f q.ty q.reserve hx)).trans (hl x hx)

private theorem writeUnknowns_sound {f : Fn} {E : Env32} {entryVal : Val}
    {q : ValueFlow} {m : MState 32 Lowering.Reg Lowering.Aux} (sf : StructFacts f)
    {ds : List Lowering.Reg} {ty : Ty} (values : List Word32)
    (h : HoldsFrom f E entryVal q m) (hc : writeUnknowns f q.reserve q.ty ds = some ty) :
    HoldsFrom f E entryVal { q with ty } (m.setRegs ds values) := by
  induction ds generalizing q m values with
  | nil =>
    cases hc
    exact h
  | cons r ds ih =>
    cases r with
    | none => cases hc
    | some rd =>
      by_cases hr : rd = NoCompiler.ISA.Armv7EM.Reg4.pc
      · simp [writeUnknowns, hr] at hc
      have hc' : writeUnknowns f q.reserve (NoCompiler.ISA.Armv7EM.Typed.Fn.writeFresh q.ty rd (f.transferFresh q.ty q.reserve) (2 ^ 32))
          ds = some ty := by simpa [writeUnknowns, hr] using hc
      let q' : ValueFlow := { q with ty := NoCompiler.ISA.Armv7EM.Typed.Fn.writeFresh q.ty rd (f.transferFresh q.ty q.reserve) (2 ^ 32) }
      cases values with
      | nil =>
        have he : m.setReg (some rd) (m.reg (some rd)) = m := by
          have he' : (fun r => if r = some rd then m.reg (some rd) else m.reg r) = m.reg := by
            funext r'
            by_cases hr' : r' = some rd <;> simp [hr']
          simp only [MState.setReg, he']
        have hnext := assignFreshWord sf h rd (m.reg (some rd)) hr (m.reg (some rd)).isLt
        rw [he] at hnext
        simpa [MState.setRegs] using ih (q := q') [] hnext hc'
      | cons v vs =>
        exact ih (q := q') vs (assignFreshWord sf h rd v hr v.isLt) hc'

private theorem setRegsAuxFlags (m : MState 32 Lowering.Reg Lowering.Aux) (ds : List Lowering.Reg)
    (vs : List Word32) :
    (m.setRegs ds vs).aux = m.aux ∧ (m.setRegs ds vs).flags = m.flags := by
  induction ds generalizing m vs with
  | nil => cases vs <;> exact ⟨rfl, rfl⟩
  | cons r ds ih =>
    cases vs with
    | nil => exact ⟨rfl, rfl⟩
    | cons v vs => exact ih (m.setReg r v) vs

private theorem setQFrom {f : Fn} {E : Env32} {entryVal : Val} {q : ValueFlow}
    {m : MState 32 Lowering.Reg Lowering.Aux} (h : HoldsFrom f E entryVal q m) (Q : Bool) :
    HoldsFrom f E entryVal q { m with flags := { m.flags with q := Q } } := by
  obtain ⟨hp, hn, hsMax, ι, h, hs, hl⟩ := h
  exact ⟨hp, hn, hsMax, ι, ⟨h.live, h.it, h.prot, h.regs, h.facts, h.flags, h.slots4, h.frame, h.fld⟩, hs, hl⟩

private theorem store_noPc {f : Fn} {S S' : Ty} {pc : Addr32}
    {acc : Machine.Access} {addr value : VExp 32 Lowering.Reg} {scratch : Option IExpr}
    (hn : ∀ p ∈ S.regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc)
    (hc : f.storeTransfer S pc acc addr value scratch = some S') :
    ∀ p ∈ S'.regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc := by
  cases he : NoCompiler.ISA.Armv7EM.Lowering.affine S pc addr scratch with
  | none => simp [NoCompiler.ISA.Armv7EM.Typed.Fn.storeTransfer, he] at hc
  | some ea =>
    by_cases hk : f.memAccessOk S ea acc.bytes acc.align true = true <;>
      simp [NoCompiler.ISA.Armv7EM.Typed.Fn.storeTransfer, NoCompiler.ISA.Armv7EM.Typed.Fn.storeAt, he, hk] at hc
    subst S'
    unfold NoCompiler.ISA.Armv7EM.Typed.Fn.storeUpdate
    split <;> exact hn

private theorem load_noPc {f : Fn} {S S' : Ty} {pc : Addr32} {dest : Reg4}
    {acc : Machine.Access} {addr : VExp 32 Lowering.Reg} {scratch : Option IExpr} {reserve : Nat}
    (hn : ∀ p ∈ S.regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc)
    (hc : f.loadTransfer S pc dest acc addr scratch reserve = some S') :
    ∀ p ∈ S'.regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc := by
  cases he : NoCompiler.ISA.Armv7EM.Lowering.affine S pc addr scratch with
  | none => simp [NoCompiler.ISA.Armv7EM.Typed.Fn.loadTransfer, he] at hc
  | some ea =>
    by_cases hd : dest = NoCompiler.ISA.Armv7EM.Reg4.pc ∨ dest = NoCompiler.ISA.Armv7EM.Reg4.sp
    · simp [NoCompiler.ISA.Armv7EM.Typed.Fn.loadTransfer, NoCompiler.ISA.Armv7EM.Typed.Fn.loadAt, he, hd] at hc
    have hp : dest ≠ NoCompiler.ISA.Armv7EM.Reg4.pc := fun e => hd (.inl e)
    by_cases hk : f.memAccessOk S ea acc.bytes acc.align false = true <;>
      simp [NoCompiler.ISA.Armv7EM.Typed.Fn.loadTransfer, NoCompiler.ISA.Armv7EM.Typed.Fn.loadAt, he, hd, hk] at hc
    cases hslot : f.loadSlot S ea acc.bytes <;> simp only [hslot, Option.some.injEq] at hc
    · cases hfld : f.loadField S ea acc <;> simp only [hfld, Option.some.injEq] at hc <;> subst S'
      · exact Ty.writeFresh_noPc hn hp
      · exact Ty.setReg_noPc hn hp
    · subst S'; exact Ty.setReg_noPc hn hp

private theorem guardGoal_eval {f : Fn} {E : Env32} {q : ValueFlow}
    {m : MState 32 Lowering.Reg Lowering.Aux} {ι : Val} {c : CExp 32 Lowering.Reg} {p : Constr}
    (h : Holds f E q.ty (Lowering.unview m) ι) (hp : m.pc = q.pc)
    (hscr : HasInt32 ι (m.reg none) q.scratch)
    (hc : q.guardGoal c = some p) (hs : p.holds ι) : c.eval m = true := by
  unfold guardGoal at hc
  split at hc
  next e mask zero =>
    by_cases ht : mask = 3#32 ∧ zero = 0#32
    · simp [ht] at hc
      obtain ⟨rfl, rfl⟩ := ht
      obtain ⟨a, ha, rfl⟩ := hc
      have hv := NoCompiler.ISA.Armv7EM.Lowering.affineWith_sound h hp ha (scratch_arg hscr)
      have hd : a.eval ι % 4 = 0 := by
        simpa [Constr.holds, Constr.eval] using hs
      rw [hasInt32_iff, show (2 : Int) ^ 32 = 4294967296 from rfl] at hv
      have hw : (e.eval m).toNat % 4 = 0 := by omega
      have heq : (e.eval m) &&& 3#32 = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, show (3#32).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        exact hw
      simp [CExp.eval, VExp.eval, BinOp.eval, heq]
    by_cases ht1 : mask = 1#32 ∧ zero = 0#32 <;> simp [ht, ht1] at hc
    obtain ⟨rfl, rfl⟩ := ht1
    obtain ⟨a, ha, rfl⟩ := hc
    have hv := NoCompiler.ISA.Armv7EM.Lowering.affineWith_sound h hp ha (scratch_arg hscr)
    have hd : a.eval ι % 2 = 0 := by
      simpa [Constr.holds, Constr.eval] using hs
    rw [hasInt32_iff, show (2 : Int) ^ 32 = 4294967296 from rfl] at hv
    have hw : (e.eval m).toNat % 2 = 0 := by omega
    have heq : (e.eval m) &&& 1#32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (1#32).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact hw
    simp [CExp.eval, VExp.eval, BinOp.eval, heq]
  next e zero =>
    by_cases hz : zero = 0#32 <;> simp [hz] at hc
    subst zero
    obtain ⟨a, ha, rfl⟩ := hc
    have hv := NoCompiler.ISA.Armv7EM.Lowering.affineWith_sound h hp ha (scratch_arg hscr)
    have hnon : (e.eval m) ≠ 0#32 := by
      intro he
      rw [he, hasInt32_iff] at hv
      have hz : a.eval ι % (2 ^ 32 : Int) = 0 := by simpa using hv.symm
      simp [eqMod32, Constr.holds, Constr.eval, IExpr.eval_sub, IExpr.eval_lit] at hs
      exact hs hz
    simp [CExp.eval, VExp.eval, hnon]
  next => cases hc


private theorem addWithCarry_comm (x y : Word32) (c : Bool) :
    addWithCarry x y c = addWithCarry y x c := by
  unfold addWithCarry
  have h1 : x.toNat + y.toNat + (if c then 1 else 0) = y.toNat + x.toNat + (if c then 1 else 0) := by omega
  have h2 : x.toInt + y.toInt + Int.ofNat (if c then 1 else 0) = y.toInt + x.toInt + Int.ofNat (if c then 1 else 0) := by omega
  dsimp only
  rw [h1, h2]

private theorem flagsTransfer_sound {f : Fn} {E : Env32} {q : ValueFlow}
    {m : MState 32 Lowering.Reg Lowering.Aux} {ι : Val} {fe : FlagExp 32 Lowering.Reg} {fl : Flags32}
    (h : Holds f E q.ty (Lowering.unview m) ι) (hp : m.pc = q.pc)
    (hscr : HasInt32 ι (m.reg none) q.scratch)
    (hf : q.flagsTransfer fe = some fl) :
    FlagsHold fl (Lowering.unview { m with flags := fe.eval m }) ι := by
  unfold flagsTransfer at hf
  split at hf
  next a b =>
    cases ha : NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc a (some q.scratch) <;> cases hb : NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc b (some q.scratch) <;>
      simp [ha, hb] at hf
    subst fl
    exact ⟨_, _, NoCompiler.ISA.Armv7EM.Lowering.affineWith_sound h hp ha (scratch_arg hscr), NoCompiler.ISA.Armv7EM.Lowering.affineWith_sound h hp hb (scratch_arg hscr),
      by simp [Lowering.unview, FlagExp.eval, CExp.eval, VExp.eval, NoCompiler.ISA.Armv7EM.Lowering.addWithCarry_flags]⟩
  next b a _ =>
    cases ha : NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc a (some q.scratch) <;> cases hb : NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc b (some q.scratch) <;>
      simp [ha, hb] at hf
    subst fl
    refine ⟨_, _, NoCompiler.ISA.Armv7EM.Lowering.affineWith_sound h hp ha (scratch_arg hscr), NoCompiler.ISA.Armv7EM.Lowering.affineWith_sound h hp hb (scratch_arg hscr), ?_⟩
    simp only [Lowering.unview, FlagExp.eval, CExp.eval, VExp.eval,
      NoCompiler.ISA.Armv7EM.Lowering.addWithCarry_flags]
    rw [addWithCarry_comm (~~~(b.eval m)) (a.eval m) true]
    simp
  next a b _ =>
    cases ha : NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc a (some q.scratch) <;> simp [ha] at hf
    subst fl
    exact ⟨_, ~~~b, NoCompiler.ISA.Armv7EM.Lowering.affineWith_sound h hp ha (scratch_arg hscr), (by simp [HasInt32, BitVec.toNat_not]),
      by simp [Lowering.unview, FlagExp.eval, CExp.eval, VExp.eval, NoCompiler.ISA.Armv7EM.Lowering.addWithCarry_flags]⟩
  next a b =>
    cases ha : NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc a (some q.scratch) <;> cases hb : NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc b (some q.scratch) <;>
      simp [ha, hb] at hf
    subst fl
    exact ⟨_, _, NoCompiler.ISA.Armv7EM.Lowering.affineWith_sound h hp ha (scratch_arg hscr), NoCompiler.ISA.Armv7EM.Lowering.affineWith_sound h hp hb (scratch_arg hscr),
      by simp [Lowering.unview, FlagExp.eval, CExp.eval, VExp.eval, NoCompiler.ISA.Armv7EM.Lowering.addWithCarry_flags]⟩
  next a c =>
    cases ha : NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc a (some q.scratch) <;> simp [ha] at hf
    subst fl
    exact ⟨_, 0#32, NoCompiler.ISA.Armv7EM.Lowering.affineWith_sound h hp ha (scratch_arg hscr),
      HasIntW.ofInt 0, by simp, by simp [Lowering.unview, FlagExp.eval, addWithCarry],
      by simp, by simp⟩
  next => cases hf

private theorem returnsToLink_sound {f : Fn} {E : Env32} {D : Dom32} {q : ValueFlow}
    {m : MState 32 Lowering.Reg Lowering.Aux} {ι : Val} {target : VExp 32 Lowering.Reg}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E q.ty (Lowering.unview m) ι) (hp : m.pc = q.pc)
    (hs : HasInt32 ι (m.reg none) q.scratch)
    (hc : returnsToLink f q target = true) : target.eval m = E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.lr := by
  cases lh : f.lrVar with
  | none => simp [returnsToLink, NoCompiler.ISA.Armv7EM.Typed.Fn.lrExpr, lh] at hc
  | some x =>
    cases ha : NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc target (some q.scratch) with
    | none => simp [returnsToLink, NoCompiler.ISA.Armv7EM.Typed.Fn.lrExpr, lh, ha] at hc
    | some a =>
      simp [returnsToLink, NoCompiler.ISA.Armv7EM.Typed.Fn.lrExpr, lh, ha] at hc
      have hv := NoCompiler.ISA.Armv7EM.Lowering.affineWith_sound h hp ha (scratch_arg hs)
      have hm := hasInt32_of_eqMod32 hv (ent_sound hc ι (baseFacts_hold sf he rfl hpre h))
      have hx : ι x = Int.ofNat (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.lr).toNat := by
        have hmem := lookup_mem lh
        rw [h.prot x (List.mem_append_right _ (List.mem_map.2 ⟨_, hmem, rfl⟩))]
        exact entryVal_reg sf.regVarNodup E.ιp E.s0 hmem
      exact HasIntW.word_eq hm (HasIntW.of_var hx)

private theorem returnGuard_sound {f : Fn} {E : Env32} {D : Dom32} {q : ValueFlow}
    {m : MState 32 Lowering.Reg Lowering.Aux} {ι : Val} {c : CExp 32 Lowering.Reg}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E q.ty (Lowering.unview m) ι) (hp : m.pc = q.pc)
    (hs : HasInt32 ι (m.reg none) q.scratch)
    (hc : returnGuard f q c = true) : c.eval m = true := by
  unfold returnGuard at hc
  split at hc
  next a limit b mask bit =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, ha⟩, hb⟩ := hc
    have ha' := returnsToLink_sound sf he hpre h hp hs ha
    have hb' := returnsToLink_sound sf he hpre h hp hs hb
    have ht : (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.lr)[0] = true := he.lrThumb
    have hlt := he.lrNotExc
    simp [CExp.eval, VExp.eval, BinOp.eval, BitVec.ult, ha', hb',
      BitVec.and_one_eq_setWidth_ofBool_getLsbD, ht, hlt]
  next => cases hc

private theorem returnTarget_sound {f : Fn} {E : Env32} {D : Dom32} {q : ValueFlow}
    {m : MState 32 Lowering.Reg Lowering.Aux} {ι : Val} {e : VExp 32 Lowering.Reg}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E q.ty (Lowering.unview m) ι) (hp : m.pc = q.pc)
    (hs : HasInt32 ι (m.reg none) q.scratch)
    (hc : returnTarget f q e = true) : e.eval m = returnPc (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.lr) := by
  unfold returnTarget at hc
  split at hc
  next target mask =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, ht⟩ := hc
    simp [VExp.eval, BinOp.eval, returnPc, returnsToLink_sound sf he hpre h hp hs ht]
  next => cases hc

private theorem calleePointer_sound {f : Fn} {E : Env32} {D : Dom32} {q : ValueFlow}
    {m : MState 32 Lowering.Reg Lowering.Aux} {ι : Val} {e : VExp 32 Lowering.Reg} {tgt : Addr32}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E q.ty (Lowering.unview m) ι) (hp : m.pc = q.pc)
    (hs : HasInt32 ι (m.reg none) q.scratch) (hc : calleePointer f q e = some tgt) :
    (e.eval m)[0] = true ∧ (NoCompiler.ISA.Armv7EM.Lowering.maskThumb e).eval m = tgt := by
  unfold calleePointer at hc
  cases ha : NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc e (some q.scratch) with
  | none => simp [ha] at hc
  | some a =>
    rw [ha] at hc
    change (f.callees.find? (fun p =>
      ent (f.hypsOf q.ty) (eqMod32 a (.lit (Int.ofNat (p.1.toNat + 1)))))).map Prod.fst = some tgt at hc
    cases hfind : f.callees.find? (fun p =>
        ent (f.hypsOf q.ty) (eqMod32 a (.lit (Int.ofNat (p.1.toNat + 1))))) with
    | none => rw [hfind] at hc; cases hc
    | some p =>
      rcases p with ⟨t, σ⟩
      rw [hfind] at hc
      simp at hc
      subst tgt
      have ⟨htEven, htLt, _⟩ := sf.calleesOk (t, σ) (List.mem_of_find?_eq_some hfind)
      dsimp only at htEven htLt
      have heq := List.find?_some hfind
      have hv := NoCompiler.ISA.Armv7EM.Lowering.affineWith_sound h hp ha (scratch_arg hs)
      have hm := hasInt32_of_eqMod32 hv (ent_sound heq ι (baseFacts_hold sf he rfl hpre h))
      have hptr : e.eval m = BitVec.ofNat 32 (t.toNat + 1) := by
        rw [hasInt32_iff] at hm
        simp only [IExpr.eval_lit, Int.ofNat_eq_natCast] at hm
        have hrLt := (e.eval m).isLt
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : t.toNat + 1 < 2 ^ 32)]
        omega
      have hor : BitVec.ofNat 32 (t.toNat + 1) = t ||| 1#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), even_or_one_toNat htEven]
      constructor
      · rw [hptr, hor]; simp
      · change e.eval m &&& 0xfffffffe#32 = t
        rw [hptr, hor]
        exact even_or_one_and_mask htEven

private theorem calleeGuard_sound {f : Fn} {E : Env32} {D : Dom32} {q : ValueFlow}
    {m : MState 32 Lowering.Reg Lowering.Aux} {ι : Val} {c : CExp 32 Lowering.Reg}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E q.ty (Lowering.unview m) ι) (hp : m.pc = q.pc)
    (hs : HasInt32 ι (m.reg none) q.scratch) (hc : calleeGuard f q c = true) : c.eval m = true := by
  unfold calleeGuard at hc
  split at hc
  next target mask bit =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨rfl, rfl⟩, hp'⟩ := hc
    cases hc : calleePointer f q target with
    | none => simp [hc] at hp'
    | some tgt =>
      have hbit := (calleePointer_sound sf he hpre h hp hs hc).1
      simp [CExp.eval, VExp.eval, BinOp.eval, BitVec.and_one_eq_setWidth_ofBool_getLsbD, hbit]
  next => cases hc

private theorem calleeTarget_sound {f : Fn} {E : Env32} {D : Dom32} {q : ValueFlow}
    {m : MState 32 Lowering.Reg Lowering.Aux} {ι : Val} {e : VExp 32 Lowering.Reg} {tgt : Addr32}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E q.ty (Lowering.unview m) ι) (hp : m.pc = q.pc)
    (hs : HasInt32 ι (m.reg none) q.scratch) (hc : calleeTarget f q e = some tgt) : e.eval m = tgt := by
  unfold calleeTarget at hc
  split at hc
  next target mask =>
    by_cases hm : mask = 0xfffffffe#32 <;> simp [hm] at hc
    subst mask
    exact (calleePointer_sound sf he hpre h hp hs hc).2
  next => cases hc

private theorem knownTarget_sound {f : Fn} {E : Env32} {D : Dom32} {q : ValueFlow}
    {m : MState 32 Lowering.Reg Lowering.Aux} {ι : Val} {e : VExp 32 Lowering.Reg} {pc : Addr32}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E q.ty (Lowering.unview m) ι) (hp : m.pc = q.pc)
    (hs : HasInt32 ι (m.reg none) q.scratch) (hc : knownTarget f q e = some pc) : e.eval m = pc := by
  cases hk : NoCompiler.Machine.Known.eval q.reg q.pc flag e with
  | none =>
    simp [knownTarget, hk] at hc
    exact calleeTarget_sound sf he hpre h hp hs hc
  | some v =>
    simp [knownTarget, hk] at hc
    subst pc
    exact NoCompiler.Machine.Known.eval_sound (known_reg hs) hp (by simp [flag]) hk

theorem sound {f : Fn} {E : Env32} {D : Dom32} {entryVal : Val}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0) :
    NoCompiler.Machine.Transfer.Sound (transfer f) Lowering.sem ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0)
      (HoldsFrom f E entryVal) := by
  constructor
  · intro q q' op m hc hm
    obtain ⟨hpc, hn, hsMax, ι, h, hs, hl⟩ := hm
    by_cases hret : q.returning = true
    · cases op <;> try simp [transfer, step, hret] at hc
      case «opaque» op ds srcs =>
        cases op <;> cases ds <;> cases srcs <;> simp [transfer, step, hret] at hc
        subst q'
        let it := NoCompiler.ISA.Armv7EM.Lowering.Flow.advance q.ty.it
        have hit : m.aux.1 = q.ty.it := h.it
        refine ⟨{ m with aux := (it, m.aux.2) }, [], ?_, ⟨by simpa [hret] using hpc, hn, hsMax, ι, ?_, hs, hl⟩, by simp⟩
        · simp [MOp.step, Lowering.sem, MState.setRegs, it, NoCompiler.ISA.Armv7EM.Lowering.Flow.advance, hit]
        · exact h.setPc_it hn m.pc it
    have hactive : q.returning = false := Bool.eq_false_iff.mpr hret
    simp only [hactive, Bool.false_eq_true, ↓reduceIte] at hpc
    cases op <;> try simp [transfer, step, stepLocal, hactive] at hc
    case setReg dest e =>
      cases dest with
      | none =>
        cases hv : NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc e (some q.scratch) with
        | none => simp [transfer, step, stepLocal, hactive, hv] at hc
        | some scratch =>
          by_cases hb : scratch.maxVar ≤ q.reserve <;> simp [transfer, step, stepLocal, hactive, hv, hb] at hc
          subst q'
          have he := NoCompiler.ISA.Armv7EM.Lowering.affineWith_sound h hpc hv (scratch_arg hs)
          refine ⟨m.setReg none (e.eval m), [], rfl, ⟨by simpa [MState.setReg, hactive] using hpc, hn, hb, ι, ?_, ?_, hl⟩, by simp⟩
          · simpa [Lowering.unview, MState.setReg] using h
          · simpa [MState.setReg] using he
      | some dest =>
        cases hv : f.assignTransfer q.ty q.pc dest e (some q.scratch) q.reserve <;> simp [transfer, step, stepLocal, hactive, hv] at hc
        subst q'
        obtain ⟨m', ι', hrun, hnext, hlow⟩ := NoCompiler.ISA.Armv7EM.Lowering.assignTransfer_sound sf h hpc (scratch_arg hs) hv (baseFacts_hold sf he rfl hpre h)
        have hm' : m.setReg (some dest) (e.eval m) = m' := by
          simpa [MOp.step] using hrun
        subst m'
        refine ⟨_, [], hrun, ⟨by simpa [MState.setReg, hactive] using hpc, assign_noPc hn hv, hsMax, ι', hnext, ?_, ?_⟩, by simp⟩
        · simpa [MState.setReg] using scratch_congr hs hsMax hlow
        · intro x hx
          exact (hlow x (below_transferFresh f q.ty q.reserve hx)).trans (hl x hx)
    case setPc e =>
      have hIt : { q.ty with it := m.aux.1 } = q.ty := by
        rw [show m.aux.1 = q.ty.it from h.it]
      by_cases hrt : returnTarget f q e = true
      · simp [stepLocal, hrt] at hc
        subst q'
        have hp := returnTarget_sound sf he hpre h hpc hs hrt
        refine ⟨{ m with pc := e.eval m }, [], rfl, ⟨by simpa using hp, hn, hsMax, ι, ?_, hs, hl⟩, by simp⟩
        exact hIt ▸ h.setPc_it hn (e.eval m) m.aux.1
      · cases hv : knownTarget f q e <;> simp [stepLocal, hrt, hv] at hc
        subst q'
        have hp := knownTarget_sound sf he hpre h hpc hs hv
        refine ⟨{ m with pc := e.eval m }, [], rfl, ⟨by simpa [hactive] using hp, hn, hsMax, ι, ?_, hs, hl⟩, by simp⟩
        exact hIt ▸ h.setPc_it hn (e.eval m) m.aux.1
    case setFlags fe =>
      subst q'
      have hh := baseFacts_hold sf he rfl hpre h
      unfold setFlagsTy
      split
      next value carry hflag =>
        cases hi : f.unsignedInput q.ty q.pc value (some q.scratch) q.reserve with
        | none =>
          simp only [hi]
          refine ⟨{ m with flags := (FlagExp.nzc value carry).eval m }, [], rfl,
            ⟨by simpa [hactive] using hpc, hn, hsMax, ι, ?_, hs, hl⟩, by simp⟩
          exact ⟨h.live, h.it, h.prot, h.regs, h.facts, by simp, h.slots4, h.frame, h.fld⟩
        | some p =>
          rcases p with ⟨op, n⟩
          simp only [hi]
          have ⟨hmax, heval, hz⟩ := NoCompiler.ISA.Armv7EM.Lowering.unsignedInput_sound
            hh h hpc (scratch_arg hs) hi
          split
          · rename_i hzero
            refine ⟨{ m with flags := (FlagExp.nzc value carry).eval m }, [], rfl,
              ⟨by simpa [hactive] using hpc, hn, hsMax, ι, ?_, hs, hl⟩, by simp⟩
            refine ⟨h.live, h.it, h.prot, h.regs, h.facts, ?_, h.slots4, h.frame, h.fld⟩
            intro fl hfl
            cases hfl
            exact ⟨0#32, 0#32, HasIntW.ofInt 0, HasIntW.ofInt 0, by simp,
              by simp [Lowering.unview, FlagExp.eval, addWithCarry, hz hzero], by simp, by simp⟩
          let x := f.transferFresh q.ty q.reserve
          let v := value.eval m
          let ι' : Val := fun y => if y == x then Int.ofNat v.toNat else ι y
          have hlow : ∀ y < x, ι' y = ι y := by
            intro y hy
            have hne : y ≠ x := Nat.ne_of_lt hy
            simp [ι', hne]
          have h' := h.reval sf (fun y hy => hlow y (Nat.lt_of_lt_of_le hy (Nat.le_max_left ..)))
          have hcongr : n.eval ι' = n.eval ι := by
            apply IExpr.eval_congr_vars
            intro y hy
            exact hlow y (Nat.lt_of_le_of_lt (IExpr.var_le_maxVar n hy) hmax)
          have hx : (IExpr.var x).eval ι' = Int.ofNat v.toNat := by simp [ι', IExpr.eval_var]
          have hf := NoCompiler.ISA.Armv7EM.Lowering.unsignedFacts_value (op := op)
            (n := n) (q := .var x) (ι := ι') (by rw [hx, hcongr]; exact heval)
          have hw : HasInt32 ι' v (.var x) :=
            HasIntW.of_eq (HasIntW.lit_toNat (ι := ι') v) (by simp [hx, IExpr.eval_lit])
          have hf' := h'.withFacts (ps := [.le (.lit 0) (.var x),
              .lt (.var x) (.lit (2 ^ 32))] ++ op.facts n (.var x)) (by
            intro p hp
            simp only [List.cons_append, List.nil_append, List.mem_cons] at hp
            rcases hp with rfl | rfl | hp
            · simp [Constr.holds, Constr.eval, hx]
            · have hv := v.isLt
              simp only [Constr.holds, Constr.lt, Constr.eval, IExpr.eval_add, IExpr.eval_lit,
                decide_eq_true_eq, hx]
              change (v.toNat : Int) + 1 ≤ 2 ^ 32
              omega
            · exact hf _ hp)
          refine ⟨{ m with flags := (FlagExp.nzc value carry).eval m }, [], rfl,
            ⟨by simpa [hactive] using hpc, hn, hsMax, ι', ?_, scratch_congr hs hsMax hlow,
              fun y hy => (hlow y (below_transferFresh f q.ty q.reserve hy)).trans (hl y hy)⟩, by simp⟩
          refine ⟨hf'.live, hf'.it, hf'.prot, hf'.regs, hf'.facts, ?_, hf'.slots4, hf'.frame, hf'.fld⟩
          intro fl hfl
          cases hfl
          exact ⟨v, 0#32, hw, HasIntW.ofInt 0, by simp,
            by simp [Lowering.unview, FlagExp.eval, addWithCarry, v], by simp, by simp⟩
      next a value hflag =>
        cases ha : NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc a (some q.scratch) with
        | none =>
          simp only [ha]
          refine ⟨{ m with flags := (FlagExp.awc a (.not value) .tt).eval m }, [], rfl,
            ⟨by simpa [hactive] using hpc, hn, hsMax, ι, ?_, hs, hl⟩, by simp⟩
          exact ⟨h.live, h.it, h.prot, h.regs, h.facts, by simp, h.slots4, h.frame, h.fld⟩
        | some ea =>
        cases hi : f.unsignedInput q.ty q.pc value (some q.scratch) q.reserve with
        | none =>
          simp only [ha, hi]
          refine ⟨{ m with flags := (FlagExp.awc a (.not value) .tt).eval m }, [], rfl,
            ⟨by simpa [hactive] using hpc, hn, hsMax, ι, ?_, hs, hl⟩, by simp⟩
          exact ⟨h.live, h.it, h.prot, h.regs, h.facts, by simp, h.slots4, h.frame, h.fld⟩
        | some p =>
          rcases p with ⟨op, n⟩
          simp only [ha, hi]
          split
          · rename_i hcond
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
            obtain ⟨_, hea⟩ := hcond
            have ⟨hmax, heval, _⟩ := NoCompiler.ISA.Armv7EM.Lowering.unsignedInput_sound
              hh h hpc (scratch_arg hs) hi
            have hae := NoCompiler.ISA.Armv7EM.Lowering.affineWith_sound h hpc ha (scratch_arg hs)
            let x := f.transferFresh q.ty q.reserve
            let v := value.eval m
            let ι' : Val := fun y => if y == x then Int.ofNat v.toNat else ι y
            have hlow : ∀ y < x, ι' y = ι y := by
              intro y hy
              have hne : y ≠ x := Nat.ne_of_lt hy
              simp [ι', hne]
            have h' := h.reval sf (fun y hy => hlow y (Nat.lt_of_lt_of_le hy (Nat.le_max_left ..)))
            have hcongr : n.eval ι' = n.eval ι := by
              apply IExpr.eval_congr_vars
              intro y hy
              exact hlow y (Nat.lt_of_le_of_lt (IExpr.var_le_maxVar n hy) hmax)
            have hacongr : ea.eval ι = ea.eval ι' := by
              symm
              apply IExpr.eval_congr_vars
              intro y hy
              exact hlow y (Nat.lt_of_le_of_lt (IExpr.var_le_maxVar ea hy) hea)
            have hae' : HasInt32 ι' (a.eval m) ea := HasIntW.of_eq hae hacongr
            have hx : (IExpr.var x).eval ι' = Int.ofNat v.toNat := by simp [ι', IExpr.eval_var]
            have hf := NoCompiler.ISA.Armv7EM.Lowering.unsignedFacts_value (op := op)
              (n := n) (q := .var x) (ι := ι') (by rw [hx, hcongr]; exact heval)
            have hw : HasInt32 ι' v (.var x) :=
              HasIntW.of_eq (HasIntW.lit_toNat (ι := ι') v) (by simp [hx, IExpr.eval_lit])
            have hf' := h'.withFacts (ps := [.le (.lit 0) (.var x),
                .lt (.var x) (.lit (2 ^ 32))] ++ op.facts n (.var x)) (by
              intro p hp
              simp only [List.cons_append, List.nil_append, List.mem_cons] at hp
              rcases hp with rfl | rfl | hp
              · simp [Constr.holds, Constr.eval, hx]
              · have hv := v.isLt
                simp only [Constr.holds, Constr.lt, Constr.eval, IExpr.eval_add, IExpr.eval_lit,
                  decide_eq_true_eq, hx]
                change (v.toNat : Int) + 1 ≤ 2 ^ 32
                omega
              · exact hf _ hp)
            refine ⟨{ m with flags := (FlagExp.awc a (.not value) .tt).eval m }, [], rfl,
              ⟨by simpa [hactive] using hpc, hn, hsMax, ι', ?_, scratch_congr hs hsMax hlow,
                fun y hy => (hlow y (below_transferFresh f q.ty q.reserve hy)).trans (hl y hy)⟩,
              by simp⟩
            refine ⟨hf'.live, hf'.it, hf'.prot, hf'.regs, hf'.facts, ?_, hf'.slots4, hf'.frame,
              hf'.fld⟩
            intro fl hfl
            cases hfl
            exact ⟨a.eval m, v, hae', hw,
              by simp [Lowering.unview, FlagExp.eval, CExp.eval, VExp.eval,
                NoCompiler.ISA.Armv7EM.Lowering.addWithCarry_flags, v]⟩
          · refine ⟨{ m with flags := (FlagExp.awc a (.not value) .tt).eval m }, [], rfl,
              ⟨by simpa [hactive] using hpc, hn, hsMax, ι, ?_, hs, hl⟩, by simp⟩
            exact ⟨h.live, h.it, h.prot, h.regs, h.facts, by simp, h.slots4, h.frame, h.fld⟩
      next _ _ _ =>
        refine ⟨_, [], rfl,
          ⟨by simpa [hactive] using hpc, hn, hsMax, ι, ?_, hs, hl⟩, by simp⟩
        exact ⟨h.live, h.it, h.prot, h.regs, h.facts,
          fun fl' hf => flagsTransfer_sound h hpc hs hf, h.slots4, h.frame, h.fld⟩
    case store acc addr value =>
      by_cases hw : 0 < acc.bytes <;> by_cases ha : 0 < acc.align <;>
        simp [transfer, step, stepLocal, hactive, hw, ha] at hc
      obtain ⟨ty, ht, rfl⟩ := hc
      obtain ⟨m', es, hr, h', hperm⟩ := NoCompiler.ISA.Armv7EM.Lowering.storeTransfer_sound sf he hpre h hpc hw ha (scratch_arg hs) ht
      let bytes := Machine.writeLE m.mem (addr.eval m) (value.eval m).toNat acc.bytes
      have hm : m' = { m with mem := bytes } := by
        dsimp only [bytes]
        by_cases hal : (addr.eval m).toNat % acc.align = 0 <;>
          simp [MOp.step, hal] at hr
        exact hr.1.symm
      subst m'
      exact ⟨_, es, hr, ⟨by simpa [MState.setReg, hactive] using hpc, store_noPc hn ht, hsMax, ι, h', hs, hl⟩, hperm⟩
    case load dest acc addr =>
      cases dest with
      | none =>
        simp only [stepLocal, loadScratch] at hc
        cases ha : NoCompiler.ISA.Armv7EM.Lowering.affine q.ty q.pc addr (some q.scratch) with
        | none => simp [ha] at hc
        | some ea =>
          by_cases hbytes : 0 < acc.bytes <;> by_cases halign : 0 < acc.align <;>
            by_cases hcheck : f.memAccessOk q.ty ea acc.bytes acc.align false = true <;>
            simp [ha, hbytes, halign, hcheck] at hc
          ·
            cases hslot : f.loadSlot q.ty ea acc.bytes with
            | none => simp [hslot] at hc
            | some scratch =>
              by_cases hb : scratch.maxVar ≤ q.reserve <;> simp [hslot, hb] at hc
              subst q'
              have hea := NoCompiler.ISA.Armv7EM.Lowering.affineWith_sound h hpc ha (scratch_arg hs)
              have hread := NoCompiler.ISA.Armv7EM.Lowering.loadSlot_sound sf h hea hslot
              have ⟨hal, hperm⟩ := memAccessOk_sound sf he hpre h hea
                hbytes halign hcheck
              let t := m.setReg none (Machine.loadVal m.mem acc (addr.eval m))
              refine ⟨t, [.rd (addr.eval m) acc.bytes], ?_,
                ⟨by simpa [t, MState.setReg, hactive] using hpc, hn, hb, ι, ?_, ?_, hl⟩, ?_⟩
              · simp [MOp.step, t, show (addr.eval m).toNat % acc.align = 0 from hal]
              · simpa [t, Lowering.unview, MState.setReg] using h
              · simpa [t, MState.setReg] using hread
              · simpa [Ev.allowedBy] using hperm
      | some dest =>
        by_cases hw : 0 < acc.bytes <;> by_cases ha : 0 < acc.align <;>
          simp [transfer, step, stepLocal, hactive, hw, ha] at hc
        obtain ⟨ty, ht, rfl⟩ := hc
        obtain ⟨m', es, ι', hr, h', hlow, hperm⟩ := NoCompiler.ISA.Armv7EM.Lowering.loadTransfer_sound sf he hpre h hpc hw ha (scratch_arg hs) ht
        have hm : m' = m.setReg (some dest) (Machine.loadVal m.mem acc (addr.eval m)) := by
          by_cases hal : (addr.eval m).toNat % acc.align = 0 <;>
            simp [MOp.step, hal] at hr
          exact hr.1.symm
        subst m'
        exact ⟨_, es, hr, ⟨by simpa [MState.setReg, hactive] using hpc, load_noPc hn ht, hsMax, ι', h',
          by simpa [MState.setReg] using scratch_congr hs hsMax hlow,
          fun x hx => (hlow x (below_transferFresh f q.ty q.reserve hx)).trans (hl x hx)⟩, hperm⟩
    case guard c =>
      obtain ⟨hc, rfl⟩ := hc
      have heval : c.eval m = true := by
        rcases hc with (hc | hc) | hc
        · unfold checkGuard at hc
          split at hc
          next ht => exact NoCompiler.Machine.Known.cond_sound (known_reg hs) hpc (by simp [flag]) ht
          next =>
            cases hg : q.guardGoal c with
            | none => simp [hg] at hc
            | some p =>
              have hent : ent (f.hypsOf q.ty) p = true := by simpa [hg] using hc
              exact guardGoal_eval h hpc hs hg (ent_sound hent ι (baseFacts_hold sf he rfl hpre h))
        · exact returnGuard_sound sf he hpre h hpc hs hc
        · exact calleeGuard_sound sf he hpre h hpc hs hc
      exact ⟨m, [], by simp [MOp.step, heval], ⟨by simpa [MState.setReg, hactive] using hpc, hn, hsMax, ι, h, hs, hl⟩, by simp⟩
    case «opaque» op ds srcs =>
      cases op
      case boundedData bound operation =>
        cases ds with
        | nil => simp [transfer, step] at hc
        | cons r rest =>
          cases rest with
          | cons _ _ => simp [transfer, step] at hc
          | nil =>
            cases r with
            | none => simp [transfer, step] at hc
            | some rd =>
              by_cases hr : rd = NoCompiler.ISA.Armv7EM.Reg4.pc <;> simp [transfer, step, stepLocal, hactive, hr] at hc
              subst q'
              let output := operation (srcs.map m.reg) m.flags
              let t := m.setReg (some rd) output.1.val
              have ht := assignFreshWord sf
                (q := q) (entryVal := entryVal) ⟨by simpa [MState.setReg, hactive] using hpc, hn, hsMax, ι, h, hs, hl⟩ rd output.1.val hr output.1.property
              have hnext := setQFrom ht output.2
              exact ⟨{ t with flags := { m.flags with q := output.2 } }, [], rfl, by
                simpa [HoldsFrom, t, MState.setReg, hactive] using hnext, by simp⟩
      case data operation =>
        cases hwrite : writeUnknowns f q.reserve q.ty ds <;> simp [transfer, step, stepLocal, hactive, hwrite] at hc
        subst q'
        let outputs := operation (srcs.map m.reg) m.flags
        let t := m.setRegs ds outputs.1
        have ht : HoldsFrom f E entryVal { q with ty := _ } t :=
          writeUnknowns_sound sf outputs.1 ⟨by simpa [MState.setReg, hactive] using hpc, hn, hsMax, ι, h, hs, hl⟩ hwrite
        have ⟨haux, hflags⟩ := setRegsAuxFlags m ds outputs.1
        have hnext := setQFrom ht outputs.2.q
        refine ⟨{ t with flags := { m.flags with q := outputs.2.q }, aux := m.aux }, [], ?_, ?_, by simp⟩
        · rfl
        · rw [← haux, ← hflags]
          simpa [HoldsFrom, hactive] using hnext
      case wideMultiply signed accumulate =>
        cases hwrite : writeUnknowns f q.reserve q.ty ds <;> simp [transfer, step, stepLocal, hactive, hwrite] at hc
        subst q'
        let outputs := NoCompiler.ISA.Armv7EM.Lowering.wideMultiplyWords signed accumulate (srcs.map m.reg)
        have ht := writeUnknowns_sound sf outputs
          (q := q) (entryVal := entryVal)
          ⟨by simpa [MState.setReg, hactive] using hpc, hn, hsMax, ι, h, hs, hl⟩ hwrite
        have ⟨haux, hflags⟩ := setRegsAuxFlags m ds outputs
        refine ⟨m.setRegs ds outputs, [], ?_, by simpa [hactive] using ht, by simp⟩
        change (Out.ok { m.setRegs ds outputs with flags := m.flags, aux := m.aux }, []) = _
        rw [← haux, ← hflags]
      case wideHalfMultiply nTop mTop =>
        cases hwrite : writeUnknowns f q.reserve q.ty ds <;> simp [transfer, step, stepLocal, hactive, hwrite] at hc
        subst q'
        let outputs := NoCompiler.ISA.Armv7EM.Lowering.wideHalfMultiplyWords nTop mTop (srcs.map m.reg)
        have ht := writeUnknowns_sound sf outputs
          (q := q) (entryVal := entryVal)
          ⟨by simpa [MState.setReg, hactive] using hpc, hn, hsMax, ι, h, hs, hl⟩ hwrite
        have ⟨haux, hflags⟩ := setRegsAuxFlags m ds outputs
        refine ⟨m.setRegs ds outputs, [], ?_, by simpa [hactive] using ht, by simp⟩
        change (Out.ok { m.setRegs ds outputs with flags := m.flags, aux := m.aux }, []) = _
        rw [← haux, ← hflags]
      case wideDualMultiply swap =>
        cases hwrite : writeUnknowns f q.reserve q.ty ds <;> simp [transfer, step, stepLocal, hactive, hwrite] at hc
        subst q'
        let outputs := NoCompiler.ISA.Armv7EM.Lowering.wideDualMultiplyWords swap (srcs.map m.reg)
        have ht := writeUnknowns_sound sf outputs
          (q := q) (entryVal := entryVal)
          ⟨by simpa [MState.setReg, hactive] using hpc, hn, hsMax, ι, h, hs, hl⟩ hwrite
        have ⟨haux, hflags⟩ := setRegsAuxFlags m ds outputs
        refine ⟨m.setRegs ds outputs, [], ?_, by simpa [hactive] using ht, by simp⟩
        change (Out.ok { m.setRegs ds outputs with flags := m.flags, aux := m.aux }, []) = _
        rw [← haux, ← hflags]
      case itActive =>
        cases ds with
        | nil => simp [transfer, step] at hc
        | cons r rs =>
          cases r <;> cases rs <;> cases srcs <;> simp [transfer, step] at hc
          subst q'
          have hit : m.aux.1 = q.ty.it := h.it
          let word := if q.ty.it.toNat &&& 15 = 0 then 0#32 else 1#32
          refine ⟨m.setReg none word, [], ?_, ⟨by simpa [MState.setReg, hactive] using hpc, hn, ?_, ι, ?_, ?_, hl⟩, by simp⟩
          · simp [MOp.step, Lowering.sem, MState.setRegs, MState.setReg, hit, word]
          · simp [IExpr.maxVar, IExpr.lit]
          · simpa [Lowering.unview, MState.setReg] using h
          · by_cases hz : q.ty.it.toNat &&& 15 = 0 <;>
              simp [word, hz, MState.setReg, HasInt32, HasIntW, IExpr.eval_lit]
      case advanceIT =>
        cases ds <;> cases srcs <;> simp [transfer, step] at hc
        subst q'
        let it := NoCompiler.ISA.Armv7EM.Lowering.Flow.advance q.ty.it
        have hit : m.aux.1 = q.ty.it := h.it
        refine ⟨{ m with aux := (it, m.aux.2) }, [], ?_, ⟨by simpa [MState.setReg, hactive] using hpc, hn, hsMax, ι, ?_, hs, hl⟩, by simp⟩
        · simp [MOp.step, Lowering.sem, MState.setRegs, it, NoCompiler.ISA.Armv7EM.Lowering.Flow.advance, hit]
        · exact h.setPc_it hn m.pc it
      case setExclusive on =>
        cases ds <;> cases srcs <;> simp [transfer, step, stepLocal, hactive] at hc
        subst q'
        refine ⟨{ m with aux := (m.aux.1, m.aux.2.1, on, m.aux.2.2.2) }, [], ?_,
          ⟨by simpa [MState.setReg, hactive] using hpc, hn, hsMax, ι, ?_, hs, hl⟩, by simp⟩
        · simp [MOp.step, Lowering.sem, MState.setRegs]
        · exact ⟨h.live, h.it, h.prot, h.regs, h.facts, h.flags, h.slots4, h.frame, h.fld⟩
      case exclusiveStatus =>
        cases ds with
        | nil => simp [transfer, step] at hc
        | cons r rest =>
          cases rest with
          | cons _ _ => simp [transfer, step] at hc
          | nil =>
            cases r with
            | none => simp [transfer, step] at hc
            | some rd =>
              cases srcs with
              | cons _ _ => simp [transfer, step] at hc
              | nil =>
                by_cases hr : rd = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
                  simp [transfer, step, stepLocal, hactive, hr] at hc
                subst q'
                let word : Word32 := if m.aux.2.2.1 then 0#32 else 1#32
                have hw : word.toNat < 2 := by
                  by_cases hx : m.aux.2.2.1 = true <;> simp [word, hx]
                have ht := assignFreshWord sf
                  (q := q) (entryVal := entryVal) ⟨by simpa [MState.setReg, hactive] using hpc, hn, hsMax, ι, h, hs, hl⟩ rd word hr hw
                refine ⟨m.setReg (some rd) word, [], ?_, by simpa [HoldsFrom, MState.setReg, hactive] using ht, by simp⟩
                simp [MOp.step, Lowering.sem, MState.setRegs, MState.setReg, word]
      case readPrimask =>
        cases ds with
        | nil => simp [transfer, step] at hc
        | cons r rest =>
          cases rest with
          | cons _ _ => simp [transfer, step] at hc
          | nil =>
            cases r with
            | none => simp [transfer, step] at hc
            | some rd =>
              cases srcs with
              | cons _ _ => simp [transfer, step] at hc
              | nil =>
                by_cases hr : rd = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
                  simp [transfer, step, stepLocal, hactive, hr] at hc
                subst q'
                let word : Word32 := if m.aux.2.2.2 then 1#32 else 0#32
                have hw : word.toNat < 2 := by
                  by_cases hx : m.aux.2.2.2 = true <;> simp [word, hx]
                have ht := assignFreshWord sf
                  (q := q) (entryVal := entryVal) ⟨by simpa [MState.setReg, hactive] using hpc, hn, hsMax, ι, h, hs, hl⟩ rd word hr hw
                refine ⟨m.setReg (some rd) word, [], ?_, by simpa [HoldsFrom, MState.setReg, hactive] using ht, by simp⟩
                simp [MOp.step, Lowering.sem, MState.setRegs, MState.setReg, word]
      case setPrimaskTo on =>
        cases ds <;> cases srcs <;> simp [transfer, step, stepLocal, hactive] at hc
        subst q'
        refine ⟨{ m with aux := (m.aux.1, m.aux.2.1, m.aux.2.2.1, on) }, [], ?_,
          ⟨by simpa [MState.setReg, hactive] using hpc, hn, hsMax, ι, ?_, hs, hl⟩, by simp⟩
        · simp [MOp.step, Lowering.sem, MState.setRegs]
        · exact ⟨h.live, h.it, h.prot, h.regs, h.facts, h.flags, h.slots4, h.frame, h.fld⟩
      case setPrimask =>
        cases ds with
        | cons _ _ => simp [transfer, step] at hc
        | nil =>
          cases srcs with
          | nil => simp [transfer, step] at hc
          | cons src rest =>
            cases rest with
            | cons _ _ => simp [transfer, step] at hc
            | nil =>
              simp [transfer, step, stepLocal, hactive] at hc
              subst q'
              refine ⟨{ m with aux := (m.aux.1, m.aux.2.1, m.aux.2.2.1, (m.reg src).getLsbD 0) }, [], ?_,
                ⟨by simpa [MState.setReg, hactive] using hpc, hn, hsMax, ι, ?_, hs, hl⟩, by simp⟩
              · simp [MOp.step, Lowering.sem, MState.setRegs]
              · exact ⟨h.live, h.it, h.prot, h.regs, h.facts, h.flags, h.slots4, h.frame, h.fld⟩
      all_goals simp [transfer, step] at hc
  · intro q c m hm
    obtain ⟨hpc, hn, hsMax, ι, h, hs, hl⟩ := hm
    by_cases heq : q.returning = true
    · exact ⟨q, by simp [transfer, heq], hpc, hn, hsMax, ι, h, hs, hl⟩
    · have hp : m.pc = q.pc := by simpa [heq] using hpc
      by_cases hc : q.test c = some (!c.eval m)
      · have hx := NoCompiler.Machine.Known.cond_sound (known_reg hs) hp (by simp [flag]) hc
        cases hb : c.eval m <;> simp [hb] at hx
      · exact ⟨q, by simp [transfer, heq, hc], hpc, hn, hsMax, ι, h, hs, hl⟩

theorem checkExecuted_sound {f : Fn} {E : Env32} {D : Dom32} {S : Ty} {s : State}
    {ι : Val} {prof : Profile} {i : Instr} {width : Nat} {ops body : List Lowering.Op}
    {pc : Addr32} {post : ValueFlow → Bool}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S s ι) (hpc : s.pc = pc)
    (hn : ∀ p ∈ S.regs, p.1 ≠ NoCompiler.ISA.Armv7EM.Reg4.pc)
    (htake : s.inITBlock = true → condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = true)
    (hprof : prof.allowsFeature i.feature = true)
    (hl : Lowering.lower i = some ops)
    (hb : NoCompiler.ISA.Armv7EM.Lowering.takenBody width (branchAllowed S) ops = some body)
    (hc : check f S pc body post = true) :
    let P := ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0)
    ∃ s' q ι', InstrOk prof P i s ∧ exec prof i s = some s' ∧
      s'.pc = (if q.returning then returnPc (E.s0.reg NoCompiler.ISA.Armv7EM.Reg4.lr) else q.pc) ∧
      Holds f E q.ty s' ι' ∧ (∀ x < f.fresh, ι' x = ι x) ∧ post q = true := by
  let P := ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0)
  have hi : HoldsFrom f E ι ⟨S, pc, .lit 0, S.maxVar, false⟩ (Lowering.view s) :=
    ⟨hpc, hn, Nat.zero_le _, ι, Lowering.unview_view s ▸ h, HasIntW.zero, fun _ _ => rfl⟩
  obtain ⟨m, es, q, hrun, hm, hp, hperm⟩ := NoCompiler.Machine.Transfer.check_sound
    (sound sf he hpre) hi hc
  have hskip : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = false := by
    cases hs : s.inITBlock
    · rfl
    · simp [htake hs]
  have hbranch (ha : branchAllowed S = true) : (s.inITBlock && !s.lastInITBlock) = false := by
    simp only [branchAllowed, Bool.or_eq_true, beq_iff_eq] at ha
    simp only [NoCompiler.ISA.Armv7EM.State.inITBlock, NoCompiler.ISA.Armv7EM.State.lastInITBlock, h.it]
    rcases ha with hz | hl
    · simp [hz]
    · simp [hl]
  have hrun' : MOp.run Lowering.sem ops (Lowering.view s) =
      (.ok (m.setReg none 0), es) := by
    rw [NoCompiler.ISA.Armv7EM.Lowering.takenBody_run hb hskip hbranch, hrun]
    simp [seqR]
  have hmu : Lowering.unview (m.setReg none 0) = Lowering.unview m := by
    simp [Lowering.unview, MState.setReg]
  have hlp : (Lowering.isa prof).lower i = some ops := by
    simp [Lowering.isa, NoCompiler.ISA.Armv7EM.Lowering.lowerFor, hprof, hl]
  have hx := (Lowering.isa prof).exec_of_run_ok (i := i) (s := s) hlp (congrArg Prod.fst hrun')
  change exec prof i s = some (Lowering.unview (m.setReg none 0)) at hx
  rw [hmu] at hx
  have hok := ((Lowering.isa prof).lower_access_ok P hlp (congrArg Prod.fst hrun')).mpr
    (by
      change ∀ e ∈ (MOp.run Lowering.sem ops (Lowering.view s)).2, e.allowedBy P
      simpa [hrun'] using hperm)
  obtain ⟨hpc', _, _, ι', h', _, hlow⟩ := hm
  exact ⟨Lowering.unview m, q, ι', hok, hx, hpc', h', hlow, hp⟩

end Fn.ValueFlow

end NoCompiler.ISA.Armv7EM.Typed
