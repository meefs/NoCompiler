import NoCompiler.ISA.Armv7EM.Rel.Exec
import NoCompiler.ISA.Armv7EM.Rel.Spec
import NoCompiler.Rel.Checker.Gen.Sound

/-!
# Foundations for ARMv7E-M symbolic step soundness

Embeds `NoCompiler.ISA.Armv7EM.State` into `NoCompiler.Rel.Gen.Mach NoCompiler.ISA.Armv7EM.Code NoCompiler.ISA.Armv7EM.Dom32` and proves the core
representation, 32-bit bitvector, memory-homomorphism, flag, shift, addressing-mode, register-list,
and ITSTATE lemmas used by `NoCompiler.ISA.Armv7EM.Rel.Sound`.
-/
namespace NoCompiler.ISA.Armv7EM.Rel
open NoCompiler.Rel

/-! ## 32-bit to 64-bit embeddings -/

/-- Embed 32-bit byte memory into the 64-bit `Rel.Mem` space (zero outside `[0, 2^32)`). -/
def embedMem (m : Addr32 → Byte) : Mem :=
  fun a => if a.toNat < 2 ^ 32 then m (a.truncate 32) else 0#8

/-- Registers in the certificate's numbering (`0..14` are `r0..r14`, zero-extended; `15..31` are 0). -/
def regN (s : State) (r : Nat) : Word :=
  if h : r < 15 then (s.regs ⟨r, by omega⟩).zeroExtend 64 else 0#64

/-- The 7 boolean flag slots (`32..38`) extracted from APSR. -/
def flagOf (s : State) : Nat → Bool
  | 0 => s.flagN
  | 1 => s.flagZ
  | 2 => s.flagC
  | 3 => s.flagV
  | 4 => s.flagN != s.flagV
  | 5 => s.flagC && !s.flagZ
  | 6 => !s.flagZ && (s.flagN == s.flagV)
  | _ => false

/-- Representation of `EPSR.IT[7:0]` in slot `64`: a literal pins the exact 8-bit `itState`,
    while any non-literal stands for `itState = 0#8` (outside an IT block). -/
def itRep (_ρ : Env) (regs : Nat → Tm) (s : State) : Prop :=
  match regs slotIT with
  | .lit w => s.itState.zeroExtend 64 = w
  | _ => s.itState = 0#8

/-- ARMv7E-M return link validity in the shared 64-bit word space. -/
def retOk32 (w : Word) : Prop :=
  w.toNat < 0xF0000000 ∧ w.getLsbD 0 = true

/-- ARMv7E-M return PC extracted from the entry `lr` value (clear Thumb bit 0). -/
def retPc32 (w : Word) : Word := w &&& 0xFFFFFFFE#64

theorem zeroExtend_truncate_eq {p : Word} (hp : p.toNat < 2 ^ 32) :
    (p.truncate 32).zeroExtend 64 = p := by
  apply BitVec.eq_of_toNat_eq
  have hp64 : p.toNat < 2 ^ 64 := p.isLt
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hp64]

theorem truncate_zeroExtend_eq (x : Word32) : (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt x.isLt]

/-- ARMv7E-M machine instance for `NoCompiler.ISA.RV64.Rel.Gen`. -/
def mach (prof : Profile) : NoCompiler.Rel.Gen.Mach Code Dom32 where
  S := State
  step c := Step prof c NoCompiler.ISA.Armv7EM.Perm32.top
  inDom D p := p.toNat < 2 ^ 32 ∧ D.mem (p.truncate 32)
  pc s := s.pc.zeroExtend 64
  live s := s.halted = false
  reg := regN
  nB := 7
  flag := flagOf
  mem s := embedMem s.mem
  pcValid p := p.toNat < 2 ^ 32
  setPc s p := s.setPc (p.truncate 32)
  setPc_pc _ _ hp := zeroExtend_truncate_eq hp
  setPc_live _ _ := Iff.rfl
  setPc_reg _ _ _ := rfl
  setPc_mem _ _ := rfl
  xrep := itRep
  xw _ _ := 0#64
  xinit s := s.itState = 0#8
  xrep_init _ regs s hxi h := by
    unfold itRep
    split
    · rename_i w hw
      exact absurd hw ((h slotIT (by decide)).1 w)
    · exact hxi
  setPc_xrep _ _ _ _ := Iff.rfl
  setPc_xw _ _ _ := rfl
  setPc_xinit _ _ := Iff.rfl
  retPc := retPc32
  retOk := retOk32
  uf _ _ _ _ := 0#64

abbrev Rep (prof : Profile) (ρ : Env) (σ : Side) (s : State) : Prop :=
  NoCompiler.Rel.Gen.Rep (mach prof) 14 ρ σ s

abbrev Cov (prof : Profile) (ρ : Env) (s' : State) (r : Res) : Prop :=
  NoCompiler.Rel.Gen.Covers (mach prof) 14 ρ s' r

/-! ## Normal-form evaluation wrappers -/

theorem nfBr_B (ρ : Env) (op : BrOp) (a b : Tm) : (nfBr op a b).B ρ = evalBr op (a.W ρ) (b.W ρ) := by
  rw [Tm.B, nfBr_eval]; rfl

theorem nfNot_B (ρ : Env) (c : Tm) : (nfNot c).B ρ = !(c.B ρ) := by
  rw [Tm.B, nfNot_eval]; rfl

theorem nfSh_W (ρ : Env) (op : ShOp) (a : Tm) (n : Nat) :
    (nfSh op a n).W ρ = evalSh op (a.W ρ) n := by
  rw [Tm.W, nfSh_eval]; rfl

theorem nfShW_W (ρ : Env) (op : ShWOp) (a : Tm) (n : Nat) :
    (nfShW op a n).W ρ = evalShW op (a.W ρ) n := by
  rw [Tm.W, nfShW_eval]; rfl

theorem nfIte_B (ρ : Env) (c a b : Tm) :
    (nfIte c a b).B ρ = if c.B ρ then a.B ρ else b.B ρ := by
  rw [Tm.B, nfIte_eval]; simp only [Tm.eval, Tm.eval_B]
  split <;> rename_i h <;> simp [h]

/-! ## Basic bitvector and term evaluation lemmas -/

theorem and_mask32_eq (x : Word) : x &&& mask32 = (x.truncate 32).zeroExtend 64 := by
  have hm : mask32 = (BitVec.allOnes 32).setWidth 64 := by decide
  rw [hm]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h32 : i < 32 <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
      BitVec.truncate, BitVec.zeroExtend, hi, h32, decide_true, decide_false, Bool.true_and,
      Bool.false_and, Bool.and_true, Bool.and_false]

theorem zx32T_W (ρ : Env) (t : Tm) : (zx32T t).W ρ = ((t.W ρ).truncate 32).zeroExtend 64 := by
  cases t with
  | b2w c =>
    simp only [zx32T, Tm.W_b2w]
    cases c.B ρ <;> decide
  | _ =>
    simp only [zx32T, nf_W, Tm.W_rop, evalR, Tm.W_lit]
    rw [LinW.W_toTm, and_mask32_eq]
    dsimp only [BitVec.truncate]
    rw [strip32_eval, lin_eval]
    try simp only [Tm.W_lit, Tm.W_rop, evalR]

theorem sx32T_W (ρ : Env) (t : Tm) : (sx32T t).W ρ = ((t.W ρ).truncate 32).signExtend 64 := by
  simp only [sx32T, nf_W, Tm.W_rwop, evalRW, w32, Tm.W_lit, BitVec.truncate]
  show BitVec.signExtend 64 (BitVec.setWidth 32 (t.W ρ) + 0#32) = BitVec.signExtend 64 (BitVec.setWidth 32 (t.W ρ))
  rw [BitVec.add_zero]

theorem subw_W (ρ : Env) (a b : Tm) :
    (nf (.rwop .subw a b)).W ρ = ((a.W ρ).truncate 32 - (b.W ρ).truncate 32).signExtend 64 := by
  simp only [nf_W, Tm.W_rwop, evalRW, w32]

theorem zx32_zeroExtend (x : Word32) : ((x.zeroExtend 64).truncate 32).zeroExtend 64 = x.zeroExtend 64 := by
  rw [truncate_zeroExtend_eq]

theorem add_zeroExtend_trunc (x y : Word32) :
    ((x.zeroExtend 64 + y.zeroExtend 64).truncate 32) = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_add, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]

theorem sub_zeroExtend_trunc (x y : Word32) :
    ((x.zeroExtend 64 - y.zeroExtend 64).truncate 32) = x - y := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  simp [BitVec.toNat_setWidth, BitVec.toNat_sub, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  omega

theorem mul_zeroExtend_trunc (x y : Word32) :
    ((x.zeroExtend 64 * y.zeroExtend 64).truncate 32) = x * y := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_mul, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]

theorem and_zeroExtend_trunc (x y : Word32) :
    ((x.zeroExtend 64 &&& y.zeroExtend 64).truncate 32) = x &&& y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, show i < 64 by omega]

theorem or_zeroExtend_trunc (x y : Word32) :
    ((x.zeroExtend 64 ||| y.zeroExtend 64).truncate 32) = x ||| y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, hi, show i < 64 by omega]

theorem xor_zeroExtend_trunc (x y : Word32) :
    ((x.zeroExtend 64 ^^^ y.zeroExtend 64).truncate 32) = x ^^^ y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hi, show i < 64 by omega]

theorem not_zeroExtend_eq (x : Word32) :
    ((x.zeroExtend 64 ^^^ mask32).truncate 32) = ~~~x := by
  have hm : mask32 = (BitVec.allOnes 32).setWidth 64 := by decide
  rw [hm]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor,
    BitVec.getLsbD_not, BitVec.getLsbD_allOnes, hi, show i < 64 by omega, decide_true,
    Bool.true_and, Bool.xor_true]

theorem movt_val_eq (x : Word32) (imm16 : BitVec 16) :
    ((((x.zeroExtend 64 &&& 0xFFFF#64) ||| (imm16.zeroExtend 32 <<< 16).zeroExtend 64).truncate 32)) =
      imm16 ++ x.extractLsb' 0 16 := by
  have hm : (0xFFFF#64 : Word) = (BitVec.allOnes 16).setWidth 64 := by decide
  rw [hm]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h16 : i < 16
  · simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_allOnes, hi, h16, show i < 64 by omega,
      show ¬ 16 ≤ i by omega, decide_true, decide_false, Bool.not_true, Bool.true_and,
      Bool.and_true, Bool.false_and, Bool.or_false, Nat.zero_add, ↓reduceIte]
  · simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append,
      BitVec.getLsbD_allOnes, hi, h16, show i < 64 by omega, show 16 ≤ i by omega,
      show i - 16 < 16 by omega, show i - 16 < 32 by omega, decide_true, decide_false,
      Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_or, ↓reduceIte]

/-! ## Memory homomorphism (`embedMem`) -/

theorem aligned32_noWrap {a : Addr32} {n : Nat} (hn : n = 1 ∨ n = 2 ∨ n = 4)
    (hal : aligned32 a n) : a.toNat + n ≤ 2 ^ 32 := by
  apply Machine.aligned_noWrap _ hal
  rcases hn with rfl | rfl | rfl <;> decide

theorem embedMem_widen (m : Addr32 → Byte) (a : Addr32) :
    embedMem m (a.setWidth 64) = m a := by
  have hwide : a.toNat < 2 ^ 64 := Nat.lt_trans a.isLt (by decide)
  simp [embedMem, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hwide, a.isLt]

theorem readLE_embedMem (m : Addr32 → Byte) (w : Nat) (a : Addr32)
    (span : a.toNat + w ≤ 2 ^ 32) :
    NoCompiler.readLE (embedMem m) (a.zeroExtend 64) w = ISA.Armv7EM.readLE m a w :=
  NoCompiler.Rel.Symbolic.MicroOp.readLE_lowWidth (by decide) (embedMem_widen m) span

theorem writeLE_embedMem (m : Addr32 → Byte) (v : Nat) (w : Nat) (a : Addr32)
    (span : a.toNat + w ≤ 2 ^ 32) :
    embedMem (ISA.Armv7EM.writeLE m a v w) = NoCompiler.writeLE (embedMem m) (a.zeroExtend 64) v w := by
  funext x
  by_cases hx : x.toNat < 2 ^ 32
  · have h := NoCompiler.Rel.Symbolic.MicroOp.writeLE_lowWidth (by decide) (embedMem_widen m) span v (x.truncate 32)
    rw [← zeroExtend_truncate_eq hx]
    rw [embedMem_widen]
    exact h.symm
  · have h := NoCompiler.Rel.Symbolic.MicroOp.writeLE_outsideWidth (by decide) (embedMem m) span v (by omega : 2 ^ 32 ≤ x.toNat)
    rw [h]
    simp [embedMem, hx]

theorem loadVal_embedMem (m : Addr32 → Byte) (a : Addr32) (mw : MemWidth) (signed : Bool)
    (hal : aligned32 a mw.bytes) :
    match mw, signed with
    | .b, false => loadVal .lbu (embedMem m) (a.zeroExtend 64) = (loadMemVal m a .b false).zeroExtend 64
    | .b, true  => ((loadVal .lb (embedMem m) (a.zeroExtend 64)).truncate 32).zeroExtend 64 =
        (loadMemVal m a .b true).zeroExtend 64
    | .h, false => loadVal .lhu (embedMem m) (a.zeroExtend 64) = (loadMemVal m a .h false).zeroExtend 64
    | .h, true  => ((loadVal .lh (embedMem m) (a.zeroExtend 64)).truncate 32).zeroExtend 64 =
        (loadMemVal m a .h true).zeroExtend 64
    | .w, _     => loadVal .lwu (embedMem m) (a.zeroExtend 64) = (loadMemVal m a .w signed).zeroExtend 64 := by
  have hnw : a.toNat + mw.bytes ≤ 2 ^ 32 :=
    aligned32_noWrap (by cases mw <;> simp [MemWidth.bytes]) hal
  cases mw <;> cases signed
  · simp only [loadVal, NoCompiler.read8, loadMemVal, NoCompiler.ISA.Armv7EM.read8, readLE_embedMem m 1 a hnw]
    have hlt := NoCompiler.Rel.Gen.readLE_lt' (embedMem m) 1 (a.zeroExtend 64)
    rw [readLE_embedMem m 1 a hnw] at hlt
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show ISA.Armv7EM.readLE m a 1 < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show ISA.Armv7EM.readLE m a 1 < 2 ^ 64 by omega)]
  · simp only [loadVal, NoCompiler.read8, loadMemVal, readLE_embedMem m 1 a hnw]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h32 : i < 32
    · by_cases h8 : i < 8 <;>
        simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_signExtend, BitVec.getLsbD_ofNat, BitVec.msb_eq_getLsbD_last,
          hi, h32, h8, show i < 64 by omega, decide_true, decide_false, Bool.true_and, ↓reduceIte]
    · simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, h32, decide_false,
        Bool.false_and, BitVec.getLsbD_of_ge (ge := show 32 ≤ i by omega), Bool.and_false]
  · simp only [loadVal, NoCompiler.read16, loadMemVal, NoCompiler.ISA.Armv7EM.read16, readLE_embedMem m 2 a hnw]
    have hlt := NoCompiler.Rel.Gen.readLE_lt' (embedMem m) 2 (a.zeroExtend 64)
    rw [readLE_embedMem m 2 a hnw] at hlt
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show ISA.Armv7EM.readLE m a 2 < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show ISA.Armv7EM.readLE m a 2 < 2 ^ 64 by omega)]
  · simp only [loadVal, NoCompiler.read16, loadMemVal, readLE_embedMem m 2 a hnw]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h32 : i < 32
    · by_cases h16 : i < 16 <;>
        simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_signExtend, BitVec.getLsbD_ofNat, BitVec.msb_eq_getLsbD_last,
          hi, h32, h16, show i < 64 by omega, decide_true, decide_false, Bool.true_and, ↓reduceIte]
    · simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, h32, decide_false,
        Bool.false_and, BitVec.getLsbD_of_ge (ge := show 32 ≤ i by omega), Bool.and_false]
  · simp only [loadVal, NoCompiler.read32, loadMemVal, NoCompiler.ISA.Armv7EM.read32, readLE_embedMem m 4 a hnw]
    have hlt := NoCompiler.Rel.Gen.readLE_lt' (embedMem m) 4 (a.zeroExtend 64)
    rw [readLE_embedMem m 4 a hnw] at hlt
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show ISA.Armv7EM.readLE m a 4 < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show ISA.Armv7EM.readLE m a 4 < 2 ^ 64 by omega)]
  · simp only [loadVal, NoCompiler.read32, loadMemVal, NoCompiler.ISA.Armv7EM.read32, readLE_embedMem m 4 a hnw]
    have hlt := NoCompiler.Rel.Gen.readLE_lt' (embedMem m) 4 (a.zeroExtend 64)
    rw [readLE_embedMem m 4 a hnw] at hlt
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show ISA.Armv7EM.readLE m a 4 < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show ISA.Armv7EM.readLE m a 4 < 2 ^ 64 by omega)]

/-! ## `Rep` accessors and update lemmas -/

theorem Rep.pcEq {prof : Profile} {ρ : Env} {σ : Side} {s : State} {p : Word}
    (h : Rep prof ρ σ s) (hp : σ.pc = some p) : s.pc.zeroExtend 64 = p := by
  have := h.1; rw [hp] at this; exact this

theorem Rep.pc32 {prof : Profile} {ρ : Env} {σ : Side} {s : State} {p : Word}
    (h : Rep prof ρ σ s) (hp : σ.pc = some p) : s.pc = p.truncate 32 := by
  rw [← truncate_zeroExtend_eq s.pc, h.pcEq hp]

theorem Rep.regEq {prof : Profile} {ρ : Env} {σ : Side} {s : State} (h : Rep prof ρ σ s)
    {r : Nat} (hr : r < 32) : (σ.regs r).W ρ = regN s r := (h.2.2.1 r hr).symm

theorem Rep.memEq {prof : Profile} {ρ : Env} {σ : Side} {s : State} (h : Rep prof ρ σ s) :
    σ.mem.M ρ = embedMem s.mem := h.2.2.2.2.1.symm

theorem Rep.itEq {prof : Profile} {ρ : Env} {σ : Side} {s : State} (h : Rep prof ρ σ s) :
    s.itState = itOf σ := by
  have hi : itRep ρ σ.regs s := h.2.2.2.2.2
  unfold itRep at hi
  unfold itOf
  cases hslot : σ.regs slotIT <;> simp only [hslot] at hi ⊢
  · exact hi
  · exact hi
  · rename_i w
    rw [← hi]
    apply BitVec.eq_of_toNat_eq
    have h8 : s.itState.toNat < 2 ^ 8 := s.itState.isLt
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h8, Nat.mod_eq_of_lt (show s.itState.toNat < 2 ^ 64 by omega)]
  all_goals exact hi

theorem rd32_W {prof : Profile} {ρ : Env} {σ : Side} {s : State} {p : Word}
    (h : Rep prof ρ σ s) (hp : σ.pc = some p) (r : Reg4) :
    (rd32 p σ r).W ρ = (s.reg r).zeroExtend 64 := by
  unfold rd32 State.reg
  by_cases hr : r = NoCompiler.ISA.Armv7EM.Reg4.pc
  · subst hr; simp [lit32, h.pc32 hp]
  · have hlt : r.val < 15 := by
      have := r.isLt
      have hne : r.val ≠ 15 := fun e => hr (Fin.ext e)
      omega
    have hbeq : (r == NoCompiler.ISA.Armv7EM.Reg4.pc) = false := beq_false_of_ne hr
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hr]
    rw [h.regEq (by omega)]
    simp [regN, hlt]

theorem rep_wr32Raw {prof : Profile} {ρ : Env} {σ : Side} {s : State}
    (h : Rep prof ρ σ s) (r : Reg4) {t : Tm} {v : Word32}
    (ht : t.W ρ = v.zeroExtend 64) :
    Rep prof ρ (wr32Raw σ r t) (s.setReg r v) := by
  by_cases hr : r = NoCompiler.ISA.Armv7EM.Reg4.pc
  · subst hr
    simp [wr32Raw, State.setReg]
    exact h
  · have hbeq : (r == NoCompiler.ISA.Armv7EM.Reg4.pc) = false := beq_false_of_ne hr
    have hlt : r.val < 15 := by
      have := r.isLt
      have hne : r.val ≠ 15 := fun e => hr (Fin.ext e)
      omega
    obtain ⟨hpc, hlive, hreg, hfl, hmem, hit⟩ := h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [wr32Raw, hbeq, Bool.false_eq_true, ↓reduceIte, Gen.set, mach, State.setReg, hr]
      exact hpc
    · simp only [mach, State.setReg, hr]; exact hlive
    · intro q hq
      simp only [wr32Raw, hbeq, Bool.false_eq_true, ↓reduceIte, Gen.get, Gen.set, mach, regN,
        State.setReg, hr]
      by_cases hqr : q = r.val
      · subst hqr
        simp only [hlt, ↓reduceDIte, ↓reduceIte, ht]
      · simp only [hqr, ↓reduceIte]
        by_cases hq15 : q < 15
        · have hne : (⟨q, by omega⟩ : Reg4) ≠ r := fun e => hqr (congrArg Fin.val e)
          have h0 := hreg q hq
          simp only [mach, regN, hq15, ↓reduceDIte, Gen.get] at h0
          simpa [hq15, hne] using h0
        · have h0 := hreg q hq
          simp only [mach, regN, hq15, ↓reduceDIte, Gen.get] at h0
          simpa [hq15] using h0
    · intro k hk hb
      have hne : 32 + k ≠ r.val := by omega
      simp only [wr32Raw, hbeq, Bool.false_eq_true, ↓reduceIte, Gen.get, Gen.set, hne] at hb ⊢
      have h0 := hfl k hk hb
      simpa [mach, flagOf, Gen.get, State.setReg, hr] using h0
    · simp only [wr32Raw, hbeq, Bool.false_eq_true, ↓reduceIte, Gen.set, mach, State.setReg, hr]
      exact hmem
    · have hne : slotIT ≠ r.val := by dsimp [slotIT]; omega
      change itRep ρ (wr32Raw σ r t).regs (s.setReg r v)
      have hit' : itRep ρ σ.regs s := hit
      unfold itRep at hit' ⊢
      simpa [wr32Raw, hbeq, Gen.set, hne, State.setReg, hr] using hit'

theorem rep_wr32 {prof : Profile} {ρ : Env} {σ : Side} {s : State}
    (h : Rep prof ρ σ s) (r : Reg4) {t : Tm} {v : Word32}
    (ht : (t.W ρ).truncate 32 = v) :
    Rep prof ρ (wr32 σ r t) (s.setReg r v) := by
  have hzx : (zx32T t).W ρ = v.zeroExtend 64 := by rw [zx32T_W, ht]
  simpa [wr32, wr32Raw] using rep_wr32Raw h r hzx

theorem rep_setMem {prof : Profile} {ρ : Env} {σ : Side} {s : State}
    (h : Rep prof ρ σ s) {mt : Tm} {m' : Addr32 → Byte}
    (hm : mt.M ρ = embedMem m') :
    Rep prof ρ { σ with mem := mt } (s.setMem m') := by
  obtain ⟨hpc, hlive, hreg, hfl, _, hit⟩ := h
  exact ⟨hpc, hlive, hreg, hfl, hm.symm, hit⟩

theorem rep_setPc_setIT {prof : Profile} {ρ : Env} {σ : Side} {s : State}
    (h : Rep prof ρ σ s) {p' : Addr32} {it' : BitVec 8} :
    Rep prof ρ (setIT { σ with pc := some (p'.zeroExtend 64) } it')
      { s with pc := p', itState := it' } := by
  obtain ⟨_, hlive, hreg, hfl, hmem, _⟩ := h
  refine ⟨rfl, hlive, ?_, ?_, hmem, ?_⟩
  · intro q hq
    have hne : q ≠ slotIT := by dsimp [slotIT]; omega
    have h0 := hreg q hq
    simp only [setIT, Gen.get, Gen.set, hne, ↓reduceIte, mach, regN] at h0 ⊢
    exact h0
  · intro k hk hb
    have hk7 : k < 7 := hk
    have hne : 32 + k ≠ slotIT := by dsimp [slotIT]; omega
    simp only [setIT, Gen.get, Gen.set, hne, ↓reduceIte] at hb ⊢
    exact hfl k hk hb
  · change itRep ρ (setIT { σ with pc := some (p'.zeroExtend 64) } it').regs
      { s with pc := p', itState := it' }
    simp [itRep, setIT, Gen.set]

theorem rep_ret_setIT {prof : Profile} {ρ : Env} {σ : Side} {s : State}
    (h : Rep prof ρ σ s) {p' : Addr32} {it' : BitVec 8}
    (hp' : p'.zeroExtend 64 = retPc32 (ρ.w 14)) :
    Rep prof ρ (setIT { σ with pc := none } it')
      { s with pc := p', itState := it' } := by
  obtain ⟨_, hlive, hreg, hfl, hmem, _⟩ := h
  refine ⟨hp', hlive, ?_, ?_, hmem, ?_⟩
  · intro q hq
    have hne : q ≠ slotIT := by dsimp [slotIT]; omega
    have h0 := hreg q hq
    simp only [setIT, Gen.get, Gen.set, hne, ↓reduceIte, mach, regN] at h0 ⊢
    exact h0
  · intro k hk hb
    have hk7 : k < 7 := hk
    have hne : 32 + k ≠ slotIT := by dsimp [slotIT]; omega
    simp only [setIT, Gen.get, Gen.set, hne, ↓reduceIte] at hb ⊢
    exact hfl k hk hb
  · change itRep ρ (setIT { σ with pc := none } it').regs
      { s with pc := p', itState := it' }
    simp [itRep, setIT, Gen.set]

/-! ## Flag evaluation lemmas -/

theorem asB_isB (t : Tm) : (asB t).isB = true := by
  unfold asB; split
  · assumption
  · rfl

theorem asB_B (ρ : Env) (t : Tm) : (asB t).B ρ = t.B ρ := by
  unfold asB; split
  · rfl
  · simp only [Tm.B_br, Tm.W_b2w, Tm.W_lit, evalBr, bool64]
    cases t.B ρ <;> decide

theorem andB_isB (a b : Tm) : (andB a b).isB = true := asB_isB _
theorem xorB_isB (a b : Tm) : (xorB a b).isB = true := asB_isB _

theorem andB_B (ρ : Env) (a b : Tm) : (andB a b).B ρ = (a.B ρ && b.B ρ) := by
  rw [andB, asB_B, nfIte_B]
  cases a.B ρ <;> simp

theorem xorB_B (ρ : Env) (a b : Tm) : (xorB a b).B ρ = (a.B ρ != b.B ρ) := by
  rw [xorB, asB_B, nfIte_B, nfNot_B]
  cases a.B ρ <;> cases b.B ρ <;> rfl

theorem rep_setFl {prof : Profile} {ρ : Env} {σ : Side} {s s' : State}
    (h : Rep prof ρ σ s) (hpc : s'.pc = s.pc) (hlive : s'.halted = s.halted)
    (hregs : s'.regs = s.regs) (hmem : s'.mem = s.mem) (hit : s'.itState = s.itState)
    {n z c v lt hi gt : Tm}
    (hn : n.isB = true → n.B ρ = s'.flagN)
    (hz : z.isB = true → z.B ρ = s'.flagZ)
    (hc : c.isB = true → c.B ρ = s'.flagC)
    (hv : v.isB = true → v.B ρ = s'.flagV)
    (hlt : lt.isB = true → lt.B ρ = (s'.flagN != s'.flagV))
    (hhi : hi.isB = true → hi.B ρ = (s'.flagC && !s'.flagZ))
    (hgt : gt.isB = true → gt.B ρ = (!s'.flagZ && (s'.flagN == s'.flagV))) :
    Rep prof ρ (setFl σ n z c v lt hi gt) s' := by
  obtain ⟨hp0, hl0, hr0, _, hm0, hi0⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [setFl, mach, hpc]; exact hp0
  · simp only [mach, hlive]; exact hl0
  · intro q hq
    have h0 := hr0 q hq
    have hne : q ≠ 32 ∧ q ≠ 33 ∧ q ≠ 34 ∧ q ≠ 35 ∧ q ≠ 36 ∧ q ≠ 37 ∧ q ≠ 38 := by omega
    simp only [setFl, Gen.get, mach, regN, hregs, slotN, slotZ, slotC, slotV, slotLT, slotHI, slotGT,
      hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2,
      ↓reduceIte] at h0 ⊢
    exact h0
  · intro k hk hb
    have hk7 : k < 7 := hk
    simp only [mach, flagOf]
    match k with
    | 0 => exact hn (by simpa [setFl, Gen.get, slotN] using hb)
    | 1 => exact hz (by simpa [setFl, Gen.get, slotN, slotZ] using hb)
    | 2 => exact hc (by simpa [setFl, Gen.get, slotN, slotZ, slotC] using hb)
    | 3 => exact hv (by simpa [setFl, Gen.get, slotN, slotZ, slotC, slotV] using hb)
    | 4 => exact hlt (by simpa [setFl, Gen.get, slotN, slotZ, slotC, slotV, slotLT] using hb)
    | 5 => exact hhi (by simpa [setFl, Gen.get, slotN, slotZ, slotC, slotV, slotLT, slotHI] using hb)
    | 6 => exact hgt (by simpa [setFl, Gen.get, slotN, slotZ, slotC, slotV, slotLT, slotHI, slotGT] using hb)
    | k + 7 => omega
  · simp only [setFl, mach, hmem]; exact hm0
  · change itRep ρ (setFl σ n z c v lt hi gt).regs s'
    have hi0' : itRep ρ σ.regs s := hi0
    unfold itRep at hi0' ⊢
    simpa [setFl, slotIT, slotN, slotZ, slotC, slotV, slotLT, slotHI, slotGT, hit] using hi0'

theorem toInt_signExtend64 (x : Word32) : (x.signExtend 64).toInt = x.toInt := by
  rw [BitVec.toInt_signExtend]
  have h1 := x.le_toInt; have h2 := x.toInt_lt
  rw [show min 64 32 = 32 by decide]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem msb_eq_blt_zero (x : Word32) :
    evalBr .blt (x.signExtend 64) 0#64 = x.msb := by
  simp only [evalBr, BitVec.slt, toInt_signExtend64, BitVec.toInt_zero]
  have hmsb : x.msb = decide (x.toInt < 0) := by
    rw [BitVec.toInt_eq_msb_cond]
    have hlt := x.isLt
    cases x.msb <;> simp <;> omega
  rw [hmsb]

theorem sub_flags_arith (x y : Word32) :
    let (res, cout, ovf) := addWithCarry x (~~~y) true
    res = x - y ∧
    res.msb = evalBr .blt (res.signExtend 64) 0#64 ∧
    (res == 0#32) = evalBr .beq (x.zeroExtend 64) (y.zeroExtend 64) ∧
    cout = !evalBr .bltu (x.zeroExtend 64) (y.zeroExtend 64) ∧
    (res.msb != ovf) = evalBr .blt (x.signExtend 64) (y.signExtend 64) ∧
    (cout && !(res == 0#32)) = evalBr .bltu (y.zeroExtend 64) (x.zeroExtend 64) ∧
    (!(res == 0#32) && (res.msb == ovf)) = evalBr .blt (y.signExtend 64) (x.signExtend 64) := by
  have hx := x.isLt; have hy := y.isLt
  have hx64 : x.toNat < 2 ^ 64 := Nat.lt_trans hx (by decide)
  have hy64 : y.toNat < 2 ^ 64 := Nat.lt_trans hy (by decide)
  have hres : BitVec.ofNat 32 (x.toNat + (~~~y).toNat + 1) = x - y := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_not]
    omega
  have hnot : (~~~y).toInt = -y.toInt - 1 := by
    rw [BitVec.toInt_eq_msb_cond, BitVec.toInt_eq_msb_cond, BitVec.msb_not, BitVec.toNat_not]
    cases y.msb <;> simp <;> omega
  have hcout : decide (x.toNat + (~~~y).toNat + 1 ≥ 2 ^ 32) =
      !evalBr .bltu (x.zeroExtend 64) (y.zeroExtend 64) := by
    simp only [evalBr, BitVec.ult, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx64,
      Nat.mod_eq_of_lt hy64, BitVec.toNat_not]
    by_cases h : x.toNat < y.toNat <;> simp [h] <;> omega
  have hbeq : (x - y == 0#32) = evalBr .beq (x.zeroExtend 64) (y.zeroExtend 64) := by
    have h1 : (x - y = 0#32) ↔ x = y := by
      constructor
      · intro h; bv_omega
      · intro h; subst h; simp
    have h2 : (x.zeroExtend 64 = y.zeroExtend 64) ↔ x = y := by
      constructor
      · intro h; have := congrArg (BitVec.truncate 32) h; simpa [truncate_zeroExtend_eq] using this
      · intro h; subst h; rfl
    simp only [evalBr]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [beq_false_of_ne (mt h1.1 hxy), beq_false_of_ne (mt h2.1 hxy)]
  have hlt_eq : ((x - y).msb != decide ((x - y).toInt ≠ x.toInt + (~~~y).toInt + Int.ofNat 1)) =
      evalBr .blt (x.signExtend 64) (y.signExtend 64) := by
    rw [hnot]
    simp only [evalBr, BitVec.slt, toInt_signExtend64]
    have hdiff : x.toInt + (-y.toInt - 1) + Int.ofNat 1 = x.toInt - y.toInt := by
      change x.toInt + (-y.toInt - 1) + 1 = x.toInt - y.toInt; omega
    rw [hdiff]
    have hmsb : (x - y).msb = decide ((x - y).toInt < 0) := by
      rw [BitVec.toInt_eq_msb_cond]; have := (x - y).isLt
      cases (x - y).msb <;> simp <;> omega
    have hsub : (x - y).toInt = x.toInt - y.toInt ∨
        (x - y).toInt = x.toInt - y.toInt + 2 ^ 32 ∨
        (x - y).toInt = x.toInt - y.toInt - 2 ^ 32 := by
      have hmod : (x - y).toInt % (2 ^ 32 : Int) = (x.toInt - y.toInt) % (2 ^ 32 : Int) := by
        rw [BitVec.toInt_eq_msb_cond, BitVec.toInt_eq_msb_cond, BitVec.toInt_eq_msb_cond,
          BitVec.toNat_sub]
        cases x.msb <;> cases y.msb <;> cases (x - y).msb <;> simp <;> omega
      have hxi := x.toInt_lt; have hxil := x.le_toInt
      have hyi := y.toInt_lt; have hyil := y.le_toInt
      have hri := (x - y).toInt_lt; have hril := (x - y).le_toInt
      omega
    rw [hmsb]
    have hxi := x.toInt_lt; have hxil := x.le_toInt
    have hyi := y.toInt_lt; have hyil := y.le_toInt
    have hri := (x - y).toInt_lt; have hril := (x - y).le_toInt
    rcases hsub with h | h | h
    · rw [h]; by_cases hlt : x.toInt < y.toInt <;> simp [hlt] <;> omega
    · rw [h]; by_cases hlt : x.toInt < y.toInt <;> simp [hlt] <;> omega
    · rw [h]; by_cases hlt : x.toInt < y.toInt <;> simp [hlt] <;> omega
  simp only [addWithCarry, ↓reduceIte, hres]
  refine ⟨trivial, (msb_eq_blt_zero (x - y)).symm, hbeq, hcout, hlt_eq, ?_, ?_⟩
  · rw [hcout, hbeq]
    simp only [evalBr, BitVec.ult, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx64, Nat.mod_eq_of_lt hy64]
    have hne : (x.zeroExtend 64 == y.zeroExtend 64) = decide (x.toNat = y.toNat) := by
      by_cases h : x.toNat = y.toNat
      · have : x = y := BitVec.eq_of_toNat_eq h
        subst this; simp
      · have : x.zeroExtend 64 ≠ y.zeroExtend 64 := fun e => h (by
          have := congrArg BitVec.toNat e
          simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx64, Nat.mod_eq_of_lt hy64] using this)
        simp [h, beq_false_of_ne this]
    rw [hne]
    by_cases h1 : x.toNat < y.toNat <;> by_cases h2 : y.toNat < x.toNat <;> simp [h1, h2] <;> omega
  · have heq : (x - y == 0#32) = decide (x.toInt = y.toInt) := by
      rw [hbeq]; simp only [evalBr]
      by_cases h : x = y
      · subst h; simp
      · have hne1 : x.zeroExtend 64 ≠ y.zeroExtend 64 := fun e => h (by
          have := congrArg (BitVec.truncate 32) e; simpa [truncate_zeroExtend_eq] using this)
        have hne2 : x.toInt ≠ y.toInt := fun e => h (BitVec.eq_of_toInt_eq e)
        simp [beq_false_of_ne hne1, hne2]
    have hge : ((x - y).msb == decide ((x - y).toInt ≠ x.toInt + (~~~y).toInt + Int.ofNat 1)) =
        !evalBr .blt (x.signExtend 64) (y.signExtend 64) := by
      rw [← hlt_eq]
      cases (x - y).msb <;> cases decide ((x - y).toInt ≠ x.toInt + (~~~y).toInt + Int.ofNat 1) <;> rfl
    rw [heq, hge]
    simp only [evalBr, BitVec.slt, toInt_signExtend64]
    by_cases h1 : x.toInt = y.toInt <;> by_cases h2 : x.toInt < y.toInt <;> simp [h1, h2] <;> omega

theorem rep_subFlags32 {prof : Profile} {ρ : Env} {σ : Side} {s : State}
    (h : Rep prof ρ σ s) {a b : Tm} {x y : Word32}
    (ha : (a.W ρ).truncate 32 = x) (hb : (b.W ρ).truncate 32 = y) :
    let (res, cout, ovf) := addWithCarry x (~~~y) true
    Rep prof ρ (subFlags32 σ a b) (s.setNZCV res.msb (res == 0#32) cout ovf) := by
  have hf := sub_flags_arith x y
  obtain ⟨hres, hn, hz, hc, hlt, hhi, hgt⟩ := hf
  have hsubw : (nf (.rwop .subw a b)).W ρ = (x - y).signExtend 64 := by rw [subw_W, ha, hb]
  have hua : (zx32T a).W ρ = x.zeroExtend 64 := by rw [zx32T_W, ha]
  have hub : (zx32T b).W ρ = y.zeroExtend 64 := by rw [zx32T_W, hb]
  have hsa : (sx32T a).W ρ = x.signExtend 64 := by rw [sx32T_W, ha]
  have hsb : (sx32T b).W ρ = y.signExtend 64 := by rw [sx32T_W, hb]
  dsimp only [subFlags32]
  apply rep_setFl (s' := s.setNZCV (addWithCarry x (~~~y) true).1.msb
    ((addWithCarry x (~~~y) true).1 == 0#32) (addWithCarry x (~~~y) true).2.1
    (addWithCarry x (~~~y) true).2.2) h rfl rfl rfl rfl rfl
  · intro _; rw [nfBr_B, hsubw, Tm.W_lit, ← hres]; exact hn.symm
  · intro _; rw [nfBr_B, hua, hub]; exact hz.symm
  · intro _; rw [nfNot_B, nfBr_B, hua, hub]; exact hc.symm
  · intro _
    rw [xorB_B, nfBr_B, nfBr_B, hsubw, Tm.W_lit, hsa, hsb, ← hres, show (0 : Word) = 0#64 from rfl]
    rw [← hn, ← hlt]
    simp only [NoCompiler.ISA.Armv7EM.State.setNZCV, addWithCarry]
    generalize (BitVec.ofNat 32 (x.toNat + (~~~y).toNat + if True then 1 else 0)).msb = b1
    generalize decide ((BitVec.ofNat 32 (x.toNat + (~~~y).toNat + if True then 1 else 0)).toInt ≠
      x.toInt + (~~~y).toInt + Int.ofNat (if True then 1 else 0)) = b2
    cases b1 <;> cases b2 <;> rfl
  · intro _; rw [nfBr_B, hsa, hsb]; exact hlt.symm
  · intro _; rw [nfBr_B, hua, hub]; exact hhi.symm
  · intro _; rw [nfBr_B, hsa, hsb]; exact hgt.symm

theorem rep_addFlags32 {prof : Profile} {ρ : Env} {σ : Side} {s : State}
    (h : Rep prof ρ σ s) {a b : Tm} {x y : Word32}
    (ha : (a.W ρ).truncate 32 = x) (hb : (b.W ρ).truncate 32 = y) :
    let (res, cout, ovf) := addWithCarry x y false
    Rep prof ρ (addFlags32 σ a b) (s.setNZCV res.msb (res == 0#32) cout ovf) := by
  have hx := x.isLt; have hy := y.isLt
  have hx64 : x.toNat < 2 ^ 64 := Nat.lt_trans hx (by decide)
  have hxy64 : (x + y).toNat < 2 ^ 64 := Nat.lt_trans (x + y).isLt (by decide)
  have hres : (addWithCarry x y false).1 = x + y := by
    apply BitVec.eq_of_toNat_eq; simp [addWithCarry, BitVec.toNat_add]
  have hr : ((nf (.rop .add a b)).W ρ).truncate 32 = x + y := by
    rw [nf_W, Tm.W_rop]; simp only [evalR]
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat ha; have h2 := congrArg BitVec.toNat hb
    simp [BitVec.toNat_setWidth, BitVec.toNat_add] at h1 h2 ⊢
    omega
  have hcout : (addWithCarry x y false).2.1 = evalBr .bltu ((x + y).zeroExtend 64) (x.zeroExtend 64) := by
    simp only [addWithCarry, evalBr, BitVec.ult, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt hxy64, Nat.mod_eq_of_lt hx64, BitVec.toNat_add]
    by_cases hsum : x.toNat + y.toNat < 2 ^ 32
    · rw [Nat.mod_eq_of_lt hsum]; simp; omega
    · have hmod : (x.toNat + y.toNat) % 2 ^ 32 = x.toNat + y.toNat - 2 ^ 32 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; simp; omega
  have hz : (x + y == 0#32) = evalBr .beq ((x + y).zeroExtend 64) 0#64 := by
    simp only [evalBr]
    by_cases h0 : x + y = 0#32
    · rw [h0]; rfl
    · have hne : (x + y).zeroExtend 64 ≠ 0#64 := fun e => h0 (by
        have := congrArg (BitVec.truncate 32) e; simpa [truncate_zeroExtend_eq] using this)
      simp [beq_false_of_ne h0, beq_false_of_ne hne]
  have hsum : (x.signExtend 64 + y.signExtend 64).toInt = x.toInt + y.toInt := by
    rw [BitVec.toInt_add, BitVec.toInt_signExtend_of_le (by decide),
      BitVec.toInt_signExtend_of_le (by decide)]
    have hx := x.toInt_lt
    have hx' := x.le_toInt
    have hy := y.toInt_lt
    have hy' := y.le_toInt
    apply Int.bmod_eq_of_le <;> omega
  have hV : (nfNot (nfBr .beq (sx32T (nf (.rop .add a b)))
      (nf (.rop .add (sx32T a) (sx32T b))))).B ρ = (addWithCarry x y false).2.2 := by
    rw [nfNot_B, nfBr_B, sx32T_W, hr, nf_W, Tm.W_rop]
    simp only [evalR, sx32T_W, ha, hb, evalBr]
    have he : ((x + y).signExtend 64 == x.signExtend 64 + y.signExtend 64) =
        decide ((x + y).toInt = x.toInt + y.toInt) := by
      rw [← hsum, ← BitVec.toInt_signExtend_of_le (v := 64) (by decide : 32 ≤ 64)]
      generalize (x + y).signExtend 64 = u
      generalize x.signExtend 64 + y.signExtend 64 = v
      by_cases h : u = v
      · simp [h]
      · have hn : u.toInt ≠ v.toInt := fun e => h (BitVec.eq_of_toInt_eq e)
        simp [beq_false_of_ne h, hn]
    rw [he]
    simp only [addWithCarry, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Int.ofNat_zero,
      Int.add_zero]
    have hres' : BitVec.ofNat 32 (x.toNat + y.toNat) = x + y := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]
    rw [hres']
    by_cases h : (x + y).toInt = x.toInt + y.toInt <;> simp [h]
  have hn : (nfBr .blt (sx32T (nf (.rop .add a b))) (.lit 0)).B ρ =
      (addWithCarry x y false).1.msb := by
    rw [nfBr_B, sx32T_W, hr, Tm.W_lit, hres]
    exact msb_eq_blt_zero (x + y)
  have hz' : (nfBr .beq (zx32T (nf (.rop .add a b))) (.lit 0)).B ρ =
      ((addWithCarry x y false).1 == 0#32) := by
    rw [nfBr_B, zx32T_W, hr, Tm.W_lit, hres]
    exact hz.symm
  dsimp only [addFlags32]
  apply rep_setFl (s' := s.setNZCV (addWithCarry x y false).1.msb
    ((addWithCarry x y false).1 == 0#32) (addWithCarry x y false).2.1
    (addWithCarry x y false).2.2) h rfl rfl rfl rfl rfl
  · intro _
    simp only [NoCompiler.ISA.Armv7EM.State.setNZCV, flagOf]
    rw [nfBr_B, sx32T_W, hr, Tm.W_lit, hres]
    exact msb_eq_blt_zero (x + y)
  · intro _
    simp only [NoCompiler.ISA.Armv7EM.State.setNZCV, flagOf]
    rw [nfBr_B, zx32T_W, hr, Tm.W_lit, hres]
    exact hz.symm
  · intro _
    simp only [NoCompiler.ISA.Armv7EM.State.setNZCV, flagOf]
    rw [nfBr_B, zx32T_W, zx32T_W, hr, ha]; exact hcout.symm
  · intro _; exact hV
  · intro _; rw [xorB_B, hn, hV]; rfl
  · intro _
    simp only [NoCompiler.ISA.Armv7EM.State.setNZCV]
    rw [andB_B, nfNot_B, nfBr_B, nfBr_B, zx32T_W, zx32T_W, hr, ha, Tm.W_lit, hres, hcout, hz]
    rfl
  · intro _
    rw [andB_B, nfNot_B, nfNot_B, xorB_B, hn, hV, hz']
    simp only [NoCompiler.ISA.Armv7EM.State.setNZCV]
    cases (addWithCarry x y false).1.msb <;> cases (addWithCarry x y false).2.2 <;> rfl

theorem rep_nzcFlags32 {prof : Profile} {ρ : Env} {σ : Side} {s : State}
    (h : Rep prof ρ σ s) {r : Tm} {v : Word32} (hr : (r.W ρ).truncate 32 = v)
    {cNew : Option Tm} {cVal : Bool}
    (hcOk : match cNew with
      | some ct => ct.isB = true → ct.B ρ = cVal
      | none => cVal = s.flagC) :
    Rep prof ρ (nzcFlags32 σ r cNew) (s.setNZC v.msb (v == 0#32) cVal) := by
  have hz : (v == 0#32) = evalBr .beq (v.zeroExtend 64) 0#64 := by
    simp only [evalBr]
    by_cases h0 : v = 0#32
    · rw [h0]; rfl
    · have hne : v.zeroExtend 64 ≠ 0#64 := fun e => h0 (by
        have := congrArg (BitVec.truncate 32) e; simpa [truncate_zeroExtend_eq] using this)
      simp [beq_false_of_ne h0, beq_false_of_ne hne]
  have hnB : (nfBr .blt (sx32T r) (.lit 0)).B ρ = v.msb := by
    rw [nfBr_B, sx32T_W, hr, Tm.W_lit]; exact msb_eq_blt_zero v
  have hzB : (nfBr .beq (zx32T r) (.lit 0)).B ρ = (v == 0#32) := by
    rw [nfBr_B, zx32T_W, hr, Tm.W_lit]; exact hz.symm
  have hV : (σ.regs slotV).isB = true → (σ.regs slotV).B ρ = s.flagV := by
    intro hb; exact h.2.2.2.1 3 (show 3 < 7 by decide) hb
  have hC : (match cNew with | some ct => ct | none => σ.regs slotC).isB = true →
      (match cNew with | some ct => ct | none => σ.regs slotC).B ρ = cVal := by
    cases cNew with
    | some ct => exact hcOk
    | none =>
      intro hb; rw [hcOk]; exact h.2.2.2.1 2 (show 2 < 7 by decide) hb
  dsimp only [nzcFlags32]
  apply rep_setFl (s' := s.setNZC v.msb (v == 0#32) cVal) h rfl rfl rfl rfl rfl
  · intro _; exact hnB
  · intro _; exact hzB
  · exact hC
  · exact hV
  · intro hb
    by_cases hvB : (σ.regs slotV).isB = true
    · simp only [hvB, ↓reduceIte, NoCompiler.ISA.Armv7EM.State.setNZC]; rw [xorB_B, hnB, hV hvB]
    · simp only [hvB, ↓reduceIte] at hb; simp [unk, Tm.isB] at hb
  · intro hb
    cases cNew with
    | some ct =>
      dsimp only at hC hb ⊢
      by_cases hcB : ct.isB = true
      · simp only [hcB, ↓reduceIte, NoCompiler.ISA.Armv7EM.State.setNZC]
        rw [andB_B, hC hcB, nfNot_B, hzB]
      · simp only [hcB, ↓reduceIte] at hb; simp [unk, Tm.isB] at hb
    | none =>
      dsimp only at hC hb ⊢
      by_cases hcB : (σ.regs slotC).isB = true
      · simp only [hcB, ↓reduceIte, NoCompiler.ISA.Armv7EM.State.setNZC]
        rw [andB_B, hC hcB, nfNot_B, hzB]
      · simp only [hcB, ↓reduceIte] at hb; simp [unk, Tm.isB] at hb
  · intro hb
    by_cases hvB : (σ.regs slotV).isB = true
    · simp only [hvB, ↓reduceIte, NoCompiler.ISA.Armv7EM.State.setNZC]
      rw [andB_B, nfNot_B, nfNot_B, hzB, xorB_B, hnB, hV hvB]
      cases v.msb <;> cases s.flagV <;> rfl
    · simp only [hvB, ↓reduceIte] at hb; simp [unk, Tm.isB] at hb

theorem condT_B {prof : Profile} {ρ : Env} {σ : Side} {s : State}
    (h : Rep prof ρ σ s) {c : Cond} {t : Tm} (ht : condT σ c = some t) :
    t.B ρ = condHolds c s.flagN s.flagZ s.flagC s.flagV := by
  have hfl := fun k (hk : k < 7) (hb : (σ.regs (32 + k)).isB = true) => h.2.2.2.1 k hk hb
  have hget : ∀ k (hk : k < 7) (t' : Tm), flagT σ (32 + k) = some t' → t'.B ρ = flagOf s k := by
    intro k hk t' hf
    unfold flagT at hf
    by_cases hb : (σ.regs (32 + k)).isB = true
    · simp only [hb, ↓reduceIte] at hf; cases hf; exact hfl k hk hb
    · simp [hb] at hf
  unfold condT at ht; unfold condHolds
  generalize hc : c.toNat = n at ht ⊢
  match n with
  | 0x0 => exact hget 1 (by decide) t ht
  | 0x1 =>
    cases hf : flagT σ slotZ with
    | none => simp [hf] at ht
    | some t' => simp [hf] at ht; subst ht; rw [nfNot_B, hget 1 (by decide) t' hf]; rfl
  | 0x2 => exact hget 2 (by decide) t ht
  | 0x3 =>
    cases hf : flagT σ slotC with
    | none => simp [hf] at ht
    | some t' => simp [hf] at ht; subst ht; rw [nfNot_B, hget 2 (by decide) t' hf]; rfl
  | 0x4 => exact hget 0 (by decide) t ht
  | 0x5 =>
    cases hf : flagT σ slotN with
    | none => simp [hf] at ht
    | some t' => simp [hf] at ht; subst ht; rw [nfNot_B, hget 0 (by decide) t' hf]; rfl
  | 0x6 => exact hget 3 (by decide) t ht
  | 0x7 =>
    cases hf : flagT σ slotV with
    | none => simp [hf] at ht
    | some t' => simp [hf] at ht; subst ht; rw [nfNot_B, hget 3 (by decide) t' hf]; rfl
  | 0x8 => exact hget 5 (by decide) t ht
  | 0x9 =>
    cases hf : flagT σ slotHI with
    | none => simp [hf] at ht
    | some t' =>
      simp [hf] at ht; subst ht; rw [nfNot_B, hget 5 (by decide) t' hf]
      simp only [flagOf]; cases s.flagC <;> cases s.flagZ <;> rfl
  | 0xA =>
    cases hf : flagT σ slotLT with
    | none => simp [hf] at ht
    | some t' =>
      simp [hf] at ht; subst ht; rw [nfNot_B, hget 4 (by decide) t' hf]
      simp only [flagOf]; cases s.flagN <;> cases s.flagV <;> rfl
  | 0xB => exact hget 4 (by decide) t ht
  | 0xC => exact hget 6 (by decide) t ht
  | 0xD =>
    cases hf : flagT σ slotGT with
    | none => simp [hf] at ht
    | some t' =>
      simp [hf] at ht; subst ht; rw [nfNot_B, hget 6 (by decide) t' hf]
      simp only [flagOf]; cases s.flagZ <;> cases s.flagN <;> cases s.flagV <;> rfl
  | 0xE => cases ht; rfl
  | n + 15 => cases ht; rfl

/-! ## Shift, logical, address-mode, register-list, and `bx` lemmas -/

theorem shiftValT_W (ρ : Env) {t : Tm} {x : Word32} (ht : t.W ρ = x.zeroExtend 64)
    (st : ShiftType) (amt : Nat) (cin : Bool) :
    (shiftValT t st amt).W ρ = (shiftC x st amt cin).1.zeroExtend 64 := by
  unfold shiftValT shiftC
  by_cases h0 : amt = 0
  · subst h0; simp [zx32T_W, ht, truncate_zeroExtend_eq]
  · have hbeq : (amt == 0) = false := beq_false_of_ne h0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    cases st with
    | lsl =>
      by_cases h32 : amt < 32
      · simp only [h32, ↓reduceIte, zx32T_W, nfSh_W, evalSh, ht]
        congr 1
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        by_cases hge : amt ≤ i <;>
          simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
            Nat.mod_eq_of_lt (show amt < 64 by omega), hi, hge, show i < 64 by omega,
            show i - amt < 32 by omega]
      · by_cases heq : amt = 32 <;> simp [h32, heq]
    | lsr =>
      by_cases h32 : amt < 32
      · simp only [h32, ↓reduceIte, nfSh_W, evalSh, zx32T_W, ht, truncate_zeroExtend_eq]
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
          Nat.mod_eq_of_lt (show amt < 64 by omega)]
      · by_cases heq : amt = 32 <;> simp [h32, heq]
    | asr =>
      by_cases h32 : amt < 32
      · simp only [h32, ↓reduceIte, zx32T_W, nfShW_W, evalShW, w32, ht, truncate_zeroExtend_eq]
        congr 1
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
          Nat.mod_eq_of_lt h32, hi, show i < 64 by omega, decide_true, Bool.true_and, ↓reduceIte]
      · simp only [h32, ↓reduceIte, zx32T_W, nfShW_W, evalShW, w32, ht, truncate_zeroExtend_eq]
        congr 1
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
          BitVec.getLsbD_sshiftRight, hi, show i < 64 by omega, decide_true, Bool.true_and,
          ↓reduceIte, show 31 % 32 = 31 by decide]
        have hmsb : x.getLsbD 31 = x.msb := (BitVec.msb_eq_getLsbD_last x).symm
        by_cases hi0 : i = 0
        · subst hi0
          simp only [show 31 + 0 < 32 by decide, ↓reduceIte, hmsb]
          cases x.msb <;> decide
        · have h31 : ¬ 31 + i < 32 := by omega
          have hones : (0xFFFFFFFF#32 : Word32) = BitVec.allOnes 32 := by decide
          simp only [h31, ↓reduceIte, hones]
          cases x.msb
          · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero, Bool.and_false]
          · simp only [↓reduceIte, BitVec.getLsbD_allOnes, hi, show ¬ 32 ≤ i by omega,
              decide_true, decide_false, Bool.not_false, Bool.true_and]
    | ror =>
      simp only
      by_cases hm : amt % 32 = 0
      · simp [hm, zx32T_W, ht, truncate_zeroExtend_eq]
      · have hbeq' : (amt % 32 == 0) = false := beq_false_of_ne hm
        simp only [hbeq', Bool.false_eq_true, ↓reduceIte, zx32T_W, nfShW_W, evalShW, w32, ht,
          truncate_zeroExtend_eq]
        congr 1
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have hmlt : amt % 32 < 32 := Nat.mod_lt _ (by decide)
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, BitVec.getLsbD_or,
          BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
          Nat.mod_eq_of_lt hmlt, hi, show i < 64 by omega, ↓reduceIte]
        rw [BitVec.getLsbD_rotateRight]
        simp only [hi, ↓reduceIte]
        by_cases hlt : amt % 32 + i < 32
        · have hge : ¬ (32 - amt % 32 ≤ i) := by omega
          have hlt2 : i < 32 - amt % 32 := by omega
          have hmod : (i + amt % 32) % 32 = amt % 32 + i := by
            rw [Nat.add_comm, Nat.mod_eq_of_lt hlt]
          simp [hge, hlt2, hmod]
        · have hge : 32 - amt % 32 ≤ i := by omega
          have hlt2 : ¬ (i < 32 - amt % 32) := by omega
          have hout : x.getLsbD (amt % 32 + i) = false := BitVec.getLsbD_of_ge x (amt % 32 + i) (by omega)
          have hmod : (i + amt % 32) % 32 = i - (32 - amt % 32) := by omega
          simp [hge, hlt2, hout, hmod]

theorem logOpT_W (ρ : Env) {a b : Tm} {x y : Word32}
    (ha : a.W ρ = x.zeroExtend 64) (hb : b.W ρ = y.zeroExtend 64) (op : LogOp) :
    (logOpT op a b).W ρ = (evalLog op x y).zeroExtend 64 := by
  have hm : mask32 = (BitVec.allOnes 32).setWidth 64 := by decide
  cases op <;> simp only [logOpT, evalLog, zx32T_W, nf_W, Tm.W_rop, evalR, Tm.W_lit, ha, hb]
  · rw [and_zeroExtend_trunc]
  · congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hm]; simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_allOnes,
      hi, show i < 64 by omega, decide_true, Bool.true_and, Bool.xor_true]
  · rw [or_zeroExtend_trunc]
  · congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hm]; simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_allOnes,
      hi, show i < 64 by omega, decide_true, Bool.true_and, Bool.xor_true]
  · rw [xor_zeroExtend_trunc]

theorem evalAddrModeT_ok {prof : Profile} {ρ : Env} {σ : Side} {s : State} {p : Word}
    (h : Rep prof ρ σ s) (hp : σ.pc = some p) (rn : Reg4) (mode : AddrMode) :
    (evalAddrModeT p σ rn mode).1.W ρ = (evalAddrMode s rn mode).1.zeroExtend 64 ∧
    match (evalAddrModeT p σ rn mode).2, (evalAddrMode s rn mode).2 with
    | some t, some a => t.W ρ = a.zeroExtend 64
    | none, none => True
    | _, _ => False := by
  have hrn := rd32_W h hp rn
  cases mode with
  | off imm =>
    exact ⟨by simp only [evalAddrModeT, evalAddrMode, zx32T_W, nf_W, Tm.W_rop, evalR, lit32,
      Tm.W_lit, hrn, add_zeroExtend_trunc], trivial⟩
  | pre imm =>
    have heq : (zx32T (nf (.rop .add (rd32 p σ rn) (lit32 (BitVec.ofInt 32 imm))))).W ρ =
        (s.reg rn + BitVec.ofInt 32 imm).zeroExtend 64 := by
      simp only [zx32T_W, nf_W, Tm.W_rop, evalR, lit32, Tm.W_lit, hrn, add_zeroExtend_trunc]
    exact ⟨heq, heq⟩
  | post imm =>
    have heq : (zx32T (nf (.rop .add (rd32 p σ rn) (lit32 (BitVec.ofInt 32 imm))))).W ρ =
        (s.reg rn + BitVec.ofInt 32 imm).zeroExtend 64 := by
      simp only [zx32T_W, nf_W, Tm.W_rop, evalR, lit32, Tm.W_lit, hrn, add_zeroExtend_trunc]
    exact ⟨hrn, heq⟩
  | reg rm sh =>
    have hrm := rd32_W h hp rm
    refine ⟨?_, trivial⟩
    simp only [evalAddrModeT, evalAddrMode, zx32T_W, nf_W, Tm.W_rop, evalR, hrn]
    by_cases hsh : sh < 32
    · simp only [hsh, ↓reduceIte, zx32T_W, nfSh_W, evalSh, hrm,
        Nat.mod_eq_of_lt (show sh < 64 by omega)]
      have hshl : (((s.reg rm).zeroExtend 64 <<< sh).truncate 32) = s.reg rm <<< sh := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        by_cases hge : sh ≤ i <;>
          simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi, hge,
            show i < 64 by omega, show i - sh < 32 by omega]
      rw [hshl, add_zeroExtend_trunc]
    · have hzero : s.reg rm <<< sh = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.getLsbD_shiftLeft, show ¬ sh ≤ i by omega]
      simp [hsh, hzero, BitVec.add_zero, truncate_zeroExtend_eq]

theorem evalDualModeT_ok {prof : Profile} {ρ : Env} {σ : Side} {s : State} {p : Word}
    (h : Rep prof ρ σ s) (hp : σ.pc = some p) (rn : Reg4) (mode : DualMode) :
    (evalDualModeT p σ rn mode).1.W ρ = (evalDualMode s rn mode).1.zeroExtend 64 ∧
    match (evalDualModeT p σ rn mode).2, (evalDualMode s rn mode).2 with
    | some t, some a => t.W ρ = a.zeroExtend 64
    | none, none => True
    | _, _ => False := by
  have hrn := rd32_W h hp rn
  cases mode with
  | off imm =>
    exact ⟨by simp only [evalDualModeT, evalDualMode, zx32T_W, nf_W, Tm.W_rop, evalR, lit32,
      Tm.W_lit, hrn, add_zeroExtend_trunc], trivial⟩
  | pre imm =>
    have heq : (zx32T (nf (.rop .add (rd32 p σ rn) (lit32 (BitVec.ofInt 32 imm))))).W ρ =
        (s.reg rn + BitVec.ofInt 32 imm).zeroExtend 64 := by
      simp only [zx32T_W, nf_W, Tm.W_rop, evalR, lit32, Tm.W_lit, hrn, add_zeroExtend_trunc]
    exact ⟨heq, heq⟩
  | post imm =>
    have heq : (zx32T (nf (.rop .add (rd32 p σ rn) (lit32 (BitVec.ofInt 32 imm))))).W ρ =
        (s.reg rn + BitVec.ofInt 32 imm).zeroExtend 64 := by
      simp only [zx32T_W, nf_W, Tm.W_rop, evalR, lit32, Tm.W_lit, hrn, add_zeroExtend_trunc]
    exact ⟨hrn, heq⟩

theorem loadValT_W {ld : LdOp → Tm → Tm → Tm} {ρ : Env}
    (hld : ∀ op m a, (ld op m a).eval ρ = (Tm.ld op m a).eval ρ)
    {mt at_ : Tm} {m : Addr32 → Byte} {a : Addr32}
    (hm : mt.M ρ = embedMem m) (ha : at_.W ρ = a.zeroExtend 64)
    (mw : MemWidth) (signed : Bool) (hal : aligned32 a mw.bytes) :
    (loadValT ld mt at_ mw signed).W ρ = (loadMemVal m a mw signed).zeroExtend 64 := by
  have h1 := loadVal_embedMem m a mw signed hal
  have hldW : ∀ op, (ld op mt at_).W ρ = loadVal op (embedMem m) (a.zeroExtend 64) := fun op => by
    rw [Tm.W, hld]; change loadVal op (mt.M ρ) (at_.W ρ) = _; rw [hm, ha]
  cases mw <;> cases signed
  · rw [loadValT, hldW]; exact h1
  · rw [loadValT, zx32T_W, hldW]; exact h1
  · rw [loadValT, hldW]; exact h1
  · rw [loadValT, zx32T_W, hldW]; exact h1
  · rw [loadValT, hldW]; exact h1
  · rw [loadValT, hldW]; exact h1

theorem loadRegsT_ok {prof : Profile} {ld : LdOp → Tm → Tm → Tm} {ρ : Env}
    (hld : ∀ op m a, (ld op m a).eval ρ = (Tm.ld op m a).eval ρ)
    (mt : Tm) (m : Addr32 → Byte) (hm : mt.M ρ = embedMem m) :
    ∀ (rs : List Reg4) (σ : Side) (s : State) (bt : Tm) (base : Addr32),
      Rep prof ρ σ s → bt.W ρ = base.zeroExtend 64 → aligned32 base 4 →
      Rep prof ρ (loadRegsT ld σ mt bt rs).1 (loadRegs s m base rs).1 ∧
      match (loadRegsT ld σ mt bt rs).2, (loadRegs s m base rs).2 with
      | some t, some v => t.W ρ = v.zeroExtend 64
      | none, none => True
      | _, _ => False
  | [], _, _, _, _, hrep, _, _ => ⟨hrep, trivial⟩
  | r :: rs, σ, s, bt, base, hrep, hbt, hal => by
    have hv : (ld .lwu mt bt).W ρ = (NoCompiler.ISA.Armv7EM.read32 m base).zeroExtend 64 := by
      simpa [loadValT, loadMemVal] using loadValT_W hld hm hbt .w false hal
    have hbt' : (zx32T (nf (.rop .add bt (.lit 4#64)))).W ρ = (base + 4#32).zeroExtend 64 := by
      rw [zx32T_W, nf_W, Tm.W_rop, Tm.W_lit, hbt]; exact congrArg (BitVec.zeroExtend 64) (add_zeroExtend_trunc base 4#32)
    have hal' : aligned32 (base + 4#32) 4 := by
      unfold aligned32 at hal ⊢
      have := base.isLt
      simp [BitVec.toNat_add]; omega
    by_cases hr : r = NoCompiler.ISA.Armv7EM.Reg4.pc
    · subst hr
      simp only [loadRegsT, loadRegs, beq_self_eq_true, ↓reduceIte]
      have ih := loadRegsT_ok hld mt m hm rs σ s _ (base + 4#32) hrep hbt' hal'
      exact ⟨ih.1, hv⟩
    · have hbeq : (r == NoCompiler.ISA.Armv7EM.Reg4.pc) = false := beq_false_of_ne hr
      simp only [loadRegsT, loadRegs, hbeq, Bool.false_eq_true, ↓reduceIte, hr]
      exact loadRegsT_ok hld mt m hm rs (wr32Raw σ r (ld .lwu mt bt))
        (s.setReg r (NoCompiler.ISA.Armv7EM.read32 m base)) _ (base + 4#32)
        (rep_wr32Raw hrep r hv) hbt' hal'

theorem storeRegsT_ok {prof : Profile} {ρ : Env} {σ : Side} {s : State} {p : Word}
    (hrep : Rep prof ρ σ s) (hp : σ.pc = some p) :
    ∀ (rs : List Reg4) (mt : Tm) (m : Addr32 → Byte) (bt : Tm) (base : Addr32),
      mt.M ρ = embedMem m → bt.W ρ = base.zeroExtend 64 → aligned32 base 4 →
      (storeRegsT p mt bt σ rs).M ρ = embedMem (storeRegs m base s rs)
  | [], _, _, _, _, hm, _, _ => hm
  | r :: rs, mt, m, bt, base, hm, hbt, hal => by
    have hnw : base.toNat + 4 ≤ 2 ^ 32 := aligned32_noWrap (Or.inr (Or.inr rfl)) hal
    have hrv : (rd32 p σ r).W ρ = (s.reg r).zeroExtend 64 := rd32_W hrep hp r
    have hrv64 : (s.reg r).toNat < 2 ^ 64 := Nat.lt_trans (s.reg r).isLt (by decide)
    have hst : (Tm.st 4 mt bt (rd32 p σ r)).M ρ =
        embedMem (ISA.Armv7EM.writeLE m base (s.reg r).toNat 4) := by
      rw [Tm.M_st, hm, hbt, hrv]
      simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hrv64]
      exact (writeLE_embedMem m (s.reg r).toNat 4 base hnw).symm
    have hbt' : (zx32T (nf (.rop .add bt (.lit 4#64)))).W ρ = (base + 4#32).zeroExtend 64 := by
      rw [zx32T_W, nf_W, Tm.W_rop, Tm.W_lit, hbt]; exact congrArg (BitVec.zeroExtend 64) (add_zeroExtend_trunc base 4#32)
    have hal' : aligned32 (base + 4#32) 4 := by
      unfold aligned32 at hal ⊢
      have := base.isLt
      simp [BitVec.toNat_add]; omega
    exact storeRegsT_ok hrep hp rs _ _ _ (base + 4#32) hst hbt' hal'

theorem isEntryLink32_sound {ρ : Env} {t : Tm} (h : isEntryLink32 t = true) :
    t.W ρ &&& 0xFFFFFFFE#64 = retPc32 (ρ.w 14) := by
  have hmask : ∀ x : Word, (x &&& 0xFFFFFFFF#64) &&& 0xFFFFFFFE#64 = x &&& 0xFFFFFFFE#64 := by
    intro x
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_and]
    by_cases h32 : j < 32
    · have h1 : (0xFFFFFFFF#64 : Word).getLsbD j = true := by
        have := (by decide : ∀ k : Fin 32, (0xFFFFFFFF#64 : Word).getLsbD k.val = true) ⟨j, h32⟩
        exact this
      simp [h1]
    · have h0 : (0xFFFFFFFE#64 : Word).getLsbD j = false := by
        rw [BitVec.getLsbD_eq_getElem hj, BitVec.getElem_eq_testBit_toNat]
        have : (0xFFFFFFFE#64 : Word).toNat < 2 ^ 32 := by decide
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h0]
  unfold isEntryLink32 at h
  split at h
  · simp [Tm.W_var, retPc32]
  · simp only [Tm.W_rop, Tm.W_var, Tm.W_lit, evalR, retPc32]
    exact hmask (ρ.w 14)
  · simp only [Tm.W_rop, Tm.W_var, Tm.W_lit, evalR, retPc32]
    rw [BitVec.and_comm (x := 0xFFFFFFFF#64)]
    exact hmask (ρ.w 14)
  · cases h

theorem isEntryRetPc32_sound {ρ : Env} {t : Tm} (h : isEntryRetPc32 t = true) :
    t.W ρ = retPc32 (ρ.w 14) := by
  unfold isEntryRetPc32 at h
  split at h
  · simp only [Tm.W_rop, Tm.W_lit, evalR]
    exact isEntryLink32_sound h
  · simp only [Tm.W_rop, Tm.W_lit, evalR]
    rw [BitVec.and_comm]
    exact isEntryLink32_sound h
  · cases h

theorem bxRes_sound {prof : Profile} {ρ : Env} {σ : Side} {s : State}
    (hrep : Rep prof ρ σ s)
    {t : Tm} {v : Word32} (ht : t.W ρ = v.zeroExtend 64)
    {tgt : Addr32} (hbx : bxWritePC v = some tgt) (nextIT : BitVec 8) :
    Cov prof ρ { s with pc := tgt, itState := nextIT } (bxRes σ nextIT t) := by
  unfold bxRes
  by_cases hlink : isEntryLink32 t = true
  · simp only [hlink, ↓reduceIte, Cov, NoCompiler.Rel.Gen.Covers]
    unfold bxWritePC at hbx
    split at hbx; · cases hbx
    split at hbx; · cases hbx
    cases hbx
    have hp' : (v &&& 0xFFFFFFFE#32).zeroExtend 64 = retPc32 (ρ.w 14) := by
      rw [← isEntryLink32_sound hlink, ht]
      have hm1 : (0xFFFFFFFE#32 : Word32) = ~~~(1#32) := by decide
      have hm2 : (0xFFFFFFFE#64 : Word) = (~~~(1#32)).setWidth 64 := by decide
      rw [hm1, hm2]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      by_cases h32 : j < 32 <;> simp [h32, hj]
    exact rep_ret_setIT hrep hp'
  · simp only [hlink]
    cases t with
    | lit w =>
      simp only
      have hwv : w.truncate 32 = v := by
        have : w = v.zeroExtend 64 := by simpa [Tm.W_lit] using ht
        rw [this, truncate_zeroExtend_eq]
      rw [hwv, hbx]
      exact rep_setPc_setIT hrep
    | _ => exact trivial

end NoCompiler.ISA.Armv7EM.Rel
