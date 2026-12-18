import NoCompiler.ISA.Armv7EM.Rel.Frame
import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness.Core

namespace NoCompiler.ISA.Armv7EM.Rel
open NoCompiler.ISA.Armv7EM.Typed

/-- A store covered by a borrow misses any active frame within the original
    stack budget. Frame checks compare zero-extended addresses. -/
theorem borrowDisjoint {f : Fn} {E : Env32} {a sp : Addr32} {w F : Nat}
    (pre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (borrow : ∃ b ∈ f.sig.borrow, ∀ j < w, NoCompiler.Typed.CapW.fp E.ιp E.F b.cap (a + BitVec.ofNat 32 j))
    (lower : (E.s0.reg Reg4.sp).toNat ≤ sp.toNat + f.sig.stack)
    (upper : sp.toNat + F ≤ (E.s0.reg Reg4.sp).toNat)
    (width : w ≤ 2^32) (pos : w > 0) (active : F > 0) :
    NoCompiler.Rel.Gen.Disj (a.zeroExtend 64) w (sp.zeroExtend 64) F := by
  obtain ⟨b, member, owns⟩ := borrow
  have sep := pre.2.2.2.2.1 b.cap (List.mem_append_left _ (List.mem_map.2 ⟨b, member, rfl⟩))
  have stack := pre.2.2.2.2.2
  have outside (j : Nat) (hj : j < w) :=
    sep (a + BitVec.ofNat 32 j) (owns j hj)
  have disj : a.toNat + w ≤ sp.toNat ∨ sp.toNat + F ≤ a.toNat := by
    apply Classical.byContradiction; intro h
    let j := sp.toNat - a.toNat
    apply outside j (by unfold j; omega)
    change ((a + BitVec.ofNat 32 j) - (E.s0.reg Reg4.sp - BitVec.ofNat 32 f.sig.stack)).toNat < f.sig.stack
    unfold j
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold NoCompiler.Rel.Gen.Disj
  simp only [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

/-- Eliminate the framed checker's store obligation using the typed
    checker's borrow coverage and active stack bounds at that instruction.
    No restriction on the base register or the value of LR is needed. -/
theorem stepF_of_borrow {f : Fn} {E : Env32} {F : Nat} {prof : Profile}
    {code : ISA.Armv7EM.Code} {s t : State}
    (pre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (step : Step prof code Perm32.top s t)
    (coverage : ∀ addr w, frameWr code s = some (addr,w) →
      ∃ a : Addr32, addr = a.zeroExtend 64 ∧ 0 < w ∧ w ≤ 2^32 ∧ 0 < F ∧
      (E.s0.reg Reg4.sp).toNat ≤ (s.reg Reg4.sp).toNat + f.sig.stack ∧
      (s.reg Reg4.sp).toNat + F ≤ (E.s0.reg Reg4.sp).toNat ∧
      ∃ b ∈ f.sig.borrow, ∀ j < w, NoCompiler.Typed.CapW.fp E.ιp E.F b.cap (a + BitVec.ofNat 32 j)) :
    StepF prof F code s t := by
  refine ⟨step, ?_⟩
  intro addr w h
  obtain ⟨a,rfl,hw,limit,active,lower,upper,borrow⟩ := coverage addr w h
  exact borrowDisjoint (f := f) (E := E) pre borrow lower upper limit hw active

def borrowStore (f : Fn) (S : Ty) (F : Nat) (rn : Reg4) (w : Nat) (imm : Int) : Bool :=
  match S.reg rn, S.reg Reg4.sp with
  | some a, some p =>
    decide (0 < w ∧ w ≤ 2^32 ∧ 0 < F) && f.capCovers S (a.add (.lit imm)) w 1 true &&
      (f.stackOffset? S p F 1).isSome
  | _, _ => false

def checkedStore (f : Fn) (S : Ty) (F : Nat) : Option Instr → Bool
  | some (.str mw _ rn mode _) =>
    rn == Reg4.sp || match mode with
      | .off imm | .pre imm => borrowStore f S F rn mw.bytes imm
      | .post _ => borrowStore f S F rn mw.bytes 0
      | _ => false
  | some (.strd _ _ rn mode) =>
    rn == Reg4.sp || match mode with
      | .off imm | .pre imm => borrowStore f S F rn 8 imm
      | .post _ => borrowStore f S F rn 8 0
  | _ => true

def checkedStores (f : Fn) (c : ISA.Armv7EM.Code) (F : Nat) : Bool :=
  (List.range f.size).all fun k =>
    (f.tyAt k).all fun S => checkedStore f S F (c.instr (f.pcOf k))

private theorem store_base {f : Fn} {S : Ty} {F w : Nat} {s : State} {a : Word}
    {c : ISA.Armv7EM.Code} (h : checkedStore f S F (c.instr s.pc) = true)
    (wr : frameWr c s = some (a,w)) :
    ∃ rn imm, a = (s.reg rn + BitVec.ofInt 32 imm).zeroExtend 64 ∧ borrowStore f S F rn w imm = true := by
  unfold frameWr at wr
  cases di : c.instr s.pc with
  | none => simp [di] at wr
  | some i =>
    rw [di] at wr h
    cases i <;> try cases wr
    case str mw rt rn mode width =>
      refine ⟨rn, ?_⟩
      by_cases he : rn = Reg4.sp
      · simp [he] at wr
      cases mode <;> simp [checkedStore, he, evalAddrMode] at h wr
      all_goals
        obtain ⟨rfl,rfl⟩ := wr
        refine ⟨_, ?_, h⟩
        simp
    case strd rt rt2 rn mode =>
      refine ⟨rn, ?_⟩
      by_cases he : rn = Reg4.sp
      · simp [he] at wr
      cases mode <;> simp [checkedStore, he, evalDualMode] at h wr
      all_goals
        obtain ⟨rfl,rfl⟩ := wr
        refine ⟨_, ?_, h⟩
        simp

theorem coversBorrowedFrame {prof : Profile} {f : Fn} {c : ISA.Armv7EM.Code} {F : Nat}
    (ok : f.check prof c = true) (leaf : f.callees = []) (checked : checkedStores f c F = true) :
    CoversTypedRuns prof f c (StepF prof F c) := by
  intro T a s t entry pre protectedCode run
  have st : f.structOk = true := by
    unfold Fn.check at ok; simp only [Bool.and_eq_true] at ok; exact ok.1.1
  have sf := structOk_spec st
  suffices ∀ u, Core.Steps (Step prof c Perm32.top) (InD [(f.entry,f.byteSize)]) s u →
      Run prof c [(f.entry,f.byteSize)] u t →
      Core.Run (StepF prof F c) (InD [(f.entry,f.byteSize)]) u t from this s (.refl _) run
  intro u steps trace
  clear run
  induction trace with
  | done h => exact .done h
  | @step u v t active one rest ih =>
    refine .step active ?_ (ih (steps.trans (.step active one (.refl _))))
    obtain ⟨⟨k, ι⟩, hk, pc, S, ty, holds⟩ :=
      Fn.reach_inv ok leaf (Machine.Dom.sub_refl _) entry pre protectedCode steps active
    have chk := List.all_eq_true.mp checked k (List.mem_range.mpr hk)
    rw [ty, ← pc] at chk
    apply stepF_of_borrow (f := f) (E := ⟨T,a.1,a.2,s⟩) pre one
    intro addr w wr
    obtain ⟨rn,imm,rfl,good⟩ := store_base (S := S) (f := f) (F := F) chk wr
    unfold borrowStore at good
    split at good <;> try contradiction
    rename_i e p ea ep
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at good
    obtain ⟨⟨⟨hw,limit,hF⟩,cap⟩,offset,stack⟩ := good
    have ha : HasInt32 ι (u.reg rn) e := holds.regs _ (lookup_mem ea)
    have hp : HasInt32 ι (u.reg Reg4.sp) p := holds.regs _ (lookup_mem ep)
    obtain ⟨_,⟨b,mem,owns,_⟩,_⟩ := capCovers_sound (E := ⟨T,a.1,a.2,s⟩) sf entry pre holds (hasInt32_add_int imm ha) hw (by decide : 1 ≥ 1) cap
    obtain ⟨eq,lo,hi,_⟩ := stackOffset_sound sf holds hp stack
    refine ⟨u.reg rn + BitVec.ofInt 32 imm,rfl,hw,limit,hF,?_,?_,b,mem,owns⟩
    all_goals
      have bound : f.sig.stack ≤ (s.reg Reg4.sp).toNat := pre.2.2.2.2.2
      change u.reg Reg4.sp = s.reg Reg4.sp + BitVec.ofInt 32 offset at eq
      have val := NoCompiler.Typed.frame_byte_toNat (i := 0) bound lo (by simp at hi; omega)
      rw [show ∀ x : Addr32, x + BitVec.ofNat 32 0 = x from fun x => by bv_omega] at val
      dsimp only
      change ((s.reg Reg4.sp + BitVec.ofInt 32 offset).toNat : Int) = (s.reg Reg4.sp).toNat + (offset + 0) at val
      simp at lo hi
      rw [eq]
      omega

end NoCompiler.ISA.Armv7EM.Rel
