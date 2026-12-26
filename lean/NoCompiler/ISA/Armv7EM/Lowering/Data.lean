import NoCompiler.Logic.BitVec
import NoCompiler.ISA.Armv7EM.Lowering.Shift

namespace NoCompiler.ISA.Armv7EM.Lowering
open NoCompiler.Machine NoCompiler.Logic

def assignWords : State → List Reg4 → List Word32 → State
  | s, r :: rs, v :: vs => assignWords (s.setReg r v) rs vs
  | s, _, _ => s

private theorem view_assignWords (s : State) (rs : List Reg4) (vs : List Word32) (temp : Word32)
    (hn : NoCompiler.ISA.Armv7EM.Reg4.pc ∉ rs) :
    ((view s).setReg none temp).setRegs (rs.map some) vs =
      (view (assignWords s rs vs)).setReg none temp := by
  induction rs generalizing s vs with
  | nil => cases vs <;> rfl
  | cons r rs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      obtain ⟨hr, hs⟩ : NoCompiler.ISA.Armv7EM.Reg4.pc ≠ r ∧ NoCompiler.ISA.Armv7EM.Reg4.pc ∉ rs := by simpa using hn
      simp only [List.map_cons, MState.setRegs, assignWords]
      have heq : ((view s).setReg none temp).setReg (some r) v =
          (view (s.setReg r v)).setReg none temp := by
        simp [view, MState.setReg, State.setReg, hr.symm]
        funext r'
        cases r' <;> simp
      rw [heq]
      exact ih _ _ hs

private theorem assignWords_pc (s : State) (rs : List Reg4) (vs : List Word32)
    (hn : NoCompiler.ISA.Armv7EM.Reg4.pc ∉ rs) : (assignWords s rs vs).pc = s.pc := by
  induction rs generalizing s vs with
  | nil => rfl
  | cons r rs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      obtain ⟨hr, hs⟩ : NoCompiler.ISA.Armv7EM.Reg4.pc ≠ r ∧ NoCompiler.ISA.Armv7EM.Reg4.pc ∉ rs := by simpa using hn
      change (assignWords (s.setReg r v) rs vs).pc = s.pc
      rw [ih _ _ hs]
      simp [State.setReg, hr.symm]

private theorem assignWords_aux (s : State) (rs : List Reg4) (vs : List Word32)
    (hn : NoCompiler.ISA.Armv7EM.Reg4.pc ∉ rs) :
    (view (assignWords s rs vs)).aux = (view s).aux := by
  induction rs generalizing s vs with
  | nil => rfl
  | cons r rs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      obtain ⟨hr, hs⟩ : NoCompiler.ISA.Armv7EM.Reg4.pc ≠ r ∧ NoCompiler.ISA.Armv7EM.Reg4.pc ∉ rs := by simpa using hn
      change (view (assignWords (s.setReg r v) rs vs)).aux = (view s).aux
      rw [ih _ _ hs]
      simp [State.setReg, view, hr.symm]

private def installFlags (s : State) (flags : Flags) : State :=
  { s with flagN := flags.n, flagZ := flags.z, flagC := flags.c, flagV := flags.v, flagQ := flags.q }

private def source (r : Reg4) : Reg := if r = NoCompiler.ISA.Armv7EM.Reg4.pc then none else some r

private theorem source_value (s : State) (r : Reg4) :
    ((view s).setReg none (s.pc + 4#32)).reg (source r) = s.reg r := by
  by_cases h : r = NoCompiler.ISA.Armv7EM.Reg4.pc <;> simp [source, view, MState.setReg, State.reg, h]

private def dataWriteWith (bad : Bool) (dst src : List Reg4) (operation : Opaque)
    (width : Nat) : List Op :=
  withIT false width
    ([.guard (if bad || dst.contains NoCompiler.ISA.Armv7EM.Reg4.pc then .not .tt else .tt),
      .setReg none (readReg NoCompiler.ISA.Armv7EM.Reg4.pc), .opaque operation (dst.map some) (src.map source)] ++ fallthrough width)

def dataWrite (bad : Bool) (dst src : List Reg4)
    (operation : List Word32 → Flags → List Word32 × Flags) (width : Nat) : List Op :=
  dataWriteWith bad dst src (.data operation) width

private def preserveNZCV (before after : Flags) : Flags :=
  { before with q := after.q }

def dataResult (s : State) (bad : Bool) (dst src : List Reg4)
    (operation : List Word32 → Flags → List Word32 × Flags) (width : Nat) : Option State :=
  let nextPc := s.pc + BitVec.ofNat 32 width
  if s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV then
    some ((s.setPc nextPc).advanceIT)
  else if bad || dst.contains NoCompiler.ISA.Armv7EM.Reg4.pc then none
  else
    let (vs, flags) := operation (src.map s.reg) (view s).flags
    let t := installFlags (assignWords s dst vs) (preserveNZCV (view s).flags flags)
    some ((t.setPc nextPc).advanceIT)

private theorem finishData (s : State) (temp : Word32) (width : Nat) :
    seqR (MOp.run sem (fallthrough width) ((view s).setReg none temp))
      (fun m => (.ok (m.setReg none 0), [])) =
      (.ok (view ((s.setPc (s.pc + BitVec.ofNat 32 width)).advanceIT)), []) := by
  by_cases h : s.itState.toNat &&& 15 = 0 <;>
    simp [fallthrough, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, BinOp.eval, sem, view,
      MState.setReg, MState.setRegs, seqR, NoCompiler.ISA.Armv7EM.State.advanceIT, NoCompiler.ISA.Armv7EM.State.inITBlock, State.setPc, h] <;>
    funext r <;> cases r <;> simp

private theorem dataWriteWith_run (s : State) (bad : Bool) (dst src : List Reg4) (op : Opaque)
    (operation : List Word32 → Flags → List Word32 × Flags) (width : Nat)
    (hsem : ∀ args flags aux, sem.opSem op args flags aux =
      ((operation args flags).1, preserveNZCV flags (operation args flags).2, aux)) :
    MOp.run sem (dataWriteWith bad dst src op width) (view s) =
      ((dataResult s bad dst src operation width).elim .fault (fun t => .ok (view t)), []) := by
  unfold dataWriteWith dataResult
  rw [withIT_linear_run]
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true
  · simp [hs]
  rw [if_neg hs, if_neg hs]
  by_cases hb : (bad || dst.contains NoCompiler.ISA.Armv7EM.Reg4.pc) = true
  · simp at hb
    simp [hb, MOp.run_cons, MOp.exec1, MOp.step, CExp.eval, seqR]
  rw [if_neg hb]
  have hn : NoCompiler.ISA.Armv7EM.Reg4.pc ∉ dst := by
    intro he
    apply hb
    simp [he]
  let t := (view s).setReg none (s.pc + 4#32)
  have args : (src.map source).map t.reg = src.map s.reg := by
    rw [List.map_map]
    exact List.map_congr_left fun r _ => source_value s r
  let pair := operation (src.map s.reg) (view s).flags
  let s' := installFlags (assignWords s dst pair.1) (preserveNZCV (view s).flags pair.2)
  have hop : MOp.exec1 sem t (.opaque op (dst.map some) (src.map source)) =
      (.ok ((view s').setReg none (s.pc + 4#32)), []) := by
    simp only [MOp.exec1, MOp.step, args, hsem]
    change (Out.ok { t.setRegs (dst.map some) pair.1 with flags := preserveNZCV (view s).flags pair.2, aux := t.aux }, []) = _
    have haux : (view (assignWords s dst pair.1)).aux = t.aux := assignWords_aux _ _ _ hn
    rw [← haux]
    unfold t
    rw [view_assignWords _ _ _ _ hn]
    cases hp : pair.2
    simp [s', installFlags, preserveNZCV, view, MState.setReg, hp]
  have hpc : s'.pc = s.pc := assignWords_pc _ _ _ hn
  have hguard : MOp.exec1 sem (view s) (.guard .tt) = (.ok (view s), []) := rfl
  have hread : MOp.exec1 sem (view s) (.setReg none (readReg NoCompiler.ISA.Armv7EM.Reg4.pc)) = (.ok t, []) := rfl
  have hseq (m : MState 32 Reg Aux) (k : MState 32 Reg Aux → Out 32 Reg Aux × List (Ev 32)) :
      seqR (.ok m, []) k = k m := by simp [seqR]
  simp only [List.cons_append, List.nil_append, hb, ↓reduceIte, MOp.run_cons, hguard, hread, hop, hseq]
  rw [finishData, hpc]
  unfold s' pair
  cases operation (src.map s.reg) (view s).flags
  rfl

theorem dataWrite_run (s : State) (bad : Bool) (dst src : List Reg4)
    (operation : List Word32 → Flags → List Word32 × Flags) (width : Nat) :
    MOp.run sem (dataWrite bad dst src operation width) (view s) =
      ((dataResult s bad dst src operation width).elim .fault (fun t => .ok (view t)), []) :=
  dataWriteWith_run s bad dst src (.data operation) operation width (fun args flags aux => by
    cases h : operation args flags <;> simp [sem, h, preserveNZCV])

private theorem setQ_eq (s : State) (q : Bool) :
    s.setQ q = { s with flagQ := s.flagQ || q } := by
  cases q <;> simp [NoCompiler.ISA.Armv7EM.State.setQ]

private def bitAt (x : VExp 32 Reg) (i : Nat) : VExp 32 Reg :=
  .zext 1 (.bin .lshr x (.lit (BitVec.ofNat 32 i)))

private theorem bitAt_eval (m : MState 32 Reg Aux) (x : VExp 32 Reg)
    (i : Nat) (hi : i < 32) :
    (bitAt x i).eval m = (if (x.eval m).getLsbD i then 1#32 else 0#32) := by
  have h : i % 2 ^ 32 = i := Nat.mod_eq_of_lt (by omega)
  simp only [bitAt, VExp.eval, BinOp.eval, BitVec.toNat_ofNat, h]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  cases j <;> cases hb : (x.eval m).getLsbD i <;>
    simp [BitVec.getLsbD_setWidth, hb]

/-- Select the index of the highest set bit, expressed as a distance from bit 31.
The one-bit coefficient selects the new distance or the previous result. -/
private def leadingZerosExpr (x : VExp 32 Reg) : Nat → VExp 32 Reg
  | 0 => .lit 32
  | i + 1 =>
    let bit := bitAt x i
    .bin .add (.bin .mul bit (.lit (BitVec.ofNat 32 (31 - i))))
      (.bin .mul (.bin .sub (.lit 1) bit) (leadingZerosExpr x i))

private theorem leadingZerosExpr_eval (m : MState 32 Reg Aux) (x : VExp 32 Reg)
    (n : Nat) (hn : n ≤ 32) :
    (leadingZerosExpr x n).eval m = BitVec.ofNat 32 (clz32.go (x.eval m) n) := by
  induction n with
  | zero => rfl
  | succ i ih =>
    simp only [leadingZerosExpr, VExp.eval, BinOp.eval, clz32.go,
      bitAt_eval m x i (by omega), ih (by omega)]
    split <;> simp

private theorem clz32_as_bitvec (x : Word32) : BitVec.ofNat 32 (clz32 x) = x.clz := by
  suffices h : ∀ n, BitVec.ofNat 32 (clz32.go x (n + 1)) = x.clzAuxRec n from h 31
  intro n
  induction n with
  | zero =>
    simp only [clz32.go, BitVec.clzAuxRec]
    split <;> rfl
  | succ n ih =>
    rw [clz32.go, BitVec.clzAuxRec]
    split <;> simp only [↓reduceIte, *]

private theorem clz32_nonzero (x : Word32) (h : x ≠ 0) :
    (x.clz.setWidth 5).setWidth 32 = x.clz := by
  apply BitVec.setWidth_setWidth_eq_self
  have hx := BitVec.clz_lt_iff_ne_zero.mpr h
  exact hx

def countLeadingZeros (rd rm : Reg4) : List Op :=
  let input := readReg rm
  withIT false 4
    ([.guard (if rd = NoCompiler.ISA.Armv7EM.Reg4.pc then .not .tt else .tt),
      .ite (.eq input (.lit 0))
        [.setReg (some rd) (.lit 32)]
        [.setReg (some rd) (.zext 5 (leadingZerosExpr input 32))]] ++ fallthrough 4)

theorem countLeadingZeros_run (prof : Profile) (rd rm : Reg4) (s : State) :
    MOp.run sem (countLeadingZeros rd rm) (view s) =
      ((exec prof (.clz rd rm) s).elim .fault (fun t => .ok (view t)), []) := by
  rw [countLeadingZeros, withIT_linear_run]
  have hn := leadingZerosExpr_eval (view s) (readReg rm) 32 (by decide)
  rw [evalReadReg] at hn
  change (leadingZerosExpr (readReg rm) 32).eval (view s) =
    BitVec.ofNat 32 (clz32 (s.reg rm)) at hn
  by_cases hin : s.itState.toNat &&& 15 = 0 <;>
  by_cases hc : condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hr : rd = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases hz : s.reg rm = 0#32 <;>
  simp [hin, hc, hr, hz, exec, Instr.feature, Instr.isBranch, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal,
    MOp.run_cons, MOp.exec1, MOp.step, fallthrough, CExp.eval, VExp.eval, seqR, evalReadReg,
    hn, clz32_nonzero, clz32_as_bitvec, spWriteGuard, Instr.width, NoCompiler.ISA.Armv7EM.State.inITBlock] <;>
    simp [hz, MState.setReg, MState.setRegs, sem, view, State.setReg, State.setPc,
      NoCompiler.ISA.Armv7EM.State.inITBlock, NoCompiler.ISA.Armv7EM.State.advanceIT, BinOp.eval, hin, hc, hr] <;>
    try (funext r; cases r <;> simp)

private def byteAt (x : VExp 32 Reg) (source target : Word32) : VExp 32 Reg :=
  .bin .shl (.zext 8 (.bin .lshr x (.lit source))) (.lit target)

private def reverseBit (x : VExp 32 Reg) (i : Nat) : VExp 32 Reg :=
  .bin .shl (bitAt x i) (.lit (BitVec.ofNat 32 (31 - i)))

private theorem reverseBit_eval (m : MState 32 Reg Aux) (x : VExp 32 Reg)
    (i : Nat) (hi : i < 32) :
    (reverseBit x i).eval m =
      (if (x.eval m).getLsbD i then 1#32 <<< (31 - i) else 0#32) := by
  have h : (31 - i) % 2 ^ 32 = 31 - i := Nat.mod_eq_of_lt (by omega)
  simp only [reverseBit, VExp.eval, BinOp.eval, BitVec.toNat_ofNat, h, bitAt_eval m x i hi]
  split <;> simp

private theorem reverseBits_eval (m : MState 32 Reg Aux) (x : VExp 32 Reg)
    (indices : List Nat) (hindices : ∀ i ∈ indices, i < 32) (acc : VExp 32 Reg) :
    (indices.foldl (fun acc i => .bin .or acc (reverseBit x i)) acc).eval m =
      indices.foldl (fun acc i =>
        if (x.eval m).getLsbD i then acc ||| (1#32 <<< (31 - i)) else acc) (acc.eval m) := by
  induction indices generalizing acc with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    rw [ih (fun j hj => hindices j (List.mem_cons_of_mem i hj))]
    simp only [VExp.eval, BinOp.eval, reverseBit_eval m x i (hindices i (by simp))]
    split <;> simp

private def reverseExpr (x : VExp 32 Reg) : RevKind → VExp 32 Reg
  | .rev => .bin .or (.bin .or (byteAt x 0 24) (byteAt x 8 16))
                    (.bin .or (byteAt x 16 8) (byteAt x 24 0))
  | .rev16 => .bin .or (.bin .or (byteAt x 16 24) (byteAt x 24 16))
                      (.bin .or (byteAt x 0 8) (byteAt x 8 0))
  | .revsh => .sext 16 (.bin .or (byteAt x 0 8) (byteAt x 8 0))
  | .rbit => (List.range 32).foldl (fun acc i => .bin .or acc (reverseBit x i)) (.lit 0)

private theorem reverseExpr_eval (kind : RevKind) (x : VExp 32 Reg) (m : MState 32 Reg Aux) :
    (reverseExpr x kind).eval m = rev32 kind (x.eval m) := by
  cases kind
  case rbit =>
    simp only [reverseExpr]
    rw [reverseBits_eval m x _ (fun _ hi => List.mem_range.mp hi)]
    rfl
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [reverseExpr, rev32, byteAt, VExp.eval, BinOp.eval, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend,
      BitVec.msb_eq_getLsbD_last]
    by_cases h8 : i < 8 <;> by_cases h16 : i < 16 <;> by_cases h24 : i < 24 <;>
      simp (disch := omega) [hi, h8, h16, h24, decide_eq_true, decide_eq_false,
        ite_eq_left, ite_eq_right, Nat.sub_sub] <;> try omega

def reverse (kind : RevKind) (rd rm : Reg4) (width : Nat) : List Op :=
  writeValue rd (reverseExpr (readReg rm) kind) false false none width

theorem reverse_run (prof : Profile) (kind : RevKind) (rd rm : Reg4) (width : Nat) (s : State) :
    MOp.run sem (reverse kind rd rm width) (view s) =
      ((exec prof (.rev kind rd rm width) s).elim .fault (fun t => .ok (view t)), []) := by
  rw [reverse, writeValue_run, reverseExpr_eval, evalReadReg]
  by_cases hr : rd = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [moveResult, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, hr, hs]

private def extendExpr (signed half : Bool) (rm : Reg4) (rot : Nat) : VExp 32 Reg :=
  let bits := if half then 16 else 8
  let value := (shiftImmediate (readReg rm) .ror rot).1
  if signed then .sext bits value else .zext bits value

private theorem extendExpr_eval (signed half : Bool) (rm : Reg4) (rot : Nat) (s : State) :
    (extendExpr signed half rm rot).eval (view s) = extendWord (s.reg rm) signed half rot s.flagC := by
  have hrot := congrArg Prod.fst (shiftImmediate_sound (view s) (readReg rm) .ror rot)
  change (shiftImmediate (readReg rm) .ror rot).1.eval (view s) =
    (shiftC ((readReg rm).eval (view s)) .ror rot s.flagC).1 at hrot
  rw [evalReadReg] at hrot
  cases signed <;> cases half <;>
    simp [extendExpr, VExp.eval, hrot, extendWord, ← BitVec.setWidth_ushiftRight_eq_extractLsb]

def extendData (signed half : Bool) (rd rm : Reg4) (rot width : Nat) : List Op :=
  writeValue rd (extendExpr signed half rm rot) false false none width

theorem extendData_run (prof : Profile) (signed half : Bool) (rd rm : Reg4) (rot width : Nat) (s : State) :
    MOp.run sem (extendData signed half rd rm rot width) (view s) =
      ((exec prof (.extend signed half rd rm rot width) s).elim .fault (fun t => .ok (view t)), []) := by
  rw [extendData, writeValue_run, extendExpr_eval]
  by_cases hr : rd = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [moveResult, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, eq_comm (a := NoCompiler.ISA.Armv7EM.Reg4.pc), hr, hs]

private def satClamp (rd : Reg4) (value : VExp 32 Reg) (lo hi : Int) (bits : Option Nat) : List Op :=
  let lower := VExp.lit (BitVec.ofInt 32 lo)
  let upper := VExp.lit (BitVec.ofInt 32 hi)
  let markQ := MOp.opaque (.data fun _ flags => ([], { flags with q := true })) [] []
  let unchanged := bits.elim value fun n => .zext n value
  [.ite (.slt upper value) [markQ, .setReg (some rd) upper]
    [.ite (.slt value lower) [markQ, .setReg (some rd) lower]
      [.setReg (some rd) unchanged]]]

private theorem satClamp_run (s : State) (rd : Reg4) (value : VExp 32 Reg)
    (lo hi : Int) (bits : Option Nat) (word : Word32)
    (hr : rd ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) (hv : value.eval (view s) = word)
    (hl : (BitVec.ofInt 32 lo).toInt = lo) (hh : (BitVec.ofInt 32 hi).toInt = hi)
    (hpass : lo ≤ word.toInt → word.toInt ≤ hi →
      bits.elim word (fun n => (word.setWidth n).setWidth 32) = word) :
    MOp.run sem (satClamp rd value lo hi bits) (view s) =
      (.ok (view (if hi < word.toInt then (s.setReg rd (BitVec.ofInt 32 hi)).setQ true
        else if word.toInt < lo then (s.setReg rd (BitVec.ofInt 32 lo)).setQ true
        else s.setReg rd word)), []) := by
  by_cases hhi : hi < word.toInt
  · simp only [satClamp, MOp.run_cons, MOp.exec1, MOp.step, CExp.eval, VExp.eval,
      BitVec.slt_eq_decide, hv, hh, hhi, decide_true, ↓reduceIte]
    simp [MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, seqR, sem, view, MState.setRegs,
      MState.setReg, State.setReg, setQ_eq, hr]
    funext r
    cases r <;> simp
  by_cases hlo : word.toInt < lo
  · simp only [satClamp, MOp.run_cons, MOp.exec1, MOp.step, CExp.eval, VExp.eval,
      BitVec.slt_eq_decide, hv, hl, hh, hlo, hhi, decide_false, decide_true,
      Bool.false_eq_true, ↓reduceIte]
    simp [MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, seqR, sem, view, MState.setRegs,
      MState.setReg, State.setReg, setQ_eq, hr]
    funext r
    cases r <;> simp
  · have hval : (bits.elim value fun n => VExp.zext n value).eval (view s) = word := by
      cases bits <;> simpa [hv, VExp.eval] using hpass (by omega) (by omega)
    simp only [satClamp, MOp.run_cons, MOp.exec1, MOp.step, CExp.eval, VExp.eval,
      BitVec.slt_eq_decide, hv, hl, hh, hlo, hhi, decide_false, Bool.false_eq_true,
      ↓reduceIte, hval]
    simp [seqR, view, MState.setReg, State.setReg, hr]
    funext r
    cases r <;> simp

private def satBody (signed : Bool) (rd rn : Reg4) (bits : Nat) (sh : ShiftType) (amt : Nat) : List Op :=
  let value := (shiftImmediate (readReg rn) sh amt).1
  if signed then
    if bits = 0 ∨ 32 < bits then [.setReg (some rd) (.lit 0)]
    else
      let bound : Nat := 2 ^ (bits - 1)
      satClamp rd value (-(Int.ofNat bound)) (Int.ofNat (bound - 1)) none
  else
    if 31 < bits then [.setReg (some rd) (.lit 0)]
    else satClamp rd value 0 (Int.ofNat (2 ^ bits - 1)) (some bits)

private theorem satBody_run (s : State) (signed : Bool) (rd rn : Reg4)
    (bits : Nat) (sh : ShiftType) (amt : Nat) (hr : rd ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) :
    MOp.run sem (satBody signed rd rn bits sh amt) (view s) =
      (.ok (view ((s.setReg rd (saturateWord (s.reg rn) signed bits sh amt s.flagC).1).setQ
        (saturateWord (s.reg rn) signed bits sh amt s.flagC).2)), []) := by
  have hv := congrArg Prod.fst (shiftImmediate_sound (view s) (readReg rn) sh amt)
  change ((shiftImmediate (readReg rn) sh amt).1.eval (view s)) =
    (shiftC ((readReg rn).eval (view s)) sh amt s.flagC).1 at hv
  rw [evalReadReg] at hv
  let word := (shiftC (s.reg rn) sh amt s.flagC).1
  have invalid :
      MOp.run sem [MOp.setReg (some rd) (VExp.lit 0)] (view s) =
        (.ok (view (s.setReg rd 0)), []) := by
    simp [MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, seqR, view, MState.setReg,
      State.setReg, hr]
    funext r
    cases r <;> simp
  have zeroInt : (BitVec.ofInt 32 0).toInt = 0 := rfl
  cases signed
  · by_cases hbits : 31 < bits
    · simpa [satBody, saturateWord, unsignedSat, hbits, NoCompiler.ISA.Armv7EM.State.setQ] using invalid
    simp only [satBody, Bool.false_eq_true, ↓reduceIte, hbits]
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show bits ≤ 31 by omega)
    have hpos := Nat.one_le_two_pow (n := bits)
    have hh : (BitVec.ofInt 32 (Int.ofNat (2 ^ bits - 1))).toInt = Int.ofNat (2 ^ bits - 1) :=
      BitVec.toInt_ofInt_eq_self (by decide) (by simp only [Int.ofNat_eq_coe]; omega) (by simp only [Int.ofNat_eq_coe]; omega)
    have hbare : ∀ l : Int, 0 ≤ l → l ≤ Int.ofNat (2 ^ bits - 1) →
        word.toInt = l → (word.setWidth bits).setWidth 32 = word := by
      intro l hlo hhi hw
      apply BitVec.setWidth_setWidth_eq_self
      rw [BitVec.lt_def, BitVec.toNat_twoPow_of_lt (by omega)]
      have hn : word.toInt.toNat = word.toNat :=
        BitVec.toNat_toInt_of_sle (BitVec.sle_iff_toInt_le.mpr (by simpa using (show 0 ≤ word.toInt by omega)))
      simp only [Int.ofNat_eq_coe] at hhi
      omega
    rw [satClamp_run s rd _ 0 _ (some bits) word hr hv zeroInt hh (fun h₁ h₂ => hbare _ h₁ h₂ rfl)]
    unfold saturateWord unsignedSat
    simp only [hbits, ↓reduceIte]
    by_cases h₁ : (Int.ofNat (2 ^ bits - 1)) < word.toInt <;>
      by_cases h₂ : word.toInt < 0 <;>
      simp only [word, Int.ofNat_eq_coe, Int.natCast_pow, Int.cast_ofNat_Int] at h₁ h₂ ⊢ <;> simp [h₁, h₂, NoCompiler.ISA.Armv7EM.State.setQ]
  · by_cases hbits : bits = 0 ∨ 32 < bits
    · simpa [satBody, saturateWord, signedSat, hbits, NoCompiler.ISA.Armv7EM.State.setQ] using invalid
    simp only [satBody, ↓reduceIte, hbits]
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show bits - 1 ≤ 31 by omega)
    have hpos := Nat.one_le_two_pow (n := bits - 1)
    have hl : (BitVec.ofInt 32 (-(Int.ofNat (2 ^ (bits - 1))))).toInt =
        -(Int.ofNat (2 ^ (bits - 1))) :=
      BitVec.toInt_ofInt_eq_self (by decide) (by simp only [Int.ofNat_eq_coe]; omega) (by simp only [Int.ofNat_eq_coe]; omega)
    have hh : (BitVec.ofInt 32 (Int.ofNat (2 ^ (bits - 1) - 1))).toInt =
        Int.ofNat (2 ^ (bits - 1) - 1) :=
      BitVec.toInt_ofInt_eq_self (by decide) (by simp only [Int.ofNat_eq_coe]; omega) (by simp only [Int.ofNat_eq_coe]; omega)
    rw [satClamp_run s rd _ _ _ none word hr hv hl hh (fun _ _ => rfl)]
    unfold saturateWord signedSat
    simp only [beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq, hbits, ↓reduceIte]
    by_cases h₁ : (Int.ofNat (2 ^ (bits - 1) - 1)) < word.toInt <;>
      by_cases h₂ : word.toInt < -(Int.ofNat (2 ^ (bits - 1))) <;>
      simp only [word, Int.ofNat_eq_coe, Int.natCast_pow, Int.cast_ofNat_Int] at h₁ h₂ ⊢ <;> simp [h₁, h₂, NoCompiler.ISA.Armv7EM.State.setQ]

def saturating (signed : Bool) (rd rn : Reg4) (satBits : Nat) (sh : ShiftType) (amt : Nat) : List Op :=
  withIT false 4
    ([.guard (if rd = NoCompiler.ISA.Armv7EM.Reg4.pc then .not .tt else .tt)] ++
      satBody signed rd rn satBits sh amt ++ fallthrough 4)

theorem saturating_run (prof : Profile) (signed : Bool) (rd rn : Reg4) (satBits : Nat)
    (sh : ShiftType) (amt : Nat) (s : State) :
    MOp.run sem (saturating signed rd rn satBits sh amt) (view s) =
      ((exec prof (.sat signed rd rn satBits sh amt) s).elim .fault (fun t => .ok (view t)), []) := by
  rw [saturating, withIT_linear_run]
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true
  · simp [hs, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch, Instr.width]
  by_cases hr : rd = NoCompiler.ISA.Armv7EM.Reg4.pc
  · simp [hs, hr, MOp.run_cons, MOp.exec1, MOp.step, CExp.eval, seqR, exec,
      Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch, spWriteGuard]
  have hguard : MOp.exec1 sem (view s) (.guard .tt) = (.ok (view s), []) := rfl
  have hseq (m : MState 32 Reg Aux) (k : MState 32 Reg Aux → Out 32 Reg Aux × List (Ev 32)) :
      seqR (.ok m, []) k = k m := by simp [seqR]
  have hscratch (t : State) : (view t).setReg none 0 = view t := by
    simp [MState.setReg, view]
    funext r
    cases r <;> simp
  simp only [hs, hr, ↓reduceIte, Bool.false_eq_true, List.cons_append, List.nil_append,
    MOp.run_cons, hguard, hseq]
  rw [MOp.run_append, satBody_run s signed rd rn satBits sh amt hr, hseq, ← hscratch, finishData]
  simp [exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch,
    spWriteGuard, Instr.width, hs, hr, State.setReg, setQ_eq]

private def signedHalf (r : Reg4) (top : Bool) : VExp 32 Reg :=
  .sext 16 (.bin .lshr (readReg r) (.lit (if top then 16 else 0)))

private theorem signedHalf_eval (s : State) (r : Reg4) (top : Bool) (m : MState 32 Reg Aux)
    (hread : (readReg r).eval m = s.reg r) :
    (signedHalf r top).eval m = BitVec.ofInt 32 (signExtendHalf (s.reg r) top) := by
  have ext (x : BitVec 16) : BitVec.ofInt 32 x.toInt = x.signExtend 32 := by
    rw [← BitVec.toInt_signExtend_of_le (v := 32) (by decide : 16 ≤ 32), BitVec.ofInt_toInt]
  have zero : (0 : Word32).toNat = 0 := rfl
  have sixteen : (16 : Word32).toNat = 16 := rfl
  cases top <;>
    simp only [signedHalf, VExp.eval, BinOp.eval, hread, signExtendHalf,
      Bool.false_eq_true, ite_false, ite_true, ext, zero, sixteen, BitVec.ushiftRight_zero,
      ← BitVec.setWidth_ushiftRight_eq_extractLsb]

def multiplyHalves (rd rn rm : Reg4) (nTop mTop : Bool) : List Op :=
  writeValue rd (.bin .mul (signedHalf rn nTop) (signedHalf rm mTop)) false false none 4

theorem multiplyHalves_run (prof : Profile) (rd rn rm : Reg4) (nTop mTop : Bool) (s : State) (hp : prof.dsp = true) :
    MOp.run sem (multiplyHalves rd rn rm nTop mTop) (view s) =
      ((exec prof (.smulxy rd rn rm nTop mTop) s).elim .fault (fun t => .ok (view t)), []) := by
  rw [multiplyHalves, writeValue_run]
  simp only [VExp.eval, BinOp.eval, signedHalf_eval s _ _ _ (evalReadReg s _), ← BitVec.ofInt_mul]
  by_cases hr : rd = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [moveResult, mulHalf, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, hr, hs, hp]

private def writeWithQ (rd : Reg4) (src : List Reg4) (value : VExp 32 Reg)
    (operation : List Word32 → Flags → List Word32 × Flags) : List Op :=
  withIT false 4
    ([.guard (if rd = NoCompiler.ISA.Armv7EM.Reg4.pc then .not .tt else .tt),
      .setReg none (readReg NoCompiler.ISA.Armv7EM.Reg4.pc),
      .opaque (.data fun args flags => ([], (operation args flags).2)) [] (src.map source),
      .setReg (some rd) value] ++ fallthrough 4)

private theorem readReg_afterQ (s : State) (r : Reg4) (q : Bool) :
    (readReg r).eval ((view { s with flagQ := q }).setReg none (s.pc + 4#32)) = s.reg r := by
  by_cases hr : r = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
    simp [readReg, VExp.eval, BinOp.eval, view, MState.setReg, State.reg, hr]

private theorem writeWithQ_run (s : State) (rd : Reg4) (src : List Reg4) (value : VExp 32 Reg)
    (operation : List Word32 → Flags → List Word32 × Flags) (word : Word32)
    (hresult : (operation (src.map s.reg) (view s).flags).1 = [word])
    (hvalue : ∀ q, value.eval ((view { s with flagQ := q }).setReg none (s.pc + 4#32)) = word) :
    MOp.run sem (writeWithQ rd src value operation) (view s) =
      MOp.run sem (dataWrite false [rd] src operation 4) (view s) := by
  rw [dataWrite_run, writeWithQ, withIT_linear_run]
  let temp := s.pc + 4#32
  let results := operation (src.map s.reg) (view s).flags
  let flagged := { s with flagQ := results.2.q }
  have hargs : (src.map source).map ((view s).setReg none temp).reg = src.map s.reg := by
    rw [List.map_map]
    exact List.map_congr_left fun r _ => source_value s r
  have hq : MOp.exec1 sem ((view s).setReg none temp)
      (.opaque (.data fun args flags => ([], (operation args flags).2)) [] (src.map source)) =
        (.ok ((view flagged).setReg none temp), []) := by
    simp only [MOp.exec1, MOp.step, hargs]
    rfl
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true
  · simp [hs, dataResult]
  by_cases hr : rd = NoCompiler.ISA.Armv7EM.Reg4.pc
  · simp [hs, hr, MOp.run_cons, MOp.exec1, MOp.step, CExp.eval, seqR, dataResult]
  let written := flagged.setReg rd word
  have hw : MOp.exec1 sem ((view flagged).setReg none temp) (.setReg (some rd) value) =
      (.ok ((view written).setReg none temp), []) := by
    have hv : value.eval ((view flagged).setReg none temp) = word := hvalue results.2.q
    simp only [MOp.exec1, MOp.step, hv]
    simp [written, view, MState.setReg, State.setReg, hr]
    funext r
    cases r <;> simp
  have hguard : MOp.exec1 sem (view s) (.guard .tt) = (.ok (view s), []) := rfl
  have hpc : MOp.exec1 sem (view s) (.setReg none (readReg NoCompiler.ISA.Armv7EM.Reg4.pc)) =
      (.ok ((view s).setReg none temp), []) := rfl
  have hseq (m : MState 32 Reg Aux) (k : MState 32 Reg Aux → Out 32 Reg Aux × List (Ev 32)) :
      seqR (.ok m, []) k = k m := by simp [seqR]
  simp only [hs, hr, ↓reduceIte, Bool.false_eq_true, List.cons_append, List.nil_append,
    MOp.run_cons, hguard, hpc, hq, hw, hseq]
  rw [finishData]
  simp only [dataResult, hs, Bool.not_eq_true, ↓reduceIte, Bool.false_or, List.contains_cons,
    List.contains_nil, Bool.or_false, beq_iff_eq, eq_comm (a := NoCompiler.ISA.Armv7EM.Reg4.pc), hr]
  simp [written, flagged, results, hresult, hr, assignWords, installFlags,
    preserveNZCV, State.setReg]
  rfl

private def halfAcc (nTop mTop : Bool) (args : List Word32) (flags : Flags) :
    List Word32 × Flags :=
  match args with
  | [x, y, z] => let (v, sat) := mulHalfAdd x y z nTop mTop
      ([v], { flags with q := flags.q || sat })
  | _ => ([], flags)

private def halfAccValue (rn rm ra : Reg4) (nTop mTop : Bool) : VExp 32 Reg :=
  .bin .add (.bin .mul (signedHalf rn nTop) (signedHalf rm mTop)) (readReg ra)

def multiplyHalfAccumulate (rd rn rm ra : Reg4) (nTop mTop : Bool) : List Op :=
  writeWithQ rd [rn, rm, ra] (halfAccValue rn rm ra nTop mTop) (halfAcc nTop mTop)

theorem multiplyHalfAccumulate_run (prof : Profile) (rd rn rm ra : Reg4) (nTop mTop : Bool)
    (s : State) (hp : prof.dsp = true) :
    MOp.run sem (multiplyHalfAccumulate rd rn rm ra nTop mTop) (view s) =
      ((exec prof (.smlaxy rd rn rm ra nTop mTop) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold multiplyHalfAccumulate
  rw [writeWithQ_run s rd [rn, rm, ra] _ _ (mulHalfAdd (s.reg rn) (s.reg rm) (s.reg ra) nTop mTop).1,
    dataWrite_run]
  · by_cases hr : rd = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
    by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
    simp [dataResult, halfAcc, assignWords, installFlags, preserveNZCV, view, exec, Instr.feature,
      NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg,
      setQ_eq, eq_comm (a := NoCompiler.ISA.Armv7EM.Reg4.pc), hr, hs, hp]
  · rfl
  · intro q
    simp only [halfAccValue, VExp.eval, BinOp.eval, signedHalf_eval s _ _ _ (readReg_afterQ s _ q),
      readReg_afterQ, ← BitVec.ofInt_mul, mulHalfAdd]
    rw [BitVec.ofInt_add, BitVec.ofInt_toInt]

private theorem signExtendHalf_swap (x : Word32) (top : Bool) :
    signExtendHalf (shiftC x .ror 16 false).1 top = signExtendHalf x (!top) := by
  cases top <;>
    simp only [signExtendHalf, shiftC, Nat.reduceBEq, Nat.reduceMod, Nat.reduceSub, ↓reduceIte,
      Bool.false_eq_true, Bool.not_true, Bool.not_false] <;>
    apply congrArg BitVec.toInt <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight] <;>
    simp (disch := omega) [hi, BitVec.getLsbD_of_ge] <;> omega

private def dualValue (rn rm : Reg4) (acc : Option Reg4) (exchange : Bool) : VExp 32 Reg :=
  let product := .bin .add (.bin .mul (signedHalf rn false) (signedHalf rm exchange))
    (.bin .mul (signedHalf rn true) (signedHalf rm (!exchange)))
  match acc with
  | none => product
  | some r => .bin .add product (readReg r)

private theorem dualValue_eval (s : State) (rn rm : Reg4) (acc : Option Reg4) (exchange q : Bool) :
    (dualValue rn rm acc exchange).eval ((view { s with flagQ := q }).setReg none (s.pc + 4#32)) =
      (mulDualAdd (s.reg rn) (s.reg rm) (acc.map fun r => (s.reg r).toInt) exchange).1 := by
  cases acc <;> cases exchange <;>
    simp only [dualValue, mulDualAdd, VExp.eval, BinOp.eval,
      signedHalf_eval s _ _ _ (readReg_afterQ s _ q), readReg_afterQ,
      signExtendHalf_swap, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false,
      Option.map_none, Option.map_some, ← BitVec.ofInt_mul, ← BitVec.ofInt_add]
  all_goals simp only [BitVec.ofInt_add, BitVec.ofInt_toInt]

private def dualOperation (exchange : Bool) (args : List Word32) (flags : Flags) :
    List Word32 × Flags :=
  match args with
  | x :: y :: rest =>
    let (v, sat) := mulDualAdd x y (rest.head?.map BitVec.toInt) exchange
    ([v], { flags with q := flags.q || sat })
  | _ => ([], flags)

def multiplyDual (rd rn rm : Reg4) (exchange : Bool) : List Op :=
  writeWithQ rd [rn, rm] (dualValue rn rm none exchange) (dualOperation exchange)

theorem multiplyDual_run (prof : Profile) (rd rn rm : Reg4) (exchange : Bool) (s : State) (hp : prof.dsp = true) :
    MOp.run sem (multiplyDual rd rn rm exchange) (view s) =
      ((exec prof (.smuad rd rn rm exchange) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold multiplyDual
  rw [writeWithQ_run s rd [rn, rm] _ _ (mulDualAdd (s.reg rn) (s.reg rm) none exchange).1,
    dataWrite_run]
  · by_cases hr : rd = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
    by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
    simp [dataResult, dualOperation, assignWords, installFlags, preserveNZCV, view, exec,
      Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch, spWriteGuard,
      Instr.width, State.setReg, setQ_eq, eq_comm (a := NoCompiler.ISA.Armv7EM.Reg4.pc), hr, hs, hp]
  · rfl
  · exact dualValue_eval s rn rm none exchange

def multiplyDualAccumulate (rd rn rm ra : Reg4) (exchange : Bool) : List Op :=
  writeWithQ rd [rn, rm, ra] (dualValue rn rm (some ra) exchange) (dualOperation exchange)

theorem multiplyDualAccumulate_run (prof : Profile) (rd rn rm ra : Reg4) (exchange : Bool) (s : State) (hp : prof.dsp = true) :
    MOp.run sem (multiplyDualAccumulate rd rn rm ra exchange) (view s) =
      ((exec prof (.smlad rd rn rm ra exchange) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold multiplyDualAccumulate
  rw [writeWithQ_run s rd [rn, rm, ra] _ _ (mulDualAdd (s.reg rn) (s.reg rm) (some (s.reg ra).toInt) exchange).1,
    dataWrite_run]
  · by_cases hr : rd = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
    by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
    simp [dataResult, dualOperation, assignWords, installFlags, preserveNZCV, view, exec,
      Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, itIllegal, Instr.isBranch, spWriteGuard,
      Instr.width, State.setReg, setQ_eq, eq_comm (a := NoCompiler.ISA.Armv7EM.Reg4.pc), hr, hs, hp]
  · rfl
  · exact dualValue_eval s rn rm (some ra) exchange

-- Signed comparisons against representable thresholds avoid widening the machine word.
-- Keep modular conversion separate from the integer inequalities.
private theorem addWithin (x y : Word32)
    (lo : -(2147483648 : Int) ≤ x.toInt + y.toInt)
    (hi : x.toInt + y.toInt < (2147483648 : Int)) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add]
  exact Int.bmod_eq_of_le lo hi

private theorem maxWordSigned :
    (0x7fffffff : Word32).toInt = 2147483647 := by decide

private theorem subtractWithin (x y : Word32)
    (lo : -(2147483648 : Int) ≤ x.toInt - y.toInt)
    (hi : x.toInt - y.toInt < (2147483648 : Int)) :
    (x - y).toInt = x.toInt - y.toInt := by
  rw [BitVec.toInt_sub]
  exact Int.bmod_eq_of_le lo hi

private theorem maxMinus (y : Word32) (hy : 0 ≤ y.toInt) :
    ((0x7fffffff : Word32) - y).toInt = 2147483647 - y.toInt := by
  have hyhi : y.toInt < (2147483648 : Int) := BitVec.toInt_lt
  calc
    _ = (0x7fffffff : Word32).toInt - y.toInt :=
      subtractWithin (0x7fffffff : Word32) y (by rw [maxWordSigned]; omega) (by rw [maxWordSigned]; omega)
    _ = _ := by rw [maxWordSigned]

private theorem maxPlus (y : Word32) (hy : y.toInt < 0) :
    ((0x7fffffff : Word32) + y).toInt = 2147483647 + y.toInt := by
  have hylo : -(2147483648 : Int) ≤ y.toInt := BitVec.le_toInt y
  calc
    _ = (0x7fffffff : Word32).toInt + y.toInt :=
      addWithin (0x7fffffff : Word32) y (by rw [maxWordSigned]; omega) (by rw [maxWordSigned]; omega)
    _ = _ := by rw [maxWordSigned]

private theorem addHigh (x y : Word32) :
    (!y.slt 0 && ((0x7fffffff : Word32) - y).slt x) =
      decide (2147483647 < x.toInt + y.toInt) := by
  have hxhi : x.toInt < (2147483648 : Int) := BitVec.toInt_lt
  have hzero : (0 : Word32).toInt = 0 := rfl
  by_cases hy : y.toInt < 0
  · have h : ¬2147483647 < x.toInt + y.toInt := by omega
    simp only [BitVec.slt_eq_decide, hzero, hy, h, decide_true, decide_false,
      Bool.not_true, Bool.false_and]
  · have hy' : 0 ≤ y.toInt := Int.le_of_not_gt hy
    simp only [BitVec.slt_eq_decide, hzero, hy, decide_false, Bool.not_false,
      Bool.true_and, maxMinus y hy']
    rw [decide_eq_decide]
    omega

private theorem minWordSigned :
    (0x80000000 : Word32).toInt = -2147483648 := by decide

private theorem minMinus (y : Word32) (hy : y.toInt < 0) :
    ((0x80000000 : Word32) - y).toInt = -2147483648 - y.toInt := by
  have hylo : -(2147483648 : Int) ≤ y.toInt := BitVec.le_toInt y
  calc
    _ = (0x80000000 : Word32).toInt - y.toInt :=
      subtractWithin (0x80000000 : Word32) y (by rw [minWordSigned]; omega) (by rw [minWordSigned]; omega)
    _ = _ := by rw [minWordSigned]

private theorem minPlus (y : Word32) (hy : 0 ≤ y.toInt) :
    ((0x80000000 : Word32) + y).toInt = -2147483648 + y.toInt := by
  have hyhi : y.toInt < (2147483648 : Int) := BitVec.toInt_lt
  calc
    _ = (0x80000000 : Word32).toInt + y.toInt :=
      addWithin (0x80000000 : Word32) y (by rw [minWordSigned]; omega) (by rw [minWordSigned]; omega)
    _ = _ := by rw [minWordSigned]

private theorem wordNegative (y : Word32) :
    y.slt 0 = decide (y.toInt < 0) := by
  rw [BitVec.slt_eq_decide]
  rfl

private theorem subHigh (x y : Word32) :
    (y.slt 0 && ((0x7fffffff : Word32) + y).slt x) =
      decide (2147483647 < x.toInt - y.toInt) := by
  have hxhi : x.toInt < (2147483648 : Int) := BitVec.toInt_lt
  by_cases hy : y.toInt < 0
  · have sign : y.slt 0 = true := (wordNegative y).trans (decide_eq_true hy)
    rw [sign, Bool.true_and, BitVec.slt_eq_decide, maxPlus y hy, decide_eq_decide]
    omega
  · have sign : y.slt 0 = false := (wordNegative y).trans (decide_eq_false hy)
    have h : ¬2147483647 < x.toInt - y.toInt := by omega
    rw [sign, Bool.false_and, decide_eq_false h]

private theorem addLow (x y : Word32) :
    (y.slt 0 && x.slt ((0x80000000 : Word32) - y)) =
      decide (x.toInt + y.toInt < -2147483648) := by
  have hxlo : -(2147483648 : Int) ≤ x.toInt := BitVec.le_toInt x
  by_cases hy : y.toInt < 0
  · have sign : y.slt 0 = true := (wordNegative y).trans (decide_eq_true hy)
    rw [sign, Bool.true_and, BitVec.slt_eq_decide, minMinus y hy, decide_eq_decide]
    omega
  · have sign : y.slt 0 = false := (wordNegative y).trans (decide_eq_false hy)
    have h : ¬x.toInt + y.toInt < -2147483648 := by omega
    rw [sign, Bool.false_and, decide_eq_false h]

private theorem subLow (x y : Word32) :
    (!y.slt 0 && x.slt ((0x80000000 : Word32) + y)) =
      decide (x.toInt - y.toInt < -2147483648) := by
  have hxlo : -(2147483648 : Int) ≤ x.toInt := BitVec.le_toInt x
  by_cases hy : y.toInt < 0
  · have sign : y.slt 0 = true := (wordNegative y).trans (decide_eq_true hy)
    have h : ¬x.toInt - y.toInt < -2147483648 := by omega
    rw [sign, Bool.not_true, Bool.false_and, decide_eq_false h]
  · have sign : y.slt 0 = false := (wordNegative y).trans (decide_eq_false hy)
    rw [sign, Bool.not_false, Bool.true_and, BitVec.slt_eq_decide,
      minPlus y (Int.le_of_not_gt hy), decide_eq_decide]
    omega

private def qHigh (sub : Bool) (x y : VExp 32 Reg) : CExp 32 Reg :=
  let sign := CExp.slt y (.lit 0)
  .and (if sub then sign else .not sign)
    (.slt (.bin (if sub then .add else .sub) (.lit 0x7fffffff) y) x)

private def qLow (sub : Bool) (x y : VExp 32 Reg) : CExp 32 Reg :=
  let sign := CExp.slt y (.lit 0)
  .and (if sub then .not sign else sign)
    (.slt x (.bin (if sub then .add else .sub) (.lit 0x80000000) y))

private def markSaturated : Op :=
  .opaque (.data fun _ flags => ([], { flags with q := true })) [] []

private def qArithmetic (sub : Bool) (rd : Reg4) (x y : VExp 32 Reg) : List Op :=
  [.ite (qHigh sub x y) [markSaturated, .setReg (some rd) (.lit 0x7fffffff)]
    [.ite (qLow sub x y) [markSaturated, .setReg (some rd) (.lit 0x80000000)]
      [.setReg (some rd) (.bin (if sub then .sub else .add) x y)]]]

private theorem signedSat32 (v : Int) :
    signedSat v 32 =
      (if 2147483647 < v then (0x7fffffff, true)
       else if v < -2147483648 then (0x80000000, true)
       else (BitVec.ofInt 32 v, false)) := by
  rfl

private theorem intSubtract (x y : Word32) :
    BitVec.ofInt 32 (x.toInt - y.toInt) = x - y := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_toInt,
    BitVec.ofInt_toInt, BitVec.sub_eq_add_neg]

private def exactArith (sub : Bool) (x y : Word32) : Int :=
  if sub then x.toInt - y.toInt else x.toInt + y.toInt

private theorem qHigh_eval (sub : Bool) (x y : VExp 32 Reg) (m : MState 32 Reg Aux) :
    (qHigh sub x y).eval m = decide (2147483647 < exactArith sub (x.eval m) (y.eval m)) := by
  cases sub
  · exact addHigh (x.eval m) (y.eval m)
  · exact subHigh (x.eval m) (y.eval m)

private theorem qLow_eval (sub : Bool) (x y : VExp 32 Reg) (m : MState 32 Reg Aux) :
    (qLow sub x y).eval m = decide (exactArith sub (x.eval m) (y.eval m) < -2147483648) := by
  cases sub
  · exact addLow (x.eval m) (y.eval m)
  · exact subLow (x.eval m) (y.eval m)

private theorem qWord_eval (sub : Bool) (x y : VExp 32 Reg) (m : MState 32 Reg Aux) :
    (VExp.bin (if sub then .sub else .add) x y).eval m =
      BitVec.ofInt 32 (exactArith sub (x.eval m) (y.eval m)) := by
  cases sub
  · simp only [Bool.false_eq_true, ↓reduceIte, VExp.eval, BinOp.eval, exactArith,
      BitVec.ofInt_add, BitVec.ofInt_toInt]
  · exact (intSubtract (x.eval m) (y.eval m)).symm

private theorem qArithmetic_run (sub : Bool) (rd : Reg4) (x y : VExp 32 Reg) (s : State)
    (hr : rd ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) (v : Int)
    (hv : exactArith sub (x.eval (view s)) (y.eval (view s)) = v) :
    MOp.run sem (qArithmetic sub rd x y) (view s) =
      (.ok (view ((s.setReg rd (signedSat v 32).1).setQ (signedSat v 32).2)), []) := by
  by_cases hhi : 2147483647 < v
  · simp only [qArithmetic, MOp.run_cons, MOp.exec1, MOp.step, qHigh_eval, hv,
      hhi, decide_true, ↓reduceIte, signedSat32, markSaturated]
    simp [MOp.run_cons, MOp.exec1, MOp.step, seqR, sem, view, MState.setRegs, MState.setReg, State.setReg, NoCompiler.ISA.Armv7EM.State.setQ, hr, VExp.eval]
    funext r
    cases r <;> simp
  by_cases hlo : v < -2147483648
  · simp only [qArithmetic, MOp.run_cons, MOp.exec1, MOp.step, qHigh_eval, qLow_eval, hv,
      hhi, hlo, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, signedSat32,
      markSaturated]
    simp [MOp.run_cons, MOp.exec1, MOp.step, seqR, sem, view, MState.setRegs, MState.setReg, State.setReg, NoCompiler.ISA.Armv7EM.State.setQ, hr, VExp.eval]
    funext r
    cases r <;> simp
  · simp only [qArithmetic, MOp.run_cons, MOp.exec1, MOp.step, qHigh_eval, qLow_eval, qWord_eval, hv,
      hhi, hlo, decide_false, Bool.false_eq_true, ↓reduceIte, signedSat32]
    simp [seqR, view, MState.setReg, State.setReg, NoCompiler.ISA.Armv7EM.State.setQ, hr]
    funext r
    cases r <;> simp

private def qBody (sub dbl : Bool) (rd rm rn : Reg4) : List Op :=
  let x := readReg rm
  let y := readReg rn
  if dbl then
    [.ite (.slt (.lit 0x3fffffff) y)
      (markSaturated :: qArithmetic sub rd x (.lit 0x7fffffff))
      [.ite (.slt y (.lit 0xc0000000))
        (markSaturated :: qArithmetic sub rd x (.lit 0x80000000))
        (qArithmetic sub rd x (.bin .add y y))]]
  else qArithmetic sub rd x y

private theorem markSaturated_step (s : State) :
    MOp.exec1 sem (view s) markSaturated = (.ok (view (s.setQ true)), []) := by
  simp [markSaturated, MOp.exec1, MOp.step, sem, MState.setRegs, view, NoCompiler.ISA.Armv7EM.State.setQ]

private theorem doubleHigh (s : State) (rn : Reg4) :
    (CExp.slt (.lit 0x3fffffff) (readReg rn)).eval (view s) =
      decide (2147483647 < 2 * (s.reg rn).toInt) := by
  simp only [CExp.eval, VExp.eval, evalReadReg, BitVec.slt_eq_decide]
  have h : (0x3fffffff : Word32).toInt = 1073741823 := by decide
  rw [h, decide_eq_decide]
  omega

private theorem doubleLow (s : State) (rn : Reg4) :
    (CExp.slt (readReg rn) (.lit 0xc0000000)).eval (view s) =
      decide (2 * (s.reg rn).toInt < -2147483648) := by
  simp only [CExp.eval, VExp.eval, evalReadReg, BitVec.slt_eq_decide]
  have h : (0xc0000000 : Word32).toInt = -1073741824 := by decide
  rw [h, decide_eq_decide]
  omega

private theorem doubleWord (y : Word32) :
    y + y = BitVec.ofInt 32 (2 * y.toInt) := by
  rw [Int.two_mul, BitVec.ofInt_add, BitVec.ofInt_toInt]

private theorem setQSticky (s : State) (rd : Reg4) (w : Word32) (b : Bool) :
    (((s.setQ true).setReg rd w).setQ b) = (s.setReg rd w).setQ true := by
  cases b <;> by_cases hr : rd = NoCompiler.ISA.Armv7EM.Reg4.pc <;> simp [NoCompiler.ISA.Armv7EM.State.setQ, State.setReg, hr]

private theorem qBody_run (sub dbl : Bool) (rd rm rn : Reg4) (s : State) (hr : rd ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) :
    MOp.run sem (qBody sub dbl rd rm rn) (view s) =
      (.ok (view ((s.setReg rd (qAddSub (s.reg rm) (s.reg rn) sub dbl).1).setQ
         (qAddSub (s.reg rm) (s.reg rn) sub dbl).2)), []) := by
  cases dbl
  · simp only [qBody, Bool.false_eq_true, ↓reduceIte, qAddSub, Bool.false_or]
    exact qArithmetic_run sub rd _ _ s hr _ (by rw [evalReadReg, evalReadReg]; rfl)
  simp only [qBody, ↓reduceIte, qAddSub]
  rw [signedSat32 (2 * (s.reg rn).toInt)]
  let d := 2 * (s.reg rn).toInt
  by_cases hhi : 2147483647 < d
  · have hq : exactArith sub ((readReg rm).eval (view (s.setQ true)))
          ((VExp.lit 0x7fffffff).eval (view (s.setQ true))) =
        exactArith sub (s.reg rm) 0x7fffffff := by
      rw [evalReadReg]; rfl
    simp only [MOp.run_cons, MOp.exec1, doubleHigh]
    simp only [markSaturated_step, seqR, qArithmetic_run sub rd _ _ _ hr _ hq]
    rw [setQSticky]
    cases sub <;> simp [exactArith, d, hhi]
  by_cases hlo : d < -2147483648
  · have hq : exactArith sub ((readReg rm).eval (view (s.setQ true)))
          ((VExp.lit 0x80000000).eval (view (s.setQ true))) =
        exactArith sub (s.reg rm) 0x80000000 := by
      rw [evalReadReg]; rfl
    simp only [MOp.run_cons, MOp.exec1, doubleHigh, doubleLow]
    simp only [markSaturated_step, seqR, qArithmetic_run sub rd _ _ _ hr _ hq]
    rw [setQSticky]
    cases sub <;> simp [exactArith, d, hhi, hlo]
  · have hq : exactArith sub ((readReg rm).eval (view s))
          ((VExp.bin .add (readReg rn) (readReg rn)).eval (view s)) =
        exactArith sub (s.reg rm) (BitVec.ofInt 32 d) := by
      simp only [VExp.eval, evalReadReg, BinOp.eval, doubleWord, d]
    simp only [MOp.run_cons, MOp.exec1, doubleHigh, doubleLow]
    simp only [seqR, qArithmetic_run sub rd _ _ _ hr _ hq]
    cases sub <;> simp [exactArith, d, hhi, hlo]

def saturatingAddSub (sub dbl : Bool) (rd rm rn : Reg4) : List Op :=
  withIT false 4
    ([.guard (if rd = NoCompiler.ISA.Armv7EM.Reg4.pc then .not .tt else .tt)] ++
      qBody sub dbl rd rm rn ++ fallthrough 4)

theorem saturatingAddSub_run (prof : Profile) (sub dbl : Bool) (rd rm rn : Reg4)
    (s : State) (hp : prof.dsp = true) :
    MOp.run sem (saturatingAddSub sub dbl rd rm rn) (view s) =
      ((exec prof (.qaddsub sub dbl rd rm rn) s).elim .fault (fun t => .ok (view t)), []) := by
  rw [saturatingAddSub, withIT_linear_run]
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true
  · simp [hs, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, hp, itIllegal, Instr.isBranch, Instr.width]
  by_cases hr : rd = NoCompiler.ISA.Armv7EM.Reg4.pc
  · simp [hs, hr, MOp.run_cons, MOp.exec1, MOp.step, CExp.eval, seqR, exec,
      Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, hp, itIllegal, Instr.isBranch, spWriteGuard]
  have hguard : MOp.exec1 sem (view s) (.guard .tt) = (.ok (view s), []) := rfl
  have hseq (m : MState 32 Reg Aux) (k : MState 32 Reg Aux → Out 32 Reg Aux × List (Ev 32)) :
      seqR (.ok m, []) k = k m := by simp [seqR]
  have hscratch (t : State) : (view t).setReg none 0 = view t := by
    simp [MState.setReg, view]
    funext r
    cases r <;> simp
  simp only [hs, hr, ↓reduceIte, Bool.false_eq_true, List.cons_append, List.nil_append,
    MOp.run_cons, hguard, hseq]
  rw [MOp.run_append, qBody_run sub dbl rd rm rn s hr, hseq, ← hscratch, finishData]
  simp [exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, hp, itIllegal, Instr.isBranch,
    spWriteGuard, Instr.width, hs, hr, State.setReg, setQ_eq]

private def laneArith (sub : Bool) (rn rm : Reg4) (shift : Word32) : VExp 32 Reg :=
  .zext 16 (.bin (if sub then .sub else .add)
    (.bin .lshr (readReg rn) (.lit shift)) (.bin .lshr (readReg rm) (.lit shift)))

private theorem laneArith_eval (s : State) (sub : Bool) (rn rm : Reg4) (shift : Word32) :
    (laneArith sub rn rm shift).eval (view s) =
      ((if sub then
          (s.reg rn).extractLsb' shift.toNat 16 - (s.reg rm).extractLsb' shift.toNat 16
        else
          (s.reg rn).extractLsb' shift.toNat 16 + (s.reg rm).extractLsb' shift.toNat 16)).setWidth 32 := by
  cases sub <;>
    simp only [laneArith, VExp.eval, BinOp.eval, Bool.false_eq_true, ite_false, ite_true,
      evalReadReg, Logic.setWidth_sub (by decide : 16 ≤ 32),
      BitVec.setWidth_add _ _ (by decide : 16 ≤ 32),
      ← BitVec.setWidth_ushiftRight_eq_extractLsb]

private def parallelAddExpr (sub : Bool) (rn rm : Reg4) : VExp 32 Reg :=
  .bin .or (.bin .shl (laneArith sub rn rm 16) (.lit 16)) (laneArith sub rn rm 0)

def parallelAdd (sub : Bool) (rd rn rm : Reg4) : List Op :=
  writeValue rd (parallelAddExpr sub rn rm) false false none 4

private theorem parallelAdd_eval (s : State) (sub : Bool) (rn rm : Reg4) :
    (parallelAddExpr sub rn rm).eval (view s) =
      parallelAdd16 (s.reg rn) (s.reg rm) sub := by
  have zero : (0 : Word32).toNat = 0 := rfl
  have sixteen : (16 : Word32).toNat = 16 := rfl
  simp only [parallelAddExpr, VExp.eval, BinOp.eval, laneArith_eval, zero, sixteen, parallelAdd16]
  rw [← BitVec.setWidth_append_eq_shiftLeft_setWidth_or, BitVec.setWidth_eq]

theorem parallelAdd_run (prof : Profile) (signed : Bool) (sub : Bool) (rd rn rm : Reg4) (s : State) (hp : prof.dsp = true) :
    MOp.run sem (parallelAdd sub rd rn rm) (view s) =
      ((exec prof (.padd16 signed sub rd rn rm) s).elim .fault (fun t => .ok (view t)), []) := by
  rw [parallelAdd, writeValue_run, parallelAdd_eval]
  by_cases hr : rd = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [moveResult, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, hr, hs, hp]

/-! SXTAB/SXTAH/UXTAB/UXTAH, SXT(A)B16/UXT(A)B16 and PKHBT/PKHTB (DSP extension). -/

private def extendAddExpr (signed half : Bool) (rn rm : Reg4) (rot : Nat) : VExp 32 Reg :=
  .bin .add (readReg rn) (extendExpr signed half rm rot)

def extendAddData (signed half : Bool) (rd rn rm : Reg4) (rot : Nat) : List Op :=
  writeValue rd (extendAddExpr signed half rn rm rot) false false none 4

theorem extendAddData_run (prof : Profile) (signed half : Bool) (rd rn rm : Reg4) (rot : Nat)
    (s : State) (hp : prof.dsp = true) :
    MOp.run sem (extendAddData signed half rd rn rm rot) (view s) =
      ((exec prof (.extendAdd signed half rd rn rm rot) s).elim .fault (fun t => .ok (view t)), []) := by
  have he : (extendAddExpr signed half rn rm rot).eval (view s) =
      s.reg rn + extendWord (s.reg rm) signed half rot s.flagC := by
    simp only [extendAddExpr, VExp.eval, BinOp.eval, evalReadReg, extendExpr_eval]
  rw [extendAddData, writeValue_run, he]
  by_cases hr : rd = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [moveResult, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, hr, hs, hp]

private def extendByteExpr (signed : Bool) (x : VExp 32 Reg) : VExp 32 Reg :=
  if signed then .sext 8 x else .zext 8 x

private theorem extendByteExpr_eval (signed : Bool) (x : VExp 32 Reg) (s : State) :
    (extendByteExpr signed x).eval (view s) = extendByte signed (x.eval (view s)) := by
  cases signed <;> rfl

private def extend16Expr (signed : Bool) (rn rm : Reg4) (rot : Nat) : VExp 32 Reg :=
  let n : VExp 32 Reg := if rn = NoCompiler.ISA.Armv7EM.Reg4.pc then .lit 0 else readReg rn
  let r := (shiftImmediate (readReg rm) .ror rot).1
  .bin .or
    (.bin .shl (.zext 16 (.bin .add (.bin .lshr n (.lit 16))
      (extendByteExpr signed (.bin .lshr r (.lit 16))))) (.lit 16))
    (.zext 16 (.bin .add n (extendByteExpr signed r)))

private theorem extend16Expr_eval (signed : Bool) (rn rm : Reg4) (rot : Nat) (s : State) :
    (extend16Expr signed rn rm rot).eval (view s) =
      extendAdd16Word (if rn == NoCompiler.ISA.Armv7EM.Reg4.pc then 0#32 else s.reg rn)
        (s.reg rm) signed rot s.flagC := by
  have hrot := congrArg Prod.fst (shiftImmediate_sound (view s) (readReg rm) .ror rot)
  change (shiftImmediate (readReg rm) .ror rot).1.eval (view s) =
    (shiftC ((readReg rm).eval (view s)) .ror rot s.flagC).1 at hrot
  rw [evalReadReg] at hrot
  have sixteen : (16 : Word32).toNat = 16 := rfl
  by_cases hn : rn = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
    simp only [extend16Expr, extendAdd16Word, VExp.eval, BinOp.eval, extendByteExpr_eval, hrot,
      evalReadReg, sixteen, hn, if_true, if_false, beq_self_eq_true, beq_iff_eq]
  all_goals rfl

def extend16Data (signed : Bool) (rd rn rm : Reg4) (rot : Nat) : List Op :=
  writeValue rd (extend16Expr signed rn rm rot) false false none 4

theorem extend16Data_run (prof : Profile) (signed : Bool) (rd rn rm : Reg4) (rot : Nat)
    (s : State) (hp : prof.dsp = true) :
    MOp.run sem (extend16Data signed rd rn rm rot) (view s) =
      ((exec prof (.extend16 signed rd rn rm rot) s).elim .fault (fun t => .ok (view t)), []) := by
  rw [extend16Data, writeValue_run, extend16Expr_eval]
  by_cases hr : rd = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [moveResult, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, hr, hs, hp]

private def packExpr (tb : Bool) (rn rm : Reg4) (amt : Nat) : VExp 32 Reg :=
  if tb then
    .bin .or (.bin .and (readReg rn) (.lit 0xFFFF0000#32))
      (.bin .and (shiftImmediate (readReg rm) .asr amt).1 (.lit 0xFFFF#32))
  else
    .bin .or (.bin .and (shiftImmediate (readReg rm) .lsl amt).1 (.lit 0xFFFF0000#32))
      (.bin .and (readReg rn) (.lit 0xFFFF#32))

private theorem packExpr_eval (tb : Bool) (rn rm : Reg4) (amt : Nat) (s : State) :
    (packExpr tb rn rm amt).eval (view s) = packHalfWord (s.reg rn) (s.reg rm) tb amt s.flagC := by
  have hasr := congrArg Prod.fst (shiftImmediate_sound (view s) (readReg rm) .asr amt)
  have hlsl := congrArg Prod.fst (shiftImmediate_sound (view s) (readReg rm) .lsl amt)
  change (shiftImmediate (readReg rm) .asr amt).1.eval (view s) =
    (shiftC ((readReg rm).eval (view s)) .asr amt s.flagC).1 at hasr
  change (shiftImmediate (readReg rm) .lsl amt).1.eval (view s) =
    (shiftC ((readReg rm).eval (view s)) .lsl amt s.flagC).1 at hlsl
  rw [evalReadReg] at hasr hlsl
  cases tb <;> simp only [packExpr, packHalfWord, VExp.eval, BinOp.eval, evalReadReg, hasr, hlsl,
    if_true, if_false, Bool.false_eq_true]

def packData (tb : Bool) (rd rn rm : Reg4) (amt : Nat) : List Op :=
  writeValue rd (packExpr tb rn rm amt) false false none 4

theorem packData_run (prof : Profile) (tb : Bool) (rd rn rm : Reg4) (amt : Nat)
    (s : State) (hp : prof.dsp = true) :
    MOp.run sem (packData tb rd rn rm amt) (view s) =
      ((exec prof (.pkh tb rd rn rm amt) s).elim .fault (fun t => .ok (view t)), []) := by
  rw [packData, writeValue_run, packExpr_eval]
  by_cases hr : rd = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [moveResult, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, hr, hs, hp]

private def wideMultiplyData (signed accumulate : Bool) (args : List Word32) (flags : Flags) :
    List Word32 × Flags := (wideMultiplyWords signed accumulate args, flags)

def multiplyWide (signed : Bool) (rdLo rdHi rn rm : Reg4) : List Op :=
  dataWriteWith (rdLo == rdHi) [rdLo, rdHi] [rn, rm] (.wideMultiply signed false) 4

def multiplyWideAccumulate (signed : Bool) (rdLo rdHi rn rm : Reg4) : List Op :=
  dataWriteWith (rdLo == rdHi) [rdLo, rdHi] [rn, rm, rdLo, rdHi] (.wideMultiply signed true) 4

theorem umull_run (prof : Profile) (rdLo rdHi rn rm : Reg4) (s : State) :
    MOp.run sem (multiplyWide false rdLo rdHi rn rm) (view s) =
      ((exec prof (.umull rdLo rdHi rn rm) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold multiplyWide
  rw [dataWriteWith_run (operation := wideMultiplyData false false)
    (hsem := by intro args flags aux; cases flags; rfl)]
  by_cases hlo : rdLo = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases hhi : rdHi = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases heq : rdLo = rdHi <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [dataResult, assignWords, installFlags, preserveNZCV, view, wideMultiplyData, wideMultiplyWords, splitWideWord, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg, eq_comm (a := NoCompiler.ISA.Armv7EM.Reg4.pc), hlo, hhi, heq, hs]

theorem smull_run (prof : Profile) (rdLo rdHi rn rm : Reg4) (s : State) :
    MOp.run sem (multiplyWide true rdLo rdHi rn rm) (view s) =
      ((exec prof (.smull rdLo rdHi rn rm) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold multiplyWide
  rw [dataWriteWith_run (operation := wideMultiplyData true false)
    (hsem := by intro args flags aux; cases flags; rfl)]
  by_cases hlo : rdLo = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases hhi : rdHi = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases heq : rdLo = rdHi <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [dataResult, assignWords, installFlags, preserveNZCV, view, wideMultiplyData, wideMultiplyWords, splitWideWord, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg, eq_comm (a := NoCompiler.ISA.Armv7EM.Reg4.pc), hlo, hhi, heq, hs]

theorem umlal_run (prof : Profile) (rdLo rdHi rn rm : Reg4) (s : State) :
    MOp.run sem (multiplyWideAccumulate false rdLo rdHi rn rm) (view s) =
      ((exec prof (.umlal rdLo rdHi rn rm) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold multiplyWideAccumulate
  rw [dataWriteWith_run (operation := wideMultiplyData false true)
    (hsem := by intro args flags aux; cases flags; rfl)]
  by_cases hlo : rdLo = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases hhi : rdHi = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases heq : rdLo = rdHi <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [dataResult, assignWords, installFlags, preserveNZCV, view, wideMultiplyData, wideMultiplyWords, splitWideWord, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg, eq_comm (a := NoCompiler.ISA.Armv7EM.Reg4.pc), hlo, hhi, heq, hs]

theorem smlal_run (prof : Profile) (rdLo rdHi rn rm : Reg4) (s : State) :
    MOp.run sem (multiplyWideAccumulate true rdLo rdHi rn rm) (view s) =
      ((exec prof (.smlal rdLo rdHi rn rm) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold multiplyWideAccumulate
  rw [dataWriteWith_run (operation := wideMultiplyData true true)
    (hsem := by intro args flags aux; cases flags; rfl)]
  by_cases hlo : rdLo = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases hhi : rdHi = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases heq : rdLo = rdHi <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [dataResult, assignWords, installFlags, preserveNZCV, view, wideMultiplyData, wideMultiplyWords, splitWideWord, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg, eq_comm (a := NoCompiler.ISA.Armv7EM.Reg4.pc), hlo, hhi, heq, hs]

private def wideHalfMultiplyData (nTop mTop : Bool) (args : List Word32) (flags : Flags) :
    List Word32 × Flags := (wideHalfMultiplyWords nTop mTop args, flags)

private def wideDualMultiplyData (swap : Bool) (args : List Word32) (flags : Flags) :
    List Word32 × Flags := (wideDualMultiplyWords swap args, flags)

def multiplyHalfWideAccumulate (rdLo rdHi rn rm : Reg4) (nTop mTop : Bool) : List Op :=
  dataWriteWith (rdLo == rdHi) [rdLo, rdHi] [rn, rm, rdLo, rdHi] (.wideHalfMultiply nTop mTop) 4

def multiplyDualWideAccumulate (rdLo rdHi rn rm : Reg4) (swap : Bool) : List Op :=
  dataWriteWith (rdLo == rdHi) [rdLo, rdHi] [rn, rm, rdLo, rdHi] (.wideDualMultiply swap) 4

theorem smlalxy_run (prof : Profile) (rdLo rdHi rn rm : Reg4) (nTop mTop : Bool) (s : State)
    (hp : prof.dsp = true) :
    MOp.run sem (multiplyHalfWideAccumulate rdLo rdHi rn rm nTop mTop) (view s) =
      ((exec prof (.smlalxy rdLo rdHi rn rm nTop mTop) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold multiplyHalfWideAccumulate
  rw [dataWriteWith_run (operation := wideHalfMultiplyData nTop mTop)
    (hsem := by intro args flags aux; cases flags; rfl)]
  by_cases hlo : rdLo = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases hhi : rdHi = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases heq : rdLo = rdHi <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [dataResult, assignWords, installFlags, preserveNZCV, view, wideHalfMultiplyData,
    wideHalfMultiplyWords, splitWideWord, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, hp,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg, eq_comm (a := NoCompiler.ISA.Armv7EM.Reg4.pc), hlo, hhi, heq, hs]

theorem smlald_run (prof : Profile) (rdLo rdHi rn rm : Reg4) (swap : Bool) (s : State)
    (hp : prof.dsp = true) :
    MOp.run sem (multiplyDualWideAccumulate rdLo rdHi rn rm swap) (view s) =
      ((exec prof (.smlald rdLo rdHi rn rm swap) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold multiplyDualWideAccumulate
  rw [dataWriteWith_run (operation := wideDualMultiplyData swap)
    (hsem := by intro args flags aux; cases flags; rfl)]
  by_cases hlo : rdLo = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases hhi : rdHi = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases heq : rdLo = rdHi <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [dataResult, assignWords, installFlags, preserveNZCV, view, wideDualMultiplyData,
    wideDualMultiplyWords, splitWideWord, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, hp,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg, eq_comm (a := NoCompiler.ISA.Armv7EM.Reg4.pc), hlo, hhi, heq, hs]

private def umaalData (args : List Word32) (flags : Flags) : List Word32 × Flags :=
  ((match args with
    | [x, y, lo, hi] => splitWideWord (umaalWide x y lo hi)
    | _ => []), flags)

def multiplyDoubleAccumulate (rdLo rdHi rn rm : Reg4) : List Op :=
  dataWriteWith (rdLo == rdHi) [rdLo, rdHi] [rn, rm, rdLo, rdHi] (.data umaalData) 4

theorem umaal_run (prof : Profile) (rdLo rdHi rn rm : Reg4) (s : State)
    (hp : prof.dsp = true) :
    MOp.run sem (multiplyDoubleAccumulate rdLo rdHi rn rm) (view s) =
      ((exec prof (.umaal rdLo rdHi rn rm) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold multiplyDoubleAccumulate
  rw [dataWriteWith_run (operation := umaalData)
    (hsem := by intro args flags aux; cases flags; rfl)]
  by_cases hlo : rdLo = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases hhi : rdHi = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases heq : rdLo = rdHi <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [dataResult, assignWords, installFlags, preserveNZCV, view, umaalData,
    splitWideWord, exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, hp,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg, eq_comm (a := NoCompiler.ISA.Armv7EM.Reg4.pc), hlo, hhi, heq, hs]

private def smmulData (acc sub round : Bool) (args : List Word32) (flags : Flags) :
    List Word32 × Flags :=
  ((match args with
    | x :: y :: rest => [smmulTop x y (if acc then rest.head? else none) sub round]
    | _ => []), flags)

def multiplyMostSignificant (rd rn rm ra : Reg4) (sub round : Bool) : List Op :=
  dataWriteWith false [rd] [rn, rm, ra] (.data (smmulData (ra != NoCompiler.ISA.Armv7EM.Reg4.pc) sub round)) 4

theorem smmul_run (prof : Profile) (rd rn rm ra : Reg4) (sub round : Bool) (s : State)
    (hp : prof.dsp = true) :
    MOp.run sem (multiplyMostSignificant rd rn rm ra sub round) (view s) =
      ((exec prof (.smmul rd rn rm ra sub round) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold multiplyMostSignificant
  rw [dataWriteWith_run (operation := smmulData (ra != NoCompiler.ISA.Armv7EM.Reg4.pc) sub round)
    (hsem := by intro args flags aux; cases flags; rfl)]
  by_cases hr : rd = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases ha : ra = NoCompiler.ISA.Armv7EM.Reg4.pc <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [dataResult, assignWords, installFlags, preserveNZCV, view, smmulData,
    exec, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, hp,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg, eq_comm (a := NoCompiler.ISA.Armv7EM.Reg4.pc), hr, ha, hs]

end NoCompiler.ISA.Armv7EM.Lowering
