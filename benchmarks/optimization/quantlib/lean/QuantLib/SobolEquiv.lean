import NoCompiler.ISA.AArch64.Model.Machine
import NoCompiler.ISA.AArch64.Rel.Spec
import NoCompiler.Core.RelComposition
import QuantLib.Code
import QuantLib.Steps
import Std.Tactic.BVDecide

/-!
# Standard NoCompiler Equivalence Proof: `SobolRsg::nextInt32Sequence`

Proves bit-exact equivalence directly on **NoCompiler's standard `NoCompiler.ISA.AArch64.Step`**
between the actual ELF code slices `QuantLib.Code.sobolOrigCode` and `QuantLib.Code.sobolOptCode`
(`0x9fe69c..0x9fe7a4` in `libQuantLib.so.1.45.0`), producing all four standard NoCompiler
theorems:
- `sobol_relSim` (`NoCompiler.Core.RelSim`)
- `sobol_regionRefines` (`NoCompiler.Core.RegionRefines`)
- `sobol_partialEquiv` (`NoCompiler.Core.PartialEquiv` with `NoCompiler.ISA.AArch64.Rel.Obs.Eq`)
- `sobol_condTotalRefine` (`NoCompiler.Core.CondTotalRefine`)

Observable postcondition at `0x9fe7a4`: `obs.Eq` (`⟨[9], 0⟩`, i.e., `pc`, `status`, `x9`,
all AAPCS64 callee-saved registers `x19..x29, sp`, and EVERY byte of memory), plus exact
preservation of `vregs`, `pstate`, `fpsr`, and all other GPRs except dead scratch `x8`, `x10`.
-/
namespace QuantLib.SobolEquiv

open NoCompiler NoCompiler.Core NoCompiler.ISA.AArch64 Arm64
open QuantLib.Code QuantLib.Steps

abbrev W := Word

/-- Original Sobol bit-search domain: `0x9fe69c..0x9fe6a8` and `0x9fe790..0x9fe7a4`. -/
def DL : Dom := [(0x9fe69c#64, 12), (0x9fe790#64, 20)]
/-- Patched Sobol domain: `0x9fe69c..0x9fe6a8` and `0x9fe7a0..0x9fe7a4`. -/
def DR : Dom := [(0x9fe69c#64, 12), (0x9fe7a0#64, 4)]

abbrev SL : State → State → Prop := NoCompiler.ISA.AArch64.Step sobolOrigCode Perm.top
abbrev SR : State → State → Prop := NoCompiler.ISA.AArch64.Step sobolOptCode Perm.top

/-- Standard NoCompiler observation: `x9` + callee-saved GPRs + `sp` + all memory (zone = 0). -/
def obs : NoCompiler.ISA.AArch64.Rel.Obs := ⟨[9], 0⟩

/-- Full exact observation at `0x9fe7a4` (stronger than `obs.Eq`: also keeps `vregs`, `pstate`, `fpsr`,
    and every GPR except `x8`, `x10`). -/
def FullObs (s0 l r : State) : Prop :=
  obs.Eq s0 l r ∧
  l.sp = r.sp ∧
  l.mem = r.mem ∧
  l.vregs = r.vregs ∧
  l.pstate = r.pstate ∧
  l.fpsr = r.fpsr ∧
  ∀ i : BitVec 5, i ≠ 8#5 → i ≠ 10#5 → l.regs.read i = r.regs.read i

/-! ## Pure Bit-Level Specification of `clz (rbit (~x))` = Trailing Ones -/

private theorem forIn_rev_bit {n : Nat} (v : BitVec n) (L : List Nat) (hL : ∀ a ∈ L, a < n)
    (acc : BitVec n) (p : Nat) (hp : p < n) :
    (Id.run (forIn L acc fun i r =>
      if v.getLsbD i = true then pure (ForInStep.yield (r ||| BitVec.ofNat n 1 <<< (n - 1 - i)))
      else pure (ForInStep.yield r))).getLsbD (n - 1 - p) =
      (acc.getLsbD (n - 1 - p) || (L.any (fun i => i == p) && v.getLsbD p)) := by
  induction L generalizing acc with
  | nil => simp
  | cons a rest ih =>
    have ha : a < n := hL a (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x < n := fun x hx => hL x (List.mem_cons_of_mem a hx)
    simp only [List.forIn_cons, List.any_cons]
    cases hva : v.getLsbD a <;> simp only [Bool.false_eq_true, ↓reduceIte, Id.run_bind, Id.run_pure]
    · rw [ih hrest]
      cases hEq : (a == p)
      · cases acc.getLsbD (n - 1 - p) <;> cases v.getLsbD p <;> cases (rest.any fun i => i == p) <;> rfl
      · have heq : a = p := by simpa using hEq
        subst heq; simp [hva]
    · rw [ih hrest]
      have hbit : (acc ||| BitVec.ofNat n 1 <<< (n - 1 - a)).getLsbD (n - 1 - p) =
          (acc.getLsbD (n - 1 - p) || (a == p)) := by
        cases hEq : (a == p)
        · have hne : a ≠ p := by simpa using hEq
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, Bool.or_false]
          have hlt : n - 1 - p < n := by omega
          by_cases hle : n - 1 - a ≤ n - 1 - p
          · have hnz : n - 1 - p - (n - 1 - a) ≠ 0 := by omega
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hnz
            simp [hlt, hm]
          · simp [hlt, hle]
        · have heq : a = p := by simpa using hEq
          subst heq
          have hlt : n - 1 - a < n := by omega
          simp [hlt]
      rw [hbit]
      cases hEq : (a == p)
      · cases acc.getLsbD (n - 1 - p) <;> cases v.getLsbD p <;> cases (rest.any fun i => i == p) <;> rfl
      · have heq : a = p := by simpa using hEq
        subst heq; simp [hva]

private theorem any_range'_eq (s m p : Nat) :
    ((List.range' s m 1).any fun i => i == p) = decide (s ≤ p ∧ p < s + m) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [List.range'_succ, List.any_cons, ih]
    by_cases h1 : s = p
    · subst h1; simp
    · have hbeq : (s == p) = false := by simp [h1]
      rw [hbeq, Bool.false_or]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega

private theorem reverseBits_getLsbD {n : Nat} (v : BitVec n) (j : Nat) (hj : j < n) :
    (reverseBits v).getLsbD (n - 1 - j) = v.getLsbD j := by
  unfold reverseBits
  simp only [Id.run_pure, Id.run_bind,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel]
  have hmem : ∀ a ∈ List.range' 0 n 1, a < n := by
    intro a ha; rw [List.mem_range'] at ha; omega
  have h := forIn_rev_bit v (List.range' 0 n 1) hmem 0#n j hj
  rw [any_range'_eq] at h
  simpa [hj] using h

def trailingOnesFrom (x : BitVec 32) : Nat → Nat → Nat
  | 0, j => j
  | k + 1, j => if x.getLsbD j then trailingOnesFrom x k (j + 1) else j

private theorem clz_loop_eq_trailingOnes (x : BitVec 32) :
    ∀ k : Nat, k ≤ 32 →
      countLeadingZeros.loop (reverseBits (~~~x)) k = trailingOnesFrom x k (32 - k) := by
  intro k hk
  induction k with
  | zero => simp [countLeadingZeros.loop, trailingOnesFrom]
  | succ k ih =>
    unfold countLeadingZeros.loop trailingOnesFrom
    have hlt : 31 - k < 32 := by omega
    have hidx : 31 - (31 - k) = k := by omega
    have hrev := reverseBits_getLsbD (~~~x) (31 - k) hlt
    rw [hidx] at hrev
    rw [hrev]
    have hnot : (~~~x).getLsbD (31 - k) = !(x.getLsbD (31 - k)) := by simp [hlt]
    rw [hnot]
    have hsub : 32 - (k + 1) = 31 - k := by omega
    rw [hsub]
    cases hx : x.getLsbD (31 - k)
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hsub2 : 31 - k + 1 = 32 - k := by omega
      rw [hsub2]
      exact ih (by omega)

theorem clz_rbit_not_eq (x : BitVec 32) :
    countLeadingZeros (reverseBits (~~~x)) = trailingOnesFrom x 32 0 :=
  clz_loop_eq_trailingOnes x 32 (Nat.le_refl 32)

private theorem trailingOnesFrom_le (x : BitVec 32) :
    ∀ (k j : Nat), trailingOnesFrom x k j ≤ j + k := by
  intro k
  induction k with
  | zero => intro j; simp [trailingOnesFrom]
  | succ k ih =>
    intro j; unfold trailingOnesFrom
    cases x.getLsbD j
    · simp
    · simp only [↓reduceIte]; have := ih (j + 1); omega

/-! ## Kernel-Checked Instruction Fetch & `NoCompiler.ISA.AArch64.Step` Lemmas -/

private theorem iL_c48 : instrAt sobolOrigCode 0x9fe69c#64 = some (.tbz .W32 true (.gpr 8#5) 0 0xf4#64) := by rfl
private theorem iL_c4c : instrAt sobolOrigCode 0x9fe6a0#64 = some (.logicalShift .W64 .ORR (.gpr 9#5) .xzr .xzr .LSL 0) := by rfl
private theorem iL_c50 : instrAt sobolOrigCode 0x9fe6a4#64 = some (.b 0x100#64) := by rfl
private theorem iL_d3c : instrAt sobolOrigCode 0x9fe790#64 = some (.logicalShift .W32 .ORR (.gpr 9#5) .xzr .xzr .LSL 0) := by rfl
private theorem iL_d40 : instrAt sobolOrigCode 0x9fe794#64 = some (.logicalShift .W32 .ORR (.gpr 10#5) .xzr (.gpr 8#5) .LSL 0) := by rfl
private theorem iL_d44 : instrAt sobolOrigCode 0x9fe798#64 = some (.bitfield .W32 .UBFM (.gpr 8#5) (.gpr 8#5) 1 31) := by rfl
private theorem iL_d48 : instrAt sobolOrigCode 0x9fe79c#64 = some (.addSubImm .W32 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false) := by rfl
private theorem iL_d4c : instrAt sobolOrigCode 0x9fe7a0#64 = some (.tbz .W32 true (.gpr 10#5) 1 (-12#64)) := by rfl

private theorem iR_c48 : instrAt sobolOptCode 0x9fe69c#64 = some (.logicalShift .W32 .ORN (.gpr 9#5) .xzr (.gpr 8#5) .LSL 0) := by rfl
private theorem iR_c4c : instrAt sobolOptCode 0x9fe6a0#64 = some (.dataProc1 .W32 .RBIT (.gpr 9#5) (.gpr 9#5)) := by rfl
private theorem iR_c50 : instrAt sobolOptCode 0x9fe6a4#64 = some (.b 0xfc#64) := by rfl
private theorem iR_d4c : instrAt sobolOptCode 0x9fe7a0#64 = some (.dataProc1 .W32 .CLZ (.gpr 9#5) (.gpr 9#5)) := by rfl

private theorem step_det_instr {c : Code} {s t : State} {i : Instr}
    (hi : instrAt c s.pc = some i) (hnsvc : i ≠ .system false 0#16)
    (hst : NoCompiler.ISA.AArch64.Step c Perm.top s t) : t = NoCompiler.ISA.AArch64.exec i s := by
  cases hst with
  | exec _ hi' _ _ => rw [hi] at hi'; cases hi'; rfl
  | ext _ he _ _ => rw [extAt_none_of_instrAt hi] at he; cases he
  | svc _ hi' _ _ => rw [hi] at hi'; cases hi'; exact absurd rfl hnsvc

private theorem step_pure {c : Code} {s : State} {i : Instr}
    (hrun : s.status = .Running) (hi : instrAt c s.pc = some i)
    (hpure : access i s = .pure) (hrun' : (NoCompiler.ISA.AArch64.exec i s).status = .Running) :
    NoCompiler.ISA.AArch64.Step c Perm.top s (NoCompiler.ISA.AArch64.exec i s) :=
  .exec hrun hi (by simp [InstrOk, hpure]) hrun'

private theorem trunc_zext32 (x : BitVec 32) : (BitVec.zeroExtend 64 x).truncate 32 = x := by bv_decide

private theorem exec_mvn (s : State) :
    NoCompiler.ISA.AArch64.exec (.logicalShift .W32 .ORN (.gpr 9#5) .xzr (.gpr 8#5) .LSL 0) s =
      { s with pc := s.pc + 4#64, regs := s.regs.write 9#5 (BitVec.zeroExtend 64 (~~~(s.regs.read 8#5).truncate 32)) } := by
  simp (config := { decide := true }) only [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execLogicalShift, evalLogical,
    shiftVal, shift32, State.advancePC, State.readReg, State.readReg32, State.readReg64,
    State.writeReg, State.writeReg64, RegFile.read, RegFile.write, ↓reduceIte]
  have hv : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        ~~~BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (s.regs.regs 8#5))) <<< (0 % 32)))))) =
      BitVec.zeroExtend 64 (~~~BitVec.truncate 32 (s.regs.regs 8#5)) := by bv_decide
  rw [hv]

private theorem exec_rbit (s : State) :
    NoCompiler.ISA.AArch64.exec (.dataProc1 .W32 .RBIT (.gpr 9#5) (.gpr 9#5)) s =
      { s with pc := s.pc + 4#64, regs := s.regs.write 9#5 (BitVec.zeroExtend 64 (reverseBits ((s.regs.read 9#5).truncate 32))) } := by
  simp (config := { decide := true }) only [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execDataProc1,
    State.advancePC, State.readReg, State.readReg32, State.readReg64,
    State.writeReg, State.writeReg64, RegFile.read, RegFile.write, trunc_zext32, ↓reduceIte]

private theorem exec_clz (s : State) :
    NoCompiler.ISA.AArch64.exec (.dataProc1 .W32 .CLZ (.gpr 9#5) (.gpr 9#5)) s =
      { s with
        pc := s.pc + 4#64
        regs := s.regs.write 9#5 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (countLeadingZeros ((s.regs.read 9#5).truncate 32))))) } := by
  simp (config := { decide := true }) only [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execDataProc1,
    State.advancePC, State.readReg, State.readReg32, State.readReg64,
    State.writeReg, State.writeReg64, RegFile.read, RegFile.write, trunc_zext32, ↓reduceIte]

private theorem exec_mov10 (s : State) :
    NoCompiler.ISA.AArch64.exec (.logicalShift .W32 .ORR (.gpr 10#5) .xzr (.gpr 8#5) .LSL 0) s =
      { s with pc := s.pc + 4#64, regs := s.regs.write 10#5 (BitVec.zeroExtend 64 ((s.regs.read 8#5).truncate 32)) } := by
  simp (config := { decide := true }) only [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execLogicalShift, evalLogical,
    shiftVal, shift32, State.advancePC, State.readReg, State.readReg32, State.readReg64,
    State.writeReg, State.writeReg64, RegFile.read, RegFile.write, ↓reduceIte]
  have hv : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (s.regs.regs 8#5))) <<< (0 % 32)))))) =
      BitVec.zeroExtend 64 (BitVec.truncate 32 (s.regs.regs 8#5)) := by bv_decide
  rw [hv]

private theorem evalBitfield_lsr1 (d x : BitVec 32) :
    BitVec.truncate 32 (evalBitfield .W32 .UBFM (BitVec.zeroExtend 64 d) (BitVec.zeroExtend 64 x) 1 31) =
      x >>> 1 := by
  simp only [evalBitfield, show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide,
    show (BitfieldOp.UBFM == BitfieldOp.SBFM) = false by decide,
    show (1 : Nat) ≤ 31 by decide, ↓reduceIte]
  bv_decide

private theorem exec_lsr8 (s : State) :
    NoCompiler.ISA.AArch64.exec (.bitfield .W32 .UBFM (.gpr 8#5) (.gpr 8#5) 1 31) s =
      { s with pc := s.pc + 4#64, regs := s.regs.write 8#5 (BitVec.zeroExtend 64 (((s.regs.read 8#5).truncate 32) >>> 1)) } := by
  simp (config := { decide := true }) only [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execBitfield,
    State.advancePC, State.readReg, State.readReg32, State.readReg64,
    State.writeReg, State.writeReg64, RegFile.read, RegFile.write, ↓reduceIte]
  rw [evalBitfield_lsr1]

private theorem exec_add9 (s : State) :
    NoCompiler.ISA.AArch64.exec (.addSubImm .W32 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false) s =
      { s with pc := s.pc + 4#64, regs := s.regs.write 9#5 (BitVec.zeroExtend 64 ((s.regs.read 9#5).truncate 32 + 1#32)) } := by
  simp (config := { decide := true }) only [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execAddSubImm, evalAddSub,
    AddWithCarry32, State.advancePC, State.readReg, State.readReg32, State.readReg64,
    State.writeReg, State.writeReg64, RegFile.read, RegFile.write, ↓reduceIte]
  have hv : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (0#33 + (BitVec.zeroExtend 33 (BitVec.truncate 32 (BitVec.zeroExtend 64 1#12)) +
        BitVec.zeroExtend 33 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (s.regs.regs 9#5))))))))) =
      BitVec.zeroExtend 64 (BitVec.truncate 32 (s.regs.regs 9#5) + 1#32) := by bv_decide
  rw [hv]

private theorem exec_tbz_step {r : BitVec 5} (hr : r ≠ 31#5) (bit : Nat) (d : W) (s : State) :
    NoCompiler.ISA.AArch64.exec (.tbz .W32 true (.gpr r) bit d) s =
      { s with pc := if (s.regs.read r).getLsbD bit then s.pc + d else s.pc + 4#64 } := by
  simp only [NoCompiler.ISA.AArch64.exec, execInstWithSvc, State.readReg64, State.setPC, State.advancePC]
  cases h : (s.regs.read r).getLsbD bit <;> simp [hr, h]

private theorem exec_movz64 (s : State) :
    NoCompiler.ISA.AArch64.exec (.logicalShift .W64 .ORR (.gpr 9#5) .xzr .xzr .LSL 0) s =
      { s with pc := s.pc + 4#64, regs := s.regs.write 9#5 0#64 } := by
  simp (config := { decide := true }) only [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execLogicalShift, evalLogical,
    shiftVal, shift64, State.advancePC, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, RegFile.write, ↓reduceIte]
  have h0 : (0#64 ||| 0#64 <<< (0 % 64)) = 0#64 := rfl
  rw [h0]

private theorem exec_movz32 (s : State) :
    NoCompiler.ISA.AArch64.exec (.logicalShift .W32 .ORR (.gpr 9#5) .xzr .xzr .LSL 0) s =
      { s with pc := s.pc + 4#64, regs := s.regs.write 9#5 0#64 } := by
  simp (config := { decide := true }) only [NoCompiler.ISA.AArch64.exec, execInstWithSvc, execLogicalShift, evalLogical,
    shiftVal, shift32, State.advancePC, State.readReg, State.readReg32, State.readReg64,
    State.writeReg, State.writeReg64, RegFile.write, ↓reduceIte]
  have h0 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)) <<< (0 % 32)))))) = 0#64 := rfl
  rw [h0]

private theorem reg_write_overwrite (rf : RegFile) (r : BitVec 5) (v1 v2 : W) :
    (rf.write r v1).write r v2 = rf.write r v2 := by
  apply RegFile.ext; funext i; by_cases h : i = r <;> simp [RegFile.write, h]

private theorem shiftRight_add (v : BitVec 32) (a b : Nat) :
    (v >>> a) >>> b = v >>> (a + b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp [BitVec.getLsbD_ushiftRight, Nat.add_comm, Nat.add_left_comm]

/-- Right side runs in 4 pure steps from `0x9fe69c` to `0x9fe7a4`. -/
theorem opt_run_with (S : State → State → Prop) (s : State)
    (pureStep : ∀ {u : State} {i : Instr}, u.mem = s.mem → u.status = .Running →
      instrAt sobolOptCode u.pc = some i → i ≠ .system false 0#16 → access i u = .pure →
      (NoCompiler.ISA.AArch64.exec i u).status = .Running → S u (NoCompiler.ISA.AArch64.exec i u))
    (hpc : s.pc = 0x9fe69c#64) (hrun : s.status = .Running) :
    Core.Run S (InD DR) s
      { s with
        pc := 0x9fe7a4#64
        regs := s.regs.write 9#5 (BitVec.ofNat 64 (trailingOnesFrom ((s.regs.read 8#5).truncate 32) 32 0)) } := by
  let x := (s.regs.read 8#5).truncate 32
  let s1 : State := { s with pc := 0x9fe6a0#64, regs := s.regs.write 9#5 (BitVec.zeroExtend 64 (~~~x)) }
  let s2 : State := { s with pc := 0x9fe6a4#64, regs := s.regs.write 9#5 (BitVec.zeroExtend 64 (reverseBits (~~~x))) }
  let s3 : State := { s with pc := 0x9fe7a0#64, regs := s.regs.write 9#5 (BitVec.zeroExtend 64 (reverseBits (~~~x))) }
  let s4 : State := { s with pc := 0x9fe7a4#64, regs := s.regs.write 9#5 (BitVec.ofNat 64 (trailingOnesFrom x 32 0)) }
  have st0 : S s s1 := by
    have := pureStep (u := s) rfl hrun (hpc ▸ iR_c48) (by decide) rfl (by rw [exec_mvn]; exact hrun)
    rw [exec_mvn, hpc] at this; exact this
  have st1 : S s1 s2 := by
    have := pureStep (u := s1) rfl hrun iR_c4c (by decide) rfl (by rw [exec_rbit]; exact hrun)
    rw [exec_rbit] at this
    simpa [s1, s2, read_write_eq, reg_write_overwrite, trunc_zext32] using this
  have st2 : S s2 s3 := by
    have := pureStep (u := s2) rfl hrun iR_c50 (by decide) rfl (by rw [exec_b]; exact hrun)
    rw [exec_b] at this
    exact this
  have st3 : S s3 s4 := by
    have := pureStep (u := s3) rfl hrun iR_d4c (by decide) rfl (by rw [exec_clz]; exact hrun)
    rw [exec_clz] at this
    have hclz : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (countLeadingZeros (reverseBits (~~~x))))) =
        BitVec.ofNat 64 (trailingOnesFrom x 32 0) := by
      rw [clz_rbit_not_eq]
      have hle := trailingOnesFrom_le x 32 0
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have hlt32 : trailingOnesFrom x 32 0 < 2 ^ 32 := by omega
      have hlt64 : trailingOnesFrom x 32 0 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt hlt64]
    simp only [s3, read_write_eq, reg_write_overwrite, trunc_zext32] at this
    rw [hclz] at this
    exact this
  exact .step ⟨hpc ▸ by decide, hrun⟩ st0
    (.step ⟨by dsimp only [s1]; decide, hrun⟩ st1
    (.step ⟨by dsimp only [s2]; decide, hrun⟩ st2
    (.step ⟨by dsimp only [s3]; decide, hrun⟩ st3
      (.done (fun h => absurd h.1 (by show ¬ DR.mem 0x9fe7a4#64; decide))))))

/-- Right side runs in 4 `SR` steps from `0x9fe69c` to `0x9fe7a4`. -/
theorem opt_run_exact (s : State) (hpc : s.pc = 0x9fe69c#64) (hrun : s.status = .Running) :
    Core.Run SR (InD DR) s
      { s with
        pc := 0x9fe7a4#64
        regs := s.regs.write 9#5 (BitVec.ofNat 64 (trailingOnesFrom ((s.regs.read 8#5).truncate 32) 32 0)) } :=
  opt_run_with SR s (fun _ live hi _ pure running => step_pure live hi pure running) hpc hrun

/-- Left loop induction on `Core.Run SL (InD DL)` from `0x9fe794` to `0x9fe7a4`. -/
private theorem orig_loop_run (x : BitVec 32) :
    ∀ (k j : Nat) (s f : State),
      k + j = 32 → j ≥ 1 →
      s.pc = 0x9fe794#64 → s.status = .Running →
      (s.regs.read 8#5).truncate 32 = x >>> (j - 1) →
      (s.regs.read 9#5).truncate 32 = BitVec.ofNat 32 (j - 1) →
      Core.Run SL (InD DL) s f →
      ∃ r8 r10, f = { s with
        pc := 0x9fe7a4#64
        regs := ((s.regs.write 10#5 r10).write 8#5 r8).write 9#5 (BitVec.ofNat 64 (trailingOnesFrom x k j)) } := by
  intro k
  induction k with
  | zero =>
    intro j s f hkj hj hpc hrun h8 h9 run
    have hj32 : j = 32 := by omega
    subst hj32
    -- Unfold 4 instructions of the loop body
    cases run with
    | done hout => exact absurd ⟨hpc ▸ by decide, hrun⟩ hout
    | step _ st0 r1 =>
      rw [step_det_instr (hpc ▸ iL_d40) (by decide) st0, exec_mov10, hpc] at r1
      cases r1 with
      | done hout => exact absurd ⟨by dsimp only; decide, hrun⟩ hout
      | step _ st1 r2 =>
        rw [step_det_instr iL_d44 (by decide) st1, exec_lsr8] at r2
        cases r2 with
        | done hout => exact absurd ⟨by dsimp only; decide, hrun⟩ hout
        | step _ st2 r3 =>
          rw [step_det_instr iL_d48 (by decide) st2, exec_add9] at r3
          cases r3 with
          | done hout => exact absurd ⟨by dsimp only; decide, hrun⟩ hout
          | step _ st3 r4 =>
            rw [step_det_instr iL_d4c (by decide) st3, exec_tbz_step (by decide)] at r4
            simp only [read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5),
              read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5),
              read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5),
              read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 9#5),
              read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 8#5),
              read_write_eq, h8, h9] at r4
            have hbit : (BitVec.zeroExtend 64 (x >>> 31)).getLsbD 1 = false := by bv_decide
            rw [hbit] at r4
            simp only [Bool.false_eq_true, ↓reduceIte] at r4
            cases r4 with
            | step hin _ _ => exact absurd hin.1 (by dsimp only; decide)
            | done _ =>
              refine ⟨BitVec.zeroExtend 64 (x >>> 31 >>> 1), BitVec.zeroExtend 64 (x >>> 31), ?_⟩
              simp [trailingOnesFrom]
  | succ k ih =>
    intro j s f hkj hj hpc hrun h8 h9 run
    cases run with
    | done hout => exact absurd ⟨hpc ▸ by decide, hrun⟩ hout
    | step _ st0 r1 =>
      rw [step_det_instr (hpc ▸ iL_d40) (by decide) st0, exec_mov10, hpc] at r1
      cases r1 with
      | done hout => exact absurd ⟨by dsimp only; decide, hrun⟩ hout
      | step _ st1 r2 =>
        rw [step_det_instr iL_d44 (by decide) st1, exec_lsr8] at r2
        cases r2 with
        | done hout => exact absurd ⟨by dsimp only; decide, hrun⟩ hout
        | step _ st2 r3 =>
          rw [step_det_instr iL_d48 (by decide) st2, exec_add9] at r3
          cases r3 with
          | done hout => exact absurd ⟨by dsimp only; decide, hrun⟩ hout
          | step _ st3 r4 =>
            rw [step_det_instr iL_d4c (by decide) st3, exec_tbz_step (by decide)] at r4
            simp only [read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5),
              read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5),
              read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5),
              read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 9#5),
              read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 8#5),
              read_write_eq, h8, h9] at r4
            have hbit : (BitVec.zeroExtend 64 (x >>> (j - 1))).getLsbD 1 = x.getLsbD j := by
              have h1 : (BitVec.zeroExtend 64 (x >>> (j - 1))).getLsbD 1 = (x >>> (j - 1)).getLsbD 1 := by bv_decide
              rw [h1, BitVec.getLsbD_ushiftRight]; congr 1; omega
            rw [hbit] at r4
            unfold trailingOnesFrom
            cases hx : x.getLsbD j
            · simp only [hx, Bool.false_eq_true, ↓reduceIte] at r4 ⊢
              cases r4 with
              | step hin _ _ => exact absurd hin.1 (by dsimp only; decide)
              | done _ =>
                refine ⟨BitVec.zeroExtend 64 (x >>> (j - 1) >>> 1), BitVec.zeroExtend 64 (x >>> (j - 1)), ?_⟩
                apply State.ext
                · apply RegFile.ext; funext i
                  by_cases hi : i = 9#5
                  · subst hi; simp only [RegFile.write, ↓reduceIte]
                    apply BitVec.eq_of_toNat_eq
                    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
                    omega
                  · simp only [RegFile.write, hi, ↓reduceIte]
                all_goals rfl
            · simp only [hx, ↓reduceIte] at r4 ⊢
              let s1 : State := { s with
                pc := 0x9fe794#64,
                regs := ((s.regs.write 10#5 (BitVec.zeroExtend 64 (x >>> (j - 1)))).write 8#5
                  (BitVec.zeroExtend 64 (x >>> (j - 1) >>> 1))).write 9#5
                  (BitVec.zeroExtend 64 (BitVec.ofNat 32 (j - 1) + 1#32)) }
              have h8' : (s1.regs.read 8#5).truncate 32 = x >>> j := by
                simp only [s1, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5),
                  read_write_eq, trunc_zext32, shiftRight_add]
                congr 1; omega
              have h9' : (s1.regs.read 9#5).truncate 32 = BitVec.ofNat 32 j := by
                simp only [s1, read_write_eq]
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
                  BitVec.toNat_add, BitVec.toNat_ofNat]
                omega
              obtain ⟨r8, r10, hf⟩ := ih (j + 1) s1 f (by omega) (by omega) rfl hrun h8' h9' r4
              refine ⟨r8, r10, ?_⟩
              rw [hf]
              have hrf : (((s1.regs.write 10#5 r10).write 8#5 r8).write 9#5 (BitVec.ofNat 64 (trailingOnesFrom x k (j + 1)))) =
                  (((s.regs.write 10#5 r10).write 8#5 r8).write 9#5 (BitVec.ofNat 64 (trailingOnesFrom x k (j + 1)))) := by
                apply RegFile.ext; funext i
                dsimp only [s1, RegFile.write]
                by_cases h9i : i = 9#5
                · simp only [h9i, ↓reduceIte]
                · by_cases h8i : i = 8#5
                  · simp only [h8i, ↓reduceIte]
                  · by_cases h10i : i = 10#5
                    · simp only [h10i, ↓reduceIte]
                    · simp only [h9i, h8i, h10i, ↓reduceIte]
              cases s; simp only [s1, hrf]

private theorem sobolOpt_noSvc :
    sobolOptCode.words.toList.all (fun w => Arm64.decode w != some (.system false 0#16)) = true := by
  decide

/-- Determinism of `SR` inside `DR` (no `svc #0` in `sobolOptCode`). -/
theorem detR : Core.Det SR (InD DR) := by
  intro s a b _ ha hb
  have hnsvc : instrAt sobolOptCode s.pc ≠ some (.system false 0#16) := by
    intro h
    unfold instrAt at h
    obtain ⟨w, hf, hd⟩ := Option.bind_eq_some_iff.mp h
    unfold Code.fetch at hf
    dsimp only at hf
    split at hf
    · have hlt : (s.pc - sobolOptCode.base).toNat / 4 < sobolOptCode.words.size :=
        Classical.byContradiction fun hc => by
          rw [Array.getElem?_eq_none (by omega)] at hf; cases hf
      rw [Array.getElem?_eq_getElem hlt] at hf
      cases hf
      have hmem : sobolOptCode.words[(s.pc - sobolOptCode.base).toNat / 4] ∈ sobolOptCode.words.toList :=
        Array.getElem_mem_toList hlt
      have hall := List.all_eq_true.mp sobolOpt_noSvc _ hmem
      rw [hd] at hall
      exact absurd hall (by decide)
    · cases hf
  cases ha with
  | exec _ hi _ _ =>
    cases hb with
    | exec _ hi' _ _ => rw [hi] at hi'; cases hi'; rfl
    | ext _ he _ _ => rw [extAt_none_of_instrAt hi] at he; cases he
    | svc _ hi' _ _ => exact absurd hi' hnsvc
  | ext _ he _ _ =>
    cases hb with
    | exec _ hi _ _ => rw [extAt_none_of_instrAt hi] at he; cases he
    | ext _ he' _ _ => rw [he] at he'; cases he'; rfl
    | svc _ hi _ _ => rw [extAt_none_of_instrAt hi] at he; cases he
  | svc _ hi _ _ => exact absurd hi hnsvc

/-- Entry precondition for the Sobol region: running at `0x9fe69c`. -/
def Pre (s : State) : Prop := s.pc = 0x9fe69c#64 ∧ s.status = .Running

/-- Core run-matching theorem directly on `NoCompiler.ISA.AArch64.Step`. -/
theorem sobol_match_shape (s f : State) (hpre : Pre s) (runL : Core.Run SL (InD DL) s f) :
    ∃ g, Core.Run SR (InD DR) s g ∧ FullObs s f g ∧
      f = { s with pc := 0x9fe7a4#64, regs := f.regs } := by
  obtain ⟨hpc, hrun⟩ := hpre
  have runR := opt_run_exact s hpc hrun
  let x := (s.regs.read 8#5).truncate 32
  refine ⟨_, runR, ?_⟩
  cases runL with
  | done hout => exact absurd ⟨hpc ▸ by decide, hrun⟩ hout
  | step _ st0 r1 =>
    rw [step_det_instr (hpc ▸ iL_c48) (by decide) st0, exec_tbz_step (by decide), hpc] at r1
    have hb : (s.regs.read 8#5).getLsbD 0 = x.getLsbD 0 := by simp [x]
    rw [hb] at r1
    cases hx0 : x.getLsbD 0
    · simp only [hx0, Bool.false_eq_true, ↓reduceIte] at r1
      cases r1 with
      | done hout => exact absurd ⟨by dsimp only; decide, hrun⟩ hout
      | step _ st1 r2 =>
        rw [step_det_instr iL_c4c (by decide) st1, exec_movz64] at r2
        cases r2 with
        | done hout => exact absurd ⟨by dsimp only; decide, hrun⟩ hout
        | step _ st2 r3 =>
          rw [step_det_instr iL_c50 (by decide) st2, exec_b] at r3
          cases r3 with
          | step hin _ _ => exact absurd hin.1 (by dsimp only [State.setPC]; decide)
          | done _ =>
            have hto : trailingOnesFrom x 32 0 = 0 := by unfold trailingOnesFrom; rw [hx0]; rfl
            rw [hto]
            refine ⟨?_, rfl⟩
            refine ⟨⟨by rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
    · simp only [hx0, ↓reduceIte] at r1
      cases r1 with
      | done hout => exact absurd ⟨by dsimp only; decide, hrun⟩ hout
      | step _ st1 r2 =>
        rw [step_det_instr iL_d3c (by decide) st1, exec_movz32] at r2
        let s0 : State := { s with pc := 0x9fe794#64, regs := s.regs.write 9#5 0#64 }
        have h8_0 : (s0.regs.read 8#5).truncate 32 = x >>> 0 := by
          simp [s0, x, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5)]
        have h9_0 : (s0.regs.read 9#5).truncate 32 = BitVec.ofNat 32 0 := by
          simp [s0, read_write_eq]
        obtain ⟨r8, r10, hf⟩ := orig_loop_run x 31 1 s0 f (by omega) (by omega) rfl hrun h8_0 h9_0 r2
        have hto : trailingOnesFrom x 32 0 = trailingOnesFrom x 31 1 := by
          unfold trailingOnesFrom; rw [hx0]; rfl
        rw [hf, hto]
        refine ⟨?_, rfl⟩
        have hreg : ∀ i : BitVec 5, i ≠ 8#5 → i ≠ 10#5 →
            (((s0.regs.write 10#5 r10).write 8#5 r8).write 9#5 (BitVec.ofNat 64 (trailingOnesFrom x 31 1))).read i =
            (s.regs.write 9#5 (BitVec.ofNat 64 (trailingOnesFrom x 31 1))).read i := by
          intro i h8 h10
          by_cases h9 : i = 9#5
          · subst h9; simp [read_write_eq]
          · simp [s0, read_write_ne _ h9, read_write_ne _ h8, read_write_ne _ h10]
        refine ⟨⟨rfl, rfl, ?_, fun _ _ => rfl⟩, rfl, rfl, rfl, rfl, rfl, hreg⟩
        intro r hr
        simp only [obs, NoCompiler.ISA.AArch64.preservedRegs, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (unfold NoCompiler.ISA.AArch64.reg; split <;> first | rfl | (apply hreg <;> decide))

theorem sobol_match_run (s f : State) (hpre : Pre s) (runL : Core.Run SL (InD DL) s f) :
    ∃ g, Core.Run SR (InD DR) s g ∧ FullObs s f g := by
  obtain ⟨g, run, obs, _⟩ := sobol_match_shape s f hpre runL
  exact ⟨g, run, obs⟩

/-- **Standard NoCompiler Region Contract** for `SobolRsg::nextInt32Sequence`. -/
def sobolContract : Core.RegionContract State where
  Rin l r := l = r ∧ Pre l
  Rout s _ l r := FullObs s l r

/-- **Standard NoCompiler `Core.RelSim`** for `SobolRsg::nextInt32Sequence`. -/
theorem sobol_relSim (s0 : State) :
    Core.RelSim SL SR (InD DL) (InD DR)
      (relSimInv (InD DL) (InD DR) sobolContract.Rin sobolContract.Rout s0 s0)
      (FullObs s0) :=
  relSim_of_run_match
    (fun l r ⟨heq, hpre⟩ => by subst heq; exact ⟨⟨hpre.1 ▸ by decide, hpre.2⟩, ⟨hpre.1 ▸ by decide, hpre.2⟩⟩)
    (fun l r f ⟨heq, hpre⟩ runL => by subst heq; exact sobol_match_run l f hpre runL)
    s0 s0

/-- **Standard NoCompiler `Core.RegionRefines`** for `SobolRsg::nextInt32Sequence`. -/
theorem sobol_regionRefines :
    Core.RegionRefines SL SR (InD DL) (InD DR) sobolContract :=
  regionRefines_of_run_match detR
    (fun l r ⟨heq, hpre⟩ => by subst heq; exact ⟨⟨hpre.1 ▸ by decide, hpre.2⟩, ⟨hpre.1 ▸ by decide, hpre.2⟩⟩)
    (fun l r f ⟨heq, hpre⟩ runL => by subst heq; exact sobol_match_run l f hpre runL)

/-- **Standard NoCompiler `Core.PartialEquiv`** (with `NoCompiler.ISA.AArch64.Rel.Obs.Eq`)
    for `SobolRsg::nextInt32Sequence`. -/
theorem sobol_partialEquiv :
    Core.PartialEquiv SL (InD DL) SR (InD DR) (fun s => s) (fun s => s) Pre obs.Eq := by
  intro s sL sR hpre runL runR
  exact ((sobol_regionRefines s s ⟨rfl, hpre⟩).1 s sL sR trivial runL runR).1

/-- **Standard NoCompiler `Core.CondTotalRefine`** for `SobolRsg::nextInt32Sequence`. -/
theorem sobol_condTotalRefine {s : State} (hpre : Pre s) :
    Core.CondTotalRefine SL SR (InD DL) (InD DR) (FullObs s) s s :=
  (sobol_relSim s).condTotalRefine detR (.inl ⟨rfl, rfl, rfl, hpre⟩)

#print axioms sobol_regionRefines
#print axioms sobol_partialEquiv
#print axioms sobol_condTotalRefine

end QuantLib.SobolEquiv
