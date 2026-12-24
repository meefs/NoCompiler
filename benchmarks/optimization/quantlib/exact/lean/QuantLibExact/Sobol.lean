import NoCompiler.ISA.AArch64.Model.Machine
import Std.Tactic.BVDecide

/-!
# Formal AArch64 Machine-Code Proof: `SobolRsg::nextInt32Sequence`

Proves bit-exact equivalence directly on NoCompiler's trusted `Arm64.decode` and
`Arm64.exec` semantics for the in-place optimization of `SobolRsg::nextInt32Sequence`
(`libQuantLib.so.1.45.0` at `0x1a24c48..0x1a24c54` and `0x1a24d3c..0x1a24d50`):

Original (trailing-ones bit-by-bit loop):
  0x1a24c48: tbnz w8, #0, 0x1a24d3c   (0x370007a8)
  0x1a24c4c: mov  x9, xzr             (0xaa1f03e9)
  0x1a24c50: b    0x1a24d50           (0x14000040)
  ...
  0x1a24d3c: mov  w9, wzr             (0x2a1f03e9)
  0x1a24d40: mov  w10, w8             (0x2a0803ea)
  0x1a24d44: lsr  w8, w8, #1          (0x53017d08)
  0x1a24d48: add  w9, w9, #1          (0x11000529)
  0x1a24d4c: tbnz w10, #1, 0x1a24d40  (0x370fffaa)

Optimized (branchless 4-instruction `mvn; rbit; b; clz`):
  0x1a24c48: mvn  w9, w8              (0x2a2803e9)
  0x1a24c4c: rbit w9, w9              (0x5ac00129)
  0x1a24c50: b    0x1a24d4c           (0x1400003f)
  0x1a24d4c: clz  w9, w9              (0x5ac01129)

Both programs converge at `0x1a24d50` with identical `x9`, `mem`, `vregs`, `sp`,
`pstate`, `fpsr`, and all live registers (`x8`, `x10` are immediately overwritten at
`0x1a24d50` by `ldr x8, [x19]; cbz x8, ret; mov w10, #24`).
-/
namespace QuantLibExact.Sobol

open Arm64 NoCompiler.ISA.AArch64

abbrev W := BitVec 64

/-- Actual machine words from original `libQuantLib.so.1.45.0`. -/
def origWord (pc : W) : Option (BitVec 32) :=
  if pc == 0x1a24c48#64 then some 0x370007a8#32
  else if pc == 0x1a24c4c#64 then some 0xaa1f03e9#32
  else if pc == 0x1a24c50#64 then some 0x14000040#32
  else if pc == 0x1a24d3c#64 then some 0x2a1f03e9#32
  else if pc == 0x1a24d40#64 then some 0x2a0803ea#32
  else if pc == 0x1a24d44#64 then some 0x53017d08#32
  else if pc == 0x1a24d48#64 then some 0x11000529#32
  else if pc == 0x1a24d4c#64 then some 0x370fffaa#32
  else none

/-- Actual machine words from patched `libQuantLib.so.1.45.0`. -/
def optWord (pc : W) : Option (BitVec 32) :=
  if pc == 0x1a24c48#64 then some 0x2a2803e9#32
  else if pc == 0x1a24c4c#64 then some 0x5ac00129#32
  else if pc == 0x1a24c50#64 then some 0x1400003f#32
  else if pc == 0x1a24d4c#64 then some 0x5ac01129#32
  else none

/-- Execute decoded AArch64 machine code from a ROM until `pc == stop` or fuel runs out. -/
def execRom (rom : W → Option (BitVec 32)) (stop : W) : Nat → State → Option State
  | 0, s => if s.pc == stop then some s else none
  | fuel + 1, s =>
    if s.pc == stop then some s
    else match rom s.pc with
      | none => none
      | some w => match decode w with
        | none => none
        | some i =>
          let t := exec i { s with status := .Running }
          match t.status with
          | .Running => execRom rom stop fuel t
          | _ => none

-- Pure bit-level characterization of `reverseBits` and `countLeadingZeros` (zero axioms!).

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
    intro a ha
    rw [List.mem_range'] at ha
    omega
  have h := forIn_rev_bit v (List.range' 0 n 1) hmem 0#n j hj
  rw [any_range'_eq] at h
  simpa [hj] using h

/-- Trailing ones of `x` starting from bit `j` (`k = 32 - j` bits remaining). -/
def trailingOnesFrom (x : BitVec 32) : Nat → Nat → Nat
  | 0, j => j
  | k + 1, j => if x.getLsbD j then trailingOnesFrom x k (j + 1) else j

private theorem clz_loop_eq_trailingOnes (x : BitVec 32) :
    ∀ k : Nat, k ≤ 32 →
      countLeadingZeros.loop (reverseBits (~~~x)) k = trailingOnesFrom x k (32 - k) := by
  intro k hk
  induction k with
  | zero =>
    simp [countLeadingZeros.loop, trailingOnesFrom]
  | succ k ih =>
    unfold countLeadingZeros.loop trailingOnesFrom
    have hlt : 31 - k < 32 := by omega
    have hidx : 31 - (31 - k) = k := by omega
    have hrev := reverseBits_getLsbD (~~~x) (31 - k) hlt
    rw [hidx] at hrev
    rw [hrev]
    have hnot : (~~~x).getLsbD (31 - k) = !(x.getLsbD (31 - k)) := by
      simp [hlt]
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
    countLeadingZeros (reverseBits (~~~x)) = trailingOnesFrom x 32 0 := by
  unfold countLeadingZeros
  exact clz_loop_eq_trailingOnes x 32 (Nat.le_refl 32)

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

private theorem trunc_zext32 (x : BitVec 32) : (BitVec.zeroExtend 64 x).truncate 32 = x := by
  bv_decide

private theorem or_zero_not32 (x : BitVec 32) : (0#32 ||| ~~~x) = ~~~x := by
  bv_decide

private theorem exec_mvn (s : State) :
    exec (.logicalShift .W32 .ORN (.gpr 9#5) .xzr (.gpr 8#5) .LSL 0) { s with status := .Running } =
      { s with
        status := .Running
        pc := s.pc + 4#64
        regs := s.regs.write 9#5 (BitVec.zeroExtend 64 (~~~(s.regs.read 8#5).truncate 32)) } := by
  simp (config := { decide := true }) only [exec, execInstWithSvc, execLogicalShift, evalLogical,
    shiftVal, shift32, State.advancePC, State.readReg, State.readReg32, State.readReg64,
    State.writeReg, State.writeReg64, RegFile.read, RegFile.write, ↓reduceIte]
  have hv : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        ~~~BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (s.regs.regs 8#5))) <<< (0 % 32)))))) =
      BitVec.zeroExtend 64 (~~~BitVec.truncate 32 (s.regs.regs 8#5)) := by bv_decide
  rw [hv]

private theorem exec_rbit (s : State) :
    exec (.dataProc1 .W32 .RBIT (.gpr 9#5) (.gpr 9#5)) { s with status := .Running } =
      { s with
        status := .Running
        pc := s.pc + 4#64
        regs := s.regs.write 9#5 (BitVec.zeroExtend 64 (reverseBits ((s.regs.read 9#5).truncate 32))) } := by
  simp (config := { decide := true }) only [exec, execInstWithSvc, execDataProc1,
    State.advancePC, State.readReg, State.readReg32, State.readReg64,
    State.writeReg, State.writeReg64, RegFile.read, RegFile.write, trunc_zext32, ↓reduceIte]

private theorem exec_b (d : W) (s : State) :
    exec (.b d) { s with status := .Running } =
      { s with status := .Running, pc := s.pc + d } := rfl

private theorem exec_clz (s : State) :
    exec (.dataProc1 .W32 .CLZ (.gpr 9#5) (.gpr 9#5)) { s with status := .Running } =
      { s with
        status := .Running
        pc := s.pc + 4#64
        regs := s.regs.write 9#5
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (countLeadingZeros ((s.regs.read 9#5).truncate 32))))) } := by
  simp (config := { decide := true }) only [exec, execInstWithSvc, execDataProc1,
    State.advancePC, State.readReg, State.readReg32, State.readReg64,
    State.writeReg, State.writeReg64, RegFile.read, RegFile.write, trunc_zext32, ↓reduceIte]

private theorem exec_mov10 (s : State) :
    exec (.logicalShift .W32 .ORR (.gpr 10#5) .xzr (.gpr 8#5) .LSL 0) { s with status := .Running } =
      { s with
        status := .Running
        pc := s.pc + 4#64
        regs := s.regs.write 10#5 (BitVec.zeroExtend 64 ((s.regs.read 8#5).truncate 32)) } := by
  simp (config := { decide := true }) only [exec, execInstWithSvc, execLogicalShift, evalLogical,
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
    exec (.bitfield .W32 .UBFM (.gpr 8#5) (.gpr 8#5) 1 31) { s with status := .Running } =
      { s with
        status := .Running
        pc := s.pc + 4#64
        regs := s.regs.write 8#5 (BitVec.zeroExtend 64 (((s.regs.read 8#5).truncate 32) >>> 1)) } := by
  simp (config := { decide := true }) only [exec, execInstWithSvc, execBitfield,
    State.advancePC, State.readReg, State.readReg32, State.readReg64,
    State.writeReg, State.writeReg64, RegFile.read, RegFile.write, ↓reduceIte]
  rw [evalBitfield_lsr1]

private theorem exec_add9 (s : State) :
    exec (.addSubImm .W32 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false) { s with status := .Running } =
      { s with
        status := .Running
        pc := s.pc + 4#64
        regs := s.regs.write 9#5 (BitVec.zeroExtend 64 ((s.regs.read 9#5).truncate 32 + 1#32)) } := by
  simp (config := { decide := true }) only [exec, execInstWithSvc, execAddSubImm, evalAddSub,
    AddWithCarry32, State.advancePC, State.readReg, State.readReg32, State.readReg64,
    State.writeReg, State.writeReg64, RegFile.read, RegFile.write, ↓reduceIte]
  have hv : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (0#33 + (BitVec.zeroExtend 33 (BitVec.truncate 32 (BitVec.zeroExtend 64 1#12)) +
        BitVec.zeroExtend 33 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (s.regs.regs 9#5))))))))) =
      BitVec.zeroExtend 64 (BitVec.truncate 32 (s.regs.regs 9#5) + 1#32) := by bv_decide
  rw [hv]

private theorem exec_tbz_step {r : BitVec 5} (hr : r ≠ 31#5) (bit : Nat) (d : W) (s : State) :
    exec (.tbz .W32 true (.gpr r) bit d) { s with status := .Running } =
      { s with
        status := .Running
        pc := if (s.regs.read r).getLsbD bit then s.pc + d else s.pc + 4#64 } := by
  simp only [exec, execInstWithSvc, State.readReg64, State.setPC, State.advancePC]
  cases h : (s.regs.read r).getLsbD bit <;> simp [hr, h]

private theorem exec_movz64 (s : State) :
    exec (.logicalShift .W64 .ORR (.gpr 9#5) .xzr .xzr .LSL 0) { s with status := .Running } =
      { s with
        status := .Running
        pc := s.pc + 4#64
        regs := s.regs.write 9#5 0#64 } := by
  simp (config := { decide := true }) only [exec, execInstWithSvc, execLogicalShift, evalLogical,
    shiftVal, shift64, State.advancePC, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, RegFile.write, ↓reduceIte]
  have h0 : (0#64 ||| 0#64 <<< (0 % 64)) = 0#64 := rfl
  rw [h0]

private theorem exec_movz32 (s : State) :
    exec (.logicalShift .W32 .ORR (.gpr 9#5) .xzr .xzr .LSL 0) { s with status := .Running } =
      { s with
        status := .Running
        pc := s.pc + 4#64
        regs := s.regs.write 9#5 0#64 } := by
  simp (config := { decide := true }) only [exec, execInstWithSvc, execLogicalShift, evalLogical,
    shiftVal, shift32, State.advancePC, State.readReg, State.readReg32, State.readReg64,
    State.writeReg, State.writeReg64, RegFile.write, ↓reduceIte]
  have h0 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)) <<< (0 % 32)))))) = 0#64 := rfl
  rw [h0]

private theorem execRom_at_stop (rom : W → Option (BitVec 32)) (stop : W) (f : Nat) (s : State)
    (h : s.pc = stop) : execRom rom stop f s = some s := by
  cases f <;> simp [execRom, h]

private theorem execRom_step {rom : W → Option (BitVec 32)} {stop : W} {fuel : Nat} {s : State}
    {w : BitVec 32} {i : Instr}
    (hne : (s.pc == stop) = false) (hrom : rom s.pc = some w) (hdec : decode w = some i)
    (hrun : (exec i { s with status := .Running }).status = .Running) :
    execRom rom stop (fuel + 1) s = execRom rom stop fuel (exec i { s with status := .Running }) := by
  simp only [execRom, hne, hrom, hdec, hrun, Bool.false_eq_true, ↓reduceIte]

private theorem dec_mvn : decode 0x2a2803e9#32 = some (.logicalShift .W32 .ORN (.gpr 9#5) .xzr (.gpr 8#5) .LSL 0) := by decide
private theorem dec_rbit : decode 0x5ac00129#32 = some (.dataProc1 .W32 .RBIT (.gpr 9#5) (.gpr 9#5)) := by decide
private theorem dec_bopt : decode 0x1400003f#32 = some (.b 0xfc#64) := by decide
private theorem dec_clz : decode 0x5ac01129#32 = some (.dataProc1 .W32 .CLZ (.gpr 9#5) (.gpr 9#5)) := by decide
private theorem dec_tbnz0 : decode 0x370007a8#32 = some (.tbz .W32 true (.gpr 8#5) 0 0xf4#64) := by decide
private theorem dec_movz64 : decode 0xaa1f03e9#32 = some (.logicalShift .W64 .ORR (.gpr 9#5) .xzr .xzr .LSL 0) := by decide
private theorem dec_borig : decode 0x14000040#32 = some (.b 0x100#64) := by decide
private theorem dec_movz32 : decode 0x2a1f03e9#32 = some (.logicalShift .W32 .ORR (.gpr 9#5) .xzr .xzr .LSL 0) := by decide
private theorem dec_mov10 : decode 0x2a0803ea#32 = some (.logicalShift .W32 .ORR (.gpr 10#5) .xzr (.gpr 8#5) .LSL 0) := by decide
private theorem dec_lsr8 : decode 0x53017d08#32 = some (.bitfield .W32 .UBFM (.gpr 8#5) (.gpr 8#5) 1 31) := by decide
private theorem dec_add9 : decode 0x11000529#32 = some (.addSubImm .W32 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false) := by decide
private theorem dec_tbnz1 : decode 0x370fffaa#32 = some (.tbz .W32 true (.gpr 10#5) 1 (-12#64)) := by decide

private theorem reg_write_overwrite (rf : RegFile) (r : BitVec 5) (v1 v2 : W) :
    (rf.write r v1).write r v2 = rf.write r v2 := by
  apply RegFile.ext; funext i
  by_cases h : i = r <;> simp [RegFile.write, h]

private theorem reg_read_write_eq (rf : RegFile) (r : BitVec 5) (v : W) :
    (rf.write r v).read r = v := by
  simp [RegFile.read, RegFile.write]

private theorem reg_read_write_ne (rf : RegFile) {r1 r2 : BitVec 5} (hne : r2 ≠ r1) (v : W) :
    (rf.write r1 v).read r2 = rf.read r2 := by
  simp [RegFile.read, RegFile.write, hne]

/-- Execute `opt` straight-line from `0x1a24c48` to `0x1a24d50` in 4 decoded AArch64 steps. -/
theorem opt_exec_exact (s : State) (hpc : s.pc = 0x1a24c48#64) :
    execRom optWord 0x1a24d50#64 4 s =
      some ({ s with
        status := .Running
        pc := 0x1a24d50#64
        regs := s.regs.write 9#5
          (BitVec.ofNat 64 (countLeadingZeros (reverseBits (~~~(s.regs.read 8#5).truncate 32)))) }) := by
  rw [execRom_step (by rw [hpc]; decide) (by rw [hpc]; rfl) dec_mvn (by rw [exec_mvn])]
  rw [exec_mvn, hpc]
  rw [execRom_step (by dsimp only; decide) (by dsimp only; rfl) dec_rbit (by rw [exec_rbit])]
  rw [exec_rbit]
  rw [execRom_step (by dsimp only; decide) (by dsimp only; rfl) dec_bopt (by rw [exec_b])]
  rw [exec_b]
  rw [execRom_step (by dsimp only; decide) (by dsimp only; rfl) dec_clz (by rw [exec_clz])]
  rw [exec_clz]
  rw [execRom_at_stop optWord 0x1a24d50#64 0 _ (by dsimp only; decide)]
  simp only [reg_read_write_eq, reg_write_overwrite, trunc_zext32]
  have hclz : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (countLeadingZeros (reverseBits (~~~(s.regs.read 8#5).truncate 32))))) =
      BitVec.ofNat 64 (countLeadingZeros (reverseBits (~~~(s.regs.read 8#5).truncate 32))) := by
    have hle : countLeadingZeros (reverseBits (~~~(s.regs.read 8#5).truncate 32)) ≤ 32 := by
      rw [clz_rbit_not_eq]
      exact trailingOnesFrom_le _ 32 0
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hlt : countLeadingZeros (reverseBits (~~~(s.regs.read 8#5).truncate 32)) < 2 ^ 32 := by omega
    have hlt64 : countLeadingZeros (reverseBits (~~~(s.regs.read 8#5).truncate 32)) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt64]
  rw [hclz]
  rfl

private theorem shiftRight_add (v : BitVec 32) (a b : Nat) :
    (v >>> a) >>> b = v >>> (a + b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [BitVec.getLsbD_ushiftRight, Nat.add_comm, Nat.add_left_comm]

/-- One iteration of the original Sobol trailing-ones loop at `0x1a24d40..0x1a24d4c`. -/
private theorem orig_loop_iter (s : State) (fuel : Nat) (hpc : s.pc = 0x1a24d40#64) :
    let w8 := (s.regs.read 8#5).truncate 32
    let w9 := (s.regs.read 9#5).truncate 32
    let s1 : State := { s with
      status := .Running
      pc := if w8.getLsbD 1 then 0x1a24d40#64 else 0x1a24d50#64
      regs := ((s.regs.write 10#5 (w8.zeroExtend 64)).write 8#5 ((w8 >>> 1).zeroExtend 64)).write 9#5 ((w9 + 1#32).zeroExtend 64) }
    execRom origWord 0x1a24d50#64 (fuel + 4) s = execRom origWord 0x1a24d50#64 fuel s1 := by
  rw [execRom_step (by rw [hpc]; decide) (by rw [hpc]; rfl) dec_mov10 (by rw [exec_mov10])]
  rw [exec_mov10, hpc]
  rw [execRom_step (by dsimp only; decide) (by dsimp only; rfl) dec_lsr8 (by rw [exec_lsr8])]
  rw [exec_lsr8]
  rw [execRom_step (by dsimp only; decide) (by dsimp only; rfl) dec_add9 (by rw [exec_add9])]
  rw [exec_add9]
  rw [execRom_step (by dsimp only; decide) (by dsimp only; rfl) dec_tbnz1
      (by rw [exec_tbz_step (by decide)])]
  rw [exec_tbz_step (by decide)]
  simp only [reg_read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5),
    reg_read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5),
    reg_read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5),
    reg_read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 9#5),
    reg_read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 8#5),
    reg_read_write_eq]
  have hbit : (BitVec.zeroExtend 64 ((s.regs.read 8#5).truncate 32)).getLsbD 1 =
      ((s.regs.read 8#5).truncate 32).getLsbD 1 := by bv_decide
  rw [hbit]
  cases ((s.regs.read 8#5).truncate 32).getLsbD 1 <;> rfl

/-- Full induction on the original trailing-ones loop from `0x1a24d40` to `0x1a24d50`. -/
private theorem orig_loop_ind (x : BitVec 32) :
    ∀ (k j : Nat) (s : State) (fuel : Nat),
      k + j = 32 →
      j ≥ 1 →
      fuel ≥ 4 * (k + 1) →
      s.pc = 0x1a24d40#64 →
      (s.regs.read 8#5).truncate 32 = x >>> (j - 1) →
      (s.regs.read 9#5).truncate 32 = BitVec.ofNat 32 (j - 1) →
      ∃ r8 r10,
        execRom origWord 0x1a24d50#64 fuel s =
          some ({ s with
            status := .Running
            pc := 0x1a24d50#64
            regs := ((s.regs.write 10#5 r10).write 8#5 r8).write 9#5
              (BitVec.ofNat 64 (trailingOnesFrom x k j)) }) := by
  intro k
  induction k with
  | zero =>
    intro j s fuel hkj hj hfuel hpc h8 h9
    have hj32 : j = 32 := by omega
    subst hj32
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 4 := ⟨fuel - 4, by omega⟩
    rw [orig_loop_iter s f' hpc]
    rw [h8, h9]
    have hbit0 : (x >>> 31).getLsbD 1 = false := by simp
    rw [hbit0]
    simp only [Bool.false_eq_true, ↓reduceIte, trailingOnesFrom]
    rw [execRom_at_stop origWord 0x1a24d50#64 f' _ rfl]
    refine ⟨BitVec.zeroExtend 64 (x >>> 31 >>> 1), BitVec.zeroExtend 64 (x >>> 31), ?_⟩
    congr 1
  | succ k ih =>
    intro j s fuel hkj hj hfuel hpc h8 h9
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 4 := ⟨fuel - 4, by omega⟩
    rw [orig_loop_iter s f' hpc]
    rw [h8, h9]
    have hbit : (x >>> (j - 1)).getLsbD 1 = x.getLsbD j := by
      rw [BitVec.getLsbD_ushiftRight]
      congr 1; omega
    rw [hbit]
    unfold trailingOnesFrom
    cases hx : x.getLsbD j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [execRom_at_stop origWord 0x1a24d50#64 f' _ rfl]
      refine ⟨BitVec.zeroExtend 64 (x >>> (j - 1) >>> 1), BitVec.zeroExtend 64 (x >>> (j - 1)), ?_⟩
      congr 1
      apply State.ext
      · apply RegFile.ext; funext i
        by_cases hi : i = 9#5
        · subst hi; simp only [RegFile.write, ↓reduceIte]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        · simp [RegFile.write, hi]
      all_goals rfl
    · simp only [↓reduceIte]
      let s1 : State := { s with
        status := .Running, pc := 0x1a24d40#64,
        regs := ((s.regs.write 10#5 (BitVec.zeroExtend 64 (x >>> (j - 1)))).write 8#5
          (BitVec.zeroExtend 64 (x >>> (j - 1) >>> 1))).write 9#5
          (BitVec.zeroExtend 64 (BitVec.ofNat 32 (j - 1) + 1#32)) }
      have h8' : (s1.regs.read 8#5).truncate 32 = x >>> j := by
        simp only [s1, reg_read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5),
          reg_read_write_eq, trunc_zext32, shiftRight_add]
        congr 1; omega
      have h9' : (s1.regs.read 9#5).truncate 32 = BitVec.ofNat 32 j := by
        simp only [s1, reg_read_write_eq]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
          BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      obtain ⟨r8, r10, hrec⟩ := ih (j + 1) s1 f' (by omega) (by omega) (by omega) rfl h8' h9'
      rw [hrec]
      refine ⟨r8, r10, ?_⟩
      congr 1
      apply State.ext
      · apply RegFile.ext; funext i
        by_cases h9i : i = 9#5
        · subst h9i; simp [s1, RegFile.write]
        · by_cases h8i : i = 8#5
          · subst h8i; simp [s1, RegFile.write]
          · by_cases h10i : i = 10#5
            · subst h10i; simp [s1, RegFile.write]
            · simp [s1, RegFile.write, h9i, h8i, h10i]
      all_goals rfl

/-- Observable state equivalence at `0x1a24d50` (agreeing on PC, memory, SIMD regs,
    SP, PSTATE, FPSR, status, `x9`, and every GPR except `x8` and `x10` which are
    immediately overwritten at `0x1a24d50` by `ldr x8, [x19]; cbz x8, ret; mov w10, #24`). -/
def EqAtD50 (s t : State) : Prop :=
  s.pc = t.pc ∧
  s.sp = t.sp ∧
  s.mem = t.mem ∧
  s.vregs = t.vregs ∧
  s.pstate = t.pstate ∧
  s.fpsr = t.fpsr ∧
  s.status = t.status ∧
  ∀ r : BitVec 5, r ≠ 8#5 → r ≠ 10#5 → s.regs.read r = t.regs.read r

/-- Main Theorem: For EVERY AArch64 machine state `s` at `0x1a24c48` (all 2^32 values of `w8`),
    executing the decoded original trailing-ones loop (fuel ≥ 134) and executing the decoded
    4-instruction `mvn; rbit; b; clz` replacement (fuel = 4) both terminate at `0x1a24d50`
    in observationally identical machine states (`EqAtD50`). -/
theorem sobol_machine_equiv (s : State) (hpc : s.pc = 0x1a24c48#64) (fuel : Nat) (hfuel : fuel ≥ 134) :
    ∃ sOrig sOpt,
      execRom origWord 0x1a24d50#64 fuel s = some sOrig ∧
      execRom optWord 0x1a24d50#64 4 s = some sOpt ∧
      EqAtD50 sOrig sOpt := by
  have hopt := opt_exec_exact s hpc
  rw [clz_rbit_not_eq ((s.regs.read 8#5).truncate 32)] at hopt
  let x := (s.regs.read 8#5).truncate 32
  obtain ⟨f1, rfl⟩ : ∃ f1, fuel = f1 + 3 := ⟨fuel - 3, by omega⟩
  rw [execRom_step (by rw [hpc]; decide) (by rw [hpc]; rfl) dec_tbnz0
      (by rw [exec_tbz_step (by decide)])]
  rw [exec_tbz_step (by decide), hpc]
  have hb : (s.regs.read 8#5).getLsbD 0 = x.getLsbD 0 := by simp [x]
  rw [hb]
  cases hx0 : x.getLsbD 0
  · -- Even case (w8 bit 0 == 0): orig executes mov x9, xzr; b 0x1a24d50
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [execRom_step (by dsimp only; decide) (by dsimp only; rfl) dec_movz64 (by rw [exec_movz64])]
    rw [exec_movz64]
    rw [execRom_step (by dsimp only; decide) (by dsimp only; rfl) dec_borig (by rw [exec_b])]
    rw [exec_b]
    rw [execRom_at_stop origWord 0x1a24d50#64 f1 _ (by dsimp only; decide)]
    have hto : trailingOnesFrom (BitVec.truncate 32 (s.regs.read 8#5)) 32 0 = 0 := by
      unfold trailingOnesFrom
      have h0 : (BitVec.truncate 32 (s.regs.read 8#5)).getLsbD 0 = false := hx0
      rw [h0]; rfl
    simp only [hto] at hopt
    refine ⟨_, _, rfl, hopt, ?_⟩
    refine ⟨by dsimp only; decide, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro r _ _; rfl
  · -- Odd case (w8 bit 0 == 1): orig executes mov w9, wzr then loops at 0x1a24d40
    simp only [↓reduceIte]
    rw [execRom_step (by dsimp only; decide) (by dsimp only; rfl) dec_movz32 (by rw [exec_movz32])]
    rw [exec_movz32]
    let s0 : State := { s with status := .Running, pc := 0x1a24d40#64, regs := s.regs.write 9#5 0#64 }
    have h8_0 : (s0.regs.read 8#5).truncate 32 = x >>> 0 := by
      simp [s0, x, reg_read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5)]
    have h9_0 : (s0.regs.read 9#5).truncate 32 = BitVec.ofNat 32 0 := by
      simp [s0, reg_read_write_eq]
    obtain ⟨r8, r10, hloop⟩ := orig_loop_ind x 31 1 s0 (f1 + 1) (by omega) (by omega) (by omega) rfl h8_0 h9_0
    change ∃ sOrig sOpt, execRom origWord 0x1a24d50#64 (f1 + 1) s0 = some sOrig ∧ _
    rw [hloop]
    have hto : trailingOnesFrom (BitVec.truncate 32 (s.regs.read 8#5)) 32 0 = trailingOnesFrom x 31 1 := by
      rw [trailingOnesFrom]
      have h0 : (BitVec.truncate 32 (s.regs.read 8#5)).getLsbD 0 = true := hx0
      rw [h0]; rfl
    simp only [hto] at hopt
    refine ⟨_, _, rfl, hopt, ?_⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro r hr8 hr10
    by_cases hr9 : r = 9#5
    · subst hr9; simp [s0, reg_read_write_eq]
    · simp [s0, reg_read_write_ne _ hr9, reg_read_write_ne _ hr8, reg_read_write_ne _ hr10]

#print axioms sobol_machine_equiv

end QuantLibExact.Sobol
