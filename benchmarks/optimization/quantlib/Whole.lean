import NoCompiler.ISA.AArch64.Model.Machine
import Std.Tactic.BVDecide
open Arm64 NoCompiler.ISA.AArch64
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

/- Exact composition for the QuantLib edits. The appended instances
   supply the instruction words for the entire original and patched symbols. -/
namespace QuantLib

abbrev W := BitVec 64
abbrev R := BitVec 5

/-- Execute a straight-line list from a running state. Each instruction must
    leave the processor running to reach the continuation. In particular,
    permission failures have no normal result. -/
def block : List Instr → State → Option State
  | [], s => some s
  | i :: rest, s =>
    let t := exec i {s with status := .Running}
    match t.status with
    | .Running => block rest t
    | _ => none

theorem block_nil (s : State) : block [] s = some s := rfl

def gate (p : Bool) (k : Option State) := if p then k else none

theorem joint (a b : Bool) (k : Option State) :
    gate a (gate b k) = gate (a && b) k := by cases a <;> cases b <;> rfl

def off (b : R) (n : W) := AddrMode.Offset (.gpr b) n
def ix (b x : R) (k : Nat) := AddrMode.RegOffset (.gpr b) (.gpr x) .UXTX k
def ld (r : R) (a : AddrMode) := Instr.ldr .W64 .X64 false (.gpr r) a
def fld (r : R) (a : AddrMode) := Instr.ldrSimd .D64 r a

theorem readX (r : R) (a : AddrMode) (xs : List Instr) (s : State)
    (ok : checkAddrSPAligned s a = true) (nw : (evalAddrMode s a).2 = none) :
    block (ld r a :: xs) s =
    gate (s.mem.canRead (ea s a) 8)
      (block xs (({s with status := .Running} : State).writeReg64 (.gpr r)
        (s.mem.readSized .X64 false (ea s a))).advancePC) := by
  generalize hs : ({s with status := .Running} : State) = t
  have ha : checkAddrSPAligned t a = true := by subst t; exact ok
  have he : evalAddrMode t a = (ea s a, none) := by
    subst t; exact Prod.ext rfl nw
  have hm : t.mem = s.mem := by subst t; rfl
  rw [block, hs]
  cases h : s.mem.canRead (ea s a) 8 <;>
    simp only [ld, exec, execInstWithSvc, execLdr, ha, he, hm, show MemWidth.X64.bytes = 8 by rfl,
      h, gate, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
    subst t <;> rfl

theorem readD (r : R) (a : AddrMode) (xs : List Instr) (s : State)
    (ok : checkAddrSPAligned s a = true) (nw : (evalAddrMode s a).2 = none) :
    block (fld r a :: xs) s =
    gate (s.mem.canRead (ea s a) 8)
      (block xs (({s with status := .Running} : State).writeVReg128 r
        (s.mem.readSimdSized .D64 (ea s a))).advancePC) := by
  generalize hs : ({s with status := .Running} : State) = t
  have ha : checkAddrSPAligned t a = true := by subst t; exact ok
  have he : evalAddrMode t a = (ea s a, none) := by
    subst t; exact Prod.ext rfl nw
  have hm : t.mem = s.mem := by subst t; rfl
  rw [block, hs]
  cases h : s.mem.canRead (ea s a) 8 <;>
    simp only [fld, exec, execInstWithSvc, ha, he, hm, show SimdMemSize.D64.bytes = 8 by rfl,
      h, gate, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
    subst t <;> rfl

def next (i : Instr) (s : State) := exec i {s with status := .Running}

theorem pureStep (i : Instr) (xs : List Instr) (s : State)
    (ok : ∀ u, (next i u).status = .Running) :
    block (i :: xs) s = block xs (next i s) := by
  rw [block]
  unfold next at *
  simp only [ok]

def cmp8 := Instr.addSubImm .W64 .SUBS .xzr (.gpr 8) 8 false
def lookupL := [
  Instr.moveWide .W32 .MOVZ (.gpr 10) 24 0, cmp8,
  .dataProc3 .W64 .MADD (.gpr 9) (.gpr 9) (.gpr 10) .xzr,
  ld 10 (off 19 72), ld 10 (ix 10 9 0), ld 9 (off 19 48)]
def lookupR := [
  ld 10 (off 19 72), Instr.addSubShift .W64 .ADD (.gpr 9) (.gpr 9) (.gpr 9) .LSL 1,
  cmp8, ld 10 (ix 10 9 3), ld 9 (off 19 48), .nop]

def mul24 (x : W) := (0#64 + x * 24#64) <<< 0
def row24 (x : W) := (AddWithCarry64 x (x <<< 1) false).1 <<< 3
theorem addrEq (x : W) : mul24 x = row24 x := by
  simp only [mul24, row24, AddWithCarry64]
  bv_decide

theorem gateEq {p q : Bool} {s t : State} (hp : p = q) (hs : s = t) :
    gate p (some s) = gate q (some t) := by rw [hp, hs]

-- The dead temporary values in x9 and x10 differ, but the second and third
-- loads overwrite them. The effective address agrees even on 64-bit wrap.
theorem lookup (s : State) : block lookupL s = block lookupR s := by
  unfold lookupL lookupR
  rw [pureStep _ _ _ (by intro; rfl), pureStep _ _ _ (by intro; rfl), pureStep _ _ _ (by intro; rfl)]
  rw [readX _ _ _ _ (by rfl) (by rfl), readX _ _ _ _ (by rfl) (by rfl),
      readX _ _ _ _ (by rfl) (by rfl), readX _ _ _ _ (by rfl) (by rfl)]
  rw [pureStep _ _ _ (by intro; rfl), pureStep _ _ _ (by intro; rfl)]
  rw [readX _ _ _ _ (by rfl) (by rfl), readX _ _ _ _ (by rfl) (by rfl), pureStep _ _ _ (by intro; rfl)]
  simp only [joint, block_nil]
  simp (config := { decide := true }) only [next, cmp8, exec, execInstWithSvc, execMoveWide,
    execDataProc3, execAddSubImm, execAddSubShift, State.advancePC, State.writeReg64, State.writeReg,
    State.readReg, State.readReg64, State.setPState, ea, evalAddrMode, off, ix, extendVal,
    RegFile.read, RegFile.write, evalAddSub, shiftVal, ↓reduceIte]
  let x := s.regs.read 9
  let base := s.regs.read 19
  let tab := s.mem.readSized .X64 false (base + 72)
  let ok := fun i => s.mem.canRead (base + 72) 8 &&
    (s.mem.canRead (tab + i) 8 && s.mem.canRead (base + 48) 8)
  refine gateEq ?_ ?_
  · exact show ok (mul24 x) = ok (row24 x) from congrArg ok (addrEq x)
  apply State.ext
  · let val := fun i => s.mem.readSized .X64 false (tab + i)
    let seq := s.mem.readSized .X64 false (base + 48)
    change (((((s.regs.write 10 24).write 9 (0 + x * 24)).write 10 tab).write 10 (val (mul24 x))).write 9 seq) =
      ((((s.regs.write 10 tab).write 9 (AddWithCarry64 x (x <<< 1) false).1).write 10 (val (row24 x))).write 9 seq)
    rw [addrEq]
    apply RegFile.ext
    funext i
    by_cases h : i = 9 <;> by_cases g : i = 10 <;> simp only [RegFile.write, h, g, ↓reduceIte]
  all_goals rfl

def shift := Instr.bitfield .W64 .UBFM (.gpr 9) (.gpr 8) 61 60
def inc := Instr.addSubImm .W32 .ADD (.gpr 26) (.gpr 8) 1 false
def mul := Instr.fpDataProc2 1 1 0 0 0
def lower := Instr.fpDataProc3 1 false 3 false 0 2 0
def upper := Instr.fpDataProc3 1 false 2 false 0 1 0
def store := Instr.strSimd .D64 0 (ix 22 9 0)

def gridL := [shift, ld 10 (off 20 0), inc, ld 11 (ix 23 9 0),
  fld 0 (ix 10 9 0), fld 1 (ix 28 9 0), ld 12 (ix 25 9 0),
  fld 2 (ix 10 11 3), fld 3 (ix 27 9 0), mul, fld 1 (ix 10 12 3),
  lower, fld 2 (ix 24 9 0), upper, store]
def gridR := [shift, ld 10 (off 20 0), fld 1 (ix 28 8 3), ld 11 (ix 23 8 3),
  fld 0 (ix 10 8 3), fld 3 (ix 27 9 0), ld 12 (ix 25 9 0),
  fld 2 (ix 10 11 3), mul, inc, fld 1 (ix 10 12 3),
  lower, fld 2 (ix 24 9 0), upper, store]

theorem shiftEq (d x : W) : evalBitfield .W64 .UBFM d x 61 60 = x <<< 3 := rfl

theorem sameStore {a b : Bool} {s t : State} (h : a = b) (e : s = t) :
    gate a (block [store] s) = gate b (block [store] t) := by rw [h,e]

-- Compare the read guards up to permutation, then equate the states before
-- the common store. In particular the same FP operations update FPSR.
theorem grid (s : State) : block gridL s = block gridR s := by
  unfold gridL gridR
  simp only [fun r b n xs s => readX r (off b n) xs s (by rfl) (by rfl),
    fun r b x k xs s => readX r (ix b x k) xs s (by rfl) (by rfl),
    fun r b x k xs s => readD r (ix b x k) xs s (by rfl) (by rfl),
    fun xs s => pureStep shift xs s (by intro; rfl),
    fun xs s => pureStep inc xs s (by intro; rfl),
    fun xs s => pureStep mul xs s (by intro; rfl),
    fun xs s => pureStep lower xs s (by intro; rfl),
    fun xs s => pureStep upper xs s (by intro; rfl), joint]
  simp (config := { decide := true }) only [next, shift, inc, mul, lower, upper,
    exec, execInstWithSvc, execBitfield, execAddSubImm, State.advancePC, State.writeReg64,
    State.writeReg, State.readReg, State.readReg64, State.readReg32, State.readVReg64, State.writeVReg64,
    State.readVReg128, State.writeVReg128, State.orFpsr, ea, evalAddrMode, off, ix, extendVal,
    RegFile.read, RegFile.write, VRegFile.read, VRegFile.write, evalAddSub, ↓reduceIte]
  simp only [shiftEq, BitVec.shiftLeft_zero]
  refine sameStore ?_ ?_
  · simp only [Bool.and_left_comm, Bool.and_assoc, Bool.and_comm]
  apply State.ext
  case regs =>
    apply RegFile.ext
    funext i
    by_cases h : i = 26#5 <;> simp [h]
  case vregs =>
    apply VRegFile.ext
    funext i
    by_cases h : i = 0#5 <;> by_cases g : i = 1#5 <;> by_cases k : i = 2#5 <;> simp [h,g,k]
  all_goals rfl

-- Thomas back substitution. The two additions consume the old index before
-- SUBS updates it. A NOP preserves the size and branch target of the loop.
def plus (d b i : R) (k : Nat) :=
  Instr.addSubShift .W64 .ADD (.gpr d) (.gpr b) (.gpr i) .LSL k
def decIndex := Instr.addSubImm .W64 .SUBS (.gpr 9) (.gpr 9) 1 false
def scale := Instr.bitfield .W64 .UBFM (.gpr 10) (.gpr 9) 61 60
def backL := [scale, decIndex, plus 11 8 10 0, plus 10 19 10 0]
def backR := [plus 10 19 9 3, plus 11 8 9 3, Instr.nop, decIndex]

theorem back (s : State) : block backL s = block backR s := by
  unfold backL backR
  simp only [fun xs u => pureStep scale xs u (by intro; rfl),
    fun xs u => pureStep decIndex xs u (by intro; rfl),
    fun xs u => pureStep .nop xs u (by intro; rfl),
    fun d b i k xs u => pureStep (plus d b i k) xs u (by intro; rfl), block_nil]
  simp (config := { decide := true }) only [next, scale, decIndex, plus, exec, execInstWithSvc,
    execBitfield, execAddSubImm, execAddSubShift, State.advancePC, State.writeReg64,
    State.writeReg, State.readReg, State.readReg64, State.setPState, RegFile.read, RegFile.write,
    evalAddSub, shiftVal, shift64, shiftEq, ↓reduceIte]
  apply congrArg some
  apply State.ext
  case regs =>
    apply RegFile.ext
    funext i
    by_cases h : i = 10#5 <;> by_cases g : i = 9#5 <;> simp [h,g]
  all_goals rfl

-- Two independent mag01 lookups can start before the merge of MT words.
def maskLow (r : R) := Instr.logicalImm .W64 .AND (.gpr 13) (.gpr r) 0x7ffffffe
def merge (d r : R) := Instr.logicalShift .W64 .ORR (.gpr d) (.gpr 13) (.gpr r) .LSL 0
def mag (r : R) := ld r (ix 8 r 3)
def pairL := [maskLow 13, merge 11 11, maskLow 10, mag 14, merge 13 18, mag 16]
def pairR := [mag 14, maskLow 13, mag 16, merge 11 11, maskLow 10, merge 13 18]

theorem pair (s : State) : block pairL s = block pairR s := by
  unfold pairL pairR mag
  simp only [fun r xs u => readX r (ix 8 r 3) xs u (by rfl) (by rfl),
    fun r xs u => pureStep (maskLow r) xs u (by intro; rfl),
    fun d r xs u => pureStep (merge d r) xs u (by intro; rfl), joint, block_nil]
  simp (config := { decide := true }) only [next, maskLow, merge, exec, execInstWithSvc,
    execLogicalImm, execLogicalShift, State.advancePC, State.writeReg64, State.writeReg,
    State.readReg, State.readReg64, ea, evalAddrMode, ix, extendVal,
    RegFile.read, RegFile.write, evalLogical, shiftVal, ↓reduceIte]
  refine gateEq rfl ?_
  apply State.ext
  case regs =>
    apply RegFile.ext
    funext i
    by_cases h : i = 14#5 <;> by_cases g : i = 16#5 <;> simp [h,g]
  all_goals rfl

-- Move the constant load after the independent denominator FMA. The rounding
-- points, operands and sticky flag updates keep their original order.
def numerator := Instr.fpDataProc3 1 false 2 false 4 1 1
def denominator := Instr.fpDataProc3 1 false 2 false 5 3 3
def loadOne := Instr.fpImm 1 0x70 4
def hornerL := [numerator, loadOne, denominator]
def hornerR := [numerator, denominator, loadOne]

theorem horner (s : State) : block hornerL s = block hornerR s := by
  unfold hornerL hornerR
  simp only [fun xs u => pureStep numerator xs u (by intro; rfl),
    fun xs u => pureStep denominator xs u (by intro; rfl),
    fun xs u => pureStep loadOne xs u (by intro; rfl), block_nil]
  simp (config := { decide := true }) only [next, numerator, denominator, loadOne,
    exec, execInstWithSvc, State.advancePC, State.readVReg64, State.writeVReg64,
    State.readVReg128, State.writeVReg128, State.orFpsr, VRegFile.read, VRegFile.write, ↓reduceIte]
  apply congrArg some
  apply State.ext
  case vregs =>
    apply VRegFile.ext
    funext i
    by_cases h : i = 3#5 <;> simp [h]
  all_goals rfl

-- In TridiagonalOperator::solveFor, compute the upper coefficient address
-- from the unmodified index in parallel with the scaled result offset.
def stride := Instr.bitfield .W64 .UBFM (.gpr 12) (.gpr 8) 61 60
def decrement := Instr.addSubImm .W64 .SUB (.gpr 8) (.gpr 8) 1 false
def triIndexL := [stride, decrement, plus 13 10 12 0]
def triIndexR := [stride, plus 13 10 8 3, decrement]

theorem triIndex (s : State) : block triIndexL s = block triIndexR s := by
  unfold triIndexL triIndexR
  simp only [fun xs u => pureStep stride xs u (by intro; rfl),
    fun xs u => pureStep decrement xs u (by intro; rfl),
    fun d b i k xs u => pureStep (plus d b i k) xs u (by intro; rfl), block_nil]
  simp (config := { decide := true }) only [next, stride, decrement, plus, exec, execInstWithSvc,
    execBitfield, execAddSubImm, execAddSubShift, State.advancePC, State.writeReg64,
    State.writeReg, State.readReg, State.readReg64, RegFile.read, RegFile.write,
    evalAddSub, shiftVal, shift64, shiftEq, ↓reduceIte]
  apply congrArg some
  apply State.ext
  case regs =>
    apply RegFile.ext
    funext i
    by_cases h : i = 8#5 <;> simp [h]
  all_goals rfl

/- A whole symbol is split at the two boundaries of the straight-line edit.
   Only the unchanged instructions may require linker fixups. -/
abbrev Binary := Array (BitVec 32)

structure FunctionBody where
  before : Binary
  edit : Binary
  afterEdit : Binary

def splitAt (code : Binary) (start len : Nat) : FunctionBody :=
  ⟨code.extract 0 start, code.extract start (start + len), code.extract (start + len) code.size⟩

structure Environment where
  base : W
  relocate : Nat → BitVec 32 → BitVec 32
  call : State → Option State

/-- Allow the immediate fields used by these objects to vary.
    The resolver is common and leaves non-relocated sites alone in a link.
    No resolver can redirect an internal branch or change its opcode. -/
def resolve (env : Environment) (j : Nat) (word : BitVec 32) : Option Instr := do
  let i ← decode word
  let mask : BitVec 32 := match i with
    | .adr true .. => 0x60ffffe0
    | .addSubImm .W64 .ADD _ _ _ false => 0x003ffc00
    | .ldrSimd .D64 _ (.Offset ..) => 0x003ffc00
    | .ldr .W64 .X64 false _ (.Offset ..) => 0x003ffc00
    | .bl _ => 0x03ffffff
    | _ => 0
  decode ((word &&& ~~~mask) ||| (env.relocate j word &&& mask))

/-- Return the complete machine state at RET. A BL invokes the common callee
    model on the post-BL state (including its actual LR and target PC).
    A fault, non-returning call or entry inside the edit has no normal result. -/
def run (env : Environment) (before afterEdit : Binary) (len : Nat)
    (edit : State → Option State) : Nat → State → Option State
  | 0, _ => none
  | fuel + 1, s => do
    guard (s.status == .Running)
    let offset := (s.pc - env.base).toNat
    guard (offset % 4 == 0)
    let j := offset / 4
    let resume := run env before afterEdit len edit fuel
    if j == before.size then
      resume (← edit s)
    else
      let word ← if j < before.size then before[j]?
        else if j < before.size + len then none
        else afterEdit[j - (before.size + len)]?
      let i ← resolve env j word
      let t := exec i s
      guard (t.status == .Running)
      match i with
      | .ret _ => some t
      | .bl _ => resume ((← env.call t).setPC (s.pc + 4))
      | _ => resume t

def execute (env : Environment) (fn : FunctionBody) (fuel : Nat) (s : State) : Option State :=
  run env fn.before fn.afterEdit fn.edit.size
    (fun u => (fn.edit.toList.mapM decode).bind (fun xs => block xs u))
    fuel (s.setPC env.base)

-- Substitution of equal state transformers in the common runner covers
-- every visit to the edit, for arbitrary fuel and initial state.
theorem compose {l r : FunctionBody} {a b : List Instr}
    (outside : l.before = r.before ∧ l.afterEdit = r.afterEdit ∧ l.edit.size = r.edit.size)
    (left : l.edit.toList.mapM decode = some a)
    (right : r.edit.toList.mapM decode = some b)
    (equal : ∀ s, block a s = block b s)
    (env : Environment) (fuel : Nat) (s : State) :
    execute env l fuel s = execute env r fuel s := by
  simp only [execute, outside.1, outside.2.1, outside.2.2, left, right, Option.bind_some, equal]

/-- All direct branches stay in this symbol and avoid the middle of the edit.
    BL resumes at the following instruction or falls off the symbol for the
    final _Unwind_Resume call. There are no indirect jumps. -/
def checkEdges (code : Binary) (start len : Nat) : Bool :=
  (List.range code.size).all fun j =>
    let target := fun (delta : W) =>
      let k := (BitVec.ofNat 64 (4*j) + delta).toNat
      k % 4 == 0 && k < 4 * code.size && (k ≤ 4 * start || 4 * (start + len) ≤ k)
    match code[j]?.bind decode with
    | none | some (.br _) | some (.blr _) => false
    | some (.b d) => target d
    | some (.bCond _ d) | some (.cbz _ _ _ d) | some (.tbz _ _ _ _ d) =>
      target d && target 4
    | some (.bl _) => j + 1 == code.size || target 4
    | some (.ret _) => true
    | _ => (start ≤ j && j < start + len) || target 4
