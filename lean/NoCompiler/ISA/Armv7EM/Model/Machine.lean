import NoCompiler.ISA.Armv7EM.Isa
import NoCompiler.Core.Reach
import NoCompiler.Machine.Memory.Basic

/-
ARMv7E-M / Thumb-2 architectural machine state, permissions, execution semantics, and step
relations (`Step` over a code image and permission, and `HwStep` fetching bytes from RAM).

Design choices (part of the trusted base of an ARMv7E-M result):
* 32-bit byte-addressed little-endian memory (`Addr32 → Byte`) and 32-bit core registers `r0..r14`
  plus 32-bit even `pc`, APSR flags `N, Z, C, V, Q`, and `EPSR.IT[7:0]` (`itState`).
* Cortex-M4 and Cortex-M7 share this single ARMv7E-M architectural model; microarchitectural
  timing (pipeline, dual-issue, cache/TCM latency) is not modeled here.
* Explicit profile gating: `Step prof` and `HwStep prof` only step when `prof.allowsFeature i.feature`
  is `true`. Floating-point (`.fp`) and system/exception/barrier/exclusive (`.system`) instructions
  never step; DSP instructions (`.dsp`) step only when `prof.dsp = true`.
* Thumb interworking & exceptions (ARMv7-M):
  - `BL` sets `LR := (pc + 4) ||| 1` (Thumb bit set).
  - `BLX Rm` checks `Rm[0] = 1` (fail-closed on even target: UsageFault INVSTATE), sets
    `LR := (pc + 2) ||| 1`, and sets `PC := Rm &&& ~1`.
  - `BX Rm` and `POP/LDM {..., pc}` check `target < 0xF0000000` (fail-closed on `EXC_RETURN`)
    and `target[0] = 1` (fail-closed on INVSTATE), then set `PC := target &&& ~1`.
* Memory alignment: single loads/stores require natural alignment (`aligned32 ea width`), and
  `LDRD`/`STRD`/`PUSH`/`POP`/`LDM`/`STM` require 4-byte alignment (matches `CCR.UNALIGN_TRP = 1`
  and `Tag_CPU_unaligned_access = 0`).
* Division by zero (`SDIV`/`UDIV` with divisor 0) fails closed (no step), which is sound for both
  `CCR.DIV_0_TRP = 0` and `CCR.DIV_0_TRP = 1`.
-/
namespace NoCompiler.ISA.Armv7EM

/-! ## 32-bit alignment, regions, permissions, and code domains -/

def aligned32 (a : Addr32) (n : Nat) : Prop := a.toNat % n = 0

instance (a : Addr32) (n : Nat) : Decidable (aligned32 a n) :=
  inferInstanceAs (Decidable (a.toNat % n = 0))

/-- Regions, permissions and code domains are the shared 32-bit ones (`isa/shared/NoCompiler/Machine/Memory/Basic.lean`). -/
abbrev Region32 := Machine.Region 32
abbrev Perm32 := Machine.Perm 32
abbrev Dom32 := Machine.Dom 32

namespace Perm32
abbrev top : Perm32 := Machine.Perm.top 32

theorem top_readable (x : Addr32) : top.readable x := Machine.Perm.top_readable x
theorem top_writable (x : Addr32) : top.writable x := Machine.Perm.top_writable x
theorem top_canRead (a : Addr32) (n : Nat) : top.canRead a n := Machine.Perm.top_canRead a n
theorem top_canWrite (a : Addr32) (n : Nat) : top.canWrite a n := Machine.Perm.top_canWrite a n
end Perm32

/-! ## Little-endian 32-bit memory helpers -/

export Machine (readLE writeLE writeLE_other readLE_congr readLE_writeLE_same)

def read8 (m : Addr32 → Byte) (a : Addr32) : Word32 := BitVec.ofNat 32 (readLE m a 1)
def read16 (m : Addr32 → Byte) (a : Addr32) : Word32 := BitVec.ofNat 32 (readLE m a 2)
def read32 (m : Addr32 → Byte) (a : Addr32) : Word32 := BitVec.ofNat 32 (readLE m a 4)

def readHalf (m : Addr32 → Byte) (a : Addr32) : Halfword := BitVec.ofNat 16 (readLE m a 2)

/-- Code image `c` is loaded verbatim in memory `m`. -/
def Code.Loaded (c : Code) (m : Addr32 → Byte) : Prop :=
  ∀ pc hw, c.fetch16 pc = some hw → readHalf m pc = hw

/-- No byte writable by `P` overlaps code image `c` (W^X). -/
def Protected (c : Code) (P : Perm32) : Prop :=
  ∀ x, P.writable x → ¬ c.mem x

/-! ## ARMv7E-M architectural state -/

structure State where
  regs    : Reg4 → Word32
  pc      : Addr32
  flagN   : Bool
  flagZ   : Bool
  flagC   : Bool
  flagV   : Bool
  flagQ   : Bool
  itState : BitVec 8
  mem     : Addr32 → Byte
  halted  : Bool := false
  /-- The local exclusive monitor is in the Exclusive Access state (set by `LDREX`, cleared by
      `STREX` and `CLREX`). It does not record an address: as on Cortex-M, a `STREX` after an
      `LDREX` succeeds whatever its address (whether a different address succeeds is
      IMPLEMENTATION DEFINED). The model has no exceptions, which would also clear it. -/
  excl    : Bool := false
  /-- PRIMASK (bit 0: configurable-priority exceptions masked). The model has no exceptions, so
      only `MRS` reads it. -/
  primask : Bool := false

namespace State

def reg (s : State) (r : Reg4) : Word32 :=
  if r = NoCompiler.ISA.Armv7EM.Reg4.pc then s.pc + 4#32 else s.regs r

def setReg (s : State) (r : Reg4) (v : Word32) : State :=
  if r = NoCompiler.ISA.Armv7EM.Reg4.pc then s else { s with regs := fun x => if x = r then v else s.regs x }

def setPc (s : State) (p : Addr32) : State := { s with pc := p }
/-- Set or clear the local exclusive monitor. -/
def setExcl (s : State) (b : Bool) : State := { s with excl := b }
/-- Set PRIMASK. -/
def setPrimask (s : State) (b : Bool) : State := { s with primask := b }
def setMem (s : State) (m : Addr32 → Byte) : State := { s with mem := m }

def setNZCV (s : State) (n z c v : Bool) : State :=
  { s with flagN := n, flagZ := z, flagC := c, flagV := v }

def setNZC (s : State) (n z c : Bool) : State :=
  { s with flagN := n, flagZ := z, flagC := c }

def setQ (s : State) (sat : Bool) : State :=
  if sat then { s with flagQ := true } else s

def inITBlock (s : State) : Bool := (s.itState.toNat &&& 0xF) != 0

def lastInITBlock (s : State) : Bool := (s.itState.toNat &&& 0xF) == 0b1000

def currentCond (s : State) : Cond :=
  if s.inITBlock then BitVec.ofNat 4 (s.itState.toNat >>> 4) else 0b1110#4

def itAdvance (it : BitVec 8) : BitVec 8 :=
  if (it.toNat &&& 0x7) == 0 then 0#8
  else
    let top3 := it.toNat &&& 0xE0
    let low5 := (it.toNat &&& 0x1F) <<< 1
    BitVec.ofNat 8 (top3 ||| (low5 &&& 0x1F))

def advanceIT (s : State) : State :=
  if s.inITBlock then { s with itState := itAdvance s.itState } else s

@[simp] theorem reg_setReg_eq (s : State) {r : Reg4} (hr : r ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) (v : Word32) :
    (s.setReg r v).reg r = v := by
  simp [reg, setReg, hr]

@[simp] theorem reg_setReg_ne (s : State) {r x : Reg4} (hx : x ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) (hne : x ≠ r) (v : Word32) :
    (s.setReg r v).reg x = s.reg x := by
  by_cases hr : r = NoCompiler.ISA.Armv7EM.Reg4.pc
  · simp [setReg, hr]
  · simp [reg, setReg, hr, hx, hne]

end State

/-! ## ARMv7E-M arithmetic, shifts, conditions, saturation, and DSP helpers -/

def condHolds (c : Cond) (n z cv v : Bool) : Bool :=
  match c.toNat with
  | 0x0 => z
  | 0x1 => !z
  | 0x2 => cv
  | 0x3 => !cv
  | 0x4 => n
  | 0x5 => !n
  | 0x6 => v
  | 0x7 => !v
  | 0x8 => cv && !z
  | 0x9 => !cv || z
  | 0xA => n == v
  | 0xB => n != v
  | 0xC => !z && (n == v)
  | 0xD => z || (n != v)
  | 0xE => true
  | _   => false

/-- ARMv7-M `AddWithCarry`: returns `(result, carry_out, overflow)`. -/
def addWithCarry (x y : Word32) (cin : Bool) : Word32 × Bool × Bool :=
  let c : Nat := if cin then 1 else 0
  let usum : Nat := x.toNat + y.toNat + c
  let ssum : Int := x.toInt + y.toInt + Int.ofNat c
  let res : Word32 := BitVec.ofNat 32 usum
  let cout : Bool := decide (usum ≥ 2 ^ 32)
  let ovf : Bool := decide (res.toInt ≠ ssum)
  (res, cout, ovf)

/-- ARMv7-M `Shift_C` for shift amount `amt` (returns `(result, carry_out)`). -/
def shiftC (x : Word32) (st : ShiftType) (amt : Nat) (cin : Bool) : Word32 × Bool :=
  if amt == 0 then (x, cin)
  else match st with
  | .lsl =>
    if amt < 32 then (x <<< amt, x.getLsbD (32 - amt))
    else if amt == 32 then (0#32, x.getLsbD 0)
    else (0#32, false)
  | .lsr =>
    if amt < 32 then (x >>> amt, x.getLsbD (amt - 1))
    else if amt == 32 then (0#32, x.msb)
    else (0#32, false)
  | .asr =>
    if amt < 32 then (x.sshiftRight amt, x.getLsbD (amt - 1))
    else (if x.msb then BitVec.allOnes 32 else 0#32, x.msb)
  | .ror =>
    let m := amt % 32
    let r := if m == 0 then x else (x >>> m) ||| (x <<< (32 - m))
    (r, r.msb)

/-- Signed saturation to `n` bits (`1 ≤ n ≤ 32`): clamps to `[-2^(n-1), 2^(n-1)-1]`. -/
def signedSat (x : Int) (n : Nat) : Word32 × Bool :=
  if n == 0 || n > 32 then (0#32, false)
  else
    let hi : Int := Int.ofNat (2 ^ (n - 1) - 1)
    let lo : Int := -(Int.ofNat (2 ^ (n - 1)))
    if x > hi then (BitVec.ofInt 32 hi, true)
    else if x < lo then (BitVec.ofInt 32 lo, true)
    else (BitVec.ofInt 32 x, false)

/-- Unsigned saturation to `n` bits (`0 ≤ n ≤ 31`): clamps to `[0, 2^n - 1]`. -/
def unsignedSat (x : Int) (n : Nat) : Word32 × Bool :=
  if n > 31 then (0#32, false)
  else
    let hi : Int := Int.ofNat (2 ^ n - 1)
    if x > hi then (BitVec.ofInt 32 hi, true)
    else if x < 0 then (0#32, true)
    else (BitVec.ofInt 32 x, false)

def signExtendHalf (x : Word32) (top : Bool) : Int :=
  let h : BitVec 16 := if top then x.extractLsb' 16 16 else x.extractLsb' 0 16
  h.toInt

/-- Sign-extend the low or high 16-bit halfword of `x` to 64 bits. -/
def signExtendHalf64 (x : Word32) (top : Bool) : BitVec 64 :=
  (if top then x.extractLsb' 16 16 else x.extractLsb' 0 16).signExtend 64

/-- Signed 16x16 -> 64 product for `SMLAL<x><y>`. -/
def mulHalfWide (x y : Word32) (nTop mTop : Bool) : BitVec 64 :=
  signExtendHalf64 x nTop * signExtendHalf64 y mTop

/-- Signed dual 16x16 -> 64 sum of products for `SMLALD{X}`. -/
def mulDualWide (x y : Word32) (swap : Bool) : BitVec 64 :=
  signExtendHalf64 x false * signExtendHalf64 y swap +
  signExtendHalf64 x true * signExtendHalf64 y (!swap)

def popcount16 (mask : BitVec 16) : Nat :=
  (List.range 16).foldl (fun acc i => if mask.getLsbD i then acc + 1 else acc) 0

def regListIndices (mask : BitVec 16) : List Reg4 :=
  (List.range 16).filterMap fun i =>
    if h : i < 16 then if mask.getLsbD i then some ⟨i, h⟩ else none else none

theorem popcount16_eq_length (rl : BitVec 16) :
    popcount16 rl = (regListIndices rl).length := by
  unfold popcount16 regListIndices
  suffices ∀ (l : List Nat) (acc : Nat), (∀ i ∈ l, i < 16) →
      l.foldl (fun a i => if rl.getLsbD i then a + 1 else a) acc =
      acc + (l.filterMap (fun i => if h : i < 16 then if rl.getLsbD i then some (⟨i, h⟩ : Reg4) else none else none)).length by
    simpa using this (List.range 16) 0 (fun i hi => List.mem_range.1 hi)
  intro l
  induction l with
  | nil => intro acc _; simp
  | cons x xs ih =>
    intro acc hlt
    have hx : x < 16 := hlt x (List.mem_cons_self ..)
    simp only [List.foldl_cons, List.filterMap_cons, hx, ↓reduceDIte]
    cases rl.getLsbD x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih acc (fun i hi => hlt i (List.mem_cons_of_mem _ hi))
    · simp only [↓reduceIte, List.length_cons]
      rw [ih (acc + 1) (fun i hi => hlt i (List.mem_cons_of_mem _ hi))]; omega

def alignDown4 (a : Addr32) : Addr32 := a &&& 0xFFFFFFFC#32

/-- Effective address of a single load/store (returns `(ea, writeback?)`). -/
def evalAddrMode (s : State) (rn : Reg4) : AddrMode → Addr32 × Option Addr32
  | .off imm => (s.reg rn + BitVec.ofInt 32 imm, none)
  | .pre imm =>
    let ea := s.reg rn + BitVec.ofInt 32 imm
    (ea, some ea)
  | .post imm =>
    let ea := s.reg rn
    (ea, some (ea + BitVec.ofInt 32 imm))
  | .reg rm sh =>
    (s.reg rn + (s.reg rm <<< sh), none)

def evalDualMode (s : State) (rn : Reg4) : DualMode → Addr32 × Option Addr32
  | .off imm => (s.reg rn + BitVec.ofInt 32 imm, none)
  | .pre imm =>
    let ea := s.reg rn + BitVec.ofInt 32 imm
    (ea, some ea)
  | .post imm =>
    let ea := s.reg rn
    (ea, some (ea + BitVec.ofInt 32 imm))

/-- ARMv7-M `BXWritePC` / `LoadWritePC`: rejects `EXC_RETURN` (≥ 0xF0000000) and requires Thumb
    bit 0 = 1 (INVSTATE UsageFault otherwise). -/
def bxWritePC (target : Word32) : Option Addr32 :=
  if target.toNat ≥ 0xF0000000 then none
  else if !target.getLsbD 0 then none
  else some (target &&& 0xFFFFFFFE#32)

def evalLog (op : LogOp) (a b : Word32) : Word32 :=
  match op with
  | .and_ => a &&& b
  | .bic  => a &&& (~~~b)
  | .orr  => a ||| b
  | .orn  => a ||| (~~~b)
  | .eor  => a ^^^ b

def clz32 (x : Word32) : Nat :=
  let rec go : Nat → Nat
    | 0 => 32
    | k + 1 => if x.getLsbD k then 31 - k else go k
  go 32

def rbit32 (x : Word32) : Word32 :=
  (List.range 32).foldl (fun acc i => if x.getLsbD i then acc ||| (1#32 <<< (31 - i)) else acc) 0#32

def rev32 (kind : RevKind) (x : Word32) : Word32 :=
  let b0 := x.extractLsb' 0 8
  let b1 := x.extractLsb' 8 8
  let b2 := x.extractLsb' 16 8
  let b3 := x.extractLsb' 24 8
  match kind with
  | .rev   => b0 ++ b1 ++ b2 ++ b3
  | .rev16 => b2 ++ b3 ++ b0 ++ b1
  | .revsh => (b0 ++ b1).signExtend 32
  | .rbit  => rbit32 x

def loadMemVal (m : Addr32 → Byte) (a : Addr32) (w : MemWidth) (signed : Bool) : Word32 :=
  match w, signed with
  | .b, false => read8 m a
  | .b, true  => (BitVec.ofNat 8 (readLE m a 1)).signExtend 32
  | .h, false => read16 m a
  | .h, true  => (BitVec.ofNat 16 (readLE m a 2)).signExtend 32
  | .w, _     => read32 m a

/-! ## Permission footprint (`Access` / `InstrOk`) -/

inductive Access
  | none
  | pure
  | rd (a : Addr32) (n : Nat)
  | wr (a : Addr32) (n : Nat)

/-- Memory access required by `i` at state `s`. A skipped IT-block instruction touches no memory. -/
def access (prof : Profile) (i : Instr) (s : State) : Access :=
  if !prof.allowsFeature i.feature then .none
  else if s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV then
    match i with
    | .it .. | .cbz .. | .bCond .. => .none
    | _ => if i.isBranch && !s.lastInITBlock then .none else .pure
  else
    match i with
    | .ldr w _ _ rn mode _ => .rd (evalAddrMode s rn mode).1 w.bytes
    | .str w _ rn mode _ => .wr (evalAddrMode s rn mode).1 w.bytes
    | .ldrLit w _ _ imm _ => .rd (alignDown4 (s.pc + 4#32) + BitVec.ofInt 32 imm) w.bytes
    | .ldrd _ _ rn mode => .rd (evalDualMode s rn mode).1 8
    | .strd _ _ rn mode => .wr (evalDualMode s rn mode).1 8
    | .push rl _ =>
      let n := 4 * popcount16 rl
      .wr (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp - BitVec.ofNat 32 n) n
    | .pop rl _ => .rd (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp) (4 * popcount16 rl)
    | .ldm rn rl _ _ => .rd (s.reg rn) (4 * popcount16 rl)
    | .stm rn rl _ _ => .wr (s.reg rn) (4 * popcount16 rl)
    | .ldrex w _ rn imm => .rd (s.reg rn + BitVec.ofNat 32 imm) w.bytes
    | .strex w _ _ rn imm => if s.excl then .wr (s.reg rn + BitVec.ofNat 32 imm) w.bytes else .pure
    | .fpUnsupported _ | .sysUnsupported _ _ => .none
    | _ => .pure

def InstrOk (prof : Profile) (P : Perm32) (i : Instr) (s : State) : Prop :=
  match access prof i s with
  | .none => False
  | .pure => True
  | .rd a n => P.canRead a n
  | .wr a n => P.canWrite a n

theorem InstrOk.mono {prof : Profile} {P Q : Perm32} (h : P.le Q) {i : Instr} {s : State}
    (hi : InstrOk prof P i s) : InstrOk prof Q i s := by
  unfold InstrOk at hi ⊢
  cases hacc : access prof i s with
  | none => rw [hacc] at hi; exact hi
  | pure => trivial
  | rd a n => rw [hacc] at hi; exact Machine.Perm.canRead_mono h hi
  | wr a n => rw [hacc] at hi; exact Machine.Perm.canWrite_mono h hi

def extendWord (x : Word32) (signed half : Bool) (rot : Nat) (carry : Bool) : Word32 :=
  let (rotated, _) := shiftC x .ror rot carry
  let res : Word32 :=
    match signed, half with
    | false, false => (rotated.extractLsb' 0 8).setWidth 32
    | true,  false => (rotated.extractLsb' 0 8).signExtend 32
    | false, true  => (rotated.extractLsb' 0 16).setWidth 32
    | true,  true  => (rotated.extractLsb' 0 16).signExtend 32
  res

/-- The low byte of `x`, sign- or zero-extended to 32 bits. -/
def extendByte (signed : Bool) (x : Word32) : Word32 :=
  if signed then (x.setWidth 8).signExtend 32 else (x.setWidth 8).setWidth 32

/-- SXTAB16/UXTAB16 (`n` the addend, 0 for SXTB16/UXTB16): halfword `i` of the result is
    halfword `i` of `n` plus the extended byte `2i` of `x ror rot` (modulo 2^16). -/
def extendAdd16Word (n x : Word32) (signed : Bool) (rot : Nat) (carry : Bool) : Word32 :=
  let r := (shiftC x .ror rot carry).1
  let lo : Word32 := ((n + extendByte signed r).setWidth 16).setWidth 32
  let hi : Word32 := (((n >>> 16) + extendByte signed (r >>> 16)).setWidth 16).setWidth 32
  (hi <<< 16) ||| lo

/-- PKHBT (`tb = false`): bottom halfword of `n`, top halfword of `m lsl amt`; PKHTB
    (`tb = true`): top halfword of `n`, bottom halfword of `m asr amt`. -/
def packHalfWord (n m : Word32) (tb : Bool) (amt : Nat) (carry : Bool) : Word32 :=
  if tb then (n &&& 0xFFFF0000#32) ||| ((shiftC m .asr amt carry).1 &&& 0xFFFF#32)
  else ((shiftC m .lsl amt carry).1 &&& 0xFFFF0000#32) ||| (n &&& 0xFFFF#32)

def saturateWord (x : Word32) (signed : Bool) (satBits : Nat) (sh : ShiftType) (amt : Nat) (carry : Bool) : Word32 × Bool :=
  let (sv, _) := shiftC x sh amt carry
  if signed then signedSat sv.toInt satBits else unsignedSat sv.toInt satBits

def mulHalfAdd (x y z : Word32) (nTop mTop : Bool) : Word32 × Bool :=
  let op1 := signExtendHalf x nTop
  let op2 := signExtendHalf y mTop
  let exact : Int := op1 * op2 + z.toInt
  let res : Word32 := BitVec.ofInt 32 exact
  let ovf : Bool := decide (res.toInt ≠ exact)
  (res, ovf)

def mulHalf (x y : Word32) (nTop mTop : Bool) : Word32 :=
  let op1 := signExtendHalf x nTop
  let op2 := signExtendHalf y mTop
  BitVec.ofInt 32 (op1 * op2)

def mulDualAdd (a b : Word32) (acc : Option Int) (x : Bool) : Word32 × Bool :=
  let r2 := if x then (shiftC b .ror 16 false).1 else b
  let p1 := signExtendHalf a false * signExtendHalf r2 false
  let p2 := signExtendHalf a true * signExtendHalf r2 true
  let exact := match acc with
    | none => p1 + p2
    | some c => p1 + p2 + c
  let res : Word32 := BitVec.ofInt 32 exact
  let ovf : Bool := decide (res.toInt ≠ exact)
  (res, ovf)

def qAddSub (rm rn : Word32) (sub dbl : Bool) : Word32 × Bool :=
  let (rnVal, q1) :=
    if dbl then signedSat (2 * rn.toInt) 32
    else (rn, false)
  let exact := if sub then rm.toInt - rnVal.toInt else rm.toInt + rnVal.toInt
  let (res, q2) := signedSat exact 32
  (res, q1 || q2)

def parallelAdd16 (rn rm : Word32) (sub : Bool) : Word32 :=
  let lo1 := rn.extractLsb' 0 16
  let hi1 := rn.extractLsb' 16 16
  let lo2 := rm.extractLsb' 0 16
  let hi2 := rm.extractLsb' 16 16
  let rLo : BitVec 16 := if sub then lo1 - lo2 else lo1 + lo2
  let rHi : BitVec 16 := if sub then hi1 - hi2 else hi1 + hi2
  rHi ++ rLo

def mulWideWord (signed : Bool) (x y : Word32) : BitVec 64 :=
  if signed then x.signExtend 64 * y.signExtend 64 else x.setWidth 64 * y.setWidth 64

/-- UMAAL's result `x * y + lo + hi` (unsigned; it never exceeds 64 bits). -/
def umaalWide (x y lo hi : Word32) : BitVec 64 :=
  mulWideWord false x y + lo.setWidth 64 + hi.setWidth 64

/-- SMMUL/SMMLA/SMMLS{R}: bits 63:32 of `(acc << 32) ± x * y`, plus `2^31` when rounding. Bits
    63:32 of the sum modulo 2^64 are those of the exact signed sum. -/
def smmulTop (x y : Word32) (acc : Option Word32) (sub round : Bool) : Word32 :=
  let a : BitVec 64 := match acc with | some r => r ++ 0#32 | none => 0#64
  let p := mulWideWord true x y
  let v := (if sub then a - p else a + p) + (if round then 0x80000000#64 else 0#64)
  v.extractLsb' 32 32

/-! ## Deterministic instruction execution (`exec`) -/

def storeRegs (m : Addr32 → Byte) (base : Addr32) (s : State) :
    List Reg4 → (Addr32 → Byte)
  | [] => m
  | r :: rs =>
    let m1 := writeLE m base (s.reg r).toNat 4
    storeRegs m1 (base + 4#32) s rs

def loadRegs (s : State) (m : Addr32 → Byte) (base : Addr32) :
    List Reg4 → State × Option Word32
  | [] => (s, none)
  | r :: rs =>
    let v := read32 m base
    if r = NoCompiler.ISA.Armv7EM.Reg4.pc then
      let (s', _) := loadRegs s m (base + 4#32) rs
      (s', some v)
    else
      let (s', pcv) := loadRegs (s.setReg r v) m (base + 4#32) rs
      (s', pcv)

/-- ARMv7-M IT block placement restrictions (Section A7.3). -/
def itIllegal (i : Instr) (s : State) : Bool :=
  match i with
  | .it .. => s.inITBlock
  | .cbz .. => s.inITBlock
  -- CPS is UNPREDICTABLE in an IT block (A7.7.29).
  | .cps _ => s.inITBlock
  -- MOVS Rd, Rm (16-bit T2, `lsls #0`) is UNPREDICTABLE in an IT block.
  | .movReg _ _ true 2 => s.inITBlock
  -- B<c> (T1, T3) is UNPREDICTABLE anywhere in an IT block, the last slot included (A7.7.12).
  | .bCond .. => s.inITBlock
  | _ => s.inITBlock && i.isBranch && !s.lastInITBlock

/-- Bits [1:0] of SP are always 0 (B1.4.1: RAZ/WI). A write of a value with either set is
    refused (no step) rather than masked: the processor would clear them. -/
def spWriteOk (r : Reg4) (v : Word32) : Bool := r != NoCompiler.ISA.Armv7EM.Reg4.sp || (v &&& 3#32) == 0#32

/-- The register writes of `i` at `s` that can reach SP with bits [1:0] set (16-bit `ADD SP, Rm`
    and `MOV SP, Rm`, `ADD`/`SUB` (immediate) to SP, `LDR` to SP and `LDR`/`STR` writeback of SP)
    write a value with them clear. The others write SP only by multiples of 4. -/
def spWriteGuard (i : Instr) (s : State) : Bool :=
  match i with
  | .addImm rd rn imm .. => spWriteOk rd (addWithCarry (s.reg rn) imm false).1
  | .subImm rd rn imm .. => spWriteOk rd (addWithCarry (s.reg rn) (~~~imm) true).1
  | .addReg rd rn rm sh amt .. =>
    spWriteOk rd (addWithCarry (s.reg rn) (shiftC (s.reg rm) sh amt s.flagC).1 false).1
  | .movReg rd rm .. => spWriteOk rd (s.reg rm)
  | .ldr w signed rt rn mode _ =>
    let (ea, wb) := evalAddrMode s rn mode
    spWriteOk rt (loadMemVal s.mem ea w signed) && wb.all (spWriteOk rn)
  | .str _ _ rn mode _ => (evalAddrMode s rn mode).2.all (spWriteOk rn)
  | .ldrLit w signed rt imm _ =>
    spWriteOk rt (loadMemVal s.mem (alignDown4 (s.pc + 4#32) + BitVec.ofInt 32 imm) w signed)
  | _ => true

/-- The unpredictable register choices of `LDREX` (no step; the decoder refuses them too). -/
def ldrexBad (rt rn : Reg4) : Bool :=
  rt == NoCompiler.ISA.Armv7EM.Reg4.pc || rt == NoCompiler.ISA.Armv7EM.Reg4.sp || rn == NoCompiler.ISA.Armv7EM.Reg4.pc

/-- The unpredictable register choices of `STREX` (no step; the decoder refuses them too). -/
def strexBad (rd rt rn : Reg4) : Bool :=
  rd == NoCompiler.ISA.Armv7EM.Reg4.pc || rd == NoCompiler.ISA.Armv7EM.Reg4.sp || rt == NoCompiler.ISA.Armv7EM.Reg4.pc || rt == NoCompiler.ISA.Armv7EM.Reg4.sp || rn == NoCompiler.ISA.Armv7EM.Reg4.pc || rd == rt || rd == rn

/-- Execute one decoded ARMv7E-M instruction under profile `prof`.
    Returns `none` on profile rejection, illegal IT placement, unaligned access, div-by-0,
    `EXC_RETURN`, or Thumb INVSTATE (`target[0] = 0`). -/
def exec (prof : Profile) (i : Instr) (s : State) : Option State :=
  if !prof.allowsFeature i.feature then none
  else
    let inIT := s.inITBlock
    if itIllegal i s then none
    else
      let nextPc := s.pc + BitVec.ofNat 32 i.width
      if inIT && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV then
        -- Condition failed inside IT block: no side effects, advance PC and ITSTATE
        some ((s.setPc nextPc).advanceIT)
      else
        if !spWriteGuard i s then none else
        let effFlags (sf sup : Bool) : Bool := sf && !(sup && inIT)
        let finish (s' : State) : State := (s'.setPc nextPc).advanceIT
        match i with
        | .movImm rd imm sf sup c? _ =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let s1 := s.setReg rd imm
            let s2 := if effFlags sf sup then
              s1.setNZC imm.msb (imm == 0#32) (c?.getD s.flagC)
            else s1
            some (finish s2)
        | .movt rd imm16 =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc || rd == NoCompiler.ISA.Armv7EM.Reg4.sp then none
          else
            let lo := (s.reg rd).extractLsb' 0 16
            let res : Word32 := imm16 ++ lo
            some (finish (s.setReg rd res))
        | .movReg rd rm sf _ =>
          let v := s.reg rm
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then
            if sf then none else
            -- `mov pc, rm` is ALUWritePC (simple interworking/branch): require even address, not EXC_RETURN
            if v.toNat ≥ 0xF0000000 || v.getLsbD 0 then none
            else some ((s.setPc v).advanceIT)
          else
            let s1 := s.setReg rd v
            let s2 := if sf then s1.setNZC v.msb (v == 0#32) s.flagC else s1
            some (finish s2)
        | .mvnImm rd imm sf c? =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let res := ~~~imm
            let s1 := s.setReg rd res
            let s2 := if sf then s1.setNZC res.msb (res == 0#32) (c?.getD s.flagC) else s1
            some (finish s2)
        | .mvnReg rd rm sh amt sf sup _ =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let (sv, cout) := shiftC (s.reg rm) sh amt s.flagC
            let res := ~~~sv
            let s1 := s.setReg rd res
            let s2 := if effFlags sf sup then s1.setNZC res.msb (res == 0#32) cout else s1
            some (finish s2)
        | .adr rd imm _ =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let res := alignDown4 (s.pc + 4#32) + BitVec.ofInt 32 imm
            some (finish (s.setReg rd res))
        | .addImm rd rn imm sf sup _ =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let (res, cout, ovf) := addWithCarry (s.reg rn) imm false
            let s1 := s.setReg rd res
            let s2 := if effFlags sf sup then s1.setNZCV res.msb (res == 0#32) cout ovf else s1
            some (finish s2)
        | .subImm rd rn imm sf sup _ =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let (res, cout, ovf) := addWithCarry (s.reg rn) (~~~imm) true
            let s1 := s.setReg rd res
            let s2 := if effFlags sf sup then s1.setNZCV res.msb (res == 0#32) cout ovf else s1
            some (finish s2)
        | .rsbImm rd rn imm sf sup _ =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let (res, cout, ovf) := addWithCarry (~~~(s.reg rn)) imm true
            let s1 := s.setReg rd res
            let s2 := if effFlags sf sup then s1.setNZCV res.msb (res == 0#32) cout ovf else s1
            some (finish s2)
        | .addReg rd rn rm sh amt sf sup _ =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let (sv, _) := shiftC (s.reg rm) sh amt s.flagC
            let (res, cout, ovf) := addWithCarry (s.reg rn) sv false
            let s1 := s.setReg rd res
            let s2 := if effFlags sf sup then s1.setNZCV res.msb (res == 0#32) cout ovf else s1
            some (finish s2)
        | .subReg rd rn rm sh amt sf sup _ =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let (sv, _) := shiftC (s.reg rm) sh amt s.flagC
            let (res, cout, ovf) := addWithCarry (s.reg rn) (~~~sv) true
            let s1 := s.setReg rd res
            let s2 := if effFlags sf sup then s1.setNZCV res.msb (res == 0#32) cout ovf else s1
            some (finish s2)
        | .rsbReg rd rn rm sh amt sf =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let (sv, _) := shiftC (s.reg rm) sh amt s.flagC
            let (res, cout, ovf) := addWithCarry (~~~(s.reg rn)) sv true
            let s1 := s.setReg rd res
            let s2 := if sf then s1.setNZCV res.msb (res == 0#32) cout ovf else s1
            some (finish s2)
        | .adcImm rd rn imm sf =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let (res, cout, ovf) := addWithCarry (s.reg rn) imm s.flagC
            let s1 := s.setReg rd res
            let s2 := if sf then s1.setNZCV res.msb (res == 0#32) cout ovf else s1
            some (finish s2)
        | .adcReg rd rn rm sh amt sf sup _ =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let (sv, _) := shiftC (s.reg rm) sh amt s.flagC
            let (res, cout, ovf) := addWithCarry (s.reg rn) sv s.flagC
            let s1 := s.setReg rd res
            let s2 := if effFlags sf sup then s1.setNZCV res.msb (res == 0#32) cout ovf else s1
            some (finish s2)
        | .sbcReg rd rn rm sh amt sf sup _ =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let (sv, _) := shiftC (s.reg rm) sh amt s.flagC
            let (res, cout, ovf) := addWithCarry (s.reg rn) (~~~sv) s.flagC
            let s1 := s.setReg rd res
            let s2 := if effFlags sf sup then s1.setNZCV res.msb (res == 0#32) cout ovf else s1
            some (finish s2)
        | .cmpImm rn imm _ =>
          let (res, cout, ovf) := addWithCarry (s.reg rn) (~~~imm) true
          some (finish (s.setNZCV res.msb (res == 0#32) cout ovf))
        | .cmnImm rn imm =>
          let (res, cout, ovf) := addWithCarry (s.reg rn) imm false
          some (finish (s.setNZCV res.msb (res == 0#32) cout ovf))
        | .cmpReg rn rm sh amt _ =>
          let (sv, _) := shiftC (s.reg rm) sh amt s.flagC
          let (res, cout, ovf) := addWithCarry (s.reg rn) (~~~sv) true
          some (finish (s.setNZCV res.msb (res == 0#32) cout ovf))
        | .cmnReg rn rm sh amt _ =>
          let (sv, _) := shiftC (s.reg rm) sh amt s.flagC
          let (res, cout, ovf) := addWithCarry (s.reg rn) sv false
          some (finish (s.setNZCV res.msb (res == 0#32) cout ovf))
        | .tstImm rn imm c? =>
          let res := s.reg rn &&& imm
          some (finish (s.setNZC res.msb (res == 0#32) (c?.getD s.flagC)))
        | .tstReg rn rm sh amt _ =>
          let (sv, cout) := shiftC (s.reg rm) sh amt s.flagC
          let res := s.reg rn &&& sv
          some (finish (s.setNZC res.msb (res == 0#32) cout))
        | .logImm op rd rn imm sf c? =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let res := evalLog op (s.reg rn) imm
            let s1 := s.setReg rd res
            let s2 := if sf then s1.setNZC res.msb (res == 0#32) (c?.getD s.flagC) else s1
            some (finish s2)
        | .logReg op rd rn rm sh amt sf sup _ =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let (sv, cout) := shiftC (s.reg rm) sh amt s.flagC
            let res := evalLog op (s.reg rn) sv
            let s1 := s.setReg rd res
            let s2 := if effFlags sf sup then s1.setNZC res.msb (res == 0#32) cout else s1
            some (finish s2)
        | .shiftImm op rd rm amt sf sup _ =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let (res, cout) := shiftC (s.reg rm) op amt s.flagC
            let s1 := s.setReg rd res
            let s2 := if effFlags sf sup then s1.setNZC res.msb (res == 0#32) cout else s1
            some (finish s2)
        | .shiftReg op rd rn rm sf sup _ =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let amt := (s.reg rm).toNat &&& 0xFF
            let (res, cout) := shiftC (s.reg rn) op amt s.flagC
            let s1 := s.setReg rd res
            let s2 := if effFlags sf sup then s1.setNZC res.msb (res == 0#32) cout else s1
            some (finish s2)
        | .extend signed half rd rm rot _ =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let res := extendWord (s.reg rm) signed half rot s.flagC
            some (finish (s.setReg rd res))
        | .bfx signed rd rn lsb wm1 =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc || lsb + wm1 + 1 > 32 then none
          else
            let w := wm1 + 1
            let raw := (s.reg rn >>> lsb) &&& BitVec.ofNat 32 ((1 <<< w) - 1)
            let res :=
              if signed && raw.getLsbD (w - 1) then
                raw ||| (~~~BitVec.ofNat 32 ((1 <<< w) - 1))
              else raw
            some (finish (s.setReg rd res))
        | .bfc rd lsb msb =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc || msb < lsb || msb ≥ 32 then none
          else
            let w := msb - lsb + 1
            let mask := (BitVec.ofNat 32 ((1 <<< w) - 1)) <<< lsb
            some (finish (s.setReg rd (s.reg rd &&& ~~~mask)))
        | .bfi rd rn lsb msb =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc || msb < lsb || msb ≥ 32 then none
          else
            let w := msb - lsb + 1
            let lowMask := BitVec.ofNat 32 ((1 <<< w) - 1)
            let mask := lowMask <<< lsb
            let ins := (s.reg rn &&& lowMask) <<< lsb
            some (finish (s.setReg rd ((s.reg rd &&& ~~~mask) ||| ins)))
        | .sat signed rd rn satBits sh amt =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let (res, q) := saturateWord (s.reg rn) signed satBits sh amt s.flagC
            some (finish ((s.setReg rd res).setQ q))
        | .clz rd rm =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else some (finish (s.setReg rd (BitVec.ofNat 32 (clz32 (s.reg rm)))))
        | .rev kind rd rm _ =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else some (finish (s.setReg rd (rev32 kind (s.reg rm))))
        | .mul rd rn rm sf sup _ =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let res := s.reg rn * s.reg rm
            let s1 := s.setReg rd res
            let s2 := if effFlags sf sup then s1.setNZC res.msb (res == 0#32) s.flagC else s1
            some (finish s2)
        | .mla rd rn rm ra =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else some (finish (s.setReg rd (s.reg rn * s.reg rm + s.reg ra)))
        | .mls rd rn rm ra =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else some (finish (s.setReg rd (s.reg ra - s.reg rn * s.reg rm)))
        | .umull rdLo rdHi rn rm =>
          if rdLo == NoCompiler.ISA.Armv7EM.Reg4.pc || rdHi == NoCompiler.ISA.Armv7EM.Reg4.pc || rdLo == rdHi then none
          else
            let p : BitVec 64 := mulWideWord false (s.reg rn) (s.reg rm)
            some (finish ((s.setReg rdLo (p.extractLsb' 0 32)).setReg rdHi (p.extractLsb' 32 32)))
        | .smull rdLo rdHi rn rm =>
          if rdLo == NoCompiler.ISA.Armv7EM.Reg4.pc || rdHi == NoCompiler.ISA.Armv7EM.Reg4.pc || rdLo == rdHi then none
          else
            let p : BitVec 64 := mulWideWord true (s.reg rn) (s.reg rm)
            some (finish ((s.setReg rdLo (p.extractLsb' 0 32)).setReg rdHi (p.extractLsb' 32 32)))
        | .umlal rdLo rdHi rn rm =>
          if rdLo == NoCompiler.ISA.Armv7EM.Reg4.pc || rdHi == NoCompiler.ISA.Armv7EM.Reg4.pc || rdLo == rdHi then none
          else
            let acc : BitVec 64 := (s.reg rdHi) ++ (s.reg rdLo)
            let p : BitVec 64 := mulWideWord false (s.reg rn) (s.reg rm) + acc
            some (finish ((s.setReg rdLo (p.extractLsb' 0 32)).setReg rdHi (p.extractLsb' 32 32)))
        | .smlal rdLo rdHi rn rm =>
          if rdLo == NoCompiler.ISA.Armv7EM.Reg4.pc || rdHi == NoCompiler.ISA.Armv7EM.Reg4.pc || rdLo == rdHi then none
          else
            let acc : BitVec 64 := (s.reg rdHi) ++ (s.reg rdLo)
            let p : BitVec 64 := mulWideWord true (s.reg rn) (s.reg rm) + acc
            some (finish ((s.setReg rdLo (p.extractLsb' 0 32)).setReg rdHi (p.extractLsb' 32 32)))
        | .div signed rd rn rm =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc || s.reg rm == 0#32 then none
          else
            let res :=
              if signed then (s.reg rn).sdiv (s.reg rm)
              else (s.reg rn) / (s.reg rm)
            some (finish (s.setReg rd res))
        | .ldr w signed rt rn mode _ =>
          let (ea, wb) := evalAddrMode s rn mode
          if !decide (aligned32 ea w.bytes) then none
          else
            let v := loadMemVal s.mem ea w signed
            let s1 := match wb with
              | some a => if rn == NoCompiler.ISA.Armv7EM.Reg4.pc then s else s.setReg rn a
              | none => s
            if rt == NoCompiler.ISA.Armv7EM.Reg4.pc then
              if w != .w then none
              else (bxWritePC v).map fun tgt => (s1.setPc tgt).advanceIT
            else some (finish (s1.setReg rt v))
        | .str w rt rn mode _ =>
          let (ea, wb) := evalAddrMode s rn mode
          if !decide (aligned32 ea w.bytes) || rt == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let m' := writeLE s.mem ea (s.reg rt).toNat w.bytes
            let s1 := s.setMem m'
            let s2 := match wb with
              | some a => if rn == NoCompiler.ISA.Armv7EM.Reg4.pc then s1 else s1.setReg rn a
              | none => s1
            some (finish s2)
        | .ldrLit w signed rt imm _ =>
          let ea := alignDown4 (s.pc + 4#32) + BitVec.ofInt 32 imm
          if !decide (aligned32 ea w.bytes) then none
          else
            let v := loadMemVal s.mem ea w signed
            if rt == NoCompiler.ISA.Armv7EM.Reg4.pc then
              if w != .w then none
              else (bxWritePC v).map fun tgt => (s.setPc tgt).advanceIT
            else some (finish (s.setReg rt v))
        | .ldrd rt rt2 rn mode =>
          let (ea, wb) := evalDualMode s rn mode
          if !decide (aligned32 ea 4) || rt == NoCompiler.ISA.Armv7EM.Reg4.pc || rt2 == NoCompiler.ISA.Armv7EM.Reg4.pc || rt == rt2 then none
          else
            let v1 := read32 s.mem ea
            let v2 := read32 s.mem (ea + 4#32)
            let s1 := match wb with
              | some a => if rn == NoCompiler.ISA.Armv7EM.Reg4.pc then s else s.setReg rn a
              | none => s
            some (finish ((s1.setReg rt v1).setReg rt2 v2))
        | .strd rt rt2 rn mode =>
          let (ea, wb) := evalDualMode s rn mode
          if !decide (aligned32 ea 4) || rt == NoCompiler.ISA.Armv7EM.Reg4.pc || rt2 == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let m1 := writeLE s.mem ea (s.reg rt).toNat 4
            let m2 := writeLE m1 (ea + 4#32) (s.reg rt2).toNat 4
            let s1 := s.setMem m2
            let s2 := match wb with
              | some a => if rn == NoCompiler.ISA.Armv7EM.Reg4.pc then s1 else s1.setReg rn a
              | none => s1
            some (finish s2)
        | .push rl _ =>
          if rl.getLsbD 13 || rl.getLsbD 15 then none
          else
            let n := 4 * popcount16 rl
            let newSp := s.reg NoCompiler.ISA.Armv7EM.Reg4.sp - BitVec.ofNat 32 n
            if !decide (aligned32 newSp 4) then none
            else
              let m' := storeRegs s.mem newSp s (regListIndices rl)
              some (finish ((s.setMem m').setReg NoCompiler.ISA.Armv7EM.Reg4.sp newSp))
        | .pop rl _ =>
          if rl.getLsbD 13 then none
          else
            let sp0 := s.reg NoCompiler.ISA.Armv7EM.Reg4.sp
            if !decide (aligned32 sp0 4) then none
            else
              let n := 4 * popcount16 rl
              let newSp := sp0 + BitVec.ofNat 32 n
              let (s1, pcv?) := loadRegs s s.mem sp0 (regListIndices rl)
              let s2 := s1.setReg NoCompiler.ISA.Armv7EM.Reg4.sp newSp
              match pcv? with
              | none => some (finish s2)
              | some pcv => (bxWritePC pcv).map fun tgt => (s2.setPc tgt).advanceIT
        | .ldm rn rl wb _ =>
          if rn == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let base := s.reg rn
            if !decide (aligned32 base 4) then none
            else
              let n := 4 * popcount16 rl
              let (s1, pcv?) := loadRegs s s.mem base (regListIndices rl)
              let s2 := if wb && !rl.getLsbD rn.val then s1.setReg rn (base + BitVec.ofNat 32 n) else s1
              match pcv? with
              | none => some (finish s2)
              | some pcv => (bxWritePC pcv).map fun tgt => (s2.setPc tgt).advanceIT
        | .stm rn rl wb _ =>
          if rn == NoCompiler.ISA.Armv7EM.Reg4.pc || rl.getLsbD 15 then none
          else
            let base := s.reg rn
            if !decide (aligned32 base 4) then none
            else
              let n := 4 * popcount16 rl
              let m' := storeRegs s.mem base s (regListIndices rl)
              let s1 := s.setMem m'
              let s2 := if wb then s1.setReg rn (base + BitVec.ofNat 32 n) else s1
              some (finish s2)
        | .b imm _ =>
          let tgt := (s.pc + 4#32) + BitVec.ofInt 32 imm
          if tgt.getLsbD 0 then none else some ((s.setPc tgt).advanceIT)
        | .bCond cond imm _ =>
          if inIT then none -- Conditional branch inside IT block is UNPREDICTABLE (A7.7.12)
          else if condHolds cond s.flagN s.flagZ s.flagC s.flagV then
            let tgt := (s.pc + 4#32) + BitVec.ofInt 32 imm
            if tgt.getLsbD 0 then none else some (s.setPc tgt)
          else some (s.setPc nextPc)
        | .cbz nz rn imm =>
          let isZero := s.reg rn == 0#32
          let taken := if nz then !isZero else isZero
          if taken then
            let tgt := (s.pc + 4#32) + BitVec.ofNat 32 imm
            if tgt.getLsbD 0 then none else some (s.setPc tgt)
          else some (s.setPc nextPc)
        | .bl imm =>
          let tgt := (s.pc + 4#32) + BitVec.ofInt 32 imm
          let retAddr := (s.pc + 4#32) ||| 1#32
          if tgt.getLsbD 0 then none
          else some (((s.setReg NoCompiler.ISA.Armv7EM.Reg4.lr retAddr).setPc tgt).advanceIT)
        | .bx rm =>
          (bxWritePC (s.reg rm)).map fun tgt => (s.setPc tgt).advanceIT
        | .blx rm =>
          let rawTgt := s.reg rm
          if !rawTgt.getLsbD 0 then none
          else
            let retAddr := (s.pc + 2#32) ||| 1#32
            let tgt := rawTgt &&& 0xFFFFFFFE#32
            some (((s.setReg NoCompiler.ISA.Armv7EM.Reg4.lr retAddr).setPc tgt).advanceIT)
        | .it firstCond mask =>
          if firstCond == 0xF#4 || mask == 0#4 then none
          else
            let newIt : BitVec 8 := firstCond ++ mask
            some { s with pc := nextPc, itState := newIt }
        | .nop _ => some (finish s)
        | .barrier _ => some (finish s)
        -- Explicit ARMv7E-M DSP extension semantics (only reachable when prof.dsp = true)
        | .smlaxy rd rn rm ra nTop mTop =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let (res, ovf) := mulHalfAdd (s.reg rn) (s.reg rm) (s.reg ra) nTop mTop
            some (finish ((s.setReg rd res).setQ ovf))
        | .smlalxy rdLo rdHi rn rm nTop mTop =>
          if rdLo == NoCompiler.ISA.Armv7EM.Reg4.pc || rdHi == NoCompiler.ISA.Armv7EM.Reg4.pc || rdLo == rdHi then none
          else
            let acc : BitVec 64 := (s.reg rdHi) ++ (s.reg rdLo)
            let p : BitVec 64 := mulHalfWide (s.reg rn) (s.reg rm) nTop mTop + acc
            some (finish ((s.setReg rdLo (p.extractLsb' 0 32)).setReg rdHi (p.extractLsb' 32 32)))
        | .smlald rdLo rdHi rn rm swap =>
          if rdLo == NoCompiler.ISA.Armv7EM.Reg4.pc || rdHi == NoCompiler.ISA.Armv7EM.Reg4.pc || rdLo == rdHi then none
          else
            let acc : BitVec 64 := (s.reg rdHi) ++ (s.reg rdLo)
            let p : BitVec 64 := mulDualWide (s.reg rn) (s.reg rm) swap + acc
            some (finish ((s.setReg rdLo (p.extractLsb' 0 32)).setReg rdHi (p.extractLsb' 32 32)))
        | .smulxy rd rn rm nTop mTop =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let res := mulHalf (s.reg rn) (s.reg rm) nTop mTop
            some (finish (s.setReg rd res))
        | .smuad rd rn rm x =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let (res, ovf) := mulDualAdd (s.reg rn) (s.reg rm) none x
            some (finish ((s.setReg rd res).setQ ovf))
        | .smlad rd rn rm ra x =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let (res, ovf) := mulDualAdd (s.reg rn) (s.reg rm) (some (s.reg ra).toInt) x
            some (finish ((s.setReg rd res).setQ ovf))
        | .qaddsub sub dbl rd rm rn =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let (res, saturated) := qAddSub (s.reg rm) (s.reg rn) sub dbl
            some (finish ((s.setReg rd res).setQ saturated))
        | .padd16 signed sub rd rn rm =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let _ := signed -- GE flags omitted in Milestone 1 (SEL unsupported)
            let res := parallelAdd16 (s.reg rn) (s.reg rm) sub
            some (finish (s.setReg rd res))
        | .extendAdd signed half rd rn rm rot =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let res := s.reg rn + extendWord (s.reg rm) signed half rot s.flagC
            some (finish (s.setReg rd res))
        | .extend16 signed rd rn rm rot =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let n := if rn == NoCompiler.ISA.Armv7EM.Reg4.pc then 0#32 else s.reg rn
            some (finish (s.setReg rd (extendAdd16Word n (s.reg rm) signed rot s.flagC)))
        | .pkh tb rd rn rm amt =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else some (finish (s.setReg rd (packHalfWord (s.reg rn) (s.reg rm) tb amt s.flagC)))
        | .umaal rdLo rdHi rn rm =>
          if rdLo == NoCompiler.ISA.Armv7EM.Reg4.pc || rdHi == NoCompiler.ISA.Armv7EM.Reg4.pc || rdLo == rdHi then none
          else
            let p := umaalWide (s.reg rn) (s.reg rm) (s.reg rdLo) (s.reg rdHi)
            some (finish ((s.setReg rdLo (p.extractLsb' 0 32)).setReg rdHi (p.extractLsb' 32 32)))
        | .smmul rd rn rm ra sub round =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then none
          else
            let acc := if ra == NoCompiler.ISA.Armv7EM.Reg4.pc then none else some (s.reg ra)
            some (finish (s.setReg rd (smmulTop (s.reg rn) (s.reg rm) acc sub round)))
        | .ldrex w rt rn imm =>
          let ea := s.reg rn + BitVec.ofNat 32 imm
          if ldrexBad rt rn || !decide (aligned32 ea w.bytes) then none
          else some (finish ((s.setReg rt (loadMemVal s.mem ea w false)).setExcl true))
        | .strex w rd rt rn imm =>
          let ea := s.reg rn + BitVec.ofNat 32 imm
          if strexBad rd rt rn ||
              !decide (aligned32 ea w.bytes) then none
          else if s.excl then
            some (finish (((s.setMem (writeLE s.mem ea (s.reg rt).toNat w.bytes)).setReg rd 0#32).setExcl false))
          else some (finish ((s.setReg rd 1#32).setExcl false))
        | .clrex => some (finish (s.setExcl false))
        | .mrsPrimask rd =>
          if rd == NoCompiler.ISA.Armv7EM.Reg4.pc || rd == NoCompiler.ISA.Armv7EM.Reg4.sp then none
          else some (finish (s.setReg rd (if s.primask then 1#32 else 0#32)))
        | .msrPrimask rn =>
          if rn == NoCompiler.ISA.Armv7EM.Reg4.pc || rn == NoCompiler.ISA.Armv7EM.Reg4.sp then none
          else some (finish (s.setPrimask ((s.reg rn).getLsbD 0)))
        | .cps disable => some (finish (s.setPrimask disable))
        | .fpUnsupported _ | .sysUnsupported _ _ => none

/-! ## Step relations (`Step` and `HwStep`) -/

/-- Fetch raw mixed-width Thumb-2 instruction directly from RAM `m` at even `pc`. -/
def fetchMemRaw (m : Addr32 → Byte) (pc : Addr32) : Option RawInstr :=
  if pc.getLsbD 0 then none
  else
    let hw1 := readHalf m pc
    if isWidePrefix hw1 then some (.wide hw1 (readHalf m (pc + 2#32)))
    else some (.narrow hw1)

/-- Hardware step relation: fetch mixed-width instruction from memory, decode, and execute under
    profile `prof`. -/
inductive HwStep (prof : Profile) : State → State → Prop
  | exec {s s' : State} {raw : RawInstr} {i : Instr} :
      s.halted = false → fetchMemRaw s.mem s.pc = some raw → decodeRaw raw = some i →
      exec prof i s = some s' → HwStep prof s s'

/-- Proof step relation: fetch from code image `c`, check memory permission `P`, execute under
    profile `prof`. -/
inductive Step (prof : Profile) (c : Code) (P : Perm32) : State → State → Prop
  | exec {s s' : State} {i : Instr} :
      s.halted = false → c.instr s.pc = some i → InstrOk prof P i s →
      exec prof i s = some s' → Step prof c P s s'

theorem Step.det {prof : Profile} {c : Code} {P : Perm32} {s s₁ s₂ : State}
    (h1 : Step prof c P s s₁) (h2 : Step prof c P s s₂) : s₁ = s₂ := by
  cases h1 with
  | exec _ hi1 _ he1 =>
    cases h2 with
    | exec _ hi2 _ he2 =>
      rw [hi1] at hi2
      cases hi2
      rw [he1] at he2
      cases he2
      rfl

theorem Step.mono {prof : Profile} {c : Code} {P Q : Perm32} (h : P.le Q) {s s' : State}
    (hs : Step prof c P s s') : Step prof c Q s s' := by
  cases hs with
  | exec hr hi hok he => exact .exec hr hi (InstrOk.mono h hok) he

theorem Step.restrict {prof : Profile} {c : Code} {P Q : Perm32} {s s₁ s₂ : State}
    (h1 : Step prof c P s s₁) (h2 : Step prof c Q s s₂) : Step prof c P s s₂ := by
  cases h1 with
  | exec hr1 hi1 hok1 he1 =>
    cases h2 with
    | exec _ hi2 _ he2 =>
      rw [hi1] at hi2; cases hi2
      rw [he1] at he2; cases he2
      exact .exec hr1 hi1 hok1 he1

/-- State is inside code domain `D` and running. -/
def InD (D : Dom32) (s : State) : Prop := D.mem s.pc ∧ s.halted = false

abbrev Reach (prof : Profile) (c : Code) (P : Perm32) (D : Dom32) (Q : State → Prop) :=
  Core.Reach (Step prof c P) (InD D) Q

abbrev Exec (prof : Profile) (c : Code) (P : Perm32) (D : Dom32) (Q : State → Prop) :=
  Core.Exec (Step prof c P) (InD D) Q

abbrev ReachP (prof : Profile) (c : Code) (P : Perm32) (D : Dom32) (Q : State → Prop) :=
  Core.ReachP (Step prof c P) (InD D) Q

abbrev ExecP (prof : Profile) (c : Code) (P : Perm32) (D : Dom32) (Q : State → Prop) :=
  Core.ExecP (Step prof c P) (InD D) Q

end NoCompiler.ISA.Armv7EM
