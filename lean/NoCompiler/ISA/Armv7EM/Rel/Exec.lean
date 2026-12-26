import NoCompiler.ISA.Armv7EM.Lowering
import NoCompiler.Rel.Checker.Gen.MicroOp
import NoCompiler.Rel.Symbolic.MicroOp.Expr
import NoCompiler.Rel.Symbolic.MicroOp.Memory
import NoCompiler.Rel.Checker.Gen.Check

/-!
# ARMv7E-M / Thumb-2 symbolic execution for `NoCompiler.ISA.RV64.Rel.Gen`

Registers and state layout in the shared `NoCompiler.Rel.Gen.Side`:
* Slots `0..14`: core registers `r0..r12`, `sp` (13), `lr` (14), stored as zero-extended 32-bit
  words (`< 2^32`). Slot 15 (`pc`) is never stored in `regs`; reads of `NoCompiler.ISA.Armv7EM.Reg4.pc` yield `pc + 4`.
* Slots `32..38`: APSR flag conditions — `N` (32), `Z` (33), `C` (34), `V` (35), and derived
  `LT` (`N ≠ V`, 36), `HI` (`C ∧ ¬Z`, 37), `GT` (`¬Z ∧ N = V`, 38). A non-boolean term marks the
  flag unknown.
* Slot `64`: `EPSR.IT[7:0]` (`itState`). A literal `.lit w` holds exact `w.truncate 8`; any
  non-literal (e.g. `.var 64` at entry, `.hv side 64` at a cut) represents `itState = 0#8`
  (outside an IT block, enforced by `cutOk` at cuts and returns).

Mixed-width fetch uses `NoCompiler.ISA.Armv7EM.Code.instr (p.truncate 32)` directly. Inside an IT block, `sym`
forks on the block's current condition (`condT`), running the instruction with IT flag suppression
on the taken branch and skipping with PC/ITSTATE advance on the untaken branch. Soundness is proved
in `NoCompiler/Armv7em/Rel/Sound.lean`.
-/
namespace NoCompiler.ISA.Armv7EM.Rel
open NoCompiler.Rel

/-! ## Slots and 32-bit term helpers -/

abbrev slotN  : Nat := 32
abbrev slotZ  : Nat := 33
abbrev slotC  : Nat := 34
abbrev slotV  : Nat := 35
abbrev slotLT : Nat := 36
abbrev slotHI : Nat := 37
abbrev slotGT : Nat := 38
abbrev slotIT : Nat := 64

def mask32 : Word := 0xFFFFFFFF#64

/-- Zero-extend the low 32 bits of `t`, stripping inner 32-bit extensions first. -/
def zx32T (t : Tm) : Tm :=
  match t with
  | .b2w c => .b2w c
  | t => nf (.rop .and (strip32 (lin t)).toTm (.lit mask32))

/-- Sign-extend the low 32 bits of `t` to 64 bits (`addw t, 0`). -/
def sx32T (t : Tm) : Tm := nf (.rwop .addw t (.lit 0))

/-- Convert a 32-bit constant to a 64-bit literal term. -/
def lit32 (w : Word32) : Tm := .lit (w.zeroExtend 64)

/-- Read a core register (`r15`/`pc` reads as `pc + 4` mod `2^32`). -/
def rd32 (p : Word) (σ : Side) (r : Reg4) : Tm :=
  if r == NoCompiler.ISA.Armv7EM.Reg4.pc then lit32 (p.truncate 32 + 4#32)
  else σ.regs r.val

/-- Write a term already guaranteed to lie in `[0, 2^32)` to a non-PC core register. -/
def wr32Raw (σ : Side) (r : Reg4) (t : Tm) : Side :=
  if r == NoCompiler.ISA.Armv7EM.Reg4.pc then σ else Gen.set σ r.val t

/-- Write the low 32 bits of `t` (zero-extended) to a non-PC core register. -/
def wr32 (σ : Side) (r : Reg4) (t : Tm) : Side :=
  if r == NoCompiler.ISA.Armv7EM.Reg4.pc then σ else Gen.set σ r.val (zx32T t)

/-- Current concrete `itState` represented by `σ` (non-literal slot 64 means `0#8`). -/
def itOf (σ : Side) : BitVec 8 :=
  match σ.regs slotIT with
  | .lit w => w.truncate 8
  | _ => 0#8

/-- Record the concrete `itState` in slot 64. -/
def setIT (σ : Side) (it : BitVec 8) : Side :=
  Gen.set σ slotIT (.lit (it.zeroExtend 64))

/-! ## APSR flags and condition codes -/

abbrev unk : Tm := .lit 0

def asB (t : Tm) : Tm := if t.isB then t else .br .beq (.b2w t) (.lit 1)
def andB (a b : Tm) : Tm := asB (nfIte a b (.blit false))
def xorB (a b : Tm) : Tm := asB (nfIte a (nfNot b) b)

def setFl (σ : Side) (n z c v lt hi gt : Tm) : Side :=
  { σ with regs := fun x =>
      if x = slotN then n else if x = slotZ then z else if x = slotC then c else
      if x = slotV then v else if x = slotLT then lt else if x = slotHI then hi else
      if x = slotGT then gt else σ.regs x }

def flagT (σ : Side) (k : Nat) : Option Tm :=
  let t := σ.regs k
  if t.isB then some t else none

/-- Flags of 32-bit `a - b` (`addWithCarry x (~~~y) true`: `subs`, `cmp`, `rsbs`). -/
def subFlags32 (σ : Side) (a b : Tm) : Side :=
  let ua := zx32T a
  let ub := zx32T b
  let sa := sx32T a
  let sb := sx32T b
  let n := nfBr .blt (nf (.rwop .subw a b)) (.lit 0)
  let lt := nfBr .blt sa sb
  setFl σ n (nfBr .beq ua ub) (nfNot (nfBr .bltu ua ub)) (xorB n lt) lt
    (nfBr .bltu ub ua) (nfBr .blt sb sa)

/-- Flags of 32-bit `a + b` (`addWithCarry x y false`: `adds`, `cmn`). -/
def addFlags32 (σ : Side) (a b : Tm) : Side :=
  let r := nf (.rop .add a b)
  let ua := zx32T a
  let n := nfBr .blt (sx32T r) (.lit 0)
  let z := nfBr .beq (zx32T r) (.lit 0)
  let c := nfBr .bltu (zx32T r) ua
  let sum := nf (.rop .add (sx32T a) (sx32T b))
  let v := nfNot (nfBr .beq (sx32T r) sum)
  let lt := xorB n v
  setFl σ n z c v lt (andB c (nfNot z)) (andB (nfNot z) (nfNot lt))

/-- Flags of `setNZC`: updates N, Z, and optionally C; preserves V; recomputes LT/HI/GT when known. -/
def nzcFlags32 (σ : Side) (r : Tm) (cNew : Option Tm) : Side :=
  let n := nfBr .blt (sx32T r) (.lit 0)
  let z := nfBr .beq (zx32T r) (.lit 0)
  let c := match cNew with | some ct => ct | none => σ.regs slotC
  let v := σ.regs slotV
  let lt := if v.isB then xorB n v else unk
  let hi := if c.isB then andB c (nfNot z) else unk
  let gt := if v.isB then andB (nfNot z) (nfNot lt) else unk
  setFl σ n z c v lt hi gt

/-- Evaluate an ARMv7-M 4-bit condition code against the symbolic flags. -/
def condT (σ : Side) (c : Cond) : Option Tm :=
  match c.toNat with
  | 0x0 => flagT σ slotZ
  | 0x1 => (flagT σ slotZ).map nfNot
  | 0x2 => flagT σ slotC
  | 0x3 => (flagT σ slotC).map nfNot
  | 0x4 => flagT σ slotN
  | 0x5 => (flagT σ slotN).map nfNot
  | 0x6 => flagT σ slotV
  | 0x7 => (flagT σ slotV).map nfNot
  | 0x8 => flagT σ slotHI
  | 0x9 => (flagT σ slotHI).map nfNot
  | 0xA => (flagT σ slotLT).map nfNot
  | 0xB => flagT σ slotLT
  | 0xC => flagT σ slotGT
  | 0xD => (flagT σ slotGT).map nfNot
  | 0xE => some (.blit true)
  | _   => some (.blit false)

/-! ## Shifts, logical ops, and addressing modes -/

/-- Symbolic 32-bit shift value matching `(shiftC x st amt cin).1`. -/
def shiftValT (t : Tm) (st : ShiftType) (amt : Nat) : Tm :=
  if amt == 0 then zx32T t
  else match st with
  | .lsl => if amt < 32 then zx32T (nfSh .slli t amt) else .lit 0
  | .lsr => if amt < 32 then nfSh .srli (zx32T t) amt else .lit 0
  | .asr =>
    if amt < 32 then zx32T (nfShW .sraiw t amt)
    else zx32T (nfShW .sraiw t 31)
  | .ror =>
    let m := amt % 32
    if m == 0 then zx32T t else zx32T (nfShW .roriw t m)

/-- Symbolic carry out of `shiftC` when `amt = 0` (preserves `C`) or unknown otherwise. -/
def shiftCarryT (amt : Nat) : Option Tm :=
  if amt == 0 then none else some unk

def logOpT (op : LogOp) (a b : Tm) : Tm :=
  match op with
  | .and_ => zx32T (nf (.rop .and a b))
  | .bic  => zx32T (nf (.rop .and a (nf (.rop .xor b (.lit mask32)))))
  | .orr  => zx32T (nf (.rop .or a b))
  | .orn  => zx32T (nf (.rop .or a (nf (.rop .xor b (.lit mask32)))))
  | .eor  => zx32T (nf (.rop .xor a b))

def evalAddrModeT (p : Word) (σ : Side) (rn : Reg4) : AddrMode → Tm × Option Tm
  | .off imm =>
    (zx32T (nf (.rop .add (rd32 p σ rn) (lit32 (BitVec.ofInt 32 imm)))), none)
  | .pre imm =>
    let ea := zx32T (nf (.rop .add (rd32 p σ rn) (lit32 (BitVec.ofInt 32 imm))))
    (ea, some ea)
  | .post imm =>
    let ea := rd32 p σ rn
    (ea, some (zx32T (nf (.rop .add ea (lit32 (BitVec.ofInt 32 imm))))))
  | .reg rm sh =>
    let off := if sh < 32 then zx32T (nfSh .slli (rd32 p σ rm) sh) else .lit 0
    (zx32T (nf (.rop .add (rd32 p σ rn) off)), none)

def evalDualModeT (p : Word) (σ : Side) (rn : Reg4) : DualMode → Tm × Option Tm
  | .off imm =>
    (zx32T (nf (.rop .add (rd32 p σ rn) (lit32 (BitVec.ofInt 32 imm)))), none)
  | .pre imm =>
    let ea := zx32T (nf (.rop .add (rd32 p σ rn) (lit32 (BitVec.ofInt 32 imm))))
    (ea, some ea)
  | .post imm =>
    let ea := rd32 p σ rn
    (ea, some (zx32T (nf (.rop .add ea (lit32 (BitVec.ofInt 32 imm))))))

/-- Load a value of width `mw` and signedness `signed` using the path-aware load simplifier `ld`. -/
def loadValT (ld : LdOp → Tm → Tm → Tm) (m a : Tm) (mw : MemWidth) (signed : Bool) : Tm :=
  match mw, signed with
  | .b, false => ld .lbu m a
  | .b, true  => zx32T (ld .lb m a)
  | .h, false => ld .lhu m a
  | .h, true  => zx32T (ld .lh m a)
  | .w, _     => ld .lwu m a

def loadRegsT (ld : LdOp → Tm → Tm → Tm) (σ : Side) (m base : Tm) : List Reg4 → Side × Option Tm
  | [] => (σ, none)
  | r :: rs =>
    let v := ld .lwu m base
    let base' := zx32T (nf (.rop .add base (.lit 4#64)))
    if r == NoCompiler.ISA.Armv7EM.Reg4.pc then
      let (σ', _) := loadRegsT ld σ m base' rs
      (σ', some v)
    else
      let (σ', pcv) := loadRegsT ld (wr32Raw σ r v) m base' rs
      (σ', pcv)

def storeRegsT (p : Word) (m base : Tm) (σ : Side) : List Reg4 → Tm
  | [] => m
  | r :: rs =>
    let m' := .st 4 m base (rd32 p σ r)
    storeRegsT p m' (zx32T (nf (.rop .add base (.lit 4#64)))) σ rs

/-- Syntactic check that `t` denotes the 32-bit entry link register `r14` (either unmasked
    `.var 14`, or masked to 32 bits as stored by `push {..., lr}` and loaded by `pop {..., pc}`). -/
def isEntryLink32 : Tm → Bool
  | .var 14 => true
  | .rop .and (.var 14) (.lit 0xFFFFFFFF#64) => true
  | .rop .and (.lit 0xFFFFFFFF#64) (.var 14) => true
  | _ => false

/-- Syntactic check that `t` denotes the cleared 32-bit return address `r14 & 0xFFFFFFFE`. -/
def isEntryRetPc32 : Tm → Bool
  | .rop .and t (.lit 0xFFFFFFFE#64) => isEntryLink32 t
  | .rop .and (.lit 0xFFFFFFFE#64) t => isEntryLink32 t
  | _ => false

/-- Return/interworking jump through a symbolic target `t` (matching `bxWritePC`). -/
def bxRes (σ : Side) (nextIT : BitVec 8) (t : Tm) : Res :=
  if isEntryLink32 t then
    .next (setIT { σ with pc := none } nextIT)
  else
    match t with
    | .lit w =>
      match bxWritePC (w.truncate 32) with
      | some tgt => .next (setIT { σ with pc := some (tgt.zeroExtend 64) } nextIT)
      | none => .dead
    | _ => .stuck

/-! ## Single-instruction symbolic execution -/

/-- Execute an ARMv7E-M instruction `i` assuming its IT condition holds (or outside an IT block).
    `inIT` controls IT flag suppression; `nextPc` and `nextIT` are the fall-through PC and ITSTATE. -/
def stepExec (ld : LdOp → Tm → Tm → Tm) (p : Word) (inIT : Bool)
    (nextPc : Word) (nextIT : BitVec 8) (i : Instr) (σ : Side) : Res :=
  let effFlags (sf sup : Bool) : Bool := sf && !(sup && inIT)
  let finish (σ' : Side) : Res := .next (setIT { σ' with pc := some nextPc } nextIT)
  match i with
  | .movImm rd imm sf sup c? _ =>
    if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then .dead
    else
      let v := lit32 imm
      let σ1 := wr32Raw σ rd v
      let σ2 := if effFlags sf sup then nzcFlags32 σ1 v (c?.map Tm.blit) else σ1
      finish σ2
  | .movt rd imm16 =>
    if rd == NoCompiler.ISA.Armv7EM.Reg4.pc || rd == NoCompiler.ISA.Armv7EM.Reg4.sp then .dead
    else
      let lo := nf (.rop .and (rd32 p σ rd) (.lit 0xFFFF#64))
      let hi : Word := (imm16.zeroExtend 32 <<< 16).zeroExtend 64
      finish (wr32 σ rd (nf (.rop .or lo (.lit hi))))
  | .movReg rd rm sf _ =>
    let v := rd32 p σ rm
    if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then
      if sf then .dead else .stuck
    else
      let σ1 := wr32Raw σ rd v
      let σ2 := if sf then nzcFlags32 σ1 v none else σ1
      finish σ2
  | .mvnImm rd imm sf c? =>
    if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then .dead
    else
      let v := lit32 (~~~imm)
      let σ1 := wr32Raw σ rd v
      let σ2 := if sf then nzcFlags32 σ1 v (c?.map Tm.blit) else σ1
      finish σ2
  | .mvnReg rd rm sh amt sf sup _ =>
    if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then .dead
    else
      let sv := shiftValT (rd32 p σ rm) sh amt
      let v := zx32T (nf (.rop .xor sv (.lit mask32)))
      let σ1 := wr32Raw σ rd v
      let σ2 := if effFlags sf sup then nzcFlags32 σ1 v (shiftCarryT amt) else σ1
      finish σ2
  | .adr rd _ _ => if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then .dead else .stuck
  | .addImm rd rn imm sf sup _ =>
    if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then .dead
    else
      let a := rd32 p σ rn
      let b := lit32 imm
      let σ1 := wr32 σ rd (nf (.rop .add a b))
      let σ2 := if effFlags sf sup then addFlags32 σ1 a b else σ1
      finish σ2
  | .subImm rd rn imm sf sup _ =>
    if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then .dead
    else
      let a := rd32 p σ rn
      let b := lit32 imm
      let σ1 := wr32 σ rd (nf (.rop .sub a b))
      let σ2 := if effFlags sf sup then subFlags32 σ1 a b else σ1
      finish σ2
  | .rsbImm rd rn imm sf sup _ =>
    if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then .dead
    else
      let a := lit32 imm
      let b := rd32 p σ rn
      let σ1 := wr32 σ rd (nf (.rop .sub a b))
      let σ2 := if effFlags sf sup then subFlags32 σ1 a b else σ1
      finish σ2
  | .addReg rd rn rm sh amt sf sup _ =>
    if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then .dead
    else
      let a := rd32 p σ rn
      let b := shiftValT (rd32 p σ rm) sh amt
      let σ1 := wr32 σ rd (nf (.rop .add a b))
      let σ2 := if effFlags sf sup then addFlags32 σ1 a b else σ1
      finish σ2
  | .subReg rd rn rm sh amt sf sup _ =>
    if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then .dead
    else
      let a := rd32 p σ rn
      let b := shiftValT (rd32 p σ rm) sh amt
      let σ1 := wr32 σ rd (nf (.rop .sub a b))
      let σ2 := if effFlags sf sup then subFlags32 σ1 a b else σ1
      finish σ2
  | .rsbReg rd rn rm sh amt sf =>
    if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then .dead
    else
      let a := shiftValT (rd32 p σ rm) sh amt
      let b := rd32 p σ rn
      let σ1 := wr32 σ rd (nf (.rop .sub a b))
      let σ2 := if sf then subFlags32 σ1 a b else σ1
      finish σ2
  | .logImm op rd rn imm sf c? =>
    if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then .dead
    else
      let res := logOpT op (rd32 p σ rn) (lit32 imm)
      let σ1 := wr32Raw σ rd res
      let σ2 := if sf then nzcFlags32 σ1 res (c?.map Tm.blit) else σ1
      finish σ2
  | .logReg op rd rn rm sh amt sf sup _ =>
    if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then .dead
    else
      let sv := shiftValT (rd32 p σ rm) sh amt
      let res := logOpT op (rd32 p σ rn) sv
      let σ1 := wr32Raw σ rd res
      let σ2 := if effFlags sf sup then nzcFlags32 σ1 res (shiftCarryT amt) else σ1
      finish σ2
  | .shiftImm op rd rm amt sf sup _ =>
    if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then .dead
    else
      let res := shiftValT (rd32 p σ rm) op amt
      let σ1 := wr32Raw σ rd res
      let σ2 := if effFlags sf sup then nzcFlags32 σ1 res (shiftCarryT amt) else σ1
      finish σ2
  | .mul rd rn rm sf sup _ =>
    if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then .dead
    else
      let res := zx32T (nf (.rop .mul (rd32 p σ rn) (rd32 p σ rm)))
      let σ1 := wr32Raw σ rd res
      let σ2 := if effFlags sf sup then nzcFlags32 σ1 res none else σ1
      finish σ2
  | .mla rd rn rm ra =>
    if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then .dead
    else
      let prod := nf (.rop .mul (rd32 p σ rn) (rd32 p σ rm))
      finish (wr32 σ rd (nf (.rop .add prod (rd32 p σ ra))))
  | .mls rd rn rm ra =>
    if rd == NoCompiler.ISA.Armv7EM.Reg4.pc then .dead
    else
      let prod := nf (.rop .mul (rd32 p σ rn) (rd32 p σ rm))
      finish (wr32 σ rd (nf (.rop .sub (rd32 p σ ra) prod)))
  | .ldr mw signed rt rn mode _ =>
    let (ea, wb) := evalAddrModeT p σ rn mode
    let v := loadValT ld σ.mem ea mw signed
    let σ1 := match wb with
      | some a => if rn == NoCompiler.ISA.Armv7EM.Reg4.pc then σ else wr32Raw σ rn a
      | none => σ
    if rt == NoCompiler.ISA.Armv7EM.Reg4.pc then
      if mw != .w then .dead else bxRes σ1 nextIT v
    else finish (wr32Raw σ1 rt v)
  | .str mw rt rn mode _ =>
    if rt == NoCompiler.ISA.Armv7EM.Reg4.pc then .dead
    else
      let (ea, wb) := evalAddrModeT p σ rn mode
      let σ1 := { σ with mem := .st mw.bytes σ.mem ea (rd32 p σ rt) }
      let σ2 := match wb with
        | some a => if rn == NoCompiler.ISA.Armv7EM.Reg4.pc then σ1 else wr32Raw σ1 rn a
        | none => σ1
      finish σ2
  | .ldrLit mw signed rt imm _ =>
    let ea32 := alignDown4 (p.truncate 32 + 4#32) + BitVec.ofInt 32 imm
    if !decide (aligned32 ea32 mw.bytes) then .dead
    else
      let v := loadValT ld σ.mem (lit32 ea32) mw signed
      if rt == NoCompiler.ISA.Armv7EM.Reg4.pc then
        if mw != .w then .dead else bxRes σ nextIT v
      else finish (wr32Raw σ rt v)
  | .ldrd rt rt2 rn mode =>
    if rt == NoCompiler.ISA.Armv7EM.Reg4.pc || rt2 == NoCompiler.ISA.Armv7EM.Reg4.pc || rt == rt2 then .dead
    else
      let (ea, wb) := evalDualModeT p σ rn mode
      let ea2 := zx32T (nf (.rop .add ea (.lit 4#64)))
      let v1 := ld .lwu σ.mem ea
      let v2 := ld .lwu σ.mem ea2
      let σ1 := match wb with
        | some a => if rn == NoCompiler.ISA.Armv7EM.Reg4.pc then σ else wr32Raw σ rn a
        | none => σ
      finish (wr32Raw (wr32Raw σ1 rt v1) rt2 v2)
  | .strd rt rt2 rn mode =>
    if rt == NoCompiler.ISA.Armv7EM.Reg4.pc || rt2 == NoCompiler.ISA.Armv7EM.Reg4.pc then .dead
    else
      let (ea, wb) := evalDualModeT p σ rn mode
      let ea2 := zx32T (nf (.rop .add ea (.lit 4#64)))
      let m1 := .st 4 σ.mem ea (rd32 p σ rt)
      let m2 := .st 4 m1 ea2 (rd32 p σ rt2)
      let σ1 := { σ with mem := m2 }
      let σ2 := match wb with
        | some a => if rn == NoCompiler.ISA.Armv7EM.Reg4.pc then σ1 else wr32Raw σ1 rn a
        | none => σ1
      finish σ2
  | .push rl _ =>
    if rl.getLsbD 13 || rl.getLsbD 15 then .dead
    else
      let n := 4 * popcount16 rl
      let newSp := zx32T (nf (.rop .sub (rd32 p σ NoCompiler.ISA.Armv7EM.Reg4.sp) (lit32 (BitVec.ofNat 32 n))))
      let m' := storeRegsT p σ.mem newSp σ (regListIndices rl)
      finish (wr32Raw { σ with mem := m' } NoCompiler.ISA.Armv7EM.Reg4.sp newSp)
  | .pop rl _ =>
    if rl.getLsbD 13 then .dead
    else
      let sp0 := rd32 p σ NoCompiler.ISA.Armv7EM.Reg4.sp
      let n := 4 * popcount16 rl
      let newSp := zx32T (nf (.rop .add sp0 (lit32 (BitVec.ofNat 32 n))))
      let (σ1, pcv?) := loadRegsT ld σ σ.mem sp0 (regListIndices rl)
      let σ2 := wr32Raw σ1 NoCompiler.ISA.Armv7EM.Reg4.sp newSp
      match pcv? with
      | none => finish σ2
      | some pcv => bxRes σ2 nextIT pcv
  | .ldm rn rl wb _ =>
    if rn == NoCompiler.ISA.Armv7EM.Reg4.pc then .dead
    else
      let base := rd32 p σ rn
      let n := 4 * popcount16 rl
      let (σ1, pcv?) := loadRegsT ld σ σ.mem base (regListIndices rl)
      let σ2 := if wb && !rl.getLsbD rn.val then
        wr32Raw σ1 rn (zx32T (nf (.rop .add base (lit32 (BitVec.ofNat 32 n)))))
      else σ1
      match pcv? with
      | none => finish σ2
      | some pcv => bxRes σ2 nextIT pcv
  | .stm rn rl wb _ =>
    if rn == NoCompiler.ISA.Armv7EM.Reg4.pc || rl.getLsbD 15 then .dead
    else
      let base := rd32 p σ rn
      let n := 4 * popcount16 rl
      let m' := storeRegsT p σ.mem base σ (regListIndices rl)
      let σ1 := { σ with mem := m' }
      let σ2 := if wb then wr32Raw σ1 rn (zx32T (nf (.rop .add base (lit32 (BitVec.ofNat 32 n))))) else σ1
      finish σ2
  | .b imm _ =>
    let tgt := (p.truncate 32 + 4#32) + BitVec.ofInt 32 imm
    if tgt.getLsbD 0 then .dead
    else .next (setIT { σ with pc := some (tgt.zeroExtend 64) } nextIT)
  | .bx rm => bxRes σ nextIT (rd32 p σ rm)
  | .it firstCond mask =>
    if firstCond == 0xF#4 || mask == 0#4 then .dead else .stuck
  | .fpUnsupported _ | .sysUnsupported _ _ => .dead
  | _ => .stuck

/-- IT placement check mirrored directly on concrete `itState`. -/
def itIllegalT (i : Instr) (it : BitVec 8) : Bool :=
  let inIT := (it.toNat &&& 0xF) != 0
  let lastInIT := (it.toNat &&& 0xF) == 0b1000
  match i with
  | .it .. => inIT
  | .cbz .. => inIT
  | .cps _ => inIT
  | .movReg _ _ true 2 => inIT
  | .bCond .. => inIT
  | _ => inIT && i.isBranch && !lastInIT

def flowReg (σ : Side) (scratch : Option Tm) : Lowering.Reg → Option Tm
  | none => scratch
  | some r => if r.val < 15 then some (σ.regs r.val) else none

def flowFlag (σ : Side) : Machine.FlagBit → Option Tm
  | .n => flagT σ slotN
  | .z => flagT σ slotZ
  | .c => flagT σ slotC
  | .v => flagT σ slotV
  | .q => none

def flowWord (σ : Side) (scratch : Option Tm) (e : Machine.VExp 32 Lowering.Reg) : Option Tm :=
  NoCompiler.Rel.Symbolic.MicroOp.wordUsing (flowReg σ scratch) (σ.pc.map Tm.lit) (flowFlag σ) e

/-- A word load already fills the Thumb destination, so the wide term can stay unsigned. -/
def loadAccess32 (acc : Machine.Access) : Machine.Access :=
  { acc with signed := acc.signed && acc.bytes != 4 }

/-- These accesses have natural alignment, so their byte spans fit in 32-bit addresses. -/
def smallAligned (acc : Machine.Access) : Bool :=
  (acc.align == acc.bytes) && [1, 2, 4].contains acc.bytes

def accessAligned (σ : Side) (scratch : Option Tm) (known : List Tm)
    (acc : Machine.Access) (ea : Machine.VExp 32 Lowering.Reg) : Bool :=
  smallAligned acc ||
    (acc.bytes == 4 && (flowWord σ scratch ea).any fun a => known.any fun b =>
      NoCompiler.Rel.Symbolic.MicroOp.alignedOffset 4 b a)

def guardAlignment (σ : Side) (scratch : Option Tm) : Machine.CExp 32 Lowering.Reg → Option Tm
  | .eq (.bin .and address (.lit mask)) (.lit zero) =>
    if mask = 3#32 ∧ zero = 0#32 then flowWord σ scratch address else none
  | _ => none

/-- Recognize the 32-bit entry link with its Thumb bit cleared. -/
def flowJump (σ : Side) : Tm → Option Side
  | .lit target => some { σ with pc := some ((target.truncate 32).zeroExtend 64) }
  | t => if isEntryRetPc32 t then some { σ with pc := none } else none

def flowCarry (σ : Side) (scratch : Option Tm) : Machine.CExp 32 Lowering.Reg → Option Tm
  | .flag .c => none
  | c => some ((NoCompiler.Rel.Symbolic.MicroOp.condition (flowReg σ scratch) (σ.pc.map Tm.lit) (flowFlag σ) c).getD unk)

def flowLoad (ld : LdOp → Tm → Tm → Tm) (σ : Side) (scratch : Option Tm)
    (known : List Tm) (acc : Machine.Access) (ea : Machine.VExp 32 Lowering.Reg) : Option Tm :=
  if accessAligned σ scratch known acc ea then do
    let a ← flowWord σ scratch ea
    let value ← NoCompiler.Rel.Symbolic.MicroOp.loadTerm ld (loadAccess32 acc) σ.mem (NoCompiler.Rel.Symbolic.MicroOp.low 32 a)
    pure (if (loadAccess32 acc).signed then zx32T value else value)
  else none

def wideProduct (signed : Bool) (a b : Tm) : Tm :=
  let extend := if signed then sx32T else zx32T
  nf (.rop .mul (extend a) (extend b))

def wideAccumulate (p lo hi : Tm) : Tm :=
  let pair := nf (.rop .or (nfSh .slli (zx32T hi) 32) (zx32T lo))
  nf (.rop .add p pair)

def wideMultiplyTerm (signed : Bool) : Bool → List Tm → Option Tm
  | false, [a, b] => some (wideProduct signed a b)
  | true, [a, b, lo, hi] => some (wideAccumulate (wideProduct signed a b) lo hi)
  | _, _ => none

def flowWideMultiply (σ : Side) (scratch : Option Tm) (signed accumulate : Bool)
    (lo hi : Reg4) (src : List Lowering.Reg) : Option Side :=
  if lo = NoCompiler.ISA.Armv7EM.Reg4.pc ∨ hi = NoCompiler.ISA.Armv7EM.Reg4.pc then none
  else do
    let args ← src.mapM (flowReg σ scratch)
    let p ← wideMultiplyTerm signed accumulate args
    pure (wr32Raw (wr32Raw σ lo (zx32T p)) hi (zx32T (nfSh .srli p 32)))

def halfSext64 (t : Tm) (top : Bool) : Tm :=
  nfSh .srai (nfSh .slli t (if top then 32 else 48)) 48

def wideHalfMultiplyTerm (nTop mTop : Bool) : List Tm → Option Tm
  | [a, b, lo, hi] =>
    let prod := nf (.rop .mul (halfSext64 a nTop) (halfSext64 b mTop))
    some (wideAccumulate prod lo hi)
  | _ => none

def wideDualMultiplyTerm (swap : Bool) : List Tm → Option Tm
  | [a, b, lo, hi] =>
    let p0 := nf (.rop .mul (halfSext64 a false) (halfSext64 b swap))
    let p1 := nf (.rop .mul (halfSext64 a true) (halfSext64 b (!swap)))
    some (wideAccumulate (nf (.rop .add p0 p1)) lo hi)
  | _ => none

def flowWideHalfMultiply (σ : Side) (scratch : Option Tm) (nTop mTop : Bool)
    (lo hi : Reg4) (src : List Lowering.Reg) : Option Side :=
  if lo = NoCompiler.ISA.Armv7EM.Reg4.pc ∨ hi = NoCompiler.ISA.Armv7EM.Reg4.pc then none
  else do
    let args ← src.mapM (flowReg σ scratch)
    let p ← wideHalfMultiplyTerm nTop mTop args
    pure (wr32Raw (wr32Raw σ lo (zx32T p)) hi (zx32T (nfSh .srli p 32)))

def flowWideDualMultiply (σ : Side) (scratch : Option Tm) (swap : Bool)
    (lo hi : Reg4) (src : List Lowering.Reg) : Option Side :=
  if lo = NoCompiler.ISA.Armv7EM.Reg4.pc ∨ hi = NoCompiler.ISA.Armv7EM.Reg4.pc then none
  else do
    let args ← src.mapM (flowReg σ scratch)
    let p ← wideDualMultiplyTerm swap args
    pure (wr32Raw (wr32Raw σ lo (zx32T p)) hi (zx32T (nfSh .srli p 32)))

/-- Interpret the PC and ITSTATE effects shared by Thumb fallthrough paths. -/
def flowStep (ld : LdOp → Tm → Tm → Tm) (σ : Side) (scratch : Option Tm) (known : List Tm) :
    Lowering.Op → Option Side
  | .setPc e => (flowWord σ scratch e).bind (flowJump σ)
  | .setReg (some r) e =>
    if r = NoCompiler.ISA.Armv7EM.Reg4.pc then none
    else (flowWord σ scratch e).map fun t => wr32Raw σ r (NoCompiler.Rel.Symbolic.MicroOp.low 32 t)
  | .load (some d) acc ea =>
    if d = NoCompiler.ISA.Armv7EM.Reg4.pc then none
    else (flowLoad ld σ scratch known acc ea).map (wr32Raw σ d)
  | .store acc ea e =>
    if accessAligned σ scratch known acc ea then do
      let a ← flowWord σ scratch ea
      let value ← flowWord σ scratch e
      pure { σ with mem :=
        NoCompiler.Rel.Symbolic.MicroOp.storeTerm acc σ.mem (NoCompiler.Rel.Symbolic.MicroOp.low 32 a) (NoCompiler.Rel.Symbolic.MicroOp.low 32 value) }
    else none
  | .guard c =>
    match NoCompiler.Rel.Symbolic.MicroOp.condition (flowReg σ scratch) (σ.pc.map Tm.lit) (flowFlag σ) c with
    | none | some (.blit false) => none
    | some _ => some σ
  | .setFlags (.nzc e carry) =>
    (flowWord σ scratch e).map fun t => nzcFlags32 σ t (flowCarry σ scratch carry)
  | .setFlags (.awc x y (.not .tt)) =>
    (flowWord σ scratch x).bind fun a => (flowWord σ scratch y).map fun b => addFlags32 σ a b
  | .setFlags (.awc x y .tt) =>
    (flowWord σ scratch x).bind fun a => (flowWord σ scratch (.not y)).map fun b => subFlags32 σ a b
  | .opaque (.wideMultiply signed accumulate) [some lo, some hi] src =>
    flowWideMultiply σ scratch signed accumulate lo hi src
  | .opaque (.wideHalfMultiply nTop mTop) [some lo, some hi] src =>
    flowWideHalfMultiply σ scratch nTop mTop lo hi src
  | .opaque (.wideDualMultiply swap) [some lo, some hi] src =>
    flowWideDualMultiply σ scratch swap lo hi src
  -- Without destinations a data operation can only update the untracked Q flag.
  | .opaque (.data _) [] _ => some σ
  | .opaque (.setIT bits) [] [] => some (setIT σ bits)
  | .opaque .advanceIT [] [] =>
    let it := itOf σ
    some (setIT σ (if (it.toNat &&& 0xF) != 0 then NoCompiler.ISA.Armv7EM.State.itAdvance it else it))
  | _ => none

def flowCond (σ : Side) (scratch : Option Tm) (c : Machine.CExp 32 Lowering.Reg) :
    Option (NoCompiler.Rel.Symbolic.MicroOp.Cond Tm) :=
  (NoCompiler.Rel.Symbolic.MicroOp.condition (flowReg σ scratch) (σ.pc.map Tm.lit) (flowFlag σ) c).map fun
    | .blit b => .known b
    | t => .term t

/-- The scratch word is local to one lowered instruction and discarded before Gen sees the state. -/
structure FlowState where
  side : Side
  scratch : Option Tm := none
  aligned : List Tm := []

def flowITDecision (σ : Side) (branch : Bool) : Option Tm :=
  let it := itOf σ
  let mask := it.toNat &&& 0xF
  if mask = 0 then some (.lit 0)
  else if branch && mask != 8 then some (.lit 2)
  else (condT σ (BitVec.ofNat 4 (it.toNat >>> 4))).map fun t => .b2w (nfNot t)

def recordAlignment (q : FlowState) : Lowering.Op → Option Tm
  | .guard c => guardAlignment q.side q.scratch c
  | .load _ acc ea | .store acc ea _ =>
    if acc.align = 4 then flowWord q.side q.scratch ea else none
  | _ => none

def scratchStep (ld : LdOp → Tm → Tm → Tm) (q : FlowState) : Lowering.Op → Option FlowState
  | .setReg none e => (flowWord q.side q.scratch e).map fun t =>
      { q with scratch := some t }
  | .load none acc ea =>
    (flowLoad ld q.side q.scratch q.aligned acc ea).map fun t =>
      { q with scratch := some t, aligned := (recordAlignment q (.load none acc ea)).toList ++ q.aligned }
  | .opaque .itActive [none] [] =>
    some { q with scratch := some (.lit (if (itOf q.side).toNat &&& 0xF = 0 then 0 else 1)) }
  | .opaque (.itDecision branch) [none] [] =>
    (flowITDecision q.side branch).map fun t => { q with scratch := some t }
  | .opaque (.condValue cond) [none] [] =>
    (condT q.side cond).map fun t => { q with scratch := some (.b2w t) }
  | op => (flowStep ld q.side q.scratch q.aligned op).map fun side =>
    { q with side, aligned := (recordAlignment q op).toList ++ q.aligned }

def symbolicFlow (ld : LdOp → Tm → Tm → Tm) :
    NoCompiler.Rel.Symbolic.MicroOp.Symbolic 32 Lowering.Reg Lowering.Opaque Tm FlowState where
  step := scratchStep ld
  cond q := flowCond q.side q.scratch

def nopViaLowering (prof : Profile) (width : Nat) (σ : Side) : Res :=
  (NoCompiler.Rel.Symbolic.MicroOp.sym (Lowering.isa prof) (symbolicFlow Tm.ld) 2 (.nop width) { side := σ }).finish fun q => some q.side

def takenViaLowering (prof : Profile) (ld : LdOp → Tm → Tm → Tm)
    (i : Instr) (allowBranch : Bool) (fuel : Nat)
    (σ : Side) : Res :=
  match (Lowering.isa prof).lower i with
  | none => .stuck
  | some lowered =>
    match NoCompiler.ISA.Armv7EM.Lowering.takenBody i.width allowBranch lowered with
    | some ops => ((symbolicFlow ld).run fuel true ops { side := σ }).finish fun q => some q.side
    | none => .stuck

/-- Register bodies supported by the shared transfer, with no dynamic SP guard. -/
def plainDst : Instr → Option Reg4
  | .movImm rd _ _ _ _ _ | .movReg rd _ _ _ | .movt rd _
  | .mvnImm rd _ _ _ | .mvnReg rd _ _ _ _ _ _
  | .logImm _ rd _ _ _ _ | .logReg _ rd _ _ _ _ _ _ _
  | .shiftImm _ rd _ _ _ _ _ => some rd
  | .addImm rd _ _ _ _ _ | .subImm rd _ _ _ _ _ | .rsbImm rd _ _ _ _ _ => some rd
  | .addReg rd _ _ _ _ _ _ _ | .subReg rd _ _ _ _ _ _ _
  | .rsbReg rd _ _ _ _ _ => some rd
  | .mul rd _ _ _ _ _ | .mla rd _ _ _ | .mls rd _ _ _ => some rd
  | _ => none

def plainData (i : Instr) : Bool :=
  (plainDst i).any fun d => d != NoCompiler.ISA.Armv7EM.Reg4.pc && d != NoCompiler.ISA.Armv7EM.Reg4.sp

def stackData (i : Instr) : Bool :=
  plainDst i == some NoCompiler.ISA.Armv7EM.Reg4.sp

/-- Address forms whose writeback needs no symbolic SP alignment check. -/
def plainAddress (base : Reg4) : AddrMode → Bool
  | .off _ => true
  | .pre _ | .post _ => base != NoCompiler.ISA.Armv7EM.Reg4.sp
  | .reg .. => true

/-- Join completed data paths with an identical control position and memory term. -/
def joinFlow (test : Tm) (yes no : FlowState) : Option FlowState :=
  if yes.side.pc = no.side.pc ∧ yes.side.mem = no.side.mem ∧ itOf yes.side = itOf no.side then
    let side := { yes.side with regs := fun r =>
      let a := yes.side.regs r
      let b := no.side.regs r
      if r < 32 || (a.isB && b.isB) then nfIte test a b else unk }
    some { side := setIT side (itOf yes.side) }
  else none

def finishFlow (q : FlowState) : Option Side :=
  some (setIT q.side (itOf q.side))

def nestedBudget : Instr → Nat
  | .qaddsub _ true .. => 5
  | _ => 4

def nestedViaLowering (prof : Profile) (ld : LdOp → Tm → Tm → Tm)
    (i : Instr) (σ : Side) : Res :=
  (NoCompiler.Rel.Symbolic.MicroOp.symWithin (Lowering.isa prof) (symbolicFlow ld) joinFlow 64 (nestedBudget i) i { side := σ }).finish finishFlow

def fullViaLowering (prof : Profile) (ld : LdOp → Tm → Tm → Tm)
    (i : Instr) (σ : Side) : Res :=
  (NoCompiler.Rel.Symbolic.MicroOp.sym (Lowering.isa prof) (symbolicFlow ld) 64 i { side := σ }).finish finishFlow

/-- Block transfers whose completion does not depend on a loaded control target. -/
def plainBlock : Instr → Bool
  | .push regs _ => !regs.getLsbD 13 && !regs.getLsbD 15
  | .stm rn regs _ _ => rn != NoCompiler.ISA.Armv7EM.Reg4.pc && !regs.getLsbD 15
  | .pop regs _ => !regs.getLsbD 13 && !regs.getLsbD 15
  | .ldm rn regs _ _ => rn != NoCompiler.ISA.Armv7EM.Reg4.pc && !regs.getLsbD 15
  | .ldrd rt rt2 _ _ => rt != NoCompiler.ISA.Armv7EM.Reg4.pc && rt2 != NoCompiler.ISA.Armv7EM.Reg4.pc && rt != rt2
  | .strd rt rt2 _ _ => rt != NoCompiler.ISA.Armv7EM.Reg4.pc && rt2 != NoCompiler.ISA.Armv7EM.Reg4.pc
  | _ => false

def loadsBlockPC : Instr → Bool
  | .pop regs _ => !regs.getLsbD 13 && regs.getLsbD 15
  | .ldm rn regs _ _ => rn != NoCompiler.ISA.Armv7EM.Reg4.pc && regs.getLsbD 15
  | _ => false

/-- Keep the existing result for operand forms the lowered symbolic domain cannot represent. -/
def onStuck (result : Res) (fallback : Unit → Res) : Res :=
  match result with
  | .stuck => fallback ()
  | result => result

/-- Execute an instruction outside an IT block. -/
def outsideSym (prof : Profile) (ld : LdOp → Tm → Tm → Tm) (p nextPc : Word)
    (it : BitVec 8) (i : Instr) (σ : Side) : Res :=
  match i with
  | .nop width => nopViaLowering prof width σ
  | .b imm width =>
    if (p.truncate 32 + 4#32 + BitVec.ofInt 32 imm).getLsbD 0 then
      stepExec ld p false nextPc it (.b imm width) σ
    else takenViaLowering prof ld (.b imm width) true 3 σ
  | .cbz nz rn imm =>
    if (p.truncate 32 + 4#32 + BitVec.ofNat 32 imm).getLsbD 0 then
      .stuck
    else fullViaLowering prof ld (.cbz nz rn imm) σ
  | .bCond c imm width =>
    if (p.truncate 32 + 4#32 + BitVec.ofInt 32 imm).getLsbD 0 then
      .stuck
    else fullViaLowering prof ld (.bCond c imm width) σ
  | .bx rm =>
    match bxRes σ it (rd32 p σ rm) with
    | .next _ => takenViaLowering prof ld (.bx rm) true 3 σ
    | result => result
  | .adr rd imm width =>
    if rd = NoCompiler.ISA.Armv7EM.Reg4.pc then stepExec ld p false nextPc it (.adr rd imm width) σ
    else takenViaLowering prof ld (.adr rd imm width) false 4 σ
  | .it firstCond mask =>
    if firstCond == 0xF#4 || mask == 0#4 then
      stepExec ld p false nextPc it (.it firstCond mask) σ
    else fullViaLowering prof ld (.it firstCond mask) σ
  | .ldrLit mw signed rd imm width =>
    let ea := alignDown4 (p.truncate 32 + 4#32) + BitVec.ofInt 32 imm
    if rd = NoCompiler.ISA.Armv7EM.Reg4.pc ∨ rd = NoCompiler.ISA.Armv7EM.Reg4.sp ∨ ¬ aligned32 ea mw.bytes then
      stepExec ld p false nextPc it (.ldrLit mw signed rd imm width) σ
    else takenViaLowering prof ld (.ldrLit mw signed rd imm width) false 3 σ
  | .ldr mw signed rt rn mode width =>
    let legacy := fun () => stepExec ld p false nextPc it (.ldr mw signed rt rn mode width) σ
    if rt != NoCompiler.ISA.Armv7EM.Reg4.pc && rt != NoCompiler.ISA.Armv7EM.Reg4.sp then
      if plainAddress rn mode then takenViaLowering prof ld (.ldr mw signed rt rn mode width) false 4 σ
      else onStuck (fullViaLowering prof ld (.ldr mw signed rt rn mode width) σ) legacy
    else legacy ()
  | .str mw rt rn mode width =>
    let legacy := fun () => stepExec ld p false nextPc it (.str mw rt rn mode width) σ
    if rt != NoCompiler.ISA.Armv7EM.Reg4.pc then
      if plainAddress rn mode then takenViaLowering prof ld (.str mw rt rn mode width) false 5 σ
      else onStuck (fullViaLowering prof ld (.str mw rt rn mode width) σ) legacy
    else legacy ()
  | .tstImm .. | .cmpImm .. | .cmnImm ..
  | .tstReg .. | .cmpReg .. | .cmnReg ..
  | .bfc .. | .bfi .. | .extend .. | .div .. | .rev .. | .smulxy .. | .smlaxy .. | .smuad .. | .smlad .. | .padd16 .. | .bl .. | .blx ..
  | .extendAdd .. | .extend16 .. | .pkh ..
  | .umull .. | .smull .. | .umlal .. | .smlal .. | .smlalxy .. | .smlald .. =>
    fullViaLowering prof ld i σ
  | .shiftReg .. | .adcImm .. | .adcReg .. | .sbcReg .. | .bfx .. | .clz .. | .sat .. | .qaddsub .. => nestedViaLowering prof ld i σ
  | i =>
    if plainData i then takenViaLowering prof ld i false 8 σ
    else if plainBlock i then fullViaLowering prof ld i σ
    else if loadsBlockPC i || stackData i then
      onStuck (fullViaLowering prof ld i σ) (fun () => stepExec ld p false nextPc it i σ)
    else stepExec ld p false nextPc it i σ

/-- Bodies already using shared term transfer can keep their lowered IT split. -/
def itLowered (i : Instr) : Bool :=
  match i with
  | .nop .. | .adr .. | .tstImm .. | .cmpImm .. | .cmnImm ..
  | .tstReg .. | .cmpReg .. | .cmnReg ..
  | .bfc .. | .bfi .. | .extend .. | .div .. | .rev .. | .smulxy .. | .smlaxy .. | .smuad .. | .smlad .. | .padd16 .. | .bl .. | .blx ..
  | .extendAdd .. | .extend16 .. | .pkh ..
  | .umull .. | .smull .. | .umlal .. | .smlal .. | .smlalxy .. | .smlald .. => true
  | _ => plainData i

def itNested : Instr → Bool
  | .shiftReg .. | .adcImm .. | .adcReg .. | .sbcReg .. | .bfx .. | .clz .. | .sat .. | .qaddsub .. => true
  | _ => false

def itGuarded (i : Instr) : Bool :=
  match i with
  | .b .. | .bx .. => true
  | .ldr _ _ rt _ _ _ => rt != NoCompiler.ISA.Armv7EM.Reg4.pc && rt != NoCompiler.ISA.Armv7EM.Reg4.sp
  | .str _ rt _ _ _ => rt != NoCompiler.ISA.Armv7EM.Reg4.pc
  | .ldrLit _ _ rt _ _ => rt != NoCompiler.ISA.Armv7EM.Reg4.pc && rt != NoCompiler.ISA.Armv7EM.Reg4.sp
  | _ => plainBlock i || loadsBlockPC i || stackData i

def itLegacy (ld : LdOp → Tm → Tm → Tm) (p nextPc : Word) (it nextIT : BitVec 8)
    (i : Instr) (σ : Side) : Res :=
  let cond : Cond := BitVec.ofNat 4 (it.toNat >>> 4)
  match condT σ cond with
  | none => .stuck
  | some cnd =>
    let skipped : Side := setIT { σ with pc := some nextPc } nextIT
    match stepExec ld p true nextPc nextIT i σ with
    | .next σT => .fork cnd σT skipped
    | _ => .stuck

/-- Full ARMv7E-M symbolic step: mixed-width fetch/decode, profile check, IT placement check,
    IT condition fork/skip/advance, and instruction execution. -/
def sym (prof : Profile) (c : Code) (ld : LdOp → Tm → Tm → Tm) (p : Word) (σ : Side) : Res :=
  match c.instr (p.truncate 32) with
  | none => .dead
  | some i =>
    if !prof.allowsFeature i.feature then .dead
    else
      let it := itOf σ
      if itIllegalT i it then .dead
      else
        let inIT := (it.toNat &&& 0xF) != 0
        let nextPc : Word := (p.truncate 32 + BitVec.ofNat 32 i.width).zeroExtend 64
        let nextIT : BitVec 8 := if inIT then NoCompiler.ISA.Armv7EM.State.itAdvance it else it
        if inIT then
          if itNested i then nestedViaLowering prof ld i σ else
          if itLowered i then fullViaLowering prof ld i σ else
          let legacy := fun () => itLegacy ld p nextPc it nextIT i σ
          if itGuarded i then onStuck (fullViaLowering prof ld i σ) legacy
          else legacy ()
        else
          outsideSym prof ld p nextPc nextIT i σ

/-- Both sides must be outside an IT block at cuts and returns (`itState = 0#8`). -/
def cutOk (σL σR : Side) : Bool :=
  (itOf σL == 0#8) && (itOf σR == 0#8)

/-- `Dom32` membership lifted to the shared 64-bit `Word` PC space. -/
def inDom32 (D : Dom32) (p : Word) : Bool :=
  decide (p.toNat < 2 ^ 32 ∧ D.mem (p.truncate 32))

/-- The ARMv7E-M `NoCompiler.Rel.Gen.Isa` instance for architectural profile `prof`. -/
def isa (prof : Profile) : NoCompiler.Rel.Gen.Isa Code Dom32 where
  inDom := inDom32
  sym := sym prof
  ra := 14
  sp := 13
  cutOk := cutOk

end NoCompiler.ISA.Armv7EM.Rel
