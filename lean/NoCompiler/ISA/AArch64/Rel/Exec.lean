import NoCompiler.ISA.AArch64.Rel.VecExec

/-
AArch64 symbolic term constructors and the instruction formulas used by the shared-graph
checker. The opaque ISA operations in Rel/Lowered.lean also reuse the vector and FP formulas.
Terms are defined in Rel/Term.lean.

A symbolic state's slots: 0 to 30 are x0 to x30, 31 is sp (the certificate's numbering, as the
signatures'), 32 to 38 are conditions on the flags: N, Z, C, V and three derived ones, LT
(N ≠ V), HI (C ∧ ¬Z) and GT (¬Z ∧ N = V). A comparison sets the derived ones as comparisons of
its operands (`cmp x, y` sets LT to `x <ₛ y`), so a conditional branch, select or compare reads
one condition, the same that RISC-V's branch would be. A slot holding a word term is an unknown
flag; a condition that needs it makes the step unsupported.

Each instruction class builds the terms of upstream's evaluator (`Arm64.execInstWithSvc`):
32-bit results are the low word zero-extended (`zx32T`, which drops the operands' own 32-bit
extensions, so a `w` register reloaded from the stack meets the one kept in a register), and
32-bit comparisons compare the zero- or sign-extended low words. What a class does not cover is
`stuck` (the checker rejects). Soundness: NoCompiler/A64/Rel/SoundStep.lean.
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.Rel Arm64

/-- The slots of the flag conditions. -/
abbrev slotN : Nat := 32
abbrev slotZ : Nat := 33
abbrev slotC : Nat := 34
abbrev slotV : Nat := 35
abbrev slotLT : Nat := 36
abbrev slotHI : Nat := 37
abbrev slotGT : Nat := 38

/-- A register as an operand: x0 to x30, sp, or zero (xzr, and register number 31 read as a
    general-purpose register). -/
def rd64 (σ : Side) : Arm64.Reg → Tm
  | .gpr i => if i.toNat < 31 then σ.regs i.toNat else .lit 0
  | .sp => σ.regs 31
  | .xzr => .lit 0

/-- Write a register; writes to the zero register are dropped. -/
def wr64 (σ : Side) : Arm64.Reg → Tm → Side
  | .gpr i, t => if i.toNat < 31 then Gen.set σ i.toNat t else σ
  | .sp, t => Gen.set σ 31 t
  | .xzr, _ => σ

def mask32 : Word := 0xffffffff

/-- The low word, zero-extended; the operand's own 32-bit extensions dropped (they do not change
    the low word). -/
def zx32T (t : Tm) : Tm :=
  match t with
  | .b2w c => .b2w c
  | t => nf (.rop .and (strip32M (lin t)).toTm (.lit mask32))

/-- The low word, sign-extended (RISC-V's `addw t 0`, normalised). -/
def sx32T (t : Tm) : Tm := nf (.rwop .addw t (.lit 0))

/-- A register read at a width. -/
def rdW (σ : Side) : Width → Arm64.Reg → Tm
  | .W64, r => rd64 σ r
  | .W32, r => zx32T (rd64 σ r)

/-- A register write at a width (32 bits: the low word, zero-extended). -/
def wrW (σ : Side) : Width → Arm64.Reg → Tm → Side
  | .W64, r, t => wr64 σ r t
  | .W32, r, t => wr64 σ r (zx32T t)

/-- The flag conditions. -/
def setFl (σ : Side) (n z c v lt hi gt : Tm) : Side :=
  { σ with regs := fun x =>
      if x = slotN then n else if x = slotZ then z else if x = slotC then c else
      if x = slotV then v else if x = slotLT then lt else if x = slotHI then hi else
      if x = slotGT then gt else σ.regs x }

/-- An unknown flag. -/
abbrev unk : Tm := .lit 0

/-- A condition in a form a flag slot holds (`isB`): a conditional of conditions is compared
    as a 0/1 word (slots hold only `isB` terms, `NoCompiler.Rel.Gen.Rep`; a conditional there would leave
    the flag unknown). -/
def asB (t : Tm) : Tm := if t.isB then t else .br .beq (.b2w t) (.lit 1)

def notB (c : Tm) : Tm := nfNot c
def andB (a b : Tm) : Tm := asB (nfIte a b (.blit false))
def xorB (a b : Tm) : Tm := asB (nfIte a (nfNot b) b)

/-- The flags of `a − b` (`subs`, `cmp`): the operands are the registers' 64-bit terms; at 32
    bits the comparisons are of the low words. -/
def subFlags (σ : Side) (w : Width) (a b : Tm) : Side :=
  match w with
  | .W64 =>
    let n := nfBr .blt (nf (.rop .sub a b)) (.lit 0)
    let lt := nfBr .blt a b
    setFl σ n (nfBr .beq a b) (nfNot (nfBr .bltu a b)) (xorB n lt) lt (nfBr .bltu b a)
      (nfBr .blt b a)
  | .W32 =>
    let ua := zx32T a
    let ub := zx32T b
    let sa := sx32T a
    let sb := sx32T b
    let n := nfBr .blt (nf (.rwop .subw a b)) (.lit 0)
    let lt := nfBr .blt sa sb
    setFl σ n (nfBr .beq ua ub) (nfNot (nfBr .bltu ua ub)) (xorB n lt) lt (nfBr .bltu ub ua)
      (nfBr .blt sb sa)

/-- A constant `k` with `0 < k < 2^bits`. -/
def posLit (bits : Nat) : Tm → Option Word
  | .lit k => if 0 < k.toNat ∧ k.toNat < 2 ^ bits then some k else none
  | _ => none

/-- The flags of `a + b` (`adds`, `cmn`). The signed overflow is known when `b` is a constant
    `k` with `0 < k < 2^(width−1)` (`cmn x, #k`): then the sum is negative exactly when
    `a <ₛ −k`. -/
def addFlags (σ : Side) (w : Width) (a b : Tm) : Side :=
  match w with
  | .W64 =>
    let r := nf (.rop .add a b)
    let n := nfBr .blt r (.lit 0)
    let z := nfBr .beq r (.lit 0)
    let c := nfBr .bltu r a
    match posLit 63 b with
    | some k =>
      let lt := nfBr .blt a (.lit (-k))
      setFl σ n z c (xorB n lt) lt (nfBr .bltu (.lit (-k)) a) (nfBr .blt (.lit (-k)) a)
    | none => setFl σ n z c unk unk (andB c (nfNot z)) unk
  | .W32 =>
    let r := nf (.rop .add a b)
    let ua := zx32T a
    let n := nfBr .blt (sx32T r) (.lit 0)
    let z := nfBr .beq (zx32T r) (.lit 0)
    let c := nfBr .bltu (zx32T r) ua
    match posLit 31 b with
    | some k =>
      let lt := nfBr .blt (sx32T a) (.lit (-k))
      setFl σ n z c (xorB n lt) lt (nfBr .bltu (.lit (BitVec.ofNat 64 (2 ^ 32) - k)) ua)
        (nfBr .blt (.lit (-k)) (sx32T a))
    | none => setFl σ n z c unk unk (andB c (nfNot z)) unk

/-- The flags of a logical result `r` (`ands`, `tst`): N and Z of the result, C and V clear. -/
def logicFlags (σ : Side) (w : Width) (r : Tm) : Side :=
  let (n, z) := match w with
    | .W64 => (nfBr .blt r (.lit 0), nfBr .beq r (.lit 0))
    | .W32 => (nfBr .blt (sx32T r) (.lit 0), nfBr .beq (zx32T r) (.lit 0))
  setFl σ n z (.blit false) (.blit false) n (.blit false) (andB (nfNot z) (nfNot n))

/-- A flag condition, if known. -/
def flagT (σ : Side) (k : Nat) : Option Tm :=
  let t := σ.regs k
  if t.isB then some t else none

/-- A condition code on the flags (`ConditionHolds`). -/
def condT (σ : Side) : CondCode → Option Tm
  | .EQ => flagT σ slotZ
  | .NE => (flagT σ slotZ).map nfNot
  | .CS => flagT σ slotC
  | .CC => (flagT σ slotC).map nfNot
  | .MI => flagT σ slotN
  | .PL => (flagT σ slotN).map nfNot
  | .VS => flagT σ slotV
  | .VC => (flagT σ slotV).map nfNot
  | .HI => flagT σ slotHI
  | .LS => (flagT σ slotHI).map nfNot
  | .GE => (flagT σ slotLT).map nfNot
  | .LT => flagT σ slotLT
  | .GT => flagT σ slotGT
  | .LE => (flagT σ slotGT).map nfNot
  | .AL => some (.blit true)
  | .NV => some (.blit true)

/-- A shifted register operand (`shiftVal`). At 32 bits only the low word counts, so the 32-bit
    shifts of RISC-V (whose low word is the 32-bit shift) stand for upstream's `shift32`. -/
def shiftT (w : Width) (t : Tm) (op : ShiftType) (amt : Nat) : Tm :=
  match w, op with
  | .W64, .LSL => nfSh .slli t (amt % 64)
  | .W64, .LSR => nfSh .srli t (amt % 64)
  | .W64, .ASR => nfSh .srai t (amt % 64)
  | .W64, .ROR => nfSh .rori t (amt % 64)
  -- only the low word counts: a left shift is the 64-bit one (a linear form), a right shift
  -- the 64-bit one of the zero-extended low word
  | .W32, .LSL => nfSh .slli t (amt % 32)
  | .W32, .LSR => nfSh .srli (zx32T t) (amt % 32)
  | .W32, .ASR => nfShW .sraiw t (amt % 32)
  | .W32, .ROR => nfShW .roriw t (amt % 32)

/-- An extended register operand at 64 bits (`extendVal .W64`, before its shift). -/
def extT (t : Tm) : ExtendType → Tm
  | .UXTB => nf (.rop .and t (.lit 0xff))
  | .UXTH => nf (.rop .and t (.lit 0xffff))
  | .UXTW => zx32T t
  | .UXTX => t
  | .SXTB => nf (.uop .sextb t)
  | .SXTH => nf (.uop .sexth t)
  | .SXTW => sx32T t
  | .SXTX => t

/-- `extendVal w`: the extended operand shifted. At 32 bits only the low word counts. -/
def extendT (t : Tm) (ext : ExtendType) (amt : Nat) : Tm := nf (.sh .slli (extT t ext) amt)

/-- Add or subtract the second operand. -/
def addSubT (op : AddSubOp) (a b : Tm) : Tm :=
  match op with
  | .ADD | .ADDS => nf (.rop .add a b)
  | .SUB | .SUBS => nf (.rop .sub a b)

/-- An add or subtract: the result at its width and, for `adds`/`subs`, the flags. The first
    operand is the register's 64-bit term (its low word is what a 32-bit operation reads). -/
def addSubRes (σ : Side) (w : Width) (op : AddSubOp) (rd : Arm64.Reg) (a b : Tm) : Side :=
  let σ1 := wrW σ w rd (addSubT op a b)
  match op with
  | .ADD | .SUB => σ1
  | .ADDS => addFlags σ1 w a b
  | .SUBS => subFlags σ1 w a b

/-- The logical operations (`evalLogical`, before the width). -/
def logicT (op : LogicalOp) (a b : Tm) : Tm :=
  match op with
  | .AND | .ANDS => nf (.rop .and a b)
  | .BIC | .BICS => nf (.rop .and a (nf (.rop .xor b (.lit (-1)))))
  | .ORR => nf (.rop .or a b)
  | .ORN => nf (.rop .or a (nf (.rop .xor b (.lit (-1)))))
  | .EOR => nf (.rop .xor a b)
  | .EON => nf (.rop .xor a (nf (.rop .xor b (.lit (-1)))))

def logicRes (σ : Side) (w : Width) (op : LogicalOp) (rd : Arm64.Reg) (a b : Tm) : Side :=
  let r := logicT op a b
  let σ1 := wrW σ w rd r
  match op with
  | .ANDS | .BICS => logicFlags σ1 w r
  | _ => σ1

/-- Move wide. -/
def moveT (σ : Side) (w : Width) (op : MoveWideOp) (rd : Arm64.Reg) (imm : BitVec 16) (hw : Nat) : Tm :=
  let sh : Word := (imm.zeroExtend 64) <<< hw
  match op with
  | .MOVZ => .lit sh
  | .MOVN => .lit (~~~sh)
  | .MOVK => nf (.rop .or (nf (.rop .and (rdW σ w rd) (.lit (~~~(0xffff#64 <<< hw))))) (.lit sh))

/-- `sbfiz` (64-bit, a field of 8, 16 or 32 bits): the sign-extended field shifted left by `pos`. -/
def sbfizTerm (src : Tm) (s pos : Nat) : Option Tm :=
  if s = 7 then some (nfSh .slli (nf (.uop .sextb src)) pos)
  else if s = 15 then some (nfSh .slli (nf (.uop .sexth src)) pos)
  else if s = 31 then some (nfSh .slli (sx32T src) pos)
  else none

/-- `UBFM`, `SBFM`, `BFM` (`evalBitfield`), the terms of its formula. -/
def bitfieldTerm (w : Arm64.RegWidth) (op : Arm64.BitfieldOp) (dst src : Tm) (immr imms : Nat) :
    Option Tm :=
  let N : Nat := match w with | .W32 => 32 | .W64 => 64
  let r := immr % N
  let s := imms % N
  if op == .UBFM && s + 1 == N then some (nfSh .srli src r)
  else if op == .SBFM && s + 1 == N then
    match w with
    | .W64 => some (nfSh .srai src r)
    | .W32 => some (nfShW .sraiw src r)
  else if op == .UBFM && r > s && s + 1 == r then some (nfSh .slli src (N - r))
  else if s ≥ r then
    let len := s - r + 1
    let fieldMask : Word := BitVec.ofNat 64 (Nat.shiftLeft 1 len - 1)
    let extracted := nf (.rop .and (nfSh .srli src r) (.lit fieldMask))
    match op with
    | .UBFM => some extracted
    | .BFM => some (nf (.rop .or (nf (.rop .and (dst) (.lit (~~~fieldMask)))) extracted))
    | .SBFM =>
      if w == .W64 && r == 0 && s == 7 then some (nf (.uop .sextb src))
      else if w == .W64 && r == 0 && s == 15 then some (nf (.uop .sexth src))
      else if w == .W64 && r == 0 && s == 31 then some (sx32T src)
      else none
  else
    let len := s + 1
    let pos := N - r
    let lowMask : Word := BitVec.ofNat 64 (Nat.shiftLeft 1 len - 1)
    let positioned := nfSh .slli (nf (.rop .and src (.lit lowMask))) pos
    match op with
    | .UBFM => some positioned
    | .BFM =>
      some (nf (.rop .or (nf (.rop .and (dst) (.lit (~~~(lowMask <<< pos))))) positioned))
    -- `sbfiz`: the low `len` bits sign-extended, then shifted to `pos` (64-bit, `len` 8, 16 or 32)
    | .SBFM => if w == .W64 then sbfizTerm src s pos else none

def bitfieldT (σ : Side) (w : Width) (op : BitfieldOp) (rd rn : Arm64.Reg) (immr imms : Nat) :
    Option Tm :=
  bitfieldTerm w op (rdW σ w rd) (rdW σ w rn) immr imms

/-- A select; between 0 and 1 it is the condition as a word (`cset`), as RISC-V's `slt` is. -/
def nfSel (c a b : Tm) : Tm :=
  match a, b with
  | .lit 0, .lit 1 => .b2w (nfNot c)
  | .lit 1, .lit 0 => .b2w c
  | a, b => nfIte c a b

/-- Conditional select. -/
def condSelT (op : CondSelectOp) (c a m : Tm) : Tm :=
  match op with
  | .CSEL => nfSel c a m
  | .CSINC => nfSel c a (nf (.rop .add m (.lit 1)))
  | .CSINV => nfSel c a (nf (.rop .xor m (.lit (-1))))
  | .CSNEG => nfSel c a (nf (.rop .sub (.lit 0) m))

/-- Two-source data processing. -/
def dp2T (w : Width) (op : DataProc2Op) (a b : Tm) : Tm :=
  match w, op with
  | .W64, .UDIV => nfIte (nfBr .beq b (.lit 0)) (.lit 0) (nf (.rop .divu a b))
  | .W64, .SDIV => nfIte (nfBr .beq b (.lit 0)) (.lit 0) (nf (.rop .div a b))
  | .W64, .LSLV => nf (.rop .sll a b)
  | .W64, .LSRV => nf (.rop .srl a b)
  | .W64, .ASRV => nf (.rop .sra a b)
  | .W64, .RORV => nf (.rop .ror a b)
  | .W32, .UDIV => nfIte (nfBr .beq (zx32T b) (.lit 0)) (.lit 0) (nf (.rwop .divuw a b))
  | .W32, .SDIV => nfIte (nfBr .beq (zx32T b) (.lit 0)) (.lit 0) (nf (.rwop .divw a b))
  | .W32, .LSLV => nf (.rwop .sllw a b)
  | .W32, .LSRV => nf (.rwop .srlw a b)
  | .W32, .ASRV => nf (.rwop .sraw a b)
  | .W32, .RORV => nf (.rwop .rorw a b)

/-- Three-source data processing (`madd`, `msub`, long and high multiplies). -/
def dp3T (σ : Side) (op : DataProc3Op) (rn rm ra : Arm64.Reg) : Tm :=
  let n := rd64 σ rn
  let m := rd64 σ rm
  let a := rd64 σ ra
  match op with
  | .MADD => nf (.rop .add a (nf (.rop .mul n m)))
  | .MSUB => nf (.rop .sub a (nf (.rop .mul n m)))
  | .SMADDL => nf (.rop .add a (nf (.rop .mul (sx32T n) (sx32T m))))
  | .SMSUBL => nf (.rop .sub a (nf (.rop .mul (sx32T n) (sx32T m))))
  | .UMADDL => nf (.rop .add a (nf (.rop .mul (zx32T n) (zx32T m))))
  | .UMSUBL => nf (.rop .sub a (nf (.rop .mul (zx32T n) (zx32T m))))
  -- the high halves are commutative: sorted operands, as `mul`'s
  | .SMULH => nf (.rop .mulh (order n m).1 (order n m).2)
  | .UMULH => nf (.rop .mulhu (order n m).1 (order n m).2)

/-- The second operand of `adc`/`sbc`: inverted for the subtractions (`a + ~b + C`). -/
def carryB (op : AddSubOp) (b : Tm) : Tm :=
  match op with
  | .ADD | .ADDS => b
  | .SUB | .SUBS => nf (.rop .xor b (.lit (-1)))

/-- `adc`, `sbc` (and the flag-setting forms): `a + b' + C`, the carry flag `c` as a 0/1 word. -/
def carryT (op : AddSubOp) (a b c : Tm) : Tm := nf (.rop .add (nf (.rop .add a (carryB op b))) (.b2w c))

/-- The flags of `adcs`/`sbcs` with result `r`: N, Z, and the carry out (with a carry in, the sum
    wraps exactly when it is at most `a`; without, when it is below `a`). V and the signed
    comparisons are left unknown. -/
def carryFlags (σ : Side) (w : Width) (a r c : Tm) : Side :=
  match w with
  | .W64 =>
    let z := nfBr .beq r (.lit 0)
    let co := asB (nfIte c (nfNot (nfBr .bltu a r)) (nfBr .bltu r a))
    setFl σ (nfBr .blt r (.lit 0)) z co unk unk (andB co (nfNot z)) unk
  | .W32 =>
    let ua := zx32T a
    let ur := zx32T r
    let z := nfBr .beq ur (.lit 0)
    let co := asB (nfIte c (nfNot (nfBr .bltu ua ur)) (nfBr .bltu ur ua))
    setFl σ (nfBr .blt (sx32T r) (.lit 0)) z co unk unk (andB co (nfNot z)) unk

/-- `adc`, `adcs`, `sbc`, `sbcs` with carry flag `c`. -/
def carryRes (σ : Side) (w : Width) (op : AddSubOp) (rd : Arm64.Reg) (a b c : Tm) : Side :=
  let r := carryT op a b c
  let σ1 := wrW σ w rd r
  match op with
  | .ADD | .SUB => σ1
  | .ADDS | .SUBS => carryFlags σ1 w a r c

/-- `extr` at 64 bits: the 64 bits from `lsb` of `n:m`; `ror` when both registers are the same
    (the form a rotate takes elsewhere). The 32-bit form is not handled. -/
def extrT (σ : Side) (w : Width) (rn rm : Arm64.Reg) (lsb : Nat) : Option Tm :=
  match w with
  | .W64 =>
    let k := lsb % 64
    if k = 0 then some (rd64 σ rm)
    else if rn = rm then some (nfSh .rori (rd64 σ rn) k)
    else some (nf (.rop .or (nfSh .srli (rd64 σ rm) k) (nfSh .slli (rd64 σ rn) (64 - k))))
  | .W32 => none

/-- The effective address and the base register's new value (`evalAddrMode`). -/
def addrT (σ : Side) : AddrMode → Tm × Option (Arm64.Reg × Tm)
  | .Offset b off => (nf (.rop .add (rd64 σ b) (.lit off)), none)
  | .UnscaledOffset b off => (nf (.rop .add (rd64 σ b) (.lit off)), none)
  | .PreIndex b off =>
    let ea := nf (.rop .add (rd64 σ b) (.lit off))
    (ea, some (b, ea))
  | .PostIndex b off => (rd64 σ b, some (b, nf (.rop .add (rd64 σ b) (.lit off))))
  | .RegOffset b ix ext amt => (nf (.rop .add (rd64 σ b) (extendT (rd64 σ ix) ext amt)), none)

/-- The base register's write-back. -/
def wb (σ : Side) : Option (Arm64.Reg × Tm) → Side
  | some (b, t) => wr64 σ b t
  | none => σ

/-- The load of `readSized sz signed`. -/
def ldOp : MemWidth → Bool → LdOp
  | .B8, false => .lbu | .B8, true => .lb
  | .H16, false => .lhu | .H16, true => .lh
  | .W32, false => .lwu | .W32, true => .lw
  | .X64, _ => .ld

/-- A load written at width `w`: unsigned loads of at most 4 bytes are already their low word. -/
def ldDest (σ : Side) (w : Width) (sz : MemWidth) (signed : Bool) (rt : Arm64.Reg) (v : Tm) : Side :=
  match w, sz, signed with
  | .W32, .B8, false | .W32, .H16, false | .W32, .W32, false => wr64 σ rt v
  | w, _, _ => wrW σ w rt v

/-- The pair access width (`execLdp`/`execStp`). -/
def pairSz (w : Width) (signed : Bool) : MemWidth :=
  if signed then .W32 else match w with | .W32 => .W32 | .W64 => .X64

def pairStep (w : Width) (signed : Bool) : Word :=
  if signed then 4#64 else match w with | .W32 => 4#64 | .W64 => 8#64

/-! ## Lane moves (`dup`, `ins`, `umov`, `smov`) -/

/-- The lane size of `simdInsDup`'s `imm5`, as upstream computes it. -/
def insE (imm5 : BitVec 5) : Nat :=
  if (imm5.extractLsb' 0 1) == 1#1 then 8
  else if (imm5.extractLsb' 0 2) == 2#2 then 16
  else if (imm5.extractLsb' 0 3) == 4#3 then 32
  else 64

/-- The lane index of `imm5`, as upstream computes it. -/
def insIdx (imm5 : BitVec 5) (e : Nat) : Nat :=
  if e == 8 then imm5.toNat >>> 1
  else if e == 16 then imm5.toNat >>> 2
  else if e == 32 then imm5.toNat >>> 3
  else imm5.toNat >>> 4

/-- The source lane index of `ins` (element), as upstream computes it. -/
def insSrc (imm4 : BitVec 4) (e : Nat) : Nat :=
  if e == 8 then imm4.toNat
  else if e == 16 then imm4.toNat >>> 1
  else if e == 32 then imm4.toNat >>> 2
  else imm4.toNat >>> 3

def vInsDup (σ : Side) (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5) :
    Option Side :=
  if imm5.extractLsb' 0 4 = 0#4 then none else
  let e := insE imm5
  let k := insIdx imm5 e
  let x := rd64 σ (Arm64.Reg.fromZRBits rn)
  if op = false ∧ imm4 = 1#4 ∧ ¬ (e = 64 ∧ q = false) then
    some (wrV σ rd.toNat e (lowQ q e fun _ => mskT e x))
  else if op = false ∧ imm4 = 0#4 ∧ ¬ (e = 64 ∧ q = false) then
    some (wrV σ rd.toNat e (lowQ q e fun _ => rdL σ rn.toNat e k))
  else if q = true ∧ op = false ∧ imm4 = 3#4 then
    some (wrV σ rd.toNat e fun i => if i = k then mskT e x else rdL σ rd.toNat e i)
  else if op = false ∧ imm4 = 7#4 ∧ ((q = true ∧ e = 64) ∨ (q = false ∧ e < 64)) then
    some (wrW σ (if q then .W64 else .W32) (Arm64.Reg.fromZRBits rd) (rdL σ rn.toNat e k))
  else if op = false ∧ imm4 = 5#4 ∧ ((q = true ∧ e < 64) ∨ (q = false ∧ e < 32)) then
    some (wrW σ (if q then .W64 else .W32) (Arm64.Reg.fromZRBits rd) (sxT e (rdL σ rn.toNat e k)))
  else if q = true ∧ op = true then
    some (wrV σ rd.toNat e fun i => if i = k then rdL σ rn.toNat e (insSrc imm4 e) else rdL σ rd.toNat e i)
  else none

/-! ## Floating point, as uninterpreted functions

A floating-point operation is a term `uf k a b c` over its operands' bits: `k` says which
operation (`fpK`), and the machine interprets it as upstream's (`fpU`, SoundStep.lean; FPCR is 0
in upstream's model, so the result is a function of the operands). The checker knows nothing
about it but that equal operations of equal operands are equal: a pair that keeps its
floating-point operations and rewrites the integer code around them is checked bit for bit;
one that reorders or contracts them is not (docs/specification/equivalence.md, "Floating point"). -/

/-- The uninterpreted function of an operation: a tag (`fpU`'s cases), double precision, fields. -/
def fpK (tag : Nat) (dbl : Bool) (f : Nat) : Nat := tag + 16 * ((if dbl then 1 else 0) + 2 * f)

/-- Vector floating point (`simdThreeSame`, the encodings of upstream's `simdFpThreeSameOk`:
    `fadd`, `fsub`, `faddp`, `fmul`, `fmla`, `fmls` on `.2s`/`.4s`/`.2d`): each lane the scalar
    operation's uninterpreted function of the lanes (`fmla`/`fmls` the `fmadd`/`fmsub` of addend
    `vd`), `faddp`'s lane `i` of pair `i` of `Vm:Vn`. -/
def vFp3 (σ : Side) (q u : Bool) (size : BitVec 2) (rm : VReg) (opc : BitVec 5) (rn rd : VReg) : Side :=
  let dbl := size.getLsbD 0
  let a := size.getLsbD 1
  let e := if dbl then 64 else 32
  let n := (if q then 128 else 64) / e
  let L (r : VReg) (i : Nat) : Tm := rdL σ r.toNat e i
  let g (i : Nat) : Tm :=
    if opc = 0b11001#5 then .uf (fpK 2 dbl (2 * (if a then 1 else 0))) (L rn i) (L rm i) (L rd i)
    else if opc = 0b11011#5 then .uf (fpK 1 dbl 0) (L rn i) (L rm i) (.lit 0)
    else if u = false then .uf (fpK 1 dbl (if a then 3 else 2)) (L rn i) (L rm i) (.lit 0)
    else if i < n / 2 then .uf (fpK 1 dbl 2) (L rn (2 * i)) (L rn (2 * i + 1)) (.lit 0)
    else .uf (fpK 1 dbl 2) (L rm (2 * (i - n / 2))) (L rm (2 * (i - n / 2) + 1)) (.lit 0)
  wrV σ rd.toNat e (lowQ q e g)

/-- Floating-point by element (the encodings of upstream's `simdFpElemOk`): lane `i` the scalar
    operation's uninterpreted function of `Vn`'s lane `i` and `Vm`'s lane `idx` (`fmla`/`fmls`
    the `fmadd`/`fmsub` of addend `Vd`'s lane `i`). -/
def vFpElem (σ : Side) (q sz : Bool) (idx op : BitVec 2) (rm rn rd : VReg) : Side :=
  let e := if sz then 64 else 32
  let L (r : VReg) (i : Nat) : Tm := rdL σ r.toNat e i
  let g (i : Nat) : Tm :=
    if op = 2#2 then .uf (fpK 1 sz 0) (L rn i) (L rm idx.toNat) (.lit 0)
    else .uf (fpK 2 sz (2 * (if op = 1#2 then 1 else 0))) (L rn i) (L rm idx.toNat) (L rd i)
  wrV σ rd.toNat e (lowQ q e g)

/-- Vector `fabs`/`fneg` on single-precision lanes (`simdTwoRegMisc`, opcode `01111`, `size = 10`;
    upstream's sign-bit operations): each lane the scalar operation's uninterpreted function
    (`fpK 3`, field 1 `fabs`, 2 `fneg`) of the lane. -/
def vFp1Ok (size : BitVec 2) (opc : BitVec 5) : Bool := size == 2#2 && opc == 0b01111#5

def vFp1 (σ : Side) (q u : Bool) (rn rd : VReg) : Side :=
  wrV σ rd.toNat 32 (lowQ q 32 fun i =>
    .uf (fpK 3 false (if u then 2 else 1)) (rdL σ rn.toNat 32 i) (.lit 0) (.lit 0))

/-- The vector conversions reuse the scalar FCVT operations on each lane. -/
def vFpCvt64 (σ : Side) (q narrow : Bool) (rn rd : VReg) : Side :=
  if narrow then
    wrV σ rd.toNat 32 fun i =>
      if q && i < 2 then rdL σ rd.toNat 32 i
      else if !q && i ≥ 2 then .lit 0
      else .uf (fpK 5 true 0) (rdL σ rn.toNat 64 (if q then i - 2 else i)) (.lit 0) (.lit 0)
  else
    wrV σ rd.toNat 64 fun i =>
      .uf (fpK 4 false 0) (rdL σ rn.toNat 32 ((if q then 2 else 0) + i)) (.lit 0) (.lit 0)

/-- `ftype` 00 (single) or 01 (double): `some dbl`; others (half precision) are not covered. -/
def fpDbl (ftype : BitVec 2) : Option Bool :=
  if ftype = 0#2 then some false else if ftype = 1#2 then some true else none

/-- A scalar floating-point result written to `Vd` (the rest of the register zero). -/
def fpWr (σ : Side) (rd : BitVec 5) (t : Tm) : Side :=
  wrV σ rd.toNat 64 fun i => if i = 0 then t else .lit 0

/-- A scalar operand: the low 64 bits of `Vn` (the operation reads the low 32 of a single). -/
def fpRd (σ : Side) (r : BitVec 5) : Tm := rdL σ r.toNat 64 0

/-- The data-processing (1 source) opcodes covered: `fabs`, `fneg`, `fsqrt`. -/
def fp1Op (opc : Nat) : Bool := opc = 1 || opc = 2 || opc = 3

/-- A square root compared with itself (\`fsqrt d, m; fcmp d, d\`): its operand \`m\`. Its V (unordered)
    is \`m\`'s \`lt\` against \`0\` (\`FP.fpSqrt32_nan\`), so the NaN check after an inlined \`sqrtf\`
    follows from the operand's sign test before it. -/
def sqrtArg (dbl : Bool) (a b : Tm) : Option Tm :=
  if a == b then
    match a with
    | .uf k m (.lit 0) (.lit 0) => if k = fpK 3 dbl 3 then some m else none
    | _ => none
  else none

def fpStep (σ : Side) : Arm64.Instr → Option Side
  | .simdFaddpScalar sz rn rd =>
    let e := if sz then 64 else 32
    some (fpWr σ rd (.uf (fpK 1 sz 2) (rdL σ rn.toNat e 0) (rdL σ rn.toNat e 1) (.lit 0)))
  | .fpDataProc2 ftype rm opc rn rd =>
    match fpDbl ftype with
    | some dbl =>
      if opc.toNat ≤ 8 then some (fpWr σ rd (.uf (fpK 1 dbl opc.toNat) (fpRd σ rn) (fpRd σ rm) (.lit 0)))
      else none
    | none => none
  | .fpDataProc3 ftype o1 rm o0 ra rn rd =>
    match fpDbl ftype with
    | some dbl =>
      some (fpWr σ rd (.uf (fpK 2 dbl ((if o1 then 1 else 0) + 2 * (if o0 then 1 else 0)))
        (fpRd σ rn) (fpRd σ rm) (fpRd σ ra)))
    | none => none
  | .fpDataProc1 ftype opc rn rd =>
    match fpDbl ftype with
    | some dbl =>
      if opc = 0#6 then
        some (fpWr σ rd (if dbl then fpRd σ rn else mskT 32 (fpRd σ rn)))
      else if dbl = false ∧ opc = 0b000101#6 then
        some (fpWr σ rd (.uf (fpK 4 false 0) (fpRd σ rn) (.lit 0) (.lit 0)))
      else if dbl = true ∧ opc = 0b000100#6 then
        some (fpWr σ rd (.uf (fpK 5 true 0) (fpRd σ rn) (.lit 0) (.lit 0)))
      else if fp1Op opc.toNat then
        some (fpWr σ rd (.uf (fpK 3 dbl opc.toNat) (fpRd σ rn) (.lit 0) (.lit 0)))
      else none
    | none => none
  | .fpImm ftype imm8 rd =>
    match fpDbl ftype with
    | some false => some (fpWr σ rd (.lit ((vfpExpandImm32 imm8).zeroExtend 64)))
    | some true => some (fpWr σ rd (.lit (vfpExpandImm64 imm8)))
    | none => none
  | .fpCompare ftype rm op rn opc2 =>
    match fpDbl ftype with
    | some dbl =>
      if op = 0#2 ∧ (opc2 = 0#5 ∨ opc2 = 8#5 ∨ opc2 = 16#5 ∨ opc2 = 24#5) then
        let sig := if opc2.getLsbD 4 then 1 else 0
        let b := if opc2.getLsbD 3 then .lit 0 else fpRd σ rm
        let fl := fun j => Tm.br .bne (.uf (fpK 6 dbl (sig + 2 * j)) (fpRd σ rn) b (.lit 0)) (.lit 0)
        let v := match sqrtArg dbl (fpRd σ rn) b with
          | some m => Tm.br .bne (.uf (fpK 6 dbl (sig + 2 * 4)) m (.lit 0) (.lit 0)) (.lit 0)
          | none => fl 3
        some (setFl σ (fl 0) (fl 1) (fl 2) v (fl 4) (fl 5) (fl 6))
      else none
    | none => none
  | .fpCondSelect ftype rm cond rn rd =>
    match fpDbl ftype, condT σ (CondCode.ofBits cond) with
    | some dbl, some c =>
      some (fpWr σ rd (nfIte c (if dbl then fpRd σ rn else mskT 32 (fpRd σ rn))
        (if dbl then fpRd σ rm else mskT 32 (fpRd σ rm))))
    | _, _ => none
  | .fmovGprVec sf ftype rmode opc rn rd =>
    match fpDbl ftype with
    | some dbl =>
      if opc = 0#3 ∨ opc = 1#3 then
        -- fcvt{n,p,m,z}{s,u}: to a general register
        some (wr64 σ (Arm64.Reg.fromZRBits rd) (.uf (fpK 7 dbl
          ((if opc = 1#3 then 1 else 0) + 2 * rmode.toNat + 8 * (if sf then 1 else 0))) (fpRd σ rn)
          (.lit 0) (.lit 0)))
      else if rmode = 0#2 ∧ (opc = 2#3 ∨ opc = 3#3) then
        -- scvtf/ucvtf from a general register
        some (fpWr σ rd (.uf (fpK 8 dbl ((if opc = 3#3 then 1 else 0) + 2 * (if sf then 1 else 0)))
          (rd64 σ (Arm64.Reg.fromZRBits rn)) (.lit 0) (.lit 0)))
      else none
    | none => none
  | _ => none

/-- An instruction formula used by the shared-graph checker or by an opaque operation.
    `ld` simplifies a load while preserving its value. -/
def step1 (ld : LdOp → Tm → Tm → Tm) (pc : Word) (i : Arm64.Instr) (σ : Side) : Res :=
  let nx := pc + 4
  let go := fun (σ' : Side) => Res.next { σ' with pc := some nx }
  match i with
  | .nop => go σ
  | .adr page rd off =>
    go (wr64 σ rd (.lit ((if page then pc &&& 0xfffffffffffff000#64 else pc) + off)))
  | .addSubImm w op rd rn imm sh =>
    go (addSubRes σ w op rd (rd64 σ rn) (.lit (if sh then (imm.zeroExtend 64) <<< 12 else imm.zeroExtend 64)))
  | .addSubShift w op rd rn rm st amt =>
    go (addSubRes σ w op rd (rd64 σ rn) (shiftT w (rd64 σ rm) st amt))
  | .logicalImm w op rd rn mask => go (logicRes σ w op rd (rd64 σ rn) (.lit mask))
  | .logicalShift w op rd rn rm st amt =>
    go (logicRes σ w op rd (rd64 σ rn) (shiftT w (rd64 σ rm) st amt))
  | .moveWide w op rd imm hw => go (wrW σ w rd (moveT σ w op rd imm hw))
  | .bitfield w op rd rn immr imms =>
    match bitfieldT σ w op rd rn immr imms with
    | some t => go (wrW σ w rd t)
    | none => .stuck
  | .condSelect w op rd rn rm cond =>
    match condT σ cond with
    | some c => go (wrW σ w rd (condSelT op c (rdW σ w rn) (rdW σ w rm)))
    | none => .stuck
  | .addSubCarry w op rd rn rm =>
    match flagT σ slotC with
    | some c => go (carryRes σ w op rd (rd64 σ rn) (rd64 σ rm) c)
    | none => .stuck
  | .extr w rd rn rm lsb =>
    match extrT σ w rn rm lsb with
    | some t => go (wrW σ w rd t)
    | none => .stuck
  | .dataProc3 w op rd rn rm ra => go (wrW σ w rd (dp3T σ op rn rm ra))
  | .ldr w sz signed rt addr =>
    let (ea, nb) := addrT σ addr
    go (ldDest (wb σ nb) w sz signed rt (ld (ldOp sz signed) σ.mem ea))
  | .str sz rt addr =>
    let (ea, nb) := addrT σ addr
    go (wb { σ with mem := .st sz.bytes σ.mem ea (rd64 σ rt) } nb)
  | .ldp w signed rt1 rt2 addr =>
    let (ea, nb) := addrT σ addr
    let sz := pairSz w signed
    let ea2 := nf (.rop .add ea (.lit (pairStep w signed)))
    let w' : Width := if signed then .W64 else w
    let σ1 := wb σ nb
    let σ2 := ldDest σ1 w' sz signed rt1 (ld (ldOp sz signed) σ.mem ea)
    go (ldDest σ2 w' sz signed rt2 (ld (ldOp sz signed) σ.mem ea2))
  | .stp w rt1 rt2 addr =>
    let (ea, nb) := addrT σ addr
    let sz := pairSz w false
    let ea2 := nf (.rop .add ea (.lit (pairStep w false)))
    let m1 := Tm.st sz.bytes σ.mem ea (rd64 σ rt1)
    go (wb { σ with mem := .st sz.bytes m1 ea2 (rd64 σ rt2) } nb)
  | .b off => .next { σ with pc := some (pc + off) }
  | .bl off => .next { wr64 σ Arm64.Reg.lr (.lit nx) with pc := some (pc + off) }
  | .fpDataProc1 ftype opc rn rd =>
    match fpStep σ (.fpDataProc1 ftype opc rn rd) with | some σ' => go σ' | none => .stuck
  | .fpDataProc2 ftype rm opc rn rd =>
    match fpStep σ (.fpDataProc2 ftype rm opc rn rd) with | some σ' => go σ' | none => .stuck
  | .simdFaddpScalar sz rn rd =>
    match fpStep σ (.simdFaddpScalar sz rn rd) with | some σ' => go σ' | none => .stuck
  | .fpDataProc3 ftype o1 rm o0 ra rn rd =>
    match fpStep σ (.fpDataProc3 ftype o1 rm o0 ra rn rd) with | some σ' => go σ' | none => .stuck
  | .fpImm ftype imm8 rd =>
    match fpStep σ (.fpImm ftype imm8 rd) with | some σ' => go σ' | none => .stuck
  | .fpCompare ftype rm op rn opc2 =>
    match fpStep σ (.fpCompare ftype rm op rn opc2) with | some σ' => go σ' | none => .stuck
  | .fpCondSelect ftype rm cond rn rd =>
    match fpStep σ (.fpCondSelect ftype rm cond rn rd) with | some σ' => go σ' | none => .stuck
  | .fmovGprVec sf ftype rmode opc rn rd =>
    if opc = 0b110#3 then
      let dst := Arm64.Reg.fromZRBits rd
      if sf = false ∧ ftype = 0#2 ∧ rmode = 0#2 then go (wr64 σ dst (rdL σ rn.toNat 32 0))
      else if sf = true ∧ ftype = 1#2 ∧ rmode = 0#2 then go (wr64 σ dst (rdL σ rn.toNat 64 0))
      else if sf = true ∧ ftype = 2#2 ∧ rmode = 1#2 then go (wr64 σ dst (rdL σ rn.toNat 64 1))
      else .stuck
    else if opc = 0b111#3 then
      let src := rd64 σ (Arm64.Reg.fromZRBits rn)
      if sf = false ∧ ftype = 0#2 ∧ rmode = 0#2 then
        go (wrV σ rd.toNat 32 fun i => if i = 0 then mskT 32 src else .lit 0)
      else if sf = true ∧ ftype = 1#2 ∧ rmode = 0#2 then
        go (wrV σ rd.toNat 64 fun i => if i = 0 then src else .lit 0)
      else if sf = true ∧ ftype = 2#2 ∧ rmode = 1#2 then
        go (wrV σ rd.toNat 64 fun i => if i = 0 then rdL σ rd.toNat 64 0 else if i = 1 then src else .lit 0)
      else .stuck
    else match fpStep σ (.fmovGprVec sf ftype rmode opc rn rd) with | some σ' => go σ' | none => .stuck
  | .simdThreeDiff q u size rm opc rn rd =>
    match vThreeDiff σ q u size rm opc rn rd with | some σ' => go σ' | none => .stuck
  | .simdAcrossLanes q u size opc rn rd =>
    match vAcrossAll σ q u size opc rn rd with | some σ' => go σ' | none => .stuck
  | .simdInsDup q op imm5 imm4 rn rd =>
    match vInsDup σ q op imm5 imm4 rn rd with | some σ' => go σ' | none => .stuck
  -- `dup` (scalar, `mov s2, v1.s[1]`): lane `k` of `vn` to lane 0 of `vd`, the rest zero
  | .simdDupScalar imm5 rn rd =>
    if imm5.extractLsb' 0 4 = 0#4 then .stuck else
    let e := insE imm5
    go (wrV σ rd.toNat e fun i => if i = 0 then rdL σ rn.toNat e (insIdx imm5 e) else .lit 0)
  | .simdImmShift q op immh immb opc rn rd =>
    match vImmShiftAll σ q op immh immb opc rn rd with | some σ' => go σ' | none => .stuck
  | .simdFpElem q sz idx op rm rn rd =>
    if simdFpElemOk q sz idx op then go (vFpElem σ q sz idx op rm rn rd) else .stuck
  | .simdThreeSame q u size rm opc rn rd =>
    if simdFpThreeSameOk q u size opc then go (vFp3 σ q u size rm opc rn rd)
    else match vThreeSameAll σ q u size rm opc rn rd with | some σ' => go σ' | none => .stuck
  | .simdTwoRegMisc q u size opc rn rd =>
    if simdFpCvt64Ok u size opc then go (vFpCvt64 σ q (opc == 0b10110#5) rn rd)
    else if vFp1Ok size opc then go (vFp1 σ q u rn rd)
    else match vTwoMiscAll σ q u size opc rn rd with | some σ' => go σ' | none => .stuck
  | .simdPermute q size rm opc rn rd =>
    match vPermute σ q size rm opc rn rd with | some σ' => go σ' | none => .stuck
  | .simdExt q rm imm4 rn rd =>
    match vExt σ q rm imm4 rn rd with | some σ' => go σ' | none => .stuck
  | _ => .stuck

end NoCompiler.ISA.AArch64.Rel
