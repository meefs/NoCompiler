import Std.Tactic.BVDecide

/-
ARMv7E-M / Thumb-2 (T32) instruction syntax, profile classification, halfword-addressed code image,
and mixed-width 16-bit / 32-bit decoder.

Scope:
* Architectural target: ARMv7E-M (shared by Cortex-M4 and Cortex-M7; microarchitectural differences
  such as pipeline/dual-issue/caches/TCM are outside the architectural step relation).
* Mixed-width Thumb-2 fetch: halfwords at 2-byte-aligned even addresses; a first halfword whose top
  5 bits are `11101`, `11110`, or `11111` (≥ 0xE800) begins a 32-bit instruction `(hw1, hw2)`,
  otherwise a 16-bit instruction `hw1` (ARMv7-M ARM A6.1).
* Explicit profile gating: base integer Thumb-2 (`.base`), optional ARMv7E-M DSP extension
  (`.dsp`, enabled only when `NoCompiler.ISA.Armv7EM.Profile.dsp = true`), and explicit classification of floating-point
  (`.fp`) and system/exception/barrier/exclusive (`.system`) encodings so they fail closed with a
  clear architectural reason rather than silently executing or decoding as garbage.

Part of the trusted base of an ARMv7E-M result.
-/
namespace NoCompiler.ISA.Armv7EM

abbrev Addr32 := BitVec 32
abbrev Word32 := BitVec 32
abbrev Halfword := BitVec 16
abbrev Byte := BitVec 8
/-- Core registers `r0..r12`, `sp` (13), `lr` (14), `pc` (15). -/
abbrev Reg4 := Fin 16
abbrev Cond := BitVec 4

namespace Reg4
abbrev r0 : Reg4 := ⟨0, by decide⟩
abbrev r1 : Reg4 := ⟨1, by decide⟩
abbrev r2 : Reg4 := ⟨2, by decide⟩
abbrev r3 : Reg4 := ⟨3, by decide⟩
abbrev r4 : Reg4 := ⟨4, by decide⟩
abbrev r5 : Reg4 := ⟨5, by decide⟩
abbrev r6 : Reg4 := ⟨6, by decide⟩
abbrev r7 : Reg4 := ⟨7, by decide⟩
abbrev r8 : Reg4 := ⟨8, by decide⟩
abbrev r9 : Reg4 := ⟨9, by decide⟩
abbrev r10 : Reg4 := ⟨10, by decide⟩
abbrev r11 : Reg4 := ⟨11, by decide⟩
abbrev r12 : Reg4 := ⟨12, by decide⟩
abbrev sp : Reg4 := ⟨13, by decide⟩
abbrev lr : Reg4 := ⟨14, by decide⟩
abbrev pc : Reg4 := ⟨15, by decide⟩
end Reg4

/-- Architectural feature profile for ARMv7E-M verification (shared by Cortex-M4 and Cortex-M7). -/
structure Profile where
  dsp : Bool := false
  fp  : Bool := false
  deriving DecidableEq, Repr

namespace Profile
def base : Profile := { dsp := false, fp := false }
def withDsp : Profile := { dsp := true, fp := false }
end Profile

/-- Architectural feature group of a decoded Thumb-2 instruction. -/
inductive Feature
  | base
  | dsp
  | fp
  | system
  deriving DecidableEq, Repr

/-- Whether `prof` permits executing an instruction of feature class `f`.
    Floating-point and system/exception instructions are never executed in Milestone 1. -/
def Profile.allowsFeature (prof : Profile) : Feature → Bool
  | .base => true
  | .dsp => prof.dsp
  | .fp => false
  | .system => false

inductive ShiftType
  | lsl | lsr | asr | ror
  deriving DecidableEq, Repr

inductive LogOp
  | and_ | bic | orr | orn | eor
  deriving DecidableEq, Repr

inductive MemWidth
  | b | h | w
  deriving DecidableEq, Repr

def MemWidth.bytes : MemWidth → Nat
  | .b => 1
  | .h => 2
  | .w => 4

inductive AddrMode
  | off (imm : Int)
  | pre (imm : Int)
  | post (imm : Int)
  | reg (rm : Reg4) (shift : Nat)
  deriving DecidableEq, Repr

inductive DualMode
  | off (imm : Int)
  | pre (imm : Int)
  | post (imm : Int)
  deriving DecidableEq, Repr

inductive RevKind
  | rev | rev16 | revsh | rbit
  deriving DecidableEq, Repr

/-- Memory barriers DMB, DSB, ISB (option SY only). The model is one core with a sequentially
    consistent memory and a fixed code image, no caches, write buffers, MPU or other bus master:
    a barrier orders nothing the model can observe, so it executes as a no-op (A7.7.33, A7.7.34,
    A7.7.37; the argument is in docs/implementation/isa.md, §3.2). -/
inductive Barrier
  | dmb | dsb | isb
  deriving DecidableEq, Repr

/-- Decoded ARMv7E-M Thumb-2 instruction. `width` is 2 (16-bit) or 4 (32-bit). -/
inductive Instr
  -- Moves and constants
  | movImm (rd : Reg4) (imm : Word32) (setFlags : Bool) (suppressInIT : Bool)
      (carry : Option Bool) (width : Nat)
  | movt (rd : Reg4) (imm16 : BitVec 16)
  | movReg (rd rm : Reg4) (setFlags : Bool) (width : Nat)
  | mvnImm (rd : Reg4) (imm : Word32) (setFlags : Bool) (carry : Option Bool)
  | mvnReg (rd rm : Reg4) (shift : ShiftType) (amt : Nat) (setFlags : Bool)
      (suppressInIT : Bool) (width : Nat)
  | adr (rd : Reg4) (imm : Int) (width : Nat)
  -- Arithmetic & comparison
  | addImm (rd rn : Reg4) (imm : Word32) (setFlags : Bool) (suppressInIT : Bool) (width : Nat)
  | subImm (rd rn : Reg4) (imm : Word32) (setFlags : Bool) (suppressInIT : Bool) (width : Nat)
  | rsbImm (rd rn : Reg4) (imm : Word32) (setFlags : Bool) (suppressInIT : Bool) (width : Nat)
  | addReg (rd rn rm : Reg4) (shift : ShiftType) (amt : Nat) (setFlags : Bool)
      (suppressInIT : Bool) (width : Nat)
  | subReg (rd rn rm : Reg4) (shift : ShiftType) (amt : Nat) (setFlags : Bool)
      (suppressInIT : Bool) (width : Nat)
  | rsbReg (rd rn rm : Reg4) (shift : ShiftType) (amt : Nat) (setFlags : Bool)
  | adcImm (rd rn : Reg4) (imm : Word32) (setFlags : Bool)
  | adcReg (rd rn rm : Reg4) (shift : ShiftType) (amt : Nat) (setFlags : Bool)
      (suppressInIT : Bool) (width : Nat)
  | sbcReg (rd rn rm : Reg4) (shift : ShiftType) (amt : Nat) (setFlags : Bool)
      (suppressInIT : Bool) (width : Nat)
  | cmpImm (rn : Reg4) (imm : Word32) (width : Nat)
  | cmnImm (rn : Reg4) (imm : Word32)
  | cmpReg (rn rm : Reg4) (shift : ShiftType) (amt : Nat) (width : Nat)
  | cmnReg (rn rm : Reg4) (shift : ShiftType) (amt : Nat) (width : Nat)
  | tstImm (rn : Reg4) (imm : Word32) (carry : Option Bool)
  | tstReg (rn rm : Reg4) (shift : ShiftType) (amt : Nat) (width : Nat)
  -- Logical & shifts
  | logImm (op : LogOp) (rd rn : Reg4) (imm : Word32) (setFlags : Bool) (carry : Option Bool)
  | logReg (op : LogOp) (rd rn rm : Reg4) (shift : ShiftType) (amt : Nat) (setFlags : Bool)
      (suppressInIT : Bool) (width : Nat)
  | shiftImm (op : ShiftType) (rd rm : Reg4) (amt : Nat) (setFlags : Bool)
      (suppressInIT : Bool) (width : Nat)
  | shiftReg (op : ShiftType) (rd rn rm : Reg4) (setFlags : Bool) (suppressInIT : Bool) (width : Nat)
  -- Extend, bitfield, saturate, byte reverse, count leading zeros
  | extend (signed : Bool) (half : Bool) (rd rm : Reg4) (rot : Nat) (width : Nat)
  | bfx (signed : Bool) (rd rn : Reg4) (lsb widthMinus1 : Nat)
  | bfc (rd : Reg4) (lsb msb : Nat)
  | bfi (rd rn : Reg4) (lsb msb : Nat)
  | sat (signed : Bool) (rd rn : Reg4) (satBits : Nat) (shift : ShiftType) (amt : Nat)
  | clz (rd rm : Reg4)
  | rev (kind : RevKind) (rd rm : Reg4) (width : Nat)
  -- Base ARMv7-M multiply / divide
  | mul (rd rn rm : Reg4) (setFlags : Bool) (suppressInIT : Bool) (width : Nat)
  | mla (rd rn rm ra : Reg4)
  | mls (rd rn rm ra : Reg4)
  | umull (rdLo rdHi rn rm : Reg4)
  | smull (rdLo rdHi rn rm : Reg4)
  | umlal (rdLo rdHi rn rm : Reg4)
  | smlal (rdLo rdHi rn rm : Reg4)
  | div (signed : Bool) (rd rn rm : Reg4)
  -- Loads & stores
  | ldr (w : MemWidth) (signed : Bool) (rt rn : Reg4) (mode : AddrMode) (width : Nat)
  | str (w : MemWidth) (rt rn : Reg4) (mode : AddrMode) (width : Nat)
  | ldrLit (w : MemWidth) (signed : Bool) (rt : Reg4) (imm : Int) (width : Nat)
  | ldrd (rt rt2 rn : Reg4) (mode : DualMode)
  | strd (rt rt2 rn : Reg4) (mode : DualMode)
  | push (regList : BitVec 16) (width : Nat)
  | pop (regList : BitVec 16) (width : Nat)
  | ldm (rn : Reg4) (regList : BitVec 16) (wback : Bool) (width : Nat)
  | stm (rn : Reg4) (regList : BitVec 16) (wback : Bool) (width : Nat)
  -- Control flow & IT
  | b (imm : Int) (width : Nat)
  | bCond (cond : Cond) (imm : Int) (width : Nat)
  | cbz (nz : Bool) (rn : Reg4) (imm : Nat)
  | bl (imm : Int)
  | bx (rm : Reg4)
  | blx (rm : Reg4)
  | it (firstCond : Cond) (mask : BitVec 4)
  | nop (width : Nat)
  /-- DMB SY / DSB SY / ISB SY (32-bit): no architectural effect in this model (`Barrier`). -/
  | barrier (kind : Barrier)
  -- Explicit ARMv7E-M DSP extension instructions (feature = .dsp)
  | smlaxy (rd rn rm ra : Reg4) (nTop mTop : Bool)
  | smlalxy (rdLo rdHi rn rm : Reg4) (nTop mTop : Bool)
  | smlald (rdLo rdHi rn rm : Reg4) (swap : Bool)
  | smulxy (rd rn rm : Reg4) (nTop mTop : Bool)
  | smuad (rd rn rm : Reg4) (x : Bool)
  | smlad (rd rn rm ra : Reg4) (x : Bool)
  | qaddsub (sub : Bool) (doubling : Bool) (rd rm rn : Reg4)
  | padd16 (signed : Bool) (sub : Bool) (rd rn rm : Reg4)
  /-- SXTAB/SXTAH/UXTAB/UXTAH: `rd := rn + extend (rm ror rot)` (A7.7.150, A7.7.152,
      A7.7.183, A7.7.185). -/
  | extendAdd (signed half : Bool) (rd rn rm : Reg4) (rot : Nat)
  /-- SXTAB16/UXTAB16, and SXTB16/UXTB16 when `rn` is PC (no addend): each halfword of
      `rd` is the halfword of `rn` plus the extended byte 0 / byte 2 of `rm ror rot`
      (A7.7.151, A7.7.153, A7.7.184, A7.7.186). -/
  | extend16 (signed : Bool) (rd rn rm : Reg4) (rot : Nat)
  /-- PKHBT (`tb = false`: bottom of `rn`, top of `rm lsl amt`) and PKHTB (`tb = true`: top
      of `rn`, bottom of `rm asr amt`, `amt` 32 for an encoded 0) (A7.7.91). -/
  | pkh (tb : Bool) (rd rn rm : Reg4) (amt : Nat)
  /-- UMAAL: `(rdHi ++ rdLo) := rn * rm + rdLo + rdHi`, unsigned (A7.7.180). -/
  | umaal (rdLo rdHi rn rm : Reg4)
  /-- SMMUL/SMMLA/SMMLS{R}: the top word of `(ra << 32) ± rn * rm` (signed; `ra = pc`: no addend,
      only without `sub`), plus `2^31` when rounding (A7.7.127-A7.7.129). -/
  | smmul (rd rn rm ra : Reg4) (sub round : Bool)
  /-- LDREX/LDREXB/LDREXH: a load from `rn + imm` that sets the local exclusive monitor
      (A7.7.52-A7.7.54). -/
  | ldrex (w : MemWidth) (rt rn : Reg4) (imm : Nat)
  /-- STREX/STREXB/STREXH: with the local monitor set, store `rt` at `rn + imm` and write 0 to
      `rd`; otherwise store nothing and write 1. Either way the monitor is cleared
      (A7.7.167-A7.7.169). -/
  | strex (w : MemWidth) (rd rt rn : Reg4) (imm : Nat)
  /-- CLREX: clear the local exclusive monitor (A7.7.24). -/
  | clrex
  /-- MRS rd, PRIMASK: `rd := PRIMASK` (zero-extended bit) (A7.7.82, B5.2.2). -/
  | mrsPrimask (rd : Reg4)
  /-- MSR PRIMASK, rn: `PRIMASK := rn[0]`, as at privileged execution (A7.7.83, B5.2.3). -/
  | msrPrimask (rn : Reg4)
  /-- CPSID i (`disable`) / CPSIE i: set / clear PRIMASK, as at privileged execution
      (A7.7.29, B5.2.1). -/
  | cps (disable : Bool)
  -- Explicitly rejected profile/runtime classes (never step in Milestone 1)
  | fpUnsupported (width : Nat)
  | sysUnsupported (name : String) (width : Nat)
  deriving DecidableEq, Repr

def Instr.width : Instr → Nat
  | .adcImm .. => 4
  | .movImm _ _ _ _ _ wid | .movReg _ _ _ wid | .mvnReg _ _ _ _ _ _ wid | .adr _ _ wid
  | .addImm _ _ _ _ _ wid | .subImm _ _ _ _ _ wid | .rsbImm _ _ _ _ _ wid
  | .addReg _ _ _ _ _ _ _ wid | .subReg _ _ _ _ _ _ _ wid | .adcReg _ _ _ _ _ _ _ wid
  | .sbcReg _ _ _ _ _ _ _ wid | .cmpImm _ _ wid | .cmpReg _ _ _ _ wid | .cmnReg _ _ _ _ wid
  | .tstReg _ _ _ _ wid | .logReg _ _ _ _ _ _ _ _ wid | .shiftImm _ _ _ _ _ _ wid
  | .shiftReg _ _ _ _ _ _ wid | .extend _ _ _ _ _ wid | .rev _ _ _ wid | .mul _ _ _ _ _ wid
  | .ldr _ _ _ _ _ wid | .str _ _ _ _ wid | .ldrLit _ _ _ _ wid | .push _ wid | .pop _ wid
  | .ldm _ _ _ wid | .stm _ _ _ wid | .b _ wid | .bCond _ _ wid | .nop wid
  | .fpUnsupported wid | .sysUnsupported _ wid => wid
  | .cbz .. | .bx _ | .blx _ | .it .. | .cps _ => 2
  | .movt .. | .mvnImm .. | .rsbReg .. | .cmnImm .. | .tstImm .. | .logImm ..
  | .bfx .. | .bfc .. | .bfi .. | .sat .. | .clz .. | .mla .. | .mls ..
  | .umull .. | .smull .. | .umlal .. | .smlal .. | .div ..
  | .ldrd .. | .strd .. | .bl _ | .barrier _
  | .smlaxy .. | .smlalxy .. | .smlald .. | .smulxy .. | .smuad .. | .smlad .. | .qaddsub .. | .padd16 ..
  | .extendAdd .. | .extend16 .. | .pkh .. | .umaal .. | .smmul ..
  | .ldrex .. | .strex .. | .clrex | .mrsPrimask _ | .msrPrimask _ => 4

def Instr.feature : Instr → Feature
  | .smlaxy .. | .smlalxy .. | .smlald .. | .smulxy .. | .smuad .. | .smlad .. | .qaddsub .. | .padd16 ..
  | .extendAdd .. | .extend16 .. | .pkh .. | .umaal .. | .smmul .. => .dsp
  | .fpUnsupported _ => .fp
  | .sysUnsupported _ _ => .system
  | _ => .base

def Instr.isBranch : Instr → Bool
  | .b .. | .bCond .. | .cbz .. | .bl _ | .bx _ | .blx _ => true
  | .pop rl _ | .ldm _ rl _ _ => rl.getLsbD 15
  -- Writes to PC are branches for the IT placement rules (last in block only).
  | .movReg rd _ _ _ | .ldr _ _ rd _ _ _ | .ldrLit _ _ rd _ _ => rd.val == 15
  | _ => false

/-! ## Raw mixed-width instructions and halfword-addressed code images -/

/-- A Thumb-2 first halfword begins a 32-bit instruction iff bits [15:11] are 11101, 11110, or 11111
    (ARMv7-M ARM A6.1). -/
def isWidePrefix (hw1 : Halfword) : Bool :=
  hw1.toNat ≥ 0xE800

inductive RawInstr
  | narrow (hw : Halfword)
  | wide (hw1 hw2 : Halfword)
  deriving DecidableEq, Repr

def RawInstr.width : RawInstr → Nat
  | .narrow _ => 2
  | .wide _ _ => 4

/-- An executable Thumb-2 code image: 16-bit halfwords from an even base address. -/
structure Code where
  base : Addr32
  halfwords : Array Halfword
  deriving DecidableEq, Repr

namespace Code

/-- Fetch one 16-bit halfword at an even address inside `c`. -/
def fetch16 (c : Code) (pc : Addr32) : Option Halfword :=
  if pc.getLsbD 0 then none
  else
    let off := (pc - c.base).toNat
    if off % 2 = 0 then c.halfwords[off / 2]? else none

/-- Mixed-width Thumb-2 fetch at `pc`. Returns `none` on odd `pc`, out-of-range `pc`, or a wide
    prefix whose second halfword falls outside `c`. -/
def fetchRaw (c : Code) (pc : Addr32) : Option RawInstr :=
  match c.fetch16 pc with
  | none => none
  | some hw1 =>
    if isWidePrefix hw1 then
      match c.fetch16 (pc + 2#32) with
      | some hw2 => some (.wide hw1 hw2)
      | none => none
    else
      some (.narrow hw1)

/-- `x` is one of the bytes covered by the code image `c`. -/
def mem (c : Code) (x : Addr32) : Prop :=
  (x - c.base).toNat < 2 * c.halfwords.size

/-- Each recorded `(pc, raw)` entry is fetched verbatim from `c`. -/
def Binds (c : Code) (entries : List (Addr32 × RawInstr)) : Prop :=
  entries.all (fun p => decide (c.fetchRaw p.1 = some p.2)) = true

instance (c : Code) (entries : List (Addr32 × RawInstr)) : Decidable (c.Binds entries) :=
  inferInstanceAs (Decidable (_ = true))

theorem Binds.fetchRaw {c : Code} {entries : List (Addr32 × RawInstr)} {pc : Addr32}
    {raw : RawInstr} (h : c.Binds entries) (he : (pc, raw) ∈ entries) :
    c.fetchRaw pc = some raw := by
  unfold Binds at h
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h (pc, raw) he)

end Code

/-! ## Bit extraction helpers -/

private def bits (w : Nat) (hi lo : Nat) : Nat :=
  (w >>> lo) &&& ((1 <<< (hi - lo + 1)) - 1)

private def bit (w : Nat) (n : Nat) : Bool :=
  ((w >>> n) &&& 1) == 1

private def regOf (n : Nat) : Reg4 := ⟨n % 16, Nat.mod_lt _ (by decide)⟩

/-- `BadReg(r)` of the ARMv7-M ARM: SP or PC where the encoding forbids both. -/
private def badReg (r : Reg4) : Bool := r.val == 13 || r.val == 15

private def popcount (n : Nat) : Nat := (List.range 16).countP (fun i => bit n i)

private def sextNat (v : Nat) (n : Nat) : Int :=
  if n == 0 then 0
  else
    let mask := 1 <<< n
    let half := 1 <<< (n - 1)
    let u := v % mask
    if u < half then Int.ofNat u else Int.ofNat u - Int.ofNat mask

private def ror32 (x : Word32) (n : Nat) : Word32 :=
  let s := n % 32
  if s == 0 then x else (x >>> s) ||| (x <<< (32 - s))

/-- `ThumbExpandImm` is UNPREDICTABLE for `imm12<11:10> = 00`, `imm12<9:8> ≠ 00`, `imm12<7:0> = 0`
    (A5.3.2). -/
def thumbExpandImmOk (imm12 : Nat) : Bool :=
  !(bits imm12 11 10 == 0 && bits imm12 9 8 != 0 && bits imm12 7 0 == 0)

/-- ARMv7-M `ThumbExpandImm_C` (Section A5.3.2): returns `(imm32, carry_out?)`.
    `carry_out? = none` means carry is preserved (`imm12[11:10] == 00`). -/
def thumbExpandImmC (imm12 : Nat) : Word32 × Option Bool :=
  let top2 := bits imm12 11 10
  let imm8 := bits imm12 7 0
  if top2 == 0 then
    let op := bits imm12 9 8
    let v : Nat :=
      match op with
      | 0 => imm8
      | 1 => (imm8 <<< 16) ||| imm8
      | 2 => (imm8 <<< 24) ||| (imm8 <<< 8)
      | _ => (imm8 <<< 24) ||| (imm8 <<< 16) ||| (imm8 <<< 8) ||| imm8
    (BitVec.ofNat 32 v, none)
  else
    let unrot : Word32 := BitVec.ofNat 32 (0x80 ||| bits imm12 6 0)
    let rot := bits imm12 11 7
    let res := ror32 unrot rot
    (res, some res.msb)

private def shiftTypeOf (n : Nat) : ShiftType :=
  match n % 4 with
  | 0 => .lsl
  | 1 => .lsr
  | 2 => .asr
  | _ => .ror

/-- Decode `(stype, imm5)` per ARMv7-M `DecodeImmShift` (A7.4.3). -/
private def decodeImmShift (stype imm5 : Nat) : ShiftType × Nat :=
  match stype % 4 with
  | 0 => (.lsl, imm5)
  | 1 => (.lsr, if imm5 == 0 then 32 else imm5)
  | 2 => (.asr, if imm5 == 0 then 32 else imm5)
  | _ => (.ror, imm5) -- RRX (imm5 = 0) handled explicitly when needed

/-! ## 16-bit Thumb (T16) Decoder (ARMv7-M ARM Section A6.2) -/

/-- 16-bit Thumb decoder (ARMv7-M ARM Table A6-1). -/
def decodeNarrow16 (hw : Halfword) : Option Instr :=
  let h := hw.toNat
  match bits h 15 11 with
  | 0b00000 =>
    let imm5 := bits h 10 6
    let rm := regOf (bits h 5 3)
    let rd := regOf (bits h 2 0)
    if imm5 == 0 then some (.movReg rd rm true 2)
    else some (.shiftImm .lsl rd rm imm5 true true 2)
  | 0b00001 =>
    let imm5 := bits h 10 6
    let rm := regOf (bits h 5 3)
    let rd := regOf (bits h 2 0)
    some (.shiftImm .lsr rd rm (if imm5 == 0 then 32 else imm5) true true 2)
  | 0b00010 =>
    let imm5 := bits h 10 6
    let rm := regOf (bits h 5 3)
    let rd := regOf (bits h 2 0)
    some (.shiftImm .asr rd rm (if imm5 == 0 then 32 else imm5) true true 2)
  | 0b00011 =>
    let opc := bits h 10 9
    let rm3 := bits h 8 6
    let rn := regOf (bits h 5 3)
    let rd := regOf (bits h 2 0)
    match opc with
    | 0 => some (.addReg rd rn (regOf rm3) .lsl 0 true true 2)
    | 1 => some (.subReg rd rn (regOf rm3) .lsl 0 true true 2)
    | 2 => some (.addImm rd rn (BitVec.ofNat 32 rm3) true true 2)
    | _ => some (.subImm rd rn (BitVec.ofNat 32 rm3) true true 2)
  | _ =>
    let top4 := bits h 15 12
    match top4 with
    | 0b0010 =>
      let rd := regOf (bits h 10 8)
      let imm8 := BitVec.ofNat 32 (bits h 7 0)
      if bit h 11 then some (.cmpImm rd imm8 2)
      else some (.movImm rd imm8 true true none 2)
    | 0b0011 =>
      let rdn := regOf (bits h 10 8)
      let imm8 := BitVec.ofNat 32 (bits h 7 0)
      if bit h 11 then some (.subImm rdn rdn imm8 true true 2)
      else some (.addImm rdn rdn imm8 true true 2)
    | 0b0100 =>
      let b11_10 := bits h 11 10
      match b11_10 with
      | 0b00 =>
        -- Data-processing (16-bit, A6.2.2)
        let op := bits h 9 6
        let rm := regOf (bits h 5 3)
        let rdn := regOf (bits h 2 0)
        match op with
        | 0x0 => some (.logReg .and_ rdn rdn rm .lsl 0 true true 2)
        | 0x1 => some (.logReg .eor rdn rdn rm .lsl 0 true true 2)
        | 0x2 => some (.shiftReg .lsl rdn rdn rm true true 2)
        | 0x3 => some (.shiftReg .lsr rdn rdn rm true true 2)
        | 0x4 => some (.shiftReg .asr rdn rdn rm true true 2)
        | 0x5 => some (.adcReg rdn rdn rm .lsl 0 true true 2)
        | 0x6 => some (.sbcReg rdn rdn rm .lsl 0 true true 2)
        | 0x7 => some (.shiftReg .ror rdn rdn rm true true 2)
        | 0x8 => some (.tstReg rdn rm .lsl 0 2)
        | 0x9 => some (.rsbImm rdn rm 0#32 true true 2)
        | 0xA => some (.cmpReg rdn rm .lsl 0 2)
        | 0xB => some (.cmnReg rdn rm .lsl 0 2)
        | 0xC => some (.logReg .orr rdn rdn rm .lsl 0 true true 2)
        | 0xD => some (.mul rdn rm rdn true true 2)
        | 0xE => some (.logReg .bic rdn rdn rm .lsl 0 true true 2)
        | _ => some (.mvnReg rdn rm .lsl 0 true true 2)
      | 0b01 =>
        -- Special data instructions and branch and exchange (A6.2.3)
        let op := bits h 9 8
        match op with
        | 0b00 => -- ADD (register, T2)
          let dn := (if bit h 7 then 8 else 0) + bits h 2 0
          let rm := bits h 6 3
          -- `ADD PC, PC` is UNPREDICTABLE, and `ADD PC, Rm` (a branch, not in the model) would be
          -- skipped in a false IT slot whatever its position: both decode to nothing
          if dn == 15 then none else
          some (.addReg (regOf dn) (regOf dn) (regOf rm) .lsl 0 false false 2)
        | 0b01 => -- CMP (register, T2)
          let n := (if bit h 7 then 8 else 0) + bits h 2 0
          let m := bits h 6 3
          -- n < 8 && m < 8, or either PC: UNPREDICTABLE
          if n < 8 && m < 8 || n == 15 || m == 15 then none
          else
            some (.cmpReg (regOf n) (regOf m) .lsl 0 2)
        | 0b10 => -- MOV (register, T1)
          let d := (if bit h 7 then 8 else 0) + bits h 2 0
          let m := bits h 6 3
          some (.movReg (regOf d) (regOf m) false 2)
        | _ => -- BX / BLX (register): bits 2:0 are (0); BLX PC is UNPREDICTABLE
          let rm := regOf (bits h 6 3)
          if bits h 2 0 != 0 then none
          else if bit h 7 then (if rm.val == 15 then none else some (.blx rm))
          else some (.bx rm)
      | _ =>
        -- LDR (literal, T1): 01001 Rt imm8
        let rt := regOf (bits h 10 8)
        let imm := Int.ofNat (bits h 7 0 * 4)
        some (.ldrLit .w false rt imm 2)
    | 0b0101 =>
      -- Load/store register offset (A6.2.4)
      let op := bits h 11 9
      let rm := regOf (bits h 8 6)
      let rn := regOf (bits h 5 3)
      let rt := regOf (bits h 2 0)
      match op with
      | 0b000 => some (.str .w rt rn (.reg rm 0) 2)
      | 0b001 => some (.str .h rt rn (.reg rm 0) 2)
      | 0b010 => some (.str .b rt rn (.reg rm 0) 2)
      | 0b011 => some (.ldr .b true rt rn (.reg rm 0) 2)
      | 0b100 => some (.ldr .w false rt rn (.reg rm 0) 2)
      | 0b101 => some (.ldr .h false rt rn (.reg rm 0) 2)
      | 0b110 => some (.ldr .b false rt rn (.reg rm 0) 2)
      | _     => some (.ldr .h true rt rn (.reg rm 0) 2)
    | 0b0110 =>
      -- STR/LDR word imm5 * 4
      let imm := Int.ofNat (bits h 10 6 * 4)
      let rn := regOf (bits h 5 3)
      let rt := regOf (bits h 2 0)
      if bit h 11 then some (.ldr .w false rt rn (.off imm) 2)
      else some (.str .w rt rn (.off imm) 2)
    | 0b0111 =>
      -- STRB/LDRB imm5
      let imm := Int.ofNat (bits h 10 6)
      let rn := regOf (bits h 5 3)
      let rt := regOf (bits h 2 0)
      if bit h 11 then some (.ldr .b false rt rn (.off imm) 2)
      else some (.str .b rt rn (.off imm) 2)
    | 0b1000 =>
      -- STRH/LDRH imm5 * 2
      let imm := Int.ofNat (bits h 10 6 * 2)
      let rn := regOf (bits h 5 3)
      let rt := regOf (bits h 2 0)
      if bit h 11 then some (.ldr .h false rt rn (.off imm) 2)
      else some (.str .h rt rn (.off imm) 2)
    | 0b1001 =>
      -- STR/LDR SP-relative imm8 * 4
      let rt := regOf (bits h 10 8)
      let imm := Int.ofNat (bits h 7 0 * 4)
      if bit h 11 then some (.ldr .w false rt NoCompiler.ISA.Armv7EM.Reg4.sp (.off imm) 2)
      else some (.str .w rt NoCompiler.ISA.Armv7EM.Reg4.sp (.off imm) 2)
    | 0b1010 =>
      -- ADR (T1) or ADD (SP plus imm, T1)
      let rd := regOf (bits h 10 8)
      let imm := bits h 7 0 * 4
      if bit h 11 then some (.addImm rd NoCompiler.ISA.Armv7EM.Reg4.sp (BitVec.ofNat 32 imm) false false 2)
      else some (.adr rd (Int.ofNat imm) 2)
    | 0b1011 =>
      -- Miscellaneous 16-bit instructions (A6.2.5)
      if bits h 11 8 == 0b0000 then
        let imm := BitVec.ofNat 32 (bits h 6 0 * 4)
        if bit h 7 then some (.subImm NoCompiler.ISA.Armv7EM.Reg4.sp NoCompiler.ISA.Armv7EM.Reg4.sp imm false false 2)
        else some (.addImm NoCompiler.ISA.Armv7EM.Reg4.sp NoCompiler.ISA.Armv7EM.Reg4.sp imm false false 2)
      else if bit h 10 == false && bit h 8 == true then
        -- CBZ / CBNZ (1011 op 0 i 1 imm5 Rn)
        let nz := bit h 11
        let imm := ((if bit h 9 then 1 else 0) <<< 6) ||| (bits h 7 3 <<< 1)
        let rn := regOf (bits h 2 0)
        some (.cbz nz rn imm)
      else if bits h 11 8 == 0b0010 then
        -- SXTH / SXTB / UXTH / UXTB
        let op := bits h 7 6
        let rm := regOf (bits h 5 3)
        let rd := regOf (bits h 2 0)
        match op with
        | 0 => some (.extend true true rd rm 0 2)
        | 1 => some (.extend true false rd rm 0 2)
        | 2 => some (.extend false true rd rm 0 2)
        | _ => some (.extend false false rd rm 0 2)
      else if bits h 11 9 == 0b010 then
        -- PUSH {reglist, M}
        let m := if bit h 8 then 1 <<< 14 else 0
        let list := bits h 7 0 ||| m
        if list == 0 then none else some (.push (BitVec.ofNat 16 list) 2)
      else if bits h 11 5 == 0b0110011 then
        -- CPSID i / CPSIE i (`b672` / `b662`); the FAULTMASK forms stay refused.
        if bits h 3 0 == 0b0010 then some (.cps (bit h 4)) else some (.sysUnsupported "cps" 2)
      else if bits h 11 8 == 0b1010 then
        let op := bits h 7 6
        let rm := regOf (bits h 5 3)
        let rd := regOf (bits h 2 0)
        match op with
        | 0 => some (.rev .rev rd rm 2)
        | 1 => some (.rev .rev16 rd rm 2)
        | 3 => some (.rev .revsh rd rm 2)
        | _ => none
      else if bits h 11 9 == 0b110 then
        -- POP {reglist, P}
        let p := if bit h 8 then 1 <<< 15 else 0
        let list := bits h 7 0 ||| p
        if list == 0 then none else some (.pop (BitVec.ofNat 16 list) 2)
      else if bits h 11 8 == 0b1110 then
        some (.sysUnsupported "bkpt" 2)
      else if bits h 11 8 == 0b1111 then
        let firstCond := bits h 7 4
        let mask := bits h 3 0
        if mask == 0 then
          match firstCond with
          | 0 => some (.nop 2)
          -- YIELD, WFE, WFI and SEV: hints with no effect on this state (an implementation may
          -- run them as NOP; the model has no interrupts and no event register).
          | 1 => some (.nop 2)
          | 2 => some (.nop 2)
          | 3 => some (.nop 2)
          | 4 => some (.nop 2)
          | _ => none
        else if firstCond == 0xF || (firstCond == 0xE && popcount mask != 1) then none
        else
          some (.it (BitVec.ofNat 4 firstCond) (BitVec.ofNat 4 mask))
      else none
    | 0b1100 =>
      -- STM / LDM (16-bit T1)
      let rn := regOf (bits h 10 8)
      let list := bits h 7 0
      if list == 0 then none
      else if bit h 11 then
        let wback := !bit list rn.val
        some (.ldm rn (BitVec.ofNat 16 list) wback 2)
      else if bit list rn.val && list % (1 <<< rn.val) != 0 then
        none -- base in the list but not lowest: the stored base is UNKNOWN
      else
        some (.stm rn (BitVec.ofNat 16 list) true 2)
    | 0b1101 =>
      let cond := bits h 11 8
      if cond == 0xE then some (.sysUnsupported "udf" 2)
      else if cond == 0xF then some (.sysUnsupported "svc" 2)
      else
        let imm := sextNat (bits h 7 0 <<< 1) 9
        some (.bCond (BitVec.ofNat 4 cond) imm 2)
    | 0b1110 =>
      if bit h 11 == false then
        let imm := sextNat (bits h 10 0 <<< 1) 12
        some (.b imm 2)
      else none -- wide prefix (cannot reach decodeNarrow16 via fetchRaw)
    | _ => none

/-! ## 32-bit Thumb-2 (T32) Decoder (ARMv7-M ARM Section A6.3) -/

/-! Each 32-bit family below applies the encoding constraints of the ARMv7-M ARM (DDI 0403E):
`BadReg` (SP/PC) operands, `(0)`/`(1)` should-be bits, and the forms marked UNPREDICTABLE or
UNDEFINED decode to `none` (fail closed) instead of being given a semantics. -/

private def decodeDpShifted (w : Nat) : Option Instr :=
  let op := bits w 24 21
  let s := bit w 20
  let rn := regOf (bits w 19 16)
  let rd := regOf (bits w 11 8)
  let rm := regOf (bits w 3 0)
  let imm5 := (bits w 14 12 <<< 2) ||| bits w 7 6
  let stype := bits w 5 4
  let (sh, amt) := decodeImmShift stype imm5
  -- bit 15 is (0); RRX (stype == 3 && imm5 == 0) is out of scope
  if bit w 15 || (stype == 3 && imm5 == 0) || badReg rm then none
  else
    match op with
    | 0b0000 => -- AND / TST
      if rd.val == 15 && s then (if badReg rn then none else some (.tstReg rn rm sh amt 4))
      else if badReg rd || badReg rn then none
      else some (.logReg .and_ rd rn rm sh amt s false 4)
    | 0b0001 =>
      if badReg rd || badReg rn then none else some (.logReg .bic rd rn rm sh amt s false 4)
    | 0b0010 => -- ORR / MOV / LSL / LSR / ASR / ROR
      if badReg rd then none
      else if rn.val == 15 then
        if stype == 0 && imm5 == 0 then some (.movReg rd rm s 4)
        else some (.shiftImm sh rd rm amt s false 4)
      else if rn.val == 13 then none
      else some (.logReg .orr rd rn rm sh amt s false 4)
    | 0b0011 => -- ORN / MVN
      if badReg rd then none
      else if rn.val == 15 then some (.mvnReg rd rm sh amt s false 4)
      else if rn.val == 13 then none
      else some (.logReg .orn rd rn rm sh amt s false 4)
    | 0b0100 => -- EOR (TEQ unsupported)
      if rd.val == 15 || badReg rd || badReg rn then none
      else some (.logReg .eor rd rn rm sh amt s false 4)
    | 0b0110 => -- PKHBT / PKHTB (DSP); bit 4 (T) is 0, S is 0
      if s || bit w 4 || badReg rd || badReg rn then none
      else some (.pkh (bit w 5) rd rn rm amt)
    | 0b1000 => -- ADD / CMN (SP-based forms unsupported here)
      if rd.val == 15 && s then (if rn.val == 15 then none else some (.cmnReg rn rm sh amt 4))
      else if badReg rd || badReg rn then none
      else some (.addReg rd rn rm sh amt s false 4)
    | 0b1010 =>
      if badReg rd || badReg rn then none else some (.adcReg rd rn rm sh amt s false 4)
    | 0b1011 =>
      if badReg rd || badReg rn then none else some (.sbcReg rd rn rm sh amt s false 4)
    | 0b1101 => -- SUB / CMP
      if rd.val == 15 && s then (if rn.val == 15 then none else some (.cmpReg rn rm sh amt 4))
      else if badReg rd || badReg rn then none
      else some (.subReg rd rn rm sh amt s false 4)
    | 0b1110 =>
      if badReg rd || badReg rn then none else some (.rsbReg rd rn rm sh amt s)
    | _ => none

private def decodeDpModImm (w : Nat) : Option Instr :=
  let op := bits w 24 21
  let s := bit w 20
  let rn := regOf (bits w 19 16)
  let rd := regOf (bits w 11 8)
  let imm12 := ((if bit w 26 then 1 else 0) <<< 11) ||| (bits w 14 12 <<< 8) ||| bits w 7 0
  if !thumbExpandImmOk imm12 then none else
  let (imm, carry) := thumbExpandImmC imm12
  match op with
  | 0b0000 =>
    if rd.val == 15 && s then (if badReg rn then none else some (.tstImm rn imm carry))
    else if badReg rd || badReg rn then none
    else some (.logImm .and_ rd rn imm s carry)
  | 0b0001 => if badReg rd || badReg rn then none else some (.logImm .bic rd rn imm s carry)
  | 0b0010 =>
    if badReg rd then none
    else if rn.val == 15 then some (.movImm rd imm s false carry 4)
    else if rn.val == 13 then none
    else some (.logImm .orr rd rn imm s carry)
  | 0b0011 =>
    if badReg rd then none
    else if rn.val == 15 then some (.mvnImm rd imm s carry)
    else if rn.val == 13 then none
    else some (.logImm .orn rd rn imm s carry)
  | 0b0100 =>
    if rd.val == 15 || badReg rd || badReg rn then none
    else some (.logImm .eor rd rn imm s carry)
  | 0b1000 =>
    if rd.val == 15 && s then (if rn.val == 15 then none else some (.cmnImm rn imm))
    else if rd.val == 15 || rn.val == 15 || (rd.val == 13 && rn.val != 13) then none
    else some (.addImm rd rn imm s false 4)
  | 0b1010 => if badReg rd || badReg rn then none else some (.adcImm rd rn imm s)
  | 0b1101 =>
    if rd.val == 15 && s then (if rn.val == 15 then none else some (.cmpImm rn imm 4))
    else if rd.val == 15 || rn.val == 15 || (rd.val == 13 && rn.val != 13) then none
    else some (.subImm rd rn imm s false 4)
  | 0b1110 => if badReg rd || badReg rn then none else some (.rsbImm rd rn imm s false 4)
  | _ => none

private def decodeDpPlainImm (w : Nat) : Option Instr :=
  let op := bits w 24 20
  let rn := regOf (bits w 19 16)
  let rd := regOf (bits w 11 8)
  let i := if bit w 26 then 1 else 0
  let imm3 := bits w 14 12
  let imm8 := bits w 7 0
  let imm12 := (i <<< 11) ||| (imm3 <<< 8) ||| imm8
  -- Saturate and bit-field forms have `i` and bit 5 as (0)
  let satBfOk := !bit w 26 && !bit w 5
  match op with
  | 0b00000 => -- ADDW / ADR (T3); ADD SP plus imm (T4) when rn = SP
    if rn.val == 15 then (if badReg rd then none else some (.adr rd (Int.ofNat imm12) 4))
    else if rd.val == 15 || (rd.val == 13 && rn.val != 13) then none
    else some (.addImm rd rn (BitVec.ofNat 32 imm12) false false 4)
  | 0b00100 => -- MOVW
    let imm16 := (bits w 19 16 <<< 12) ||| imm12
    if badReg rd then none else some (.movImm rd (BitVec.ofNat 32 imm16) false false none 4)
  | 0b01010 => -- SUBW / ADR (T2)
    if rn.val == 15 then (if badReg rd then none else some (.adr rd (-Int.ofNat imm12) 4))
    else if rd.val == 15 || (rd.val == 13 && rn.val != 13) then none
    else some (.subImm rd rn (BitVec.ofNat 32 imm12) false false 4)
  | 0b01100 => -- MOVT
    let imm16 := (bits w 19 16 <<< 12) ||| imm12
    if badReg rd then none else some (.movt rd (BitVec.ofNat 16 imm16))
  | 0b10000 | 0b10010 => -- SSAT (signed saturate)
    let sh := if bit w 21 then ShiftType.asr else ShiftType.lsl
    let amt := (imm3 <<< 2) ||| bits w 7 6
    let satImm := bits w 4 0
    if !satBfOk || badReg rd || badReg rn then none
    else if sh == .asr && amt == 0 then none -- SSAT16 (DSP, separate)
    else some (.sat true rd rn (satImm + 1) sh amt)
  | 0b11000 | 0b11010 => -- USAT (unsigned saturate)
    let sh := if bit w 21 then ShiftType.asr else ShiftType.lsl
    let amt := (imm3 <<< 2) ||| bits w 7 6
    let satImm := bits w 4 0
    if !satBfOk || badReg rd || badReg rn then none
    else if sh == .asr && amt == 0 then none -- USAT16
    else some (.sat false rd rn satImm sh amt)
  | 0b10100 | 0b11100 => -- SBFX / UBFX: lsb + width - 1 ≤ 31
    let lsb := (imm3 <<< 2) ||| bits w 7 6
    let wm1 := bits w 4 0
    if !satBfOk || badReg rd || badReg rn || lsb + wm1 > 31 then none
    else some (.bfx (op == 0b10100) rd rn lsb wm1)
  | 0b10110 => -- BFC / BFI: msb ≥ lsb
    let lsb := (imm3 <<< 2) ||| bits w 7 6
    let msb := bits w 4 0
    if !satBfOk || badReg rd || msb < lsb then none
    else if rn.val == 15 then some (.bfc rd lsb msb)
    else if rn.val == 13 then none
    else some (.bfi rd rn lsb msb)
  | _ => none

private def decodeBranchesMisc (w : Nat) : Option Instr :=
  let op1 := bits w 26 20
  let op2 := bits w 14 12
  if (op2 &&& 0b101) == 0b000 then
    -- Conditional branch B<c>.W (T3) or Misc control
    if (op1 &&& 0b0111000) != 0b0111000 then
      -- B<c>.W: S:J2:J1:imm6:imm11:0 (21-bit signed)
      let s := if bit w 26 then 1 else 0
      let cond := BitVec.ofNat 4 (bits w 25 22)
      let imm6 := bits w 21 16
      let j1 := if bit w 13 then 1 else 0
      let j2 := if bit w 11 then 1 else 0
      let imm11 := bits w 10 0
      let raw := (s <<< 20) ||| (j2 <<< 19) ||| (j1 <<< 18) ||| (imm6 <<< 12) ||| (imm11 <<< 1)
      some (.bCond cond (sextNat raw 21) 4)
    else
      -- Miscellaneous control instructions (MSR, MRS, DSB, DMB, ISB, NOP.W): all refused
      -- except NOP.W (`f3af 8000`) and the SY barriers (`f3bf 8f4f/8f5f/8f6f`).
      if w == 0xf3af8000 || w == 0xf3af8001 || w == 0xf3af8002 || w == 0xf3af8003 ||
          w == 0xf3af8004 then some (.nop 4)
      -- DSB SY / DMB SY / ISB SY (A7.7.34, A7.7.33, A7.7.37); other options stay refused.
      else if w == 0xf3bf8f4f then some (.barrier .dsb)
      else if w == 0xf3bf8f5f then some (.barrier .dmb)
      else if w == 0xf3bf8f6f then some (.barrier .isb)
      -- CLREX (A7.7.24)
      else if w == 0xf3bf8f2f then some .clrex
      else if bits w 26 20 == 0b0111010 then some (.sysUnsupported "hint32" 4)
      else if bits w 26 20 == 0b0111011 then some (.sysUnsupported "misc_ctrl" 4)
      -- MSR PRIMASK, rn (`f38n 8810`) / MRS rd, PRIMASK (`f3ef 8d10`); sp or pc unpredictable.
      else if bits w 31 20 == 0xf38 && bits w 15 0 == 0x8810 then
        (if badReg (regOf (bits w 19 16)) then none else some (.msrPrimask (regOf (bits w 19 16))))
      else if bits w 31 16 == 0xf3ef && bits w 15 12 == 0b1000 && bits w 7 0 == 0x10 then
        (if badReg (regOf (bits w 11 8)) then none else some (.mrsPrimask (regOf (bits w 11 8))))
      else if bits w 26 20 == 0b0111000 || bits w 26 20 == 0b0111001 then
        some (.sysUnsupported "msr" 4)
      else if bits w 26 20 == 0b0111110 || bits w 26 20 == 0b0111111 then
        some (.sysUnsupported "mrs" 4)
      else if bits w 26 20 == 0b1111111 then
        some (.sysUnsupported "udf.w" 4)
      else none
  else if (op2 &&& 0b101) == 0b001 then
    -- Unconditional branch B.W (T4): S:I1:I2:imm10:imm11:0 (25-bit signed)
    let s := if bit w 26 then 1 else 0
    let j1 := if bit w 13 then 1 else 0
    let j2 := if bit w 11 then 1 else 0
    let i1 := if j1 == s then 1 else 0
    let i2 := if j2 == s then 1 else 0
    let imm10 := bits w 25 16
    let imm11 := bits w 10 0
    let raw := (s <<< 24) ||| (i1 <<< 23) ||| (i2 <<< 22) ||| (imm10 <<< 12) ||| (imm11 <<< 1)
    some (.b (sextNat raw 25) 4)
  else if (op2 &&& 0b101) == 0b101 then
    -- BL (T1): S:I1:I2:imm10:imm11:0 (25-bit signed)
    let s := if bit w 26 then 1 else 0
    let j1 := if bit w 13 then 1 else 0
    let j2 := if bit w 11 then 1 else 0
    let i1 := if j1 == s then 1 else 0
    let i2 := if j2 == s then 1 else 0
    let imm10 := bits w 25 16
    let imm11 := bits w 10 0
    let raw := (s <<< 24) ||| (i1 <<< 23) ||| (i2 <<< 22) ||| (imm10 <<< 12) ||| (imm11 <<< 1)
    some (.bl (sextNat raw 25))
  else none

/-- LDM/STM/PUSH/POP (T2): bit 13 is (0), and for stores bit 15 too; a list of fewer than two
    registers, a PC base, `P` and `M` together, and writeback with the base in the list are
    UNPREDICTABLE. -/
private def decodeLoadStoreMultiple (w : Nat) : Option Instr :=
  let op := bits w 24 23
  let wback := bit w 21
  let load := bit w 20
  let rn := regOf (bits w 19 16)
  let listN := bits w 15 0
  let list := BitVec.ofNat 16 listN
  let baseOk := rn.val != 15 && !(wback && bit listN rn.val)
  if bit listN 13 || popcount listN < 2 then none
  else match op, load with
  | 0b01, true =>
    if bit listN 15 && bit listN 14 then none
    else if rn.val == 13 && wback then some (.pop list 4)
    else if baseOk then some (.ldm rn list wback 4)
    else none
  | 0b01, false =>
    if bit listN 15 || !baseOk then none else some (.stm rn list wback 4)
  | 0b10, false =>
    if bit listN 15 then none
    else if rn.val == 13 && wback then some (.push list 4)
    else none -- STMDB general
  | _, _ => none

/-- LDRD/STRD (immediate): `BadReg(t)`, `BadReg(t2)`, `t = t2` (loads), writeback onto `t`/`t2`,
    and a PC base (literal form, unsupported) decode to `none`. -/
private def decodeLoadStoreDual (w : Nat) : Option Instr :=
  let p := bit w 24
  let u := bit w 23
  let wb := bit w 21
  let load := bit w 20
  let rn := regOf (bits w 19 16)
  let rt := regOf (bits w 15 12)
  let rt2 := regOf (bits w 11 8)
  let imm8 := bits w 7 0 * 4
  if !p && !wb then
    -- Exclusive or table branch. Unpredictable forms (a PC base, `BadReg` registers, a
    -- `STREX` status register equal to the base or the data, a nonzero `(1)` field) decode to
    -- `none`.
    let op3 := bits w 7 4
    let low := regOf (bits w 3 0)
    if !u then
      -- LDREX (T1: bits 11:8 are `(1)(1)(1)(1)`) / STREX (T1: `rd` in bits 11:8)
      if rn.val == 15 || badReg rt then none
      else if load then (if rt2.val == 15 then some (.ldrex .w rt rn imm8) else none)
      else if badReg rt2 || rt2 == rn || rt2 == rt then none
      else some (.strex .w rt2 rt rn imm8)
    else if op3 == 0b0100 || op3 == 0b0101 then
      -- LDREXB/LDREXH (bits 11:8 and 3:0 are `(1)`) / STREXB/STREXH (`rd` in bits 3:0)
      let size := if op3 == 0b0100 then MemWidth.b else .h
      if rn.val == 15 || badReg rt || rt2.val != 15 then none
      else if load then (if low.val == 15 then some (.ldrex size rt rn 0) else none)
      else if badReg low || low == rn || low == rt then none
      else some (.strex size low rt rn 0)
    else if load then some (.sysUnsupported "tb" 4)
    else none
  else if rn.val == 15 || badReg rt || badReg rt2 || (load && rt == rt2) ||
      (wb && (rn == rt || rn == rt2)) then none
  -- SP-base writeback: flagged as potentially undefined by LLVM; refused until established.
  else if wb && rn.val == 13 then none
  else
    let off : Int := if u then Int.ofNat imm8 else -Int.ofNat imm8
    let mode : DualMode :=
      if p && !wb then .off off
      else if p && wb then .pre off
      else .post off
    if load then some (.ldrd rt rt2 rn mode)
    else some (.strd rt rt2 rn mode)

/-- Single loads/stores. Refused: unprivileged `LDRT`/`STRT` (`P U W = 110`), `LDRSW`, hint
    forms (byte/halfword loads to PC), SP as a byte/halfword target, PC as a store source,
    PC as a store base, writeback onto the target, and SP/PC as an offset register. -/
private def decodeLoadStoreSingle (w : Nat) : Option Instr :=
  let load := bit w 20
  let size := bits w 22 21
  let signed := bit w 24
  let rn := regOf (bits w 19 16)
  let rt := regOf (bits w 15 12)
  let mw? : Option MemWidth :=
    match size with
    | 0 => some .b
    | 1 => some .h
    | 2 => if signed then none else some .w
    | _ => none
  match mw? with
  | none => none
  | some mw =>
    -- Target restrictions: byte/halfword loads to PC are hints, SP is UNPREDICTABLE there;
    -- stores: PC never, SP only for words.
    let rtOk :=
      if load then (mw == .w || !badReg rt)
      else rt.val != 15 && (mw == .w || rt.val != 13)
    if !load && signed then none
    else if !rtOk then none
    else if rn.val == 15 then
      -- Literal load (stores with a PC base are UNDEFINED)
      if !load then none
      else
        let imm12 := bits w 11 0
        let off : Int := if bit w 23 then Int.ofNat imm12 else -Int.ofNat imm12
        some (.ldrLit mw signed rt off 4)
    else if bit w 23 then
      -- 12-bit unsigned offset
      let imm12 := Int.ofNat (bits w 11 0)
      if load then some (.ldr mw signed rt rn (.off imm12) 4)
      else some (.str mw rt rn (.off imm12) 4)
    else if bit w 11 then
      -- 8-bit immediate: pre/post/offset (P U W = 110 is LDRT/STRT, P = W = 0 UNDEFINED)
      let p := bit w 10
      let u := bit w 9
      let wb := bit w 8
      let imm8 := bits w 7 0
      let off : Int := if u then Int.ofNat imm8 else -Int.ofNat imm8
      if (!p && !wb) || (p && u && !wb) || (wb && rn == rt) then none
      else
        let mode : AddrMode :=
          if p && !wb then .off off
          else if p && wb then .pre off
          else .post off
        if load then some (.ldr mw signed rt rn mode 4)
        else some (.str mw rt rn mode 4)
    else if bits w 11 6 == 0 then
      -- Register offset with shift (0..3)
      let rm := regOf (bits w 3 0)
      let sh := bits w 5 4
      if badReg rm then none
      else if load then some (.ldr mw signed rt rn (.reg rm sh) 4)
      else some (.str mw rt rn (.reg rm sh) 4)
    else none

/-- Data processing (register), A5.3.12: bits 15:12 are `1111`; operands are not SP/PC. -/
private def decodeDpReg (w : Nat) : Option Instr :=
  let rn := regOf (bits w 19 16)
  let rd := regOf (bits w 11 8)
  let op2 := bits w 7 4
  let rm := regOf (bits w 3 0)
  if bits w 15 12 != 0b1111 || badReg rd || badReg rm then none
  else if op2 == 0b0000 && !bit w 23 then
    -- Register-controlled shifts: LSL/LSR/ASR/ROR (register, T2)
    let s := bit w 20
    let sh := shiftTypeOf (bits w 22 21)
    if badReg rn then none else some (.shiftReg sh rd rn rm s false 4)
  else if !bit w 23 && (op2 &&& 0b1100) == 0b1000 && rn.val == 15 then
    -- SXTH / UXTH / SXTB / UXTB, SXTB16 / UXTB16 (32-bit, A6.3.12)
    let rot := bits w 5 4 * 8
    match bits w 22 20 with
    | 0b000 => some (.extend true true rd rm rot 4)
    | 0b001 => some (.extend false true rd rm rot 4)
    | 0b010 => some (.extend16 true rd rn rm rot)
    | 0b011 => some (.extend16 false rd rn rm rot)
    | 0b100 => some (.extend true false rd rm rot 4)
    | 0b101 => some (.extend false false rd rm rot 4)
    | _ => none
  else if !bit w 23 && (op2 &&& 0b1100) == 0b1000 then
    -- SXTAH / UXTAH / SXTAB16 / UXTAB16 / SXTAB / UXTAB (DSP, A6.3.12); Rn is not SP
    let rot := bits w 5 4 * 8
    if rn.val == 13 then none
    else match bits w 22 20 with
    | 0b000 => some (.extendAdd true true rd rn rm rot)
    | 0b001 => some (.extendAdd false true rd rn rm rot)
    | 0b010 => some (.extend16 true rd rn rm rot)
    | 0b011 => some (.extend16 false rd rn rm rot)
    | 0b100 => some (.extendAdd true false rd rn rm rot)
    | 0b101 => some (.extendAdd false false rd rn rm rot)
    | _ => none
  else if bit w 23 && (op2 == 0b0000 || op2 == 0b0100) then
    -- Parallel addition and subtraction (DSP extension, A6.3.13): SADD16/SSUB16/UADD16/USUB16
    let signed := op2 == 0b0000
    if badReg rn then none
    else match bits w 22 20 with
    | 0b001 => some (.padd16 signed false rd rn rm)
    | 0b101 => some (.padd16 signed true rd rn rm)
    | _ => none
  else if bits w 23 22 == 0b10 && bits w 7 6 == 0b10 then
    -- Miscellaneous operations (A5.3.15). REV/REV16/RBIT/REVSH/CLZ encode Rm twice.
    let op1m := bits w 21 20
    let op2m := bits w 5 4
    if badReg rn then none
    else match op1m, op2m with
    | 0b00, 0b00 => some (.qaddsub false false rd rm rn) -- QADD
    | 0b00, 0b01 => some (.qaddsub false true rd rm rn)  -- QDADD
    | 0b00, 0b10 => some (.qaddsub true false rd rm rn)  -- QSUB
    | 0b00, 0b11 => some (.qaddsub true true rd rm rn)   -- QDSUB
    | 0b01, op => if rn != rm then none else
      match op with
      | 0b00 => some (.rev .rev rd rm 4)
      | 0b01 => some (.rev .rev16 rd rm 4)
      | 0b10 => some (.rev .rbit rd rm 4)
      | _ => some (.rev .revsh rd rm 4)
    | 0b11, 0b00 => if rn != rm then none else some (.clz rd rm)
    | _, _ => none
  else none

/-- Multiply, multiply-accumulate and DSP halfword multiplies (A5.3.16): bits 7:6 are `00`;
    `Rd`, `Rn`, `Rm` are not SP/PC; `Ra` is not SP (PC selects the non-accumulating form). -/
private def decodeMultiply (w : Nat) : Option Instr :=
  let op1 := bits w 22 20
  let rn := regOf (bits w 19 16)
  let ra := regOf (bits w 15 12)
  let rd := regOf (bits w 11 8)
  let op2 := bits w 5 4
  let rm := regOf (bits w 3 0)
  if bits w 7 6 != 0 || badReg rd || badReg rn || badReg rm || ra.val == 13 then none
  else match op1 with
  | 0b000 =>
    if op2 == 0b00 then
      if ra.val == 15 then some (.mul rd rn rm false false 4)
      else some (.mla rd rn rm ra)
    else if op2 == 0b01 then
      if ra.val == 15 then none else some (.mls rd rn rm ra)
    else none
  | 0b001 =>
    -- DSP SMLABB/BT/TB/TT (ra != 15) and SMULBB/BT/TB/TT (ra == 15)
    let nTop := bit w 5
    let mTop := bit w 4
    if ra.val == 15 then some (.smulxy rd rn rm nTop mTop)
    else some (.smlaxy rd rn rm ra nTop mTop)
  | 0b010 =>
    -- DSP SMLAD/SMLADX (ra != 15) and SMUAD/SMUADX (ra == 15)
    if bits w 5 5 == 0 then
      let x := bit w 4
      if ra.val == 15 then some (.smuad rd rn rm x)
      else some (.smlad rd rn rm ra x)
    else none
  | 0b101 =>
    -- DSP SMMLA{R} (ra != 15) and SMMUL{R} (ra == 15)
    if bits w 5 5 == 0 then some (.smmul rd rn rm ra false (bit w 4)) else none
  | 0b110 =>
    -- DSP SMMLS{R}
    if bits w 5 5 == 0 && ra.val != 15 then some (.smmul rd rn rm ra true (bit w 4)) else none
  | _ => none

/-- Long multiply and divide (A5.3.17): no SP/PC operands, `RdLo ≠ RdHi`; SDIV/UDIV have
    bits 15:12 as `(1)(1)(1)(1)`. -/
private def decodeMultiplyLong (w : Nat) : Option Instr :=
  let op1 := bits w 22 20
  let rn := regOf (bits w 19 16)
  let rdLo := regOf (bits w 15 12)
  let rdHi := regOf (bits w 11 8)
  let op2 := bits w 7 4
  let rm := regOf (bits w 3 0)
  if badReg rn || badReg rm || badReg rdHi then none
  else match op1, op2 with
  | 0b001, 0b1111 => if rdLo.val != 15 then none else some (.div true rdHi rn rm)
  | 0b011, 0b1111 => if rdLo.val != 15 then none else some (.div false rdHi rn rm)
  | _, _ =>
    if badReg rdLo || rdLo == rdHi then none
    else match op1, op2 with
    | 0b000, 0b0000 => some (.smull rdLo rdHi rn rm)
    | 0b010, 0b0000 => some (.umull rdLo rdHi rn rm)
    | 0b100, 0b0000 => some (.smlal rdLo rdHi rn rm)
    | 0b100, 0b1000 => some (.smlalxy rdLo rdHi rn rm false false)
    | 0b100, 0b1001 => some (.smlalxy rdLo rdHi rn rm false true)
    | 0b100, 0b1010 => some (.smlalxy rdLo rdHi rn rm true false)
    | 0b100, 0b1011 => some (.smlalxy rdLo rdHi rn rm true true)
    | 0b100, 0b1100 => some (.smlald rdLo rdHi rn rm false)
    | 0b100, 0b1101 => some (.smlald rdLo rdHi rn rm true)
    | 0b110, 0b0000 => some (.umlal rdLo rdHi rn rm)
    | 0b110, 0b0110 => some (.umaal rdLo rdHi rn rm)
    | _, _ => none

/-- Decode a 32-bit Thumb-2 instruction `(hw1, hw2)` (ARMv7-M ARM Table A6-9). -/
def decodeWide (hw1 hw2 : Halfword) : Option Instr :=
  let w : Nat := (hw1.toNat <<< 16) ||| hw2.toNat
  let op1 := bits w 28 27
  let op2 := bits w 26 20
  let op := bit w 15
  match op1 with
  | 0b01 =>
    if (op2 &&& 0b1100100) == 0b0000000 then decodeLoadStoreMultiple w
    else if (op2 &&& 0b1100100) == 0b0000100 then decodeLoadStoreDual w
    else if (op2 &&& 0b1100000) == 0b0100000 then decodeDpShifted w
    else if (op2 &&& 0b1000000) == 0b1000000 then
      -- Coprocessor / Floating-Point (VFPv4/FPv5: coproc 10 or 11)
      let cp := bits w 11 8
      if cp == 10 || cp == 11 then some (.fpUnsupported 4)
      else some (.sysUnsupported "coproc" 4)
    else none
  | 0b10 =>
    if !op then
      if (op2 &&& 0b0100000) == 0 then decodeDpModImm w
      else decodeDpPlainImm w
    else decodeBranchesMisc w
  | 0b11 =>
    if (op2 &&& 0b1110001) == 0b0000000 && !bit w 24 then decodeLoadStoreSingle w
    else if (op2 &&& 0b1100000) == 0b0000000 then decodeLoadStoreSingle w
    else if (op2 &&& 0b1110000) == 0b0100000 then decodeDpReg w
    else if (op2 &&& 0b1111000) == 0b0110000 then decodeMultiply w
    else if (op2 &&& 0b1111000) == 0b0111000 then decodeMultiplyLong w
    else if (op2 &&& 0b1000000) == 0b1000000 then
      let cp := bits w 11 8
      if cp == 10 || cp == 11 then some (.fpUnsupported 4)
      else some (.sysUnsupported "coproc" 4)
    else none
  | _ => none

private theorem bits_eq_extract (word : BitVec 32) (hi lo : Nat) :
    bits word.toNat hi lo = (word.extractLsb' lo (hi - lo + 1)).toNat := by
  simp [bits, Nat.shiftLeft_eq, BitVec.extractLsb'_toNat]

private theorem bit_eq_extract (word : BitVec 32) (atBit : Nat) :
    bit word.toNat atBit = (word.extractLsb' atBit 1 == 1#1) := by
  rw [Bool.eq_iff_iff]
  simp only [bit, beq_iff_eq, BitVec.toNat_eq, BitVec.extractLsb'_toNat, Nat.and_one_is_mod]
  rfl

def blOffset (word : BitVec 32) : BitVec 25 :=
  let s := word.extractLsb' 26 1 == 1
  let i1 := (word.extractLsb' 13 1 == 1) == s
  let i2 := (word.extractLsb' 11 1 == 1) == s
  let imm10 := (word.extractLsb' 16 10).toNat
  let imm11 := (word.extractLsb' 0 11).toNat
  BitVec.ofNat 25 ((s.toNat <<< 24) ||| (i1.toNat <<< 23) ||| (i2.toNat <<< 22) |||
    (imm10 <<< 12) ||| (imm11 <<< 1))

/-- The BL decoder recovers the displacement from its split immediate fields. -/
theorem decodeWide_bl (hw1 hw2 : Halfword) (delta : BitVec 25)
    (major : (hw1 ++ hw2).extractLsb' 27 2 = 2)
    (wide : (hw1 ++ hw2).extractLsb' 15 1 = 1)
    (link : (hw1 ++ hw2).extractLsb' 12 3 &&& 5 = 5)
    (offset : blOffset (hw1 ++ hw2) = delta) :
    decodeWide hw1 hw2 = some (.bl delta.toInt) := by
  have tag := congrArg BitVec.toNat link
  rw [BitVec.toNat_and] at tag
  change ((hw1 ++ hw2).extractLsb' 12 3).toNat &&& 5 = 5 at tag
  unfold decodeWide
  simp only [← BitVec.toNat_append, bits_eq_extract, bit_eq_extract, major, wide]
  change decodeBranchesMisc (hw1 ++ hw2).toNat = some (.bl delta.toInt)
  unfold decodeBranchesMisc
  simp only [bits_eq_extract, bit_eq_extract, tag, show ((5 : Nat) == 0) = false from rfl,
    show ((5 : Nat) == 1) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
    ite_false, ite_true]
  rw [← offset]
  have signed (raw : Nat) : sextNat raw 25 = (BitVec.ofNat 25 raw).toInt := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
    change (if raw % 33554432 < 16777216 then Int.ofNat (raw % 33554432)
        else Int.ofNat (raw % 33554432) - 33554432) = _
    have test : raw % 33554432 < 16777216 ↔ 2 * (raw % 33554432) < 2^25 := by omega
    by_cases h : raw % 33554432 < 16777216
    · rw [ite_eq_left h, ite_eq_left (test.mp h)]
      rfl
    · rw [ite_eq_right h, ite_eq_right (fun yes => h (test.mpr yes))]
      rfl
  rw [signed]
  unfold blOffset
  cases s : ((hw1 ++ hw2).extractLsb' 26 1 == 1) <;>
    cases j1 : ((hw1 ++ hw2).extractLsb' 13 1 == 1) <;>
    cases j2 : ((hw1 ++ hw2).extractLsb' 11 1 == 1) <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] <;> rfl

/-- Reconstruct the immediate shared by the Thumb-2 MOVW and MOVT encodings. -/
def moveWideImmediate (word : BitVec 32) : BitVec 16 :=
  word.extractLsb' 16 4 ++ word.extractLsb' 26 1 ++
    word.extractLsb' 12 3 ++ word.extractLsb' 0 8

theorem decodeWide_move (hw1 hw2 : Halfword) (rd : Reg4) (imm : BitVec 16) (top : Bool)
    (major : (hw1 ++ hw2).extractLsb' 27 2 = 2)
    (plain : (hw1 ++ hw2).extractLsb' 20 7 &&& 32 = 32)
    (wide : (hw1 ++ hw2).extractLsb' 15 1 = 0)
    (opcode : (hw1 ++ hw2).extractLsb' 20 5 = if top then 12 else 4)
    (dest : ((hw1 ++ hw2).extractLsb' 8 4).toNat = rd.val)
    (valid : rd.val ≠ 13 ∧ rd.val ≠ 15)
    (immediate : moveWideImmediate (hw1 ++ hw2) = imm) :
    decodeWide hw1 hw2 = some
      (if top then .movt rd imm else .movImm rd (imm.setWidth 32) false false none 4) := by
  have tag := congrArg BitVec.toNat plain
  rw [BitVec.toNat_and] at tag
  change ((hw1 ++ hw2).extractLsb' 20 7).toNat &&& 32 = 32 at tag
  have regEq : regOf ((hw1 ++ hw2).extractLsb' 8 4).toNat = rd := by
    apply Fin.ext
    simp [regOf, dest, Nat.mod_eq_of_lt rd.isLt]
  unfold decodeWide
  simp only [← BitVec.toNat_append, bits_eq_extract, bit_eq_extract, major, wide, tag]
  change decodeDpPlainImm (hw1 ++ hw2).toNat = _
  cases top <;>
    simp only [decodeDpPlainImm, bits_eq_extract, bit_eq_extract, opcode, Bool.false_eq_true,
      ite_false, ite_true, regEq, badReg, beq_iff_eq]
  all_goals simp [regEq, valid.1, valid.2]
  all_goals
    have shift (n k width : Nat) : BitVec.ofNat width (n <<< k) = BitVec.ofNat width n <<< k := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_mod_mod]
    rw [← immediate]
    simp only [shift]
    first
    | change
        ((BitVec.ofNat 32 ((hw1 ++ hw2).extractLsb' 16 4).toNat <<< 12) |||
          ((BitVec.ofNat 32 (if ((hw1 ++ hw2).extractLsb' 26 1) = 1#1 then 1 else 0) <<< 11) |||
            (BitVec.ofNat 32 ((hw1 ++ hw2).extractLsb' 12 3).toNat <<< 8) |||
          BitVec.ofNat 32 ((hw1 ++ hw2).extractLsb' 0 8).toNat)) = (moveWideImmediate (hw1 ++ hw2)).setWidth 32
    | change
        ((BitVec.ofNat 16 ((hw1 ++ hw2).extractLsb' 16 4).toNat <<< 12) |||
          ((BitVec.ofNat 16 (if ((hw1 ++ hw2).extractLsb' 26 1) = 1#1 then 1 else 0) <<< 11) |||
            (BitVec.ofNat 16 ((hw1 ++ hw2).extractLsb' 12 3).toNat <<< 8) |||
          BitVec.ofNat 16 ((hw1 ++ hw2).extractLsb' 0 8).toNat)) = moveWideImmediate (hw1 ++ hw2)
    simp only [← BitVec.toNat_eq, BitVec.ofNat_toNat]
    generalize hw1 ++ hw2 = word
    by_cases bitOne : word.extractLsb' 26 1 = 1#1 <;>
      simp only [bitOne, ite_true, ite_false, moveWideImmediate] <;> bv_decide

/-- Decode a fetched raw Thumb-2 instruction (16-bit or 32-bit). -/
def decodeRaw : RawInstr → Option Instr
  | .narrow hw => decodeNarrow16 hw
  | .wide hw1 hw2 => decodeWide hw1 hw2

/-- Fetch and decode the instruction at `pc` in code image `c`. -/
def Code.instr (c : Code) (pc : Addr32) : Option Instr :=
  (c.fetchRaw pc).bind decodeRaw

end NoCompiler.ISA.Armv7EM
