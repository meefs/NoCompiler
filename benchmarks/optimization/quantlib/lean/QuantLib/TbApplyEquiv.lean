import NoCompiler.ISA.AArch64.Model.Adequacy
import NoCompiler.ISA.AArch64.Rel.Spec
import NoCompiler.Core.RelComposition
import QuantLib.Code
import QuantLib.IEEE
import QuantLib.Guards
import QuantLib.Stencils
import QuantLib.Steps
import QuantLib.InstrLemmas
import QuantLib.ExtraLemmas

/-!
# Standard NoCompiler Machine-Code Equivalence Proof: `TripleBandLinearOp::apply`

Connects the actual ELF machine code (`tbApplyOrigCode` at `0x19ef468..0x19ef4cc` vs
`tbApplyHookCode` + `tbApplyOptCode` at `0x1f00330..0x1f00540`) directly on **NoCompiler's
standard `NoCompiler.ISA.AArch64.HwStep`** (`HwS`), discharging ALL FOUR standard NoCompiler
theorems across ALL 3 exits (normal exit `0x19ef534` and both null-pointer assertion exits
`0x19ef4cc`, `0x19ef4fc`):
- `tbApply_relSim` (`NoCompiler.Core.RelSim`)
- `tbApply_regionRefines` (`NoCompiler.Core.RegionRefines`)
- `tbApply_partialEquiv` (`NoCompiler.Core.PartialEquiv`)
- `tbApply_condTotalRefine` (`NoCompiler.Core.CondTotalRefine`)
-/
namespace QuantLib.TbApplyEquiv

open NoCompiler NoCompiler.Core NoCompiler.ISA.AArch64 Arm64
open QuantLib.Code QuantLib.IEEE QuantLib.Guards QuantLib.Stencils QuantLib.Steps

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- Original `TripleBandLinearOp::apply` loop domain (`0x19ef468..0x19ef4cc`, 25 words). -/
def DL : Dom := [(0x19ef468#64, 0x64)]
/-- Patched domain: original hook + placed `nc_tb_apply` (`0x1f00330..0x1f00540`, 132 words). -/
def DR : Dom := [(0x19ef468#64, 0x64), (0x1f00330#64, 0x210)]

/-- Standard NoCompiler observation: at `0x19ef534`, epilogue restores `x19..x30` from stack
    (`x26` is dead before `ldp x26, x25, [sp, #32]` at `0x19ef544`). -/
def obs : NoCompiler.ISA.AArch64.Rel.Obs := ⟨[], 0⟩

private theorem memDL_of {s : State} (a : Word) (h : s.pc = a) (ha : DL.mem a) : DL.mem s.pc := h ▸ ha
private theorem memDR_of {s : State} (a : Word) (h : s.pc = a) (ha : DR.mem a) : DR.mem s.pc := h ▸ ha

private theorem memDR_opt (off : Nat) (hoff : off < 0x210) : DR.mem (0x1f00330#64 + BitVec.ofNat 64 off) := by
  unfold DR Machine.Dom.mem
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
  right
  have he : 0x1f00330#64 + BitVec.ofNat 64 off - 0x1f00330#64 = BitVec.ofNat 64 off := by bv_omega
  rw [he]; simp; omega

private theorem memDR_range (base : Nat) (hRange : base + 32 ≤ 0x210) :
    ∀ k < 8, DR.mem ((0x1f00330#64 + BitVec.ofNat 64 base) + BitVec.ofNat 64 (4 * k)) := by
  intro k hk
  have he : (0x1f00330#64 + BitVec.ofNat 64 base) + BitVec.ofNat 64 (4 * k) =
      0x1f00330#64 + BitVec.ofNat 64 (base + 4 * k) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [he]; exact memDR_opt (base + 4 * k) (by omega)

private theorem memDR_of_DL {a : Word} (h : DL.mem a) : DR.mem a := by
  unfold DR Machine.Dom.mem; unfold DL Machine.Dom.mem at h
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at h ⊢
  exact .inl h

/-! ## 1. Top-Level Instruction Decode Lemmas -/

private theorem dec_H468 : (tbApplyHookCode.fetch 0x19ef468#64).bind Arm64.decode = some (.b (0x1f00330#64 - 0x19ef468#64)) := rfl
private theorem dec_L468 : (tbApplyOrigCode.fetch 0x19ef468#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 19#5) (.Offset (.gpr 21#5) 80#64)) := rfl
private theorem dec_L46c : (tbApplyOrigCode.fetch 0x19ef46c#64).bind Arm64.decode = some (.cbz .W64 false (.gpr 19#5) (0x19ef4cc#64 - 0x19ef46c#64)) := rfl
private theorem dec_L470 : (tbApplyOrigCode.fetch 0x19ef470#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 19#5) 8#64)) := rfl
private theorem dec_L474 : (tbApplyOrigCode.fetch 0x19ef474#64).bind Arm64.decode = some (.cbz .W64 false (.gpr 8#5) (0x19ef4fc#64 - 0x19ef474#64)) := rfl
private theorem dec_L478 : (tbApplyOrigCode.fetch 0x19ef478#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 8#5) 0#64)) := rfl
private theorem dec_L47c : (tbApplyOrigCode.fetch 0x19ef47c#64).bind Arm64.decode = some (.logicalShift .W32 .ORR (.gpr 8#5) .xzr (.gpr 26#5) .LSL 0) := rfl
private theorem dec_L480 : (tbApplyOrigCode.fetch 0x19ef480#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 9#5) (.gpr 8#5) .LSL 0) := rfl
private theorem dec_L484 : (tbApplyOrigCode.fetch 0x19ef484#64).bind Arm64.decode = some (.bCond .LS (0x19ef534#64 - 0x19ef484#64)) := rfl
private theorem dec_L488 : (tbApplyOrigCode.fetch 0x19ef488#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 8#5) 61 60) := rfl
private theorem dec_L48c : (tbApplyOrigCode.fetch 0x19ef48c#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 20#5) 0#64)) := rfl
private theorem dec_L490 : (tbApplyOrigCode.fetch 0x19ef490#64).bind Arm64.decode = some (.addSubImm .W32 .ADD (.gpr 26#5) (.gpr 8#5) 1#12 false) := rfl
private theorem dec_L494 : (tbApplyOrigCode.fetch 0x19ef494#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 11#5) (.RegOffset (.gpr 23#5) (.gpr 9#5) .UXTX 0)) := rfl
private theorem dec_L498 : (tbApplyOrigCode.fetch 0x19ef498#64).bind Arm64.decode = some (.ldrSimd .D64 0#5 (.RegOffset (.gpr 10#5) (.gpr 9#5) .UXTX 0)) := rfl
private theorem dec_L49c : (tbApplyOrigCode.fetch 0x19ef49c#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.RegOffset (.gpr 28#5) (.gpr 9#5) .UXTX 0)) := rfl
private theorem dec_L4a0 : (tbApplyOrigCode.fetch 0x19ef4a0#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 12#5) (.RegOffset (.gpr 25#5) (.gpr 9#5) .UXTX 0)) := rfl
private theorem dec_L4a4 : (tbApplyOrigCode.fetch 0x19ef4a4#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.RegOffset (.gpr 10#5) (.gpr 11#5) .UXTX 3)) := rfl
private theorem dec_L4a8 : (tbApplyOrigCode.fetch 0x19ef4a8#64).bind Arm64.decode = some (.ldrSimd .D64 3#5 (.RegOffset (.gpr 27#5) (.gpr 9#5) .UXTX 0)) := rfl
private theorem dec_L4ac : (tbApplyOrigCode.fetch 0x19ef4ac#64).bind Arm64.decode = some (.fpDataProc2 1#2 1#5 0#4 0#5 0#5) := rfl
private theorem dec_L4b0 : (tbApplyOrigCode.fetch 0x19ef4b0#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 3)) := rfl
private theorem dec_L4b4 : (tbApplyOrigCode.fetch 0x19ef4b4#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 3#5 false 0#5 2#5 0#5) := rfl
private theorem dec_L4b8 : (tbApplyOrigCode.fetch 0x19ef4b8#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.RegOffset (.gpr 24#5) (.gpr 9#5) .UXTX 0)) := rfl
private theorem dec_L4bc : (tbApplyOrigCode.fetch 0x19ef4bc#64).bind Arm64.decode = some (.fpDataProc3 1#2 false 2#5 false 0#5 1#5 0#5) := rfl
private theorem dec_L4c0 : (tbApplyOrigCode.fetch 0x19ef4c0#64).bind Arm64.decode = some (.strSimd .D64 0#5 (.RegOffset (.gpr 22#5) (.gpr 9#5) .UXTX 0)) := rfl
private theorem dec_L4c4 : (tbApplyOrigCode.fetch 0x19ef4c4#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 19#5) (.Offset (.gpr 21#5) 80#64)) := rfl
private theorem dec_L4c8 : (tbApplyOrigCode.fetch 0x19ef4c8#64).bind Arm64.decode = some (.cbz .W64 true (.gpr 19#5) (0x19ef470#64 - 0x19ef4c8#64)) := rfl

private theorem dec_O330 : (tbApplyOptCode.fetch 0x1f00330#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 19#5) (.Offset (.gpr 21#5) 80#64)) := rfl
private theorem dec_O334 : (tbApplyOptCode.fetch 0x1f00334#64).bind Arm64.decode = some (.cbz .W64 false (.gpr 19#5) (0x1f00538#64 - 0x1f00334#64)) := rfl
private theorem dec_O338 : (tbApplyOptCode.fetch 0x1f00338#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 19#5) 8#64)) := rfl
private theorem dec_O33c : (tbApplyOptCode.fetch 0x1f0033c#64).bind Arm64.decode = some (.cbz .W64 false (.gpr 8#5) (0x1f0053c#64 - 0x1f0033c#64)) := rfl
private theorem dec_O340 : (tbApplyOptCode.fetch 0x1f00340#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 8#5) 0#64)) := rfl
private theorem dec_O344 : (tbApplyOptCode.fetch 0x1f00344#64).bind Arm64.decode = some (.cbz .W64 false (.gpr 9#5) (0x1f00534#64 - 0x1f00344#64)) := rfl
private theorem dec_O348 : (tbApplyOptCode.fetch 0x1f00348#64).bind Arm64.decode = some (.addSubImm .W64 .SUBS .xzr (.gpr 9#5) 2#12 false) := rfl
private theorem dec_O34c : (tbApplyOptCode.fetch 0x1f0034c#64).bind Arm64.decode = some (.bCond .CC (0x1f00530#64 - 0x1f0034c#64)) := rfl
private theorem dec_O350 : (tbApplyOptCode.fetch 0x1f00350#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 10#5) (.gpr 9#5) 32 63) := rfl
private theorem dec_O354 : (tbApplyOptCode.fetch 0x1f00354#64).bind Arm64.decode = some (.cbz .W64 true (.gpr 10#5) (0x1f00530#64 - 0x1f00354#64)) := rfl
private theorem dec_O358 : (tbApplyOptCode.fetch 0x1f00358#64).bind Arm64.decode = some (.ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 20#5) 0#64)) := rfl
private theorem dec_O35c : (tbApplyOptCode.fetch 0x1f0035c#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 17#5) (.gpr 9#5) 61 60) := rfl
private theorem dec_O360 : (tbApplyOptCode.fetch 0x1f00360#64).bind Arm64.decode = some (.moveWide .W64 .MOVZ (.gpr 14#5) 8#16 0) := rfl
private theorem dec_O364 : (tbApplyOptCode.fetch 0x1f00364#64).bind Arm64.decode = some (.addSubImm .W64 .ADD (.gpr 15#5) (.gpr 21#5) 80#12 false) := rfl
private theorem dec_O388 : (tbApplyOptCode.fetch 0x1f00388#64).bind Arm64.decode = some (.addSubImm .W64 .ADD (.gpr 15#5) (.gpr 19#5) 8#12 false) := rfl
private theorem dec_O4ac : (tbApplyOptCode.fetch 0x1f004ac#64).bind Arm64.decode = some (.logicalImm .W64 .AND (.gpr 17#5) (.gpr 9#5) 0xfffffffffffffffe#64) := rfl
private theorem dec_O4b0 : (tbApplyOptCode.fetch 0x1f004b0#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 17#5) (.gpr 17#5) 61 60) := rfl
private theorem dec_O4b4 : (tbApplyOptCode.fetch 0x1f004b4#64).bind Arm64.decode = some (.logicalShift .W64 .ORR (.gpr 16#5) .xzr .xzr .LSL 0) := rfl
private theorem dec_O4b8 : (tbApplyOptCode.fetch 0x1f004b8#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 11#5) (.gpr 23#5) (.gpr 16#5) .LSL 0) := rfl
private theorem dec_O4bc : (tbApplyOptCode.fetch 0x1f004bc#64).bind Arm64.decode = some (.ldp .W64 false (.gpr 11#5) (.gpr 14#5) (.Offset (.gpr 11#5) 0#64)) := rfl
private theorem dec_O4c0 : (tbApplyOptCode.fetch 0x1f004c0#64).bind Arm64.decode = some (.addSubShift .W64 .ADD (.gpr 12#5) (.gpr 25#5) (.gpr 16#5) .LSL 0) := rfl
private theorem dec_O4c4 : (tbApplyOptCode.fetch 0x1f004c4#64).bind Arm64.decode = some (.ldp .W64 false (.gpr 12#5) (.gpr 15#5) (.Offset (.gpr 12#5) 0#64)) := rfl
private theorem dec_O4dc : (tbApplyOptCode.fetch 0x1f004dc#64).bind Arm64.decode = some (.ldrSimd .Q128 0#5 (.RegOffset (.gpr 10#5) (.gpr 16#5) .UXTX 0)) := rfl
private theorem dec_O4e0 : (tbApplyOptCode.fetch 0x1f004e0#64).bind Arm64.decode = some (.ldrSimd .Q128 1#5 (.RegOffset (.gpr 28#5) (.gpr 16#5) .UXTX 0)) := rfl
private theorem dec_O4e4 : (tbApplyOptCode.fetch 0x1f004e4#64).bind Arm64.decode = some (.ldrSimd .D64 2#5 (.RegOffset (.gpr 10#5) (.gpr 11#5) .UXTX 3)) := rfl
private theorem dec_O4e8 : (tbApplyOptCode.fetch 0x1f004e8#64).bind Arm64.decode = some (.ldrSimd .D64 4#5 (.RegOffset (.gpr 10#5) (.gpr 14#5) .UXTX 3)) := rfl
private theorem dec_O4ec : (tbApplyOptCode.fetch 0x1f004ec#64).bind Arm64.decode = some (.simdPermute true 3#2 4#5 3#3 2#5 2#5) := rfl
private theorem dec_O4f0 : (tbApplyOptCode.fetch 0x1f004f0#64).bind Arm64.decode = some (.ldrSimd .Q128 3#5 (.RegOffset (.gpr 27#5) (.gpr 16#5) .UXTX 0)) := rfl
private theorem dec_O4f4 : (tbApplyOptCode.fetch 0x1f004f4#64).bind Arm64.decode = some (.simdThreeSame true true 1#2 1#5 0b11011#5 0#5 0#5) := rfl
private theorem dec_O4f8 : (tbApplyOptCode.fetch 0x1f004f8#64).bind Arm64.decode = some (.ldrSimd .D64 1#5 (.RegOffset (.gpr 10#5) (.gpr 12#5) .UXTX 3)) := rfl
private theorem dec_O4fc : (tbApplyOptCode.fetch 0x1f004fc#64).bind Arm64.decode = some (.ldrSimd .D64 5#5 (.RegOffset (.gpr 10#5) (.gpr 15#5) .UXTX 3)) := rfl
private theorem dec_O500 : (tbApplyOptCode.fetch 0x1f00500#64).bind Arm64.decode = some (.simdPermute true 3#2 5#5 3#3 1#5 1#5) := rfl
private theorem dec_O504 : (tbApplyOptCode.fetch 0x1f00504#64).bind Arm64.decode = some (.simdThreeSame true false 1#2 3#5 0b11001#5 2#5 0#5) := rfl
private theorem dec_O508 : (tbApplyOptCode.fetch 0x1f00508#64).bind Arm64.decode = some (.ldrSimd .Q128 2#5 (.RegOffset (.gpr 24#5) (.gpr 16#5) .UXTX 0)) := rfl
private theorem dec_O50c : (tbApplyOptCode.fetch 0x1f0050c#64).bind Arm64.decode = some (.simdThreeSame true false 1#2 2#5 0b11001#5 1#5 0#5) := rfl
private theorem dec_O510 : (tbApplyOptCode.fetch 0x1f00510#64).bind Arm64.decode = some (.strSimd .Q128 0#5 (.RegOffset (.gpr 22#5) (.gpr 16#5) .UXTX 0)) := rfl
private theorem dec_O514 : (tbApplyOptCode.fetch 0x1f00514#64).bind Arm64.decode = some (.addSubImm .W64 .ADD (.gpr 16#5) (.gpr 16#5) 16#12 false) := rfl
private theorem dec_O518 : (tbApplyOptCode.fetch 0x1f00518#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 16#5) (.gpr 17#5) .LSL 0) := rfl
private theorem dec_O51c : (tbApplyOptCode.fetch 0x1f0051c#64).bind Arm64.decode = some (.bCond .CC (0x1f004b8#64 - 0x1f0051c#64)) := rfl
private theorem dec_O520 : (tbApplyOptCode.fetch 0x1f00520#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 16#5) 3 63) := rfl
private theorem dec_O524 : (tbApplyOptCode.fetch 0x1f00524#64).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 9#5) .LSL 0) := rfl
private theorem dec_O528 : (tbApplyOptCode.fetch 0x1f00528#64).bind Arm64.decode = some (.bCond .CS (0x1f00534#64 - 0x1f00528#64)) := rfl
private theorem dec_O52c : (tbApplyOptCode.fetch 0x1f0052c#64).bind Arm64.decode = some (.bitfield .W64 .UBFM (.gpr 26#5) (.gpr 16#5) 3 63) := rfl
private theorem dec_O530 : (tbApplyOptCode.fetch 0x1f00530#64).bind Arm64.decode = some (.b (0x19ef478#64 - 0x1f00530#64)) := rfl
private theorem dec_O534 : (tbApplyOptCode.fetch 0x1f00534#64).bind Arm64.decode = some (.b (0x19ef534#64 - 0x1f00534#64)) := rfl
private theorem dec_O538 : (tbApplyOptCode.fetch 0x1f00538#64).bind Arm64.decode = some (.b (0x19ef4cc#64 - 0x1f00538#64)) := rfl
private theorem dec_O53c : (tbApplyOptCode.fetch 0x1f0053c#64).bind Arm64.decode = some (.b (0x19ef4fc#64 - 0x1f0053c#64)) := rfl

/-! ## 2. Arithmetic & Memory Permission Helpers -/

private theorem ofNat_lsl3 (i : Nat) : (BitVec.ofNat 64 i) <<< 3 = off8 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [off8, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have : (i % 2 ^ 64) * 2 ^ 3 % 2 ^ 64 = (8 * i) % 2 ^ 64 := by omega
  simp [Nat.mul_comm]

private theorem off8_lsr3 (i : Nat) (hi : i < 2 ^ 32) : (off8 i) >>> 3 = BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [off8, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem off8_add16 (i : Nat) : off8 i + 16#64 = off8 (i + 2) := by
  apply BitVec.eq_of_toNat_eq; simp [off8, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem addr_add_off8_8 (base : Word) (i : Nat) : (base + off8 i) + 8#64 = base + off8 (i + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [off8, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem and_neg2_eq (n : Nat) (hn : n < 2 ^ 32) :
    BitVec.ofNat 64 n &&& 0xfffffffffffffffe#64 = BitVec.ofNat 64 (2 * (n / 2)) := by
  have hb : ∀ x : Word, (x &&& 0xfffffffffffffffe#64).toNat = 2 * (x.toNat / 2) := by
    intro x
    have : x &&& 0xfffffffffffffffe#64 = (x >>> 1) <<< 1 := by bv_decide
    rw [this, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have := x.isLt; omega
  apply BitVec.eq_of_toNat_eq
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * (n / 2) < 2 ^ 64)] using hb (BitVec.ofNat 64 n)

private theorem cmp_lo_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ConditionHolds .CC (AddWithCarry64 (BitVec.ofNat 64 a) (~~~(BitVec.ofNat 64 b)) true).2 = decide (a < b) := by
  have h1 : ∀ x y : Word, ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = BitVec.ult x y := by
    intro x y; unfold ConditionHolds AddWithCarry64; dsimp only; bv_decide
  rw [h1]; simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem cmp_hs_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 a) (~~~(BitVec.ofNat 64 b)) true).2 = decide (b ≤ a) := by
  have h1 : ∀ x y : Word, ConditionHolds .CS (AddWithCarry64 x (~~~y) true).2 = BitVec.ule y x := by
    intro x y; unfold ConditionHolds AddWithCarry64; dsimp only; bv_decide
  rw [h1]; simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem cmp_ls_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ConditionHolds .LS (AddWithCarry64 (BitVec.ofNat 64 a) (~~~(BitVec.ofNat 64 b)) true).2 = decide (a ≤ b) := by
  have h1 : ∀ x y : Word, ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = BitVec.ule x y := by
    intro x y; unfold ConditionHolds AddWithCarry64; dsimp only; bv_decide
  rw [h1]; simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem trunc32_ext64_ofNat (i : Nat) (hi : i < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 i) = BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

private theorem add32_ofNat (i : Nat) (hi : i + 1 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 i + 1#32) = BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem canRead16_of_pair {m : Memory} {a : Word}
    (h0 : m.canRead a 8 = true) (h1 : m.canRead (a + 8#64) 8 = true) :
    m.canRead a 16 = true := by
  unfold Memory.canRead at h0 h1 ⊢
  simp only [Bool.and_eq_true] at h0 h1 ⊢
  have joinPerm : ∀ {p : Option Arm64.Perm → Bool} {b : Word} {k n : Nat},
      m.allPerm p b k = true → m.allPerm p (b + BitVec.ofNat 64 k) n = true →
      m.allPerm p b (k + n) = true := by
    intro p b k n hk hn
    induction k generalizing b with
    | zero => simpa using hn
    | succ k ih =>
      rw [show k + 1 + n = (k + n) + 1 by omega]
      unfold Memory.allPerm at hk ⊢; simp only [Bool.and_eq_true] at hk ⊢
      refine ⟨hk.1, ih hk.2 ?_⟩
      have ha : (b + 1#64) + BitVec.ofNat 64 k = b + BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rwa [ha]
  have joinNlf : ∀ {b : Word} {k n : Nat},
      m.allNoLazyFree b k = true → m.allNoLazyFree (b + BitVec.ofNat 64 k) n = true →
      m.allNoLazyFree b (k + n) = true := by
    intro b k n hk hn
    induction k generalizing b with
    | zero => simpa using hn
    | succ k ih =>
      rw [show k + 1 + n = (k + n) + 1 by omega]
      unfold Memory.allNoLazyFree at hk ⊢; simp only [Bool.and_eq_true] at hk ⊢
      refine ⟨hk.1, ih hk.2 ?_⟩
      have ha : (b + 1#64) + BitVec.ofNat 64 k = b + BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rwa [ha]
  exact ⟨joinPerm (k := 8) (n := 8) h0.1 h1.1, joinNlf (k := 8) (n := 8) h0.2 h1.2⟩

private theorem canWrite16_of_pair {m : Memory} {a : Word}
    (h0 : m.canWrite a 8 = true) (h1 : m.canWrite (a + 8#64) 8 = true) :
    m.canWrite a 16 = true := by
  unfold Memory.canWrite at h0 h1 ⊢
  have joinPerm : ∀ {p : Option Arm64.Perm → Bool} {b : Word} {k n : Nat},
      m.allPerm p b k = true → m.allPerm p (b + BitVec.ofNat 64 k) n = true →
      m.allPerm p b (k + n) = true := by
    intro p b k n hk hn
    induction k generalizing b with
    | zero => simpa using hn
    | succ k ih =>
      rw [show k + 1 + n = (k + n) + 1 by omega]
      unfold Memory.allPerm at hk ⊢; simp only [Bool.and_eq_true] at hk ⊢
      refine ⟨hk.1, ih hk.2 ?_⟩
      have ha : (b + 1#64) + BitVec.ofNat 64 k = b + BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rwa [ha]
  exact joinPerm (k := 8) (n := 8) h0 h1

/-! ## 3. Metadata Disjointness, Permissions, Entry Relation, and Exit Observation -/

/-- Exact 4 metadata `CHECK_DISJOINT` guards checked by `nc_tb_apply` (`0x1f00368..0x1f003ec`). -/
def tbApplyMetaGuards (ret x21 mesher layout x20 : Word) (n : Nat) : Bool :=
  let len := BitVec.ofNat 64 (8 * n)
  checkDisjointPasses ret len (x21 + 80#64) 8#64 &&
  checkDisjointPasses ret len (mesher + 8#64) 8#64 &&
  checkDisjointPasses ret len layout 8#64 &&
  checkDisjointPasses ret len x20 8#64

/-- Combined 10 `CHECK_DISJOINT` guards checked by `nc_tb_apply`. -/
def tbApplyAllGuards (x21 mesher layout x20 : Word) (p : TbApplyPtrs) (n : Nat) : Bool :=
  tbApplyMetaGuards p.ret x21 mesher layout x20 n && tbApplyGuards p n

/-- Fast-path memory permissions and code-zone disjointness for `TripleBandLinearOp::apply`. -/
structure FastMemOk (Z : Word → Prop) (x20 x21 mesher layout : Word) (p : TbApplyPtrs) (n : Nat) (m : Memory) : Prop where
  valMesher : m.read64 (x21 + 80#64) = mesher
  valLayout : m.read64 (mesher + 8#64) = layout
  valSize   : m.read64 layout = BitVec.ofNat 64 n
  valRPtr   : m.read64 x20 = p.r
  rdMesher  : m.canRead (x21 + 80#64) 8 = true
  rdLayout  : m.canRead (mesher + 8#64) 8 = true
  rdSize    : m.canRead layout 8 = true
  rdRPtr    : m.canRead x20 8 = true
  rdI0      : ∀ i < n, m.canRead (p.i0 + off8 i) 8 = true
  rdI2      : ∀ i < n, m.canRead (p.i2 + off8 i) 8 = true
  rdR       : ∀ i < n, m.canRead (p.r + off8 i) 8 = true
  rdLo      : ∀ i < n, m.canRead (p.lo + off8 i) 8 = true
  rdDi      : ∀ i < n, m.canRead (p.di + off8 i) 8 = true
  rdUp      : ∀ i < n, m.canRead (p.up + off8 i) 8 = true
  wrRet     : ∀ i < n, m.canWrite (p.ret + off8 i) 8 = true
  rdRIdx    : ∀ idx : Word, m.canRead (p.r + (idx <<< 3)) 8 = true
  zI0       : ∀ i < n, ∀ k < 8, ¬ Z (p.i0 + off8 i + BitVec.ofNat 64 k)
  zI2       : ∀ i < n, ∀ k < 8, ¬ Z (p.i2 + off8 i + BitVec.ofNat 64 k)
  zR        : ∀ i < n, ∀ k < 8, ¬ Z (p.r + off8 i + BitVec.ofNat 64 k)
  zLo       : ∀ i < n, ∀ k < 8, ¬ Z (p.lo + off8 i + BitVec.ofNat 64 k)
  zDi       : ∀ i < n, ∀ k < 8, ¬ Z (p.di + off8 i + BitVec.ofNat 64 k)
  zUp       : ∀ i < n, ∀ k < 8, ¬ Z (p.up + off8 i + BitVec.ofNat 64 k)
  zRIdx     : ∀ idx : Word, ∀ k < 8, ¬ Z (p.r + (idx <<< 3) + BitVec.ofNat 64 k)

private theorem elem8_disj_slot {ret slot : Word} {n i : Nat}
    (hn : 8 * n < 2 ^ 64) (hi : i < n)
    (hd : DisjointRanges ret (BitVec.ofNat 64 (8 * n)) slot 8#64) :
    Disjoint8 (ret + off8 i) slot := by
  intro j k hj hk
  have hret := hd.1
  have hslot := hd.2.1
  have hsep := hd.2.2
  have hlen : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by simp [Nat.mod_eq_of_lt hn]
  have h8 : (8#64 : Word).toNat = 8 := by decide
  rw [hlen] at hret hsep; rw [h8] at hslot hsep
  intro heq
  have h1 : (ret + off8 i + BitVec.ofNat 64 j).toNat = ret.toNat + 8 * i + j := by
    simp [off8, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h2 : (slot + BitVec.ofNat 64 k).toNat = slot.toNat + k := by
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have := congrArg BitVec.toNat heq
  rw [h1, h2] at this; omega

private theorem fastMemOk_write64 {Z : Word → Prop} {x20 x21 mesher layout : Word}
    {p : TbApplyPtrs} {n i : Nat} {m : Memory}
    (hn : 8 * n < 2 ^ 64) (hi : i < n)
    (hmeta : tbApplyMetaGuards p.ret x21 mesher layout x20 n = true)
    (h : FastMemOk Z x20 x21 mesher layout p n m) (v : Word) :
    FastMemOk Z x20 x21 mesher layout p n (m.write64 (p.ret + off8 i) v) := by
  unfold tbApplyMetaGuards at hmeta
  simp only [Bool.and_eq_true] at hmeta
  rcases hmeta with ⟨⟨⟨dM, dL⟩, dS⟩, dR⟩
  have eM := elem8_disj_slot hn hi (checkDisjoint_sound _ _ _ _ dM)
  have eL := elem8_disj_slot hn hi (checkDisjoint_sound _ _ _ _ dL)
  have eS := elem8_disj_slot hn hi (checkDisjoint_sound _ _ _ _ dS)
  have eR := elem8_disj_slot hn hi (checkDisjoint_sound _ _ _ _ dR)
  exact {
    valMesher := by rw [read64_write64_disjoint _ eM]; exact h.valMesher
    valLayout := by rw [read64_write64_disjoint _ eL]; exact h.valLayout
    valSize   := by rw [read64_write64_disjoint _ eS]; exact h.valSize
    valRPtr   := by rw [read64_write64_disjoint _ eR]; exact h.valRPtr
    rdMesher  := canRead_write64 h.rdMesher, rdLayout := canRead_write64 h.rdLayout
    rdSize    := canRead_write64 h.rdSize, rdRPtr := canRead_write64 h.rdRPtr
    rdI0  := fun j hj => canRead_write64 (h.rdI0 j hj)
    rdI2  := fun j hj => canRead_write64 (h.rdI2 j hj)
    rdR   := fun j hj => canRead_write64 (h.rdR j hj)
    rdLo  := fun j hj => canRead_write64 (h.rdLo j hj)
    rdDi  := fun j hj => canRead_write64 (h.rdDi j hj)
    rdUp  := fun j hj => canRead_write64 (h.rdUp j hj)
    wrRet := fun j hj => canWrite_write64 (h.wrRet j hj)
    rdRIdx := fun idx => canRead_write64 (h.rdRIdx idx)
    zI0 := h.zI0, zI2 := h.zI2, zR := h.zR, zLo := h.zLo, zDi := h.zDi, zUp := h.zUp, zRIdx := h.zRIdx }

private theorem fastMemOk_write128 {Z : Word → Prop} {x20 x21 mesher layout : Word}
    {p : TbApplyPtrs} {n i : Nat} {m : Memory}
    (hn : 8 * n < 2 ^ 64) (hi : i + 1 < n)
    (hmeta : tbApplyMetaGuards p.ret x21 mesher layout x20 n = true)
    (h : FastMemOk Z x20 x21 mesher layout p n m) (v : BitVec 128) :
    FastMemOk Z x20 x21 mesher layout p n (m.write128 (p.ret + off8 i) v) := by
  rw [write128_eq, addr_add_off8_8]
  exact fastMemOk_write64 hn hi hmeta (fastMemOk_write64 hn (by omega) hmeta h _) _

/-- Data address accessed by any memory instruction in `[0x19ef470, 0x19ef4cc)`. -/
def tailDataAddr (s : State) : Option Word :=
  if s.pc = 0x19ef470#64 then some (s.regs.read 19#5 + 8#64)
  else if s.pc = 0x19ef478#64 then some (s.regs.read 8#5)
  else if s.pc = 0x19ef48c#64 then some (s.regs.read 20#5)
  else if s.pc = 0x19ef494#64 then some (s.regs.read 23#5 + s.regs.read 9#5)
  else if s.pc = 0x19ef498#64 then some (s.regs.read 10#5 + s.regs.read 9#5)
  else if s.pc = 0x19ef49c#64 then some (s.regs.read 28#5 + s.regs.read 9#5)
  else if s.pc = 0x19ef4a0#64 then some (s.regs.read 25#5 + s.regs.read 9#5)
  else if s.pc = 0x19ef4a4#64 then some (s.regs.read 10#5 + (s.regs.read 11#5 <<< 3))
  else if s.pc = 0x19ef4a8#64 then some (s.regs.read 27#5 + s.regs.read 9#5)
  else if s.pc = 0x19ef4b0#64 then some (s.regs.read 10#5 + (s.regs.read 12#5 <<< 3))
  else if s.pc = 0x19ef4b8#64 then some (s.regs.read 24#5 + s.regs.read 9#5)
  else if s.pc = 0x19ef4c0#64 then some (s.regs.read 22#5 + s.regs.read 9#5)
  else if s.pc = 0x19ef4c4#64 then some (s.regs.read 21#5 + 80#64)
  else none

/-- Every data access along `l`'s original execution avoids patched code bytes `Z`
    (trivially `True` when `Z = fun _ => False`). -/
def DataAvoidsZ (Z : Word → Prop) (l : State) : Prop :=
  ∀ s', Core.Steps HwS (InD DL) l s' → ∀ a, tailDataAddr s' = some a →
    ∀ k < 8, ¬ Z (a + BitVec.ofNat 64 k)

/-- Matching memory permissions and lazy-free flags outside code zone `Z`. -/
def PermEqZ (Z : Word → Prop) (m1 m2 : Memory) : Prop :=
  ∀ a, ¬ Z a → m1.perm a = m2.perm a ∧ m1.isLazyFree a = m2.isLazyFree a

private theorem permEqZ_canRead {Z : Word → Prop} {m1 m2 : Memory} (hp : PermEqZ Z m1 m2)
    {a : Word} {n : Nat} (hz : ∀ k < n, ¬ Z (a + BitVec.ofNat 64 k)) :
    m1.canRead a n = m2.canRead a n := by
  have hallP : ∀ {p : Option Arm64.Perm → Bool} {b : Word} {k : Nat},
      (∀ j < k, ¬ Z (b + BitVec.ofNat 64 j)) → m1.allPerm p b k = m2.allPerm p b k := by
    intro p b k hzb
    induction k generalizing b with
    | zero => rfl
    | succ k ih =>
      unfold Memory.allPerm
      have h0 : ¬ Z b := by simpa using hzb 0 (by omega)
      rw [(hp b h0).1, ih (fun j hj => by
        have := hzb (j + 1) (by omega)
        have ha : (b + 1#64) + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (j + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rwa [ha])]
  have hallN : ∀ {b : Word} {k : Nat},
      (∀ j < k, ¬ Z (b + BitVec.ofNat 64 j)) → m1.allNoLazyFree b k = m2.allNoLazyFree b k := by
    intro b k hzb
    induction k generalizing b with
    | zero => rfl
    | succ k ih =>
      unfold Memory.allNoLazyFree
      have h0 : ¬ Z b := by simpa using hzb 0 (by omega)
      rw [(hp b h0).2, ih (fun j hj => by
        have := hzb (j + 1) (by omega)
        have ha : (b + 1#64) + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (j + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rwa [ha])]
  unfold Memory.canRead; rw [hallP hz, hallN hz]

private theorem permEqZ_canWrite {Z : Word → Prop} {m1 m2 : Memory} (hp : PermEqZ Z m1 m2)
    {a : Word} {n : Nat} (hz : ∀ k < n, ¬ Z (a + BitVec.ofNat 64 k)) :
    m1.canWrite a n = m2.canWrite a n := by
  have hallP : ∀ {p : Option Arm64.Perm → Bool} {b : Word} {k : Nat},
      (∀ j < k, ¬ Z (b + BitVec.ofNat 64 j)) → m1.allPerm p b k = m2.allPerm p b k := by
    intro p b k hzb
    induction k generalizing b with
    | zero => rfl
    | succ k ih =>
      unfold Memory.allPerm
      have h0 : ¬ Z b := by simpa using hzb 0 (by omega)
      rw [(hp b h0).1, ih (fun j hj => by
        have := hzb (j + 1) (by omega)
        have ha : (b + 1#64) + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (j + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rwa [ha])]
  unfold Memory.canWrite; exact hallP hz

private theorem permEqZ_write8 {Z : Word → Prop} {m1 m2 : Memory} (hp : PermEqZ Z m1 m2)
    (a : Word) (v : BitVec 8) : PermEqZ Z (m1.write8 a v) (m2.write8 a v) := by
  intro x hx
  rw [perm_write8, perm_write8, isLazyFree_write8, isLazyFree_write8]
  refine ⟨(hp x hx).1, ?_⟩
  split
  · rfl
  · exact (hp x hx).2

private theorem permEqZ_write64 {Z : Word → Prop} {m1 m2 : Memory} (hp : PermEqZ Z m1 m2)
    (a v : Word) : PermEqZ Z (m1.write64 a v) (m2.write64 a v) := by
  unfold Memory.write64; dsimp only
  exact (((((((permEqZ_write8 hp _ _ |> fun h => permEqZ_write8 h _ _) |> fun h => permEqZ_write8 h _ _)
    |> fun h => permEqZ_write8 h _ _) |> fun h => permEqZ_write8 h _ _)
    |> fun h => permEqZ_write8 h _ _) |> fun h => permEqZ_write8 h _ _) |> fun h => permEqZ_write8 h _ _)

/-- Entry relation for `TripleBandLinearOp::apply` at `0x19ef468`. -/
structure EntryRel (Z : Word → Prop) (l r : State) : Prop where
  pcL     : l.pc = 0x19ef468#64
  pcR     : r.pc = 0x19ef468#64
  liveL   : l.status = .Running
  liveR   : r.status = .Running
  regsEq  : l.regs = r.regs
  vregsEq : l.vregs = r.vregs
  spEq    : l.sp = r.sp
  x26Zero : l.regs.read 26#5 = 0#64
  memZ    : MemZ Z l.mem r.mem
  permEq  : PermEqZ Z l.mem r.mem
  loadL   : tbApplyOrigCode.LoadedA l.mem
  loadRH  : tbApplyHookCode.LoadedA r.mem
  loadRO  : tbApplyOptCode.LoadedA r.mem
  rdMesherL : l.mem.canRead (l.regs.read 21#5 + 80#64) 8 = true
  zMesher   : ∀ k < 8, ¬ Z (l.regs.read 21#5 + 80#64 + BitVec.ofNat 64 k)
  avoidsZ   : DataAvoidsZ Z l
  fastOk    : ∀ (mesher layout : Word) (n : Nat),
    l.mem.read64 (l.regs.read 21#5 + 80#64) = mesher → mesher ≠ 0#64 →
    l.mem.read64 (mesher + 8#64) = layout → layout ≠ 0#64 →
    l.mem.read64 layout = BitVec.ofNat 64 n → 2 ≤ n → n < 2 ^ 32 →
    let p : TbApplyPtrs :=
      { r := l.mem.read64 (l.regs.read 20#5), i0 := l.regs.read 23#5, i2 := l.regs.read 25#5,
        lo := l.regs.read 27#5, di := l.regs.read 28#5, up := l.regs.read 24#5, ret := l.regs.read 22#5 }
    FastMemOk Z (l.regs.read 20#5) (l.regs.read 21#5) mesher layout p n l.mem ∧
    FastMemOk Z (r.regs.read 20#5) (r.regs.read 21#5) mesher layout p n r.mem

/-- Exit observation across ALL 3 exits (`0x19ef534`, `0x19ef4cc`, `0x19ef4fc`). -/
def ExitObs (Z : Word → Prop) (l r : State) : Prop :=
  (l.pc = 0x19ef534#64 ∧ r.pc = 0x19ef534#64 ∧
   l.status = .Running ∧ r.status = .Running ∧
   l.sp = r.sp ∧ MemZ Z l.mem r.mem ∧
   (∀ j : BitVec 5, j.toNat ≥ 19 → j ≠ 26#5 → l.regs.read j = r.regs.read j))
  ∨
  ((l.pc = 0x19ef4cc#64 ∨ l.pc = 0x19ef4fc#64) ∧ r.pc = l.pc ∧
   l.status = .Running ∧ r.status = .Running ∧
   l.sp = r.sp ∧ MemZ Z l.mem r.mem ∧
   l.regs.read 2#5 = r.regs.read 2#5 ∧ l.regs.read 13#5 = r.regs.read 13#5 ∧
   (∀ j : BitVec 5, j.toNat ≥ 19 → l.regs.read j = r.regs.read j))

/-! ## 4. Universal Lockstep Fallback Simulation (`0x19ef470..0x19ef4c8`) -/

/-- Full lockstep relation in `[0x19ef470, 0x19ef4cc)` (covers ALL pre-write fallbacks, even
    with aliasing, non-constant metadata, or `n ≥ 2^32`, by direct induction on `Core.Run`!). -/
structure TailRel (Z : Word → Prop) (l r : State) : Prop where
  pcEq    : l.pc = r.pc
  pcIn    : l.pc = 0x19ef470#64 ∨ l.pc = 0x19ef474#64 ∨ l.pc = 0x19ef478#64 ∨ l.pc = 0x19ef47c#64 ∨
            l.pc = 0x19ef480#64 ∨ l.pc = 0x19ef484#64 ∨ l.pc = 0x19ef488#64 ∨ l.pc = 0x19ef48c#64 ∨
            l.pc = 0x19ef490#64 ∨ l.pc = 0x19ef494#64 ∨ l.pc = 0x19ef498#64 ∨ l.pc = 0x19ef49c#64 ∨
            l.pc = 0x19ef4a0#64 ∨ l.pc = 0x19ef4a4#64 ∨ l.pc = 0x19ef4a8#64 ∨ l.pc = 0x19ef4ac#64 ∨
            l.pc = 0x19ef4b0#64 ∨ l.pc = 0x19ef4b4#64 ∨ l.pc = 0x19ef4b8#64 ∨ l.pc = 0x19ef4bc#64 ∨
            l.pc = 0x19ef4c0#64 ∨ l.pc = 0x19ef4c4#64 ∨ l.pc = 0x19ef4c8#64 ∨
            l.pc = 0x19ef534#64 ∨ l.pc = 0x19ef4cc#64 ∨ l.pc = 0x19ef4fc#64
  liveL   : l.status = .Running
  liveR   : r.status = .Running
  spEq    : l.sp = r.sp
  memZ    : MemZ Z l.mem r.mem
  permEq  : PermEqZ Z l.mem r.mem
  loadL   : tbApplyOrigCode.LoadedA l.mem
  loadRH  : tbApplyHookCode.LoadedA r.mem
  avoidsZ : DataAvoidsZ Z l
  -- Registers live at each point:
  r2Eq    : l.regs.read 2#5 = r.regs.read 2#5
  r8Eq    : l.regs.read 8#5 = r.regs.read 8#5
  r9Eq    : l.pc = 0x19ef47c#64 ∨ l.pc = 0x19ef480#64 ∨ l.pc = 0x19ef48c#64 ∨ l.pc = 0x19ef490#64 ∨
            l.pc = 0x19ef494#64 ∨ l.pc = 0x19ef498#64 ∨ l.pc = 0x19ef49c#64 ∨ l.pc = 0x19ef4a0#64 ∨
            l.pc = 0x19ef4a4#64 ∨ l.pc = 0x19ef4a8#64 ∨ l.pc = 0x19ef4ac#64 ∨ l.pc = 0x19ef4b0#64 ∨
            l.pc = 0x19ef4b4#64 ∨ l.pc = 0x19ef4b8#64 ∨ l.pc = 0x19ef4bc#64 ∨ l.pc = 0x19ef4c0#64 →
            l.regs.read 9#5 = r.regs.read 9#5
  r10Eq   : l.pc = 0x19ef490#64 ∨ l.pc = 0x19ef494#64 ∨ l.pc = 0x19ef498#64 ∨ l.pc = 0x19ef49c#64 ∨
            l.pc = 0x19ef4a0#64 ∨ l.pc = 0x19ef4a4#64 ∨ l.pc = 0x19ef4a8#64 ∨ l.pc = 0x19ef4ac#64 ∨
            l.pc = 0x19ef4b0#64 → l.regs.read 10#5 = r.regs.read 10#5
  r11Eq   : l.pc = 0x19ef498#64 ∨ l.pc = 0x19ef49c#64 ∨ l.pc = 0x19ef4a0#64 ∨ l.pc = 0x19ef4a4#64 →
            l.regs.read 11#5 = r.regs.read 11#5
  r12Eq   : l.pc = 0x19ef4a4#64 ∨ l.pc = 0x19ef4a8#64 ∨ l.pc = 0x19ef4ac#64 ∨ l.pc = 0x19ef4b0#64 →
            l.regs.read 12#5 = r.regs.read 12#5
  r13Eq   : l.regs.read 13#5 = r.regs.read 13#5
  r19Eq   : l.regs.read 19#5 = r.regs.read 19#5
  r20to30 : ∀ j : BitVec 5, j.toNat ≥ 20 → l.regs.read j = r.regs.read j
  psEq    : l.pc = 0x19ef484#64 → l.pstate = r.pstate
  d0Eq    : l.pc = 0x19ef49c#64 ∨ l.pc = 0x19ef4a0#64 ∨ l.pc = 0x19ef4a4#64 ∨ l.pc = 0x19ef4a8#64 ∨
            l.pc = 0x19ef4ac#64 ∨ l.pc = 0x19ef4b0#64 ∨ l.pc = 0x19ef4b4#64 ∨ l.pc = 0x19ef4b8#64 ∨
            l.pc = 0x19ef4bc#64 ∨ l.pc = 0x19ef4c0#64 → l.readVReg64 0#5 = r.readVReg64 0#5
  d1Eq    : l.pc = 0x19ef4a0#64 ∨ l.pc = 0x19ef4a4#64 ∨ l.pc = 0x19ef4a8#64 ∨ l.pc = 0x19ef4ac#64 ∨
            l.pc = 0x19ef4b4#64 ∨ l.pc = 0x19ef4b8#64 ∨ l.pc = 0x19ef4bc#64 → l.readVReg64 1#5 = r.readVReg64 1#5
  d2Eq    : l.pc = 0x19ef4a8#64 ∨ l.pc = 0x19ef4ac#64 ∨ l.pc = 0x19ef4b0#64 ∨ l.pc = 0x19ef4b4#64 ∨
            l.pc = 0x19ef4bc#64 → l.readVReg64 2#5 = r.readVReg64 2#5
  d3Eq    : l.pc = 0x19ef4ac#64 ∨ l.pc = 0x19ef4b0#64 ∨ l.pc = 0x19ef4b4#64 → l.readVReg64 3#5 = r.readVReg64 3#5

private theorem tbApplyHook_fetch_eq_orig (pc : Word) (hmem : DL.mem pc) (hne : pc ≠ 0x19ef468#64) :
    tbApplyHookCode.fetch pc = tbApplyOrigCode.fetch pc := by
  unfold DL Machine.Dom.mem at hmem
  simp only [List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq] at hmem
  unfold Code.fetch tbApplyHookCode tbApplyOrigCode; dsimp only
  by_cases hmod : (pc - 0x19ef468#64).toNat % 4 = 0
  · simp only [hmod, ↓reduceIte]
    have hnz : (pc - 0x19ef468#64).toNat ≠ 0 := by
      intro hz; apply hne
      have : pc - 0x19ef468#64 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hz); bv_omega
    have hk : (pc - 0x19ef468#64).toNat / 4 = 1 ∨ (pc - 0x19ef468#64).toNat / 4 = 2 ∨
        (pc - 0x19ef468#64).toNat / 4 = 3 ∨ (pc - 0x19ef468#64).toNat / 4 = 4 ∨
        (pc - 0x19ef468#64).toNat / 4 = 5 ∨ (pc - 0x19ef468#64).toNat / 4 = 6 ∨
        (pc - 0x19ef468#64).toNat / 4 = 7 ∨ (pc - 0x19ef468#64).toNat / 4 = 8 ∨
        (pc - 0x19ef468#64).toNat / 4 = 9 ∨ (pc - 0x19ef468#64).toNat / 4 = 10 ∨
        (pc - 0x19ef468#64).toNat / 4 = 11 ∨ (pc - 0x19ef468#64).toNat / 4 = 12 ∨
        (pc - 0x19ef468#64).toNat / 4 = 13 ∨ (pc - 0x19ef468#64).toNat / 4 = 14 ∨
        (pc - 0x19ef468#64).toNat / 4 = 15 ∨ (pc - 0x19ef468#64).toNat / 4 = 16 ∨
        (pc - 0x19ef468#64).toNat / 4 = 17 ∨ (pc - 0x19ef468#64).toNat / 4 = 18 ∨
        (pc - 0x19ef468#64).toNat / 4 = 19 ∨ (pc - 0x19ef468#64).toNat / 4 = 20 ∨
        (pc - 0x19ef468#64).toNat / 4 = 21 ∨ (pc - 0x19ef468#64).toNat / 4 = 22 ∨
        (pc - 0x19ef468#64).toNat / 4 = 23 ∨ (pc - 0x19ef468#64).toNat / 4 = 24 := by omega
    rcases hk with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h]; rfl)
  · simp only [hmod, ↓reduceIte]

private theorem dec_H_tail {pc : Word} {i : Instr} (hmem : DL.mem pc) (hne : pc ≠ 0x19ef468#64)
    (h : (tbApplyOrigCode.fetch pc).bind Arm64.decode = some i) :
    (tbApplyHookCode.fetch pc).bind Arm64.decode = some i := by
  rwa [tbApplyHook_fetch_eq_orig pc hmem hne]

private theorem canRead_of_ldr64_off_running {s : State} {rd rn : BitVec 5} {imm : Word}
    (hrn : rn ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.ldr .W64 .X64 false (.gpr rd) (.Offset (.gpr rn) imm)) s).status = .Running) :
    s.mem.canRead (s.regs.read rn + imm) 8 = true := by
  cases hcr : s.mem.canRead (s.regs.read rn + imm) 8 with
  | true => rfl
  | false =>
    exfalso
    have hfail : (NoCompiler.ISA.AArch64.exec (.ldr .W64 .X64 false (.gpr rd) (.Offset (.gpr rn) imm)) s).status ≠ .Running := by
      simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
        AddrMode.baseReg, evalAddrMode, State.readReg64, hrn, MemWidth.bytes, hcr, State.setStatus]
    exact hfail h

private theorem canRead_of_ldr64_reg_running {s : State} {rd rn rm : BitVec 5}
    (hrn : rn ≠ 31#5) (hrm : rm ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.ldr .W64 .X64 false (.gpr rd) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s).status = .Running) :
    s.mem.canRead (s.regs.read rn + s.regs.read rm) 8 = true := by
  cases hcr : s.mem.canRead (s.regs.read rn + s.regs.read rm) 8 with
  | true => rfl
  | false =>
    exfalso
    have hfail : (NoCompiler.ISA.AArch64.exec (.ldr .W64 .X64 false (.gpr rd) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s).status ≠ .Running := by
      simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
        AddrMode.baseReg, evalAddrMode, extendVal, State.readReg64, hrn, hrm, MemWidth.bytes, hcr, State.setStatus]
    exact hfail h

private theorem canRead_of_ldrD_reg_running {s : State} {vd rn rm : BitVec 5} {sh : Nat}
    (hrn : rn ≠ 31#5) (hrm : rm ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.ldrSimd .D64 vd (.RegOffset (.gpr rn) (.gpr rm) .UXTX sh)) s).status = .Running) :
    s.mem.canRead (s.regs.read rn + (s.regs.read rm <<< sh)) 8 = true := by
  cases hcr : s.mem.canRead (s.regs.read rn + (s.regs.read rm <<< sh)) 8 with
  | true => rfl
  | false =>
    exfalso
    have hfail : (NoCompiler.ISA.AArch64.exec (.ldrSimd .D64 vd (.RegOffset (.gpr rn) (.gpr rm) .UXTX sh)) s).status ≠ .Running := by
      simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
        AddrMode.baseReg, evalAddrMode, extendVal, State.readReg64, hrn, hrm, SimdMemSize.bytes, hcr, State.setStatus]
    exact hfail h

private theorem canWrite_of_strD_reg_running {s : State} {vd rn rm : BitVec 5}
    (hrn : rn ≠ 31#5) (hrm : rm ≠ 31#5)
    (h : (NoCompiler.ISA.AArch64.exec (.strSimd .D64 vd (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s).status = .Running) :
    s.mem.canWrite (s.regs.read rn + s.regs.read rm) 8 = true := by
  cases hcw : s.mem.canWrite (s.regs.read rn + s.regs.read rm) 8 with
  | true => rfl
  | false =>
    exfalso
    have hfail : (NoCompiler.ISA.AArch64.exec (.strSimd .D64 vd (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s).status ≠ .Running := by
      simp [NoCompiler.ISA.AArch64.exec, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
        AddrMode.baseReg, evalAddrMode, extendVal, State.readReg64, hrn, hrm, SimdMemSize.bytes, hcw, State.setStatus]
    exact hfail h

@[local simp] private theorem setR_pc (s : State) (r : BitVec 5) (v : Word) : (setR s r v).pc = s.pc := rfl
@[local simp] private theorem setD_pc (s : State) (r : BitVec 5) (v : Word) : (setD s r v).pc = s.pc := rfl
@[local simp] private theorem setD_regs (s : State) (r : BitVec 5) (v : Word) : (setD s r v).regs = s.regs := rfl
@[local simp] private theorem orFpsr_pc (s : State) (f : BitVec 32) : (s.orFpsr f).pc = s.pc := rfl
@[local simp] private theorem orFpsr_regs (s : State) (f : BitVec 32) : (s.orFpsr f).regs = s.regs := rfl
@[local simp] private theorem orFpsr_vregs (s : State) (f : BitVec 32) : (s.orFpsr f).vregs = s.vregs := rfl
@[local simp] private theorem setMem_pc (s : State) (m : Memory) : (s.setMem m).pc = s.pc := rfl
@[local simp] private theorem setMem_regs (s : State) (m : Memory) : (s.setMem m).regs = s.regs := rfl
@[local simp] private theorem setPState_pc (s : State) (ps : PState) : (s.setPState ps).pc = s.pc := rfl
@[local simp] private theorem setPState_regs (s : State) (ps : PState) : (s.setPState ps).regs = s.regs := rfl
@[local simp] private theorem advancePC_regs (s : State) : s.advancePC.regs = s.regs := rfl
@[local simp] private theorem advancePC_vregs (s : State) : s.advancePC.vregs = s.vregs := rfl
@[local simp] private theorem advancePC_pstate (s : State) : s.advancePC.pstate = s.pstate := rfl
@[local simp] private theorem advancePC_readVReg64 (s : State) (r : BitVec 5) : s.advancePC.readVReg64 r = s.readVReg64 r := rfl
@[local simp] private theorem orFpsr_readVReg64 (s : State) (f : BitVec 32) (r : BitVec 5) : (s.orFpsr f).readVReg64 r = s.readVReg64 r := rfl
@[local simp] private theorem setR_readVReg64 (s : State) (rn : BitVec 5) (v : Word) (vd : BitVec 5) : (setR s rn v).readVReg64 vd = s.readVReg64 vd := rfl
@[local simp] private theorem readVReg64_setD_eq' (s : State) (r : BitVec 5) (v : Word) : (setD s r v).readVReg64 r = v := readVReg64_setD_eq s r v
@[local simp] private theorem setMem_readVReg64 (s : State) (m : Memory) (r : BitVec 5) : (s.setMem m).readVReg64 r = s.readVReg64 r := rfl
@[local simp] private theorem setPState_readVReg64 (s : State) (ps : PState) (r : BitVec 5) : (s.setPState ps).readVReg64 r = s.readVReg64 r := rfl

private theorem tail_lockstep_4c8 {Z : Word → Prop} {l l' r : State}
    (ht : TailRel Z l r) (hin : InD DL l) (hst : HwS l l') (hpc : l.pc = 0x19ef4c8#64) :
    ∃ r', HwS r r' ∧ TailRel Z l' r' := by
  have hav' : DataAvoidsZ Z l' := fun s'' hst'' => ht.avoidsZ s'' (.step hin hst hst'')
  obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dec_L4c8
  obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp (dec_H_tail (by rw [← hpc]; exact hin.1) (by decide) dec_L4c8)
  have hinv := hwStep_inv_fetch (fetchMem_of_loaded ht.loadL (hpc ▸ hfL) hdL) (by intro h; cases h) hst
  rw [exec_cbz64 l true (by decide)] at hinv
  have hinv' : l' = if (l.regs.read 19#5 != 0#64) = true then l.setPC (l.pc + (0x19ef470#64 - 0x19ef4c8#64)) else l.advancePC := by
    simpa using hinv
  have stR : HwS r (if (l.regs.read 19#5 != 0#64) = true then r.setPC (r.pc + (0x19ef470#64 - 0x19ef4c8#64)) else r.advancePC) := by
    have := hwStep_of_fetch (s := r) ht.liveR (fetchMem_of_loaded ht.loadRH ((ht.pcEq ▸ hpc) ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_cbz64 r true (by decide), ← ht.r19Eq] at this
    simpa using this
  refine ⟨_, stR, ?_⟩; subst hinv'
  cases h19 : (l.regs.read 19#5 != 0#64)
  · simp only [h19, Bool.false_eq_true, ↓reduceIte] at hav' ⊢
    exact {
      pcEq := by simp [State.advancePC, ht.pcEq], pcIn := by simp [State.advancePC, hpc]
      liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
      loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
      r2Eq := ht.r2Eq, r8Eq := ht.r8Eq, r13Eq := ht.r13Eq, r19Eq := ht.r19Eq, r20to30 := ht.r20to30
      r9Eq := fun h => by simp [State.advancePC, hpc] at h
      r10Eq := fun h => by simp [State.advancePC, hpc] at h
      r11Eq := fun h => by simp [State.advancePC, hpc] at h
      r12Eq := fun h => by simp [State.advancePC, hpc] at h
      psEq := fun h => by simp [State.advancePC, hpc] at h
      d0Eq := fun h => by simp [State.advancePC, hpc] at h
      d1Eq := fun h => by simp [State.advancePC, hpc] at h
      d2Eq := fun h => by simp [State.advancePC, hpc] at h
      d3Eq := fun h => by simp [State.advancePC, hpc] at h }
  · simp only [h19, ↓reduceIte] at hav' ⊢
    have hpcL' : l.pc + (0x19ef470#64 - 0x19ef4c8#64) = 0x19ef470#64 := by rw [hpc, add_sub_cancel_bv]
    have hpcR' : r.pc + (0x19ef470#64 - 0x19ef4c8#64) = 0x19ef470#64 := by rw [← ht.pcEq, hpcL']
    rw [hpcL'] at hav' ⊢; rw [hpcR']
    exact {
      pcEq := rfl
      pcIn := Or.inl rfl
      liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
      loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
      r2Eq := ht.r2Eq, r8Eq := ht.r8Eq, r13Eq := ht.r13Eq, r19Eq := ht.r19Eq, r20to30 := ht.r20to30
      r9Eq := fun h => by simp [State.setPC] at h
      r10Eq := fun h => by simp [State.setPC] at h
      r11Eq := fun h => by simp [State.setPC] at h
      r12Eq := fun h => by simp [State.setPC] at h
      psEq := fun h => by simp [State.setPC] at h
      d0Eq := fun h => by simp [State.setPC] at h
      d1Eq := fun h => by simp [State.setPC] at h
      d2Eq := fun h => by simp [State.setPC] at h
      d3Eq := fun h => by simp [State.setPC] at h }

/-- Helper: one lockstep step of `TailRel` when `l.pc ∈ DL` (each of the 23 instructions in `0x19ef470..0x19ef4c8`!). -/
private theorem tail_lockstep_one {Z : Word → Prop} {l l' r : State}
    (ht : TailRel Z l r) (hin : InD DL l) (hst : HwS l l') (hlive' : l'.status = .Running) :
    ∃ r', HwS r r' ∧ TailRel Z l' r' := by
  have hav' : DataAvoidsZ Z l' := fun s'' hst'' => ht.avoidsZ s'' (.step hin hst hst'')
  have hpcL_in := ht.pcIn
  -- Dispatch on the 23 possible PCs inside `DL` (the 3 exit PCs contradict `hin.1`)
  rcases hpcL_in with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc |
    hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc |
    hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  -- 0x19ef470: ldr x8, [x19, #8]
  · obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dec_L470
    obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp (dec_H_tail (by rw [← hpc]; exact hin.1) (by decide) dec_L470)
    have hinv := hwStep_inv_fetch (fetchMem_of_loaded ht.loadL (hpc ▸ hfL) hdL) (by intro h; cases h) hst
    have hz : ∀ k < 8, ¬ Z (l.regs.read 19#5 + 8#64 + BitVec.ofNat 64 k) :=
      ht.avoidsZ l (.refl _) _ (by simp [tailDataAddr, hpc])
    have hrdL : l.mem.canRead (l.regs.read 19#5 + 8#64) 8 = true :=
      canRead_of_ldr64_off_running (by decide) (hinv ▸ hlive')
    have hrdR : r.mem.canRead (r.regs.read 19#5 + 8#64) 8 = true := by
      rw [← ht.r19Eq, ← permEqZ_canRead ht.permEq hz]; exact hrdL
    have hvEq : l.mem.read64 (l.regs.read 19#5 + 8#64) = r.mem.read64 (r.regs.read 19#5 + 8#64) := by
      rw [← ht.r19Eq]; exact ht.memZ.read64 hz
    rw [exec_ldr64_off l (by decide) (by decide) 8#64 hrdL] at hinv
    have stR := hwStep_of_fetch (s := r) ht.liveR (fetchMem_of_loaded ht.loadRH ((ht.pcEq ▸ hpc) ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_ldr64_off r (by decide) (by decide) 8#64 hrdR] at stR
    refine ⟨_, stR, ?_⟩
    subst hinv
    exact {
      pcEq := by simp [State.advancePC, ht.pcEq], pcIn := by right; left; simp [State.advancePC, hpc]
      liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
      loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
      r2Eq := by simp [setR, read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 8#5), ht.r2Eq]
      r8Eq := by simp [setR, hvEq]
      r9Eq := fun h => by simp [State.advancePC, hpc] at h
      r10Eq := fun h => by simp [State.advancePC, hpc] at h
      r11Eq := fun h => by simp [State.advancePC, hpc] at h
      r12Eq := fun h => by simp [State.advancePC, hpc] at h
      r13Eq := by simp [setR, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 8#5), ht.r13Eq]
      r19Eq := by simp [setR, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 8#5), ht.r19Eq]
      r20to30 := fun j hj => by
        have hne : j ≠ 8#5 := by intro h; subst h; simp at hj
        simp [setR, read_write_ne _ hne, ht.r20to30 j hj]
      psEq := fun h => by simp [State.advancePC, hpc] at h
      d0Eq := fun h => by simp [State.advancePC, hpc] at h
      d1Eq := fun h => by simp [State.advancePC, hpc] at h
      d2Eq := fun h => by simp [State.advancePC, hpc] at h
      d3Eq := fun h => by simp [State.advancePC, hpc] at h }
  -- 0x19ef474: cbz x8, 0x19ef4fc
  · obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dec_L474
    obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp (dec_H_tail (by rw [← hpc]; exact hin.1) (by decide) dec_L474)
    have hinv := hwStep_inv_fetch (fetchMem_of_loaded ht.loadL (hpc ▸ hfL) hdL) (by intro h; cases h) hst
    rw [exec_cbz64 l false (by decide)] at hinv
    have stR := hwStep_of_fetch (s := r) ht.liveR (fetchMem_of_loaded ht.loadRH ((ht.pcEq ▸ hpc) ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_cbz64 r false (by decide), ← ht.r8Eq] at stR
    refine ⟨_, stR, ?_⟩; subst hinv
    cases h8 : (l.regs.read 8#5 == 0#64)
    · simp only [h8, Bool.false_eq_true, ↓reduceIte] at hav' ⊢
      exact {
        pcEq := by simp [State.advancePC, ht.pcEq], pcIn := by right; right; left; simp [State.advancePC, hpc]
        liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
        loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
        r2Eq := ht.r2Eq, r8Eq := ht.r8Eq, r13Eq := ht.r13Eq, r19Eq := ht.r19Eq, r20to30 := ht.r20to30
        r9Eq := fun h => by simp [State.advancePC, hpc] at h
        r10Eq := fun h => by simp [State.advancePC, hpc] at h
        r11Eq := fun h => by simp [State.advancePC, hpc] at h
        r12Eq := fun h => by simp [State.advancePC, hpc] at h
        psEq := fun h => by simp [State.advancePC, hpc] at h
        d0Eq := fun h => by simp [State.advancePC, hpc] at h
        d1Eq := fun h => by simp [State.advancePC, hpc] at h
        d2Eq := fun h => by simp [State.advancePC, hpc] at h
        d3Eq := fun h => by simp [State.advancePC, hpc] at h }
    · simp only [h8, Bool.false_eq_true, ↓reduceIte] at hav' ⊢
      exact {
        pcEq := by simp [State.setPC, ht.pcEq]
        pcIn := by simp [State.setPC, hpc]
        liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
        loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
        r2Eq := ht.r2Eq, r8Eq := ht.r8Eq, r13Eq := ht.r13Eq, r19Eq := ht.r19Eq, r20to30 := ht.r20to30
        r9Eq := fun h => by simp [State.setPC, hpc] at h
        r10Eq := fun h => by simp [State.setPC, hpc] at h
        r11Eq := fun h => by simp [State.setPC, hpc] at h
        r12Eq := fun h => by simp [State.setPC, hpc] at h
        psEq := fun h => by simp [State.setPC, hpc] at h
        d0Eq := fun h => by simp [State.setPC, hpc] at h
        d1Eq := fun h => by simp [State.setPC, hpc] at h
        d2Eq := fun h => by simp [State.setPC, hpc] at h
        d3Eq := fun h => by simp [State.setPC, hpc] at h }
  -- 0x19ef478: ldr x9, [x8]
  · obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dec_L478
    obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp (dec_H_tail (by rw [← hpc]; exact hin.1) (by decide) dec_L478)
    have hinv := hwStep_inv_fetch (fetchMem_of_loaded ht.loadL (hpc ▸ hfL) hdL) (by intro h; cases h) hst
    have hz : ∀ k < 8, ¬ Z (l.regs.read 8#5 + 0#64 + BitVec.ofNat 64 k) := by
      simpa using ht.avoidsZ l (.refl _) _ (by simp [tailDataAddr, hpc])
    have hrdL : l.mem.canRead (l.regs.read 8#5 + 0#64) 8 = true :=
      canRead_of_ldr64_off_running (by decide) (hinv ▸ hlive')
    have hrdR : r.mem.canRead (r.regs.read 8#5 + 0#64) 8 = true := by
      rw [← ht.r8Eq, ← permEqZ_canRead ht.permEq hz]; exact hrdL
    have hvEq : l.mem.read64 (l.regs.read 8#5 + 0#64) = r.mem.read64 (r.regs.read 8#5 + 0#64) := by
      rw [← ht.r8Eq]; exact ht.memZ.read64 hz
    rw [exec_ldr64_off l (by decide) (by decide) 0#64 hrdL] at hinv
    have stR := hwStep_of_fetch (s := r) ht.liveR (fetchMem_of_loaded ht.loadRH ((ht.pcEq ▸ hpc) ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_ldr64_off r (by decide) (by decide) 0#64 hrdR] at stR
    refine ⟨_, stR, ?_⟩; subst hinv
    exact {
      pcEq := by simp [State.advancePC, ht.pcEq], pcIn := by simp [State.advancePC, hpc]
      liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
      loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
      r2Eq := by simp [setR, read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 9#5), ht.r2Eq]
      r8Eq := by simp [setR, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5), ht.r8Eq]
      r9Eq := fun _ => by simp [setR]; simpa using hvEq
      r10Eq := fun h => by simp [State.advancePC, hpc] at h
      r11Eq := fun h => by simp [State.advancePC, hpc] at h
      r12Eq := fun h => by simp [State.advancePC, hpc] at h
      r13Eq := by simp [setR, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 9#5), ht.r13Eq]
      r19Eq := by simp [setR, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 9#5), ht.r19Eq]
      r20to30 := fun j hj => by
        have hne : j ≠ 9#5 := by intro h; subst h; simp at hj
        simp [setR, read_write_ne _ hne, ht.r20to30 j hj]
      psEq := fun h => by simp [State.advancePC, hpc] at h
      d0Eq := fun h => by simp [State.advancePC, hpc] at h
      d1Eq := fun h => by simp [State.advancePC, hpc] at h
      d2Eq := fun h => by simp [State.advancePC, hpc] at h
      d3Eq := fun h => by simp [State.advancePC, hpc] at h }
  -- 0x19ef47c: mov w8, w26
  · obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dec_L47c
    obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp (dec_H_tail (by rw [← hpc]; exact hin.1) (by decide) dec_L47c)
    have hinv := hwStep_inv_fetch (fetchMem_of_loaded ht.loadL (hpc ▸ hfL) hdL) (by intro h; cases h) hst
    rw [exec_mov32 l (by decide) (by decide)] at hinv
    have stR := hwStep_of_fetch (s := r) ht.liveR (fetchMem_of_loaded ht.loadRH ((ht.pcEq ▸ hpc) ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_mov32 r (by decide) (by decide)] at stR
    refine ⟨_, stR, ?_⟩; subst hinv
    have h26 := ht.r20to30 26#5 (by decide)
    have h9 := ht.r9Eq (by simp [hpc])
    exact {
      pcEq := by simp [State.advancePC, ht.pcEq], pcIn := by simp [State.advancePC, hpc]
      liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
      loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
      r2Eq := by simp [setR, read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 8#5), ht.r2Eq]
      r8Eq := by simp [setR, h26]
      r9Eq := fun _ => by simp [setR, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5), h9]
      r10Eq := fun h => by simp [State.advancePC, hpc] at h
      r11Eq := fun h => by simp [State.advancePC, hpc] at h
      r12Eq := fun h => by simp [State.advancePC, hpc] at h
      r13Eq := by simp [setR, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 8#5), ht.r13Eq]
      r19Eq := by simp [setR, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 8#5), ht.r19Eq]
      r20to30 := fun j hj => by
        have hne : j ≠ 8#5 := by intro h; subst h; simp at hj
        simp [setR, read_write_ne _ hne, ht.r20to30 j hj]
      psEq := fun h => by simp [State.advancePC, hpc] at h
      d0Eq := fun h => by simp [State.advancePC, hpc] at h
      d1Eq := fun h => by simp [State.advancePC, hpc] at h
      d2Eq := fun h => by simp [State.advancePC, hpc] at h
      d3Eq := fun h => by simp [State.advancePC, hpc] at h }
  -- 0x19ef480: cmp x9, x8
  · obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dec_L480
    obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp (dec_H_tail (by rw [← hpc]; exact hin.1) (by decide) dec_L480)
    have hinv := hwStep_inv_fetch (fetchMem_of_loaded ht.loadL (hpc ▸ hfL) hdL) (by intro h; cases h) hst
    rw [exec_cmp_reg l (by decide) (by decide)] at hinv
    have stR := hwStep_of_fetch (s := r) ht.liveR (fetchMem_of_loaded ht.loadRH ((ht.pcEq ▸ hpc) ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_cmp_reg r (by decide) (by decide)] at stR
    refine ⟨_, stR, ?_⟩; subst hinv
    have h9 := ht.r9Eq (by simp [hpc])
    exact {
      pcEq := by simp [State.advancePC, ht.pcEq], pcIn := by simp [State.advancePC, hpc]
      liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
      loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
      r2Eq := ht.r2Eq, r8Eq := ht.r8Eq, r13Eq := ht.r13Eq, r19Eq := ht.r19Eq, r20to30 := ht.r20to30
      r9Eq := fun h => by simp [State.advancePC, hpc] at h
      r10Eq := fun h => by simp [State.advancePC, hpc] at h
      r11Eq := fun h => by simp [State.advancePC, hpc] at h
      r12Eq := fun h => by simp [State.advancePC, hpc] at h
      psEq := fun _ => by simp [State.setPState, h9, ht.r8Eq]
      d0Eq := fun h => by simp [State.advancePC, hpc] at h
      d1Eq := fun h => by simp [State.advancePC, hpc] at h
      d2Eq := fun h => by simp [State.advancePC, hpc] at h
      d3Eq := fun h => by simp [State.advancePC, hpc] at h }
  -- 0x19ef484: b.ls 0x19ef534
  · obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dec_L484
    obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp (dec_H_tail (by rw [← hpc]; exact hin.1) (by decide) dec_L484)
    have hinv := hwStep_inv_fetch (fetchMem_of_loaded ht.loadL (hpc ▸ hfL) hdL) (by intro h; cases h) hst
    rw [exec_bCond] at hinv
    have stR := hwStep_of_fetch (s := r) ht.liveR (fetchMem_of_loaded ht.loadRH ((ht.pcEq ▸ hpc) ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_bCond, ← ht.psEq hpc] at stR
    refine ⟨_, stR, ?_⟩; subst hinv
    cases hls : ConditionHolds .LS l.pstate
    · simp only [hls, Bool.false_eq_true, ↓reduceIte] at hav' ⊢
      exact {
        pcEq := by simp [State.advancePC, ht.pcEq], pcIn := by simp [State.advancePC, hpc]
        liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
        loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
        r2Eq := ht.r2Eq, r8Eq := ht.r8Eq, r13Eq := ht.r13Eq, r19Eq := ht.r19Eq, r20to30 := ht.r20to30
        r9Eq := fun h => by simp [State.advancePC, hpc] at h
        r10Eq := fun h => by simp [State.advancePC, hpc] at h
        r11Eq := fun h => by simp [State.advancePC, hpc] at h
        r12Eq := fun h => by simp [State.advancePC, hpc] at h
        psEq := fun h => by simp [State.advancePC, hpc] at h
        d0Eq := fun h => by simp [State.advancePC, hpc] at h
        d1Eq := fun h => by simp [State.advancePC, hpc] at h
        d2Eq := fun h => by simp [State.advancePC, hpc] at h
        d3Eq := fun h => by simp [State.advancePC, hpc] at h }
    · simp only [hls, ↓reduceIte] at hav' ⊢
      exact {
        pcEq := by simp [State.setPC, ht.pcEq], pcIn := by simp [State.setPC, hpc]
        liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
        loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
        r2Eq := ht.r2Eq, r8Eq := ht.r8Eq, r13Eq := ht.r13Eq, r19Eq := ht.r19Eq, r20to30 := ht.r20to30
        r9Eq := fun h => by simp [State.setPC, hpc] at h
        r10Eq := fun h => by simp [State.setPC, hpc] at h
        r11Eq := fun h => by simp [State.setPC, hpc] at h
        r12Eq := fun h => by simp [State.setPC, hpc] at h
        psEq := fun h => by simp [State.setPC, hpc] at h
        d0Eq := fun h => by simp [State.setPC, hpc] at h
        d1Eq := fun h => by simp [State.setPC, hpc] at h
        d2Eq := fun h => by simp [State.setPC, hpc] at h
        d3Eq := fun h => by simp [State.setPC, hpc] at h }
  -- 0x19ef488: lsl x9, x8, #3
  · obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dec_L488
    obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp (dec_H_tail (by rw [← hpc]; exact hin.1) (by decide) dec_L488)
    have hinv := hwStep_inv_fetch (fetchMem_of_loaded ht.loadL (hpc ▸ hfL) hdL) (by intro h; cases h) hst
    rw [exec_lsl3_64 l (by decide) (by decide)] at hinv
    have stR := hwStep_of_fetch (s := r) ht.liveR (fetchMem_of_loaded ht.loadRH ((ht.pcEq ▸ hpc) ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_lsl3_64 r (by decide) (by decide)] at stR
    refine ⟨_, stR, ?_⟩; subst hinv
    exact {
      pcEq := by simp [State.advancePC, ht.pcEq], pcIn := by simp [State.advancePC, hpc]
      liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
      loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
      r2Eq := by simp [setR, read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 9#5), ht.r2Eq]
      r8Eq := by simp [setR, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5), ht.r8Eq]
      r9Eq := fun _ => by simp [setR, ht.r8Eq]
      r10Eq := fun h => by simp [State.advancePC, hpc] at h
      r11Eq := fun h => by simp [State.advancePC, hpc] at h
      r12Eq := fun h => by simp [State.advancePC, hpc] at h
      r13Eq := by simp [setR, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 9#5), ht.r13Eq]
      r19Eq := by simp [setR, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 9#5), ht.r19Eq]
      r20to30 := fun j hj => by
        have hne : j ≠ 9#5 := by intro h; subst h; simp at hj
        simp [setR, read_write_ne _ hne, ht.r20to30 j hj]
      psEq := fun h => by simp [State.advancePC, hpc] at h
      d0Eq := fun h => by simp [State.advancePC, hpc] at h
      d1Eq := fun h => by simp [State.advancePC, hpc] at h
      d2Eq := fun h => by simp [State.advancePC, hpc] at h
      d3Eq := fun h => by simp [State.advancePC, hpc] at h }
  -- 0x19ef48c: ldr x10, [x20]
  · obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dec_L48c
    obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp (dec_H_tail (by rw [← hpc]; exact hin.1) (by decide) dec_L48c)
    have hinv := hwStep_inv_fetch (fetchMem_of_loaded ht.loadL (hpc ▸ hfL) hdL) (by intro h; cases h) hst
    have hz : ∀ k < 8, ¬ Z (l.regs.read 20#5 + 0#64 + BitVec.ofNat 64 k) := by
      simpa using ht.avoidsZ l (.refl _) _ (by simp [tailDataAddr, hpc])
    have hrdL : l.mem.canRead (l.regs.read 20#5 + 0#64) 8 = true :=
      canRead_of_ldr64_off_running (by decide) (hinv ▸ hlive')
    have h20 := ht.r20to30 20#5 (by decide)
    have hrdR : r.mem.canRead (r.regs.read 20#5 + 0#64) 8 = true := by
      rw [← h20, ← permEqZ_canRead ht.permEq hz]; exact hrdL
    have hvEq : l.mem.read64 (l.regs.read 20#5 + 0#64) = r.mem.read64 (r.regs.read 20#5 + 0#64) := by
      rw [← h20]; exact ht.memZ.read64 hz
    rw [exec_ldr64_off l (by decide) (by decide) 0#64 hrdL] at hinv
    have stR := hwStep_of_fetch (s := r) ht.liveR (fetchMem_of_loaded ht.loadRH ((ht.pcEq ▸ hpc) ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_ldr64_off r (by decide) (by decide) 0#64 hrdR] at stR
    refine ⟨_, stR, ?_⟩; subst hinv
    have h9 := ht.r9Eq (by simp [hpc])
    exact {
      pcEq := by simp [State.advancePC, ht.pcEq], pcIn := by simp [State.advancePC, hpc]
      liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
      loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
      r2Eq := by simp [setR, read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 10#5), ht.r2Eq]
      r8Eq := by simp [setR, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5), ht.r8Eq]
      r9Eq := fun _ => by simp [setR, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5), h9]
      r10Eq := fun _ => by simp [setR]; simpa using hvEq
      r11Eq := fun h => by simp [State.advancePC, hpc] at h
      r12Eq := fun h => by simp [State.advancePC, hpc] at h
      r13Eq := by simp [setR, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 10#5), ht.r13Eq]
      r19Eq := by simp [setR, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 10#5), ht.r19Eq]
      r20to30 := fun j hj => by
        have hne : j ≠ 10#5 := by intro h; subst h; simp at hj
        simp [setR, read_write_ne _ hne, ht.r20to30 j hj]
      psEq := fun h => by simp [State.advancePC, hpc] at h
      d0Eq := fun h => by simp [State.advancePC, hpc] at h
      d1Eq := fun h => by simp [State.advancePC, hpc] at h
      d2Eq := fun h => by simp [State.advancePC, hpc] at h
      d3Eq := fun h => by simp [State.advancePC, hpc] at h }
  -- 0x19ef490: add w26, w8, #1
  · obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dec_L490
    obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp (dec_H_tail (by rw [← hpc]; exact hin.1) (by decide) dec_L490)
    have hinv := hwStep_inv_fetch (fetchMem_of_loaded ht.loadL (hpc ▸ hfL) hdL) (by intro h; cases h) hst
    rw [exec_add_imm32 l (by decide) (by decide) 1#12] at hinv
    have stR := hwStep_of_fetch (s := r) ht.liveR (fetchMem_of_loaded ht.loadRH ((ht.pcEq ▸ hpc) ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_add_imm32 r (by decide) (by decide) 1#12] at stR
    refine ⟨_, stR, ?_⟩; subst hinv
    have h9 := ht.r9Eq (by simp [hpc])
    have h10 := ht.r10Eq (by simp [hpc])
    exact {
      pcEq := by simp [State.advancePC, ht.pcEq], pcIn := by simp [State.advancePC, hpc]
      liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
      loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
      r2Eq := by simp [setR, read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 26#5), ht.r2Eq]
      r8Eq := by simp [setR, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 26#5), ht.r8Eq]
      r9Eq := fun _ => by simp [setR, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 26#5), h9]
      r10Eq := fun _ => by simp [setR, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 26#5), h10]
      r11Eq := fun h => by simp [State.advancePC, hpc] at h
      r12Eq := fun h => by simp [State.advancePC, hpc] at h
      r13Eq := by simp [setR, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 26#5), ht.r13Eq]
      r19Eq := by simp [setR, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 26#5), ht.r19Eq]
      r20to30 := fun j hj => by
        by_cases h26 : j = 26#5
        · subst h26; simp [setR, ht.r8Eq]
        · simp [setR, read_write_ne _ h26, ht.r20to30 j hj]
      psEq := fun h => by simp [State.advancePC, hpc] at h
      d0Eq := fun h => by simp [State.advancePC, hpc] at h
      d1Eq := fun h => by simp [State.advancePC, hpc] at h
      d2Eq := fun h => by simp [State.advancePC, hpc] at h
      d3Eq := fun h => by simp [State.advancePC, hpc] at h }
  -- 0x19ef494: ldr x11, [x23, x9]
  · obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dec_L494
    obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp (dec_H_tail (by rw [← hpc]; exact hin.1) (by decide) dec_L494)
    have hinv := hwStep_inv_fetch (fetchMem_of_loaded ht.loadL (hpc ▸ hfL) hdL) (by intro h; cases h) hst
    have hz : ∀ k < 8, ¬ Z (l.regs.read 23#5 + l.regs.read 9#5 + BitVec.ofNat 64 k) :=
      ht.avoidsZ l (.refl _) _ (by simp [tailDataAddr, hpc])
    have hrdL : l.mem.canRead (l.regs.read 23#5 + l.regs.read 9#5) 8 = true :=
      canRead_of_ldr64_reg_running (by decide) (by decide) (hinv ▸ hlive')
    have h23 := ht.r20to30 23#5 (by decide); have h9 := ht.r9Eq (by simp [hpc]); have h10 := ht.r10Eq (by simp [hpc])
    have hrdR : r.mem.canRead (r.regs.read 23#5 + r.regs.read 9#5) 8 = true := by
      rw [← h23, ← h9, ← permEqZ_canRead ht.permEq hz]; exact hrdL
    have hvEq : l.mem.read64 (l.regs.read 23#5 + l.regs.read 9#5) = r.mem.read64 (r.regs.read 23#5 + r.regs.read 9#5) := by
      rw [← h23, ← h9]; exact ht.memZ.read64 hz
    rw [exec_ldr64_reg l (by decide) (by decide) (by decide) hrdL] at hinv
    have stR := hwStep_of_fetch (s := r) ht.liveR (fetchMem_of_loaded ht.loadRH ((ht.pcEq ▸ hpc) ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_ldr64_reg r (by decide) (by decide) (by decide) hrdR] at stR
    refine ⟨_, stR, ?_⟩; subst hinv
    exact {
      pcEq := by simp [State.advancePC, ht.pcEq], pcIn := by simp [State.advancePC, hpc]
      liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
      loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
      r2Eq := by simp [setR, read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 11#5), ht.r2Eq]
      r8Eq := by simp [setR, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 11#5), ht.r8Eq]
      r9Eq := fun _ => by simp [setR, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 11#5), h9]
      r10Eq := fun _ => by simp [setR, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 11#5), h10]
      r11Eq := fun _ => by simp [setR, hvEq]
      r12Eq := fun h => by simp [State.advancePC, hpc] at h
      r13Eq := by simp [setR, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 11#5), ht.r13Eq]
      r19Eq := by simp [setR, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 11#5), ht.r19Eq]
      r20to30 := fun j hj => by
        have hne : j ≠ 11#5 := by intro h; subst h; simp at hj
        simp [setR, read_write_ne _ hne, ht.r20to30 j hj]
      psEq := fun h => by simp [State.advancePC, hpc] at h
      d0Eq := fun h => by simp [State.advancePC, hpc] at h
      d1Eq := fun h => by simp [State.advancePC, hpc] at h
      d2Eq := fun h => by simp [State.advancePC, hpc] at h
      d3Eq := fun h => by simp [State.advancePC, hpc] at h }
  -- 0x19ef498: ldr d0, [x10, x9]
  · obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dec_L498
    obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp (dec_H_tail (by rw [← hpc]; exact hin.1) (by decide) dec_L498)
    have hinv := hwStep_inv_fetch (fetchMem_of_loaded ht.loadL (hpc ▸ hfL) hdL) (by intro h; cases h) hst
    have hz : ∀ k < 8, ¬ Z (l.regs.read 10#5 + l.regs.read 9#5 + BitVec.ofNat 64 k) :=
      ht.avoidsZ l (.refl _) _ (by simp [tailDataAddr, hpc])
    have hrdL : l.mem.canRead (l.regs.read 10#5 + l.regs.read 9#5) 8 = true :=
      by simpa using canRead_of_ldrD_reg_running (sh := 0) (by decide) (by decide) (hinv ▸ hlive')
    have h9 := ht.r9Eq (by simp [hpc]); have h10 := ht.r10Eq (by simp [hpc]); have h11 := ht.r11Eq (by simp [hpc])
    have hrdR : r.mem.canRead (r.regs.read 10#5 + r.regs.read 9#5) 8 = true := by
      rw [← h10, ← h9, ← permEqZ_canRead ht.permEq hz]; exact hrdL
    have hvEq : l.mem.read64 (l.regs.read 10#5 + l.regs.read 9#5) = r.mem.read64 (r.regs.read 10#5 + r.regs.read 9#5) := by
      rw [← h10, ← h9]; exact ht.memZ.read64 hz
    rw [exec_ldr_d_reg l 0#5 (by decide) (by decide) hrdL] at hinv
    have stR := hwStep_of_fetch (s := r) ht.liveR (fetchMem_of_loaded ht.loadRH ((ht.pcEq ▸ hpc) ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_ldr_d_reg r 0#5 (by decide) (by decide) hrdR] at stR
    refine ⟨_, stR, ?_⟩; subst hinv
    exact {
      pcEq := by simp [State.advancePC, ht.pcEq], pcIn := by simp [State.advancePC, hpc]
      liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
      loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
      r2Eq := ht.r2Eq, r8Eq := ht.r8Eq, r9Eq := fun _ => h9, r10Eq := fun _ => h10, r11Eq := fun _ => h11
      r12Eq := fun h => by simp [State.advancePC, hpc] at h
      r13Eq := ht.r13Eq, r19Eq := ht.r19Eq, r20to30 := ht.r20to30
      psEq := fun h => by simp [State.advancePC, hpc] at h
      d0Eq := fun _ => by simp [hvEq]
      d1Eq := fun h => by simp [State.advancePC, hpc] at h
      d2Eq := fun h => by simp [State.advancePC, hpc] at h
      d3Eq := fun h => by simp [State.advancePC, hpc] at h }
  -- 0x19ef49c: ldr d1, [x28, x9]
  · obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dec_L49c
    obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp (dec_H_tail (by rw [← hpc]; exact hin.1) (by decide) dec_L49c)
    have hinv := hwStep_inv_fetch (fetchMem_of_loaded ht.loadL (hpc ▸ hfL) hdL) (by intro h; cases h) hst
    have hz : ∀ k < 8, ¬ Z (l.regs.read 28#5 + l.regs.read 9#5 + BitVec.ofNat 64 k) :=
      ht.avoidsZ l (.refl _) _ (by simp [tailDataAddr, hpc])
    have hrdL : l.mem.canRead (l.regs.read 28#5 + l.regs.read 9#5) 8 = true :=
      by simpa using canRead_of_ldrD_reg_running (sh := 0) (by decide) (by decide) (hinv ▸ hlive')
    have h28 := ht.r20to30 28#5 (by decide); have h9 := ht.r9Eq (by simp [hpc])
    have h10 := ht.r10Eq (by simp [hpc]); have h11 := ht.r11Eq (by simp [hpc]); have hd0 := ht.d0Eq (by simp [hpc])
    have hrdR : r.mem.canRead (r.regs.read 28#5 + r.regs.read 9#5) 8 = true := by
      rw [← h28, ← h9, ← permEqZ_canRead ht.permEq hz]; exact hrdL
    have hvEq : l.mem.read64 (l.regs.read 28#5 + l.regs.read 9#5) = r.mem.read64 (r.regs.read 28#5 + r.regs.read 9#5) := by
      rw [← h28, ← h9]; exact ht.memZ.read64 hz
    rw [exec_ldr_d_reg l 1#5 (by decide) (by decide) hrdL] at hinv
    have stR := hwStep_of_fetch (s := r) ht.liveR (fetchMem_of_loaded ht.loadRH ((ht.pcEq ▸ hpc) ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_ldr_d_reg r 1#5 (by decide) (by decide) hrdR] at stR
    refine ⟨_, stR, ?_⟩; subst hinv
    exact {
      pcEq := by simp [State.advancePC, ht.pcEq], pcIn := by simp [State.advancePC, hpc]
      liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
      loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
      r2Eq := ht.r2Eq, r8Eq := ht.r8Eq, r9Eq := fun _ => h9, r10Eq := fun _ => h10, r11Eq := fun _ => h11
      r12Eq := fun h => by simp [State.advancePC, hpc] at h
      r13Eq := ht.r13Eq, r19Eq := ht.r19Eq, r20to30 := ht.r20to30
      psEq := fun h => by simp [State.advancePC, hpc] at h
      d0Eq := fun _ => by simp [readVReg64_setD_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), hd0]
      d1Eq := fun _ => by simp [hvEq]
      d2Eq := fun h => by simp [State.advancePC, hpc] at h
      d3Eq := fun h => by simp [State.advancePC, hpc] at h }
  -- 0x19ef4a0: ldr x12, [x25, x9]
  · obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dec_L4a0
    obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp (dec_H_tail (by rw [← hpc]; exact hin.1) (by decide) dec_L4a0)
    have hinv := hwStep_inv_fetch (fetchMem_of_loaded ht.loadL (hpc ▸ hfL) hdL) (by intro h; cases h) hst
    have hz : ∀ k < 8, ¬ Z (l.regs.read 25#5 + l.regs.read 9#5 + BitVec.ofNat 64 k) :=
      ht.avoidsZ l (.refl _) _ (by simp [tailDataAddr, hpc])
    have hrdL : l.mem.canRead (l.regs.read 25#5 + l.regs.read 9#5) 8 = true :=
      canRead_of_ldr64_reg_running (by decide) (by decide) (hinv ▸ hlive')
    have h25 := ht.r20to30 25#5 (by decide); have h9 := ht.r9Eq (by simp [hpc])
    have h10 := ht.r10Eq (by simp [hpc]); have h11 := ht.r11Eq (by simp [hpc])
    have hd0 := ht.d0Eq (by simp [hpc]); have hd1 := ht.d1Eq (by simp [hpc])
    have hrdR : r.mem.canRead (r.regs.read 25#5 + r.regs.read 9#5) 8 = true := by
      rw [← h25, ← h9, ← permEqZ_canRead ht.permEq hz]; exact hrdL
    have hvEq : l.mem.read64 (l.regs.read 25#5 + l.regs.read 9#5) = r.mem.read64 (r.regs.read 25#5 + r.regs.read 9#5) := by
      rw [← h25, ← h9]; exact ht.memZ.read64 hz
    rw [exec_ldr64_reg l (by decide) (by decide) (by decide) hrdL] at hinv
    have stR := hwStep_of_fetch (s := r) ht.liveR (fetchMem_of_loaded ht.loadRH ((ht.pcEq ▸ hpc) ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_ldr64_reg r (by decide) (by decide) (by decide) hrdR] at stR
    refine ⟨_, stR, ?_⟩; subst hinv
    exact {
      pcEq := by simp [State.advancePC, ht.pcEq], pcIn := by simp [State.advancePC, hpc]
      liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
      loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
      r2Eq := by simp [setR, read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 12#5), ht.r2Eq]
      r8Eq := by simp [setR, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 12#5), ht.r8Eq]
      r9Eq := fun _ => by simp [setR, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 12#5), h9]
      r10Eq := fun _ => by simp [setR, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 12#5), h10]
      r11Eq := fun _ => by simp [setR, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 12#5), h11]
      r12Eq := fun _ => by simp [setR, hvEq]
      r13Eq := by simp [setR, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 12#5), ht.r13Eq]
      r19Eq := by simp [setR, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 12#5), ht.r19Eq]
      r20to30 := fun j hj => by
        have hne : j ≠ 12#5 := by intro h; subst h; simp at hj
        simp [setR, read_write_ne _ hne, ht.r20to30 j hj]
      psEq := fun h => by simp [State.advancePC, hpc] at h
      d0Eq := fun _ => hd0, d1Eq := fun _ => hd1
      d2Eq := fun h => by simp [State.advancePC, hpc] at h
      d3Eq := fun h => by simp [State.advancePC, hpc] at h }
  -- 0x19ef4a4: ldr d2, [x10, x11, lsl #3]
  · obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dec_L4a4
    obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp (dec_H_tail (by rw [← hpc]; exact hin.1) (by decide) dec_L4a4)
    have hinv := hwStep_inv_fetch (fetchMem_of_loaded ht.loadL (hpc ▸ hfL) hdL) (by intro h; cases h) hst
    have hz : ∀ k < 8, ¬ Z (l.regs.read 10#5 + (l.regs.read 11#5 <<< 3) + BitVec.ofNat 64 k) :=
      ht.avoidsZ l (.refl _) _ (by simp [tailDataAddr, hpc])
    have hrdL : l.mem.canRead (l.regs.read 10#5 + (l.regs.read 11#5 <<< 3)) 8 = true :=
      canRead_of_ldrD_reg_running (sh := 3) (by decide) (by decide) (hinv ▸ hlive')
    have h9 := ht.r9Eq (by simp [hpc]); have h10 := ht.r10Eq (by simp [hpc])
    have h11 := ht.r11Eq (by simp [hpc]); have h12 := ht.r12Eq (by simp [hpc])
    have hd0 := ht.d0Eq (by simp [hpc]); have hd1 := ht.d1Eq (by simp [hpc])
    have hrdR : r.mem.canRead (r.regs.read 10#5 + (r.regs.read 11#5 <<< 3)) 8 = true := by
      rw [← h10, ← h11, ← permEqZ_canRead ht.permEq hz]; exact hrdL
    have hvEq : l.mem.read64 (l.regs.read 10#5 + (l.regs.read 11#5 <<< 3)) =
        r.mem.read64 (r.regs.read 10#5 + (r.regs.read 11#5 <<< 3)) := by
      rw [← h10, ← h11]; exact ht.memZ.read64 hz
    rw [exec_ldr_d_reg_lsl3 l 2#5 (by decide) (by decide) hrdL] at hinv
    have stR := hwStep_of_fetch (s := r) ht.liveR (fetchMem_of_loaded ht.loadRH ((ht.pcEq ▸ hpc) ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_ldr_d_reg_lsl3 r 2#5 (by decide) (by decide) hrdR] at stR
    refine ⟨_, stR, ?_⟩; subst hinv
    exact {
      pcEq := by simp [State.advancePC, ht.pcEq], pcIn := by simp [State.advancePC, hpc]
      liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
      loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
      r2Eq := ht.r2Eq, r8Eq := ht.r8Eq, r9Eq := fun _ => h9, r10Eq := fun _ => h10
      r11Eq := fun h => by simp [State.advancePC, hpc] at h
      r12Eq := fun _ => h12, r13Eq := ht.r13Eq, r19Eq := ht.r19Eq, r20to30 := ht.r20to30
      psEq := fun h => by simp [State.advancePC, hpc] at h
      d0Eq := fun _ => by simp [readVReg64_setD_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5), hd0]
      d1Eq := fun _ => by simp [readVReg64_setD_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5), hd1]
      d2Eq := fun _ => by simp [hvEq]
      d3Eq := fun h => by simp [State.advancePC, hpc] at h }
  -- 0x19ef4a8: ldr d3, [x27, x9]
  · obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dec_L4a8
    obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp (dec_H_tail (by rw [← hpc]; exact hin.1) (by decide) dec_L4a8)
    have hinv := hwStep_inv_fetch (fetchMem_of_loaded ht.loadL (hpc ▸ hfL) hdL) (by intro h; cases h) hst
    have hz : ∀ k < 8, ¬ Z (l.regs.read 27#5 + l.regs.read 9#5 + BitVec.ofNat 64 k) :=
      ht.avoidsZ l (.refl _) _ (by simp [tailDataAddr, hpc])
    have hrdL : l.mem.canRead (l.regs.read 27#5 + l.regs.read 9#5) 8 = true :=
      by simpa using canRead_of_ldrD_reg_running (sh := 0) (by decide) (by decide) (hinv ▸ hlive')
    have h27 := ht.r20to30 27#5 (by decide); have h9 := ht.r9Eq (by simp [hpc])
    have h10 := ht.r10Eq (by simp [hpc]); have h12 := ht.r12Eq (by simp [hpc])
    have hd0 := ht.d0Eq (by simp [hpc]); have hd1 := ht.d1Eq (by simp [hpc]); have hd2 := ht.d2Eq (by simp [hpc])
    have hrdR : r.mem.canRead (r.regs.read 27#5 + r.regs.read 9#5) 8 = true := by
      rw [← h27, ← h9, ← permEqZ_canRead ht.permEq hz]; exact hrdL
    have hvEq : l.mem.read64 (l.regs.read 27#5 + l.regs.read 9#5) = r.mem.read64 (r.regs.read 27#5 + r.regs.read 9#5) := by
      rw [← h27, ← h9]; exact ht.memZ.read64 hz
    rw [exec_ldr_d_reg l 3#5 (by decide) (by decide) hrdL] at hinv
    have stR := hwStep_of_fetch (s := r) ht.liveR (fetchMem_of_loaded ht.loadRH ((ht.pcEq ▸ hpc) ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_ldr_d_reg r 3#5 (by decide) (by decide) hrdR] at stR
    refine ⟨_, stR, ?_⟩; subst hinv
    exact {
      pcEq := by simp [State.advancePC, ht.pcEq], pcIn := by simp [State.advancePC, hpc]
      liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
      loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
      r2Eq := ht.r2Eq, r8Eq := ht.r8Eq, r9Eq := fun _ => h9, r10Eq := fun _ => h10
      r11Eq := fun h => by simp [State.advancePC, hpc] at h
      r12Eq := fun _ => h12, r13Eq := ht.r13Eq, r19Eq := ht.r19Eq, r20to30 := ht.r20to30
      psEq := fun h => by simp [State.advancePC, hpc] at h
      d0Eq := fun _ => by simp [readVReg64_setD_ne _ (by decide : (0#5 : BitVec 5) ≠ 3#5), hd0]
      d1Eq := fun _ => by simp [readVReg64_setD_ne _ (by decide : (1#5 : BitVec 5) ≠ 3#5), hd1]
      d2Eq := fun _ => by simp [readVReg64_setD_ne _ (by decide : (2#5 : BitVec 5) ≠ 3#5), hd2]
      d3Eq := fun _ => by simp [hvEq] }
  -- 0x19ef4ac: fmul d0, d0, d1
  · obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dec_L4ac
    obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp (dec_H_tail (by rw [← hpc]; exact hin.1) (by decide) dec_L4ac)
    have hinv := hwStep_inv_fetch (fetchMem_of_loaded ht.loadL (hpc ▸ hfL) hdL) (by intro h; cases h) hst
    rw [exec_fmul64 l 0#5 0#5 1#5] at hinv
    have stR := hwStep_of_fetch (s := r) ht.liveR (fetchMem_of_loaded ht.loadRH ((ht.pcEq ▸ hpc) ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_fmul64 r 0#5 0#5 1#5] at stR
    refine ⟨_, stR, ?_⟩; subst hinv
    have h9 := ht.r9Eq (by simp [hpc]); have h10 := ht.r10Eq (by simp [hpc]); have h12 := ht.r12Eq (by simp [hpc])
    have hd0 := ht.d0Eq (by simp [hpc]); have hd1 := ht.d1Eq (by simp [hpc])
    have hd2 := ht.d2Eq (by simp [hpc]); have hd3 := ht.d3Eq (by simp [hpc])
    exact {
      pcEq := by simp [State.advancePC, ht.pcEq], pcIn := by simp [State.advancePC, hpc]
      liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
      loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
      r2Eq := ht.r2Eq, r8Eq := ht.r8Eq, r9Eq := fun _ => h9, r10Eq := fun _ => h10
      r11Eq := fun h => by simp [State.advancePC, hpc] at h
      r12Eq := fun _ => h12, r13Eq := ht.r13Eq, r19Eq := ht.r19Eq, r20to30 := ht.r20to30
      psEq := fun h => by simp [State.advancePC, hpc] at h
      d0Eq := fun _ => by simp [hd0, hd1]
      d1Eq := fun h => by simp [State.advancePC, hpc] at h
      d2Eq := fun _ => by simp [readVReg64_setD_ne _ (by decide : (2#5 : BitVec 5) ≠ 0#5), hd2]
      d3Eq := fun _ => by simp [readVReg64_setD_ne _ (by decide : (3#5 : BitVec 5) ≠ 0#5), hd3] }
  -- 0x19ef4b0: ldr d1, [x10, x12, lsl #3]
  · obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dec_L4b0
    obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp (dec_H_tail (by rw [← hpc]; exact hin.1) (by decide) dec_L4b0)
    have hinv := hwStep_inv_fetch (fetchMem_of_loaded ht.loadL (hpc ▸ hfL) hdL) (by intro h; cases h) hst
    have hz : ∀ k < 8, ¬ Z (l.regs.read 10#5 + (l.regs.read 12#5 <<< 3) + BitVec.ofNat 64 k) :=
      ht.avoidsZ l (.refl _) _ (by simp [tailDataAddr, hpc])
    have hrdL : l.mem.canRead (l.regs.read 10#5 + (l.regs.read 12#5 <<< 3)) 8 = true :=
      canRead_of_ldrD_reg_running (sh := 3) (by decide) (by decide) (hinv ▸ hlive')
    have h9 := ht.r9Eq (by simp [hpc]); have h10 := ht.r10Eq (by simp [hpc]); have h12 := ht.r12Eq (by simp [hpc])
    have hd0 := ht.d0Eq (by simp [hpc]); have hd2 := ht.d2Eq (by simp [hpc]); have hd3 := ht.d3Eq (by simp [hpc])
    have hrdR : r.mem.canRead (r.regs.read 10#5 + (r.regs.read 12#5 <<< 3)) 8 = true := by
      rw [← h10, ← h12, ← permEqZ_canRead ht.permEq hz]; exact hrdL
    have hvEq : l.mem.read64 (l.regs.read 10#5 + (l.regs.read 12#5 <<< 3)) =
        r.mem.read64 (r.regs.read 10#5 + (r.regs.read 12#5 <<< 3)) := by
      rw [← h10, ← h12]; exact ht.memZ.read64 hz
    rw [exec_ldr_d_reg_lsl3 l 1#5 (by decide) (by decide) hrdL] at hinv
    have stR := hwStep_of_fetch (s := r) ht.liveR (fetchMem_of_loaded ht.loadRH ((ht.pcEq ▸ hpc) ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_ldr_d_reg_lsl3 r 1#5 (by decide) (by decide) hrdR] at stR
    refine ⟨_, stR, ?_⟩; subst hinv
    exact {
      pcEq := by simp [State.advancePC, ht.pcEq], pcIn := by simp [State.advancePC, hpc]
      liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
      loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
      r2Eq := ht.r2Eq, r8Eq := ht.r8Eq, r9Eq := fun _ => h9
      r10Eq := fun h => by simp [State.advancePC, hpc] at h
      r11Eq := fun h => by simp [State.advancePC, hpc] at h
      r12Eq := fun h => by simp [State.advancePC, hpc] at h
      r13Eq := ht.r13Eq, r19Eq := ht.r19Eq, r20to30 := ht.r20to30
      psEq := fun h => by simp [State.advancePC, hpc] at h
      d0Eq := fun _ => by simp [readVReg64_setD_ne _ (by decide : (0#5 : BitVec 5) ≠ 1#5), hd0]
      d1Eq := fun _ => by simp [hvEq]
      d2Eq := fun _ => by simp [readVReg64_setD_ne _ (by decide : (2#5 : BitVec 5) ≠ 1#5), hd2]
      d3Eq := fun _ => by simp [readVReg64_setD_ne _ (by decide : (3#5 : BitVec 5) ≠ 1#5), hd3] }
  -- 0x19ef4b4: fmadd d0, d2, d3, d0
  · obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dec_L4b4
    obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp (dec_H_tail (by rw [← hpc]; exact hin.1) (by decide) dec_L4b4)
    have hinv := hwStep_inv_fetch (fetchMem_of_loaded ht.loadL (hpc ▸ hfL) hdL) (by intro h; cases h) hst
    rw [exec_fmadd64 l 0#5 2#5 3#5 0#5] at hinv
    have stR := hwStep_of_fetch (s := r) ht.liveR (fetchMem_of_loaded ht.loadRH ((ht.pcEq ▸ hpc) ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_fmadd64 r 0#5 2#5 3#5 0#5] at stR
    refine ⟨_, stR, ?_⟩; subst hinv
    have h9 := ht.r9Eq (by simp [hpc])
    have hd0 := ht.d0Eq (by simp [hpc]); have hd1 := ht.d1Eq (by simp [hpc])
    have hd2 := ht.d2Eq (by simp [hpc]); have hd3 := ht.d3Eq (by simp [hpc])
    exact {
      pcEq := by simp [State.advancePC, ht.pcEq], pcIn := by simp [State.advancePC, hpc]
      liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
      loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
      r2Eq := ht.r2Eq, r8Eq := ht.r8Eq, r9Eq := fun _ => h9
      r10Eq := fun h => by simp [State.advancePC, hpc] at h
      r11Eq := fun h => by simp [State.advancePC, hpc] at h
      r12Eq := fun h => by simp [State.advancePC, hpc] at h
      r13Eq := ht.r13Eq, r19Eq := ht.r19Eq, r20to30 := ht.r20to30
      psEq := fun h => by simp [State.advancePC, hpc] at h
      d0Eq := fun _ => by simp [hd0, hd2, hd3]
      d1Eq := fun _ => by simp [readVReg64_setD_ne _ (by decide : (1#5 : BitVec 5) ≠ 0#5), hd1]
      d2Eq := fun h => by simp [State.advancePC, hpc] at h
      d3Eq := fun h => by simp [State.advancePC, hpc] at h }
  -- 0x19ef4b8: ldr d2, [x24, x9]
  · obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dec_L4b8
    obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp (dec_H_tail (by rw [← hpc]; exact hin.1) (by decide) dec_L4b8)
    have hinv := hwStep_inv_fetch (fetchMem_of_loaded ht.loadL (hpc ▸ hfL) hdL) (by intro h; cases h) hst
    have hz : ∀ k < 8, ¬ Z (l.regs.read 24#5 + l.regs.read 9#5 + BitVec.ofNat 64 k) :=
      ht.avoidsZ l (.refl _) _ (by simp [tailDataAddr, hpc])
    have hrdL : l.mem.canRead (l.regs.read 24#5 + l.regs.read 9#5) 8 = true :=
      by simpa using canRead_of_ldrD_reg_running (sh := 0) (by decide) (by decide) (hinv ▸ hlive')
    have h24 := ht.r20to30 24#5 (by decide); have h9 := ht.r9Eq (by simp [hpc])
    have hd0 := ht.d0Eq (by simp [hpc]); have hd1 := ht.d1Eq (by simp [hpc])
    have hrdR : r.mem.canRead (r.regs.read 24#5 + r.regs.read 9#5) 8 = true := by
      rw [← h24, ← h9, ← permEqZ_canRead ht.permEq hz]; exact hrdL
    have hvEq : l.mem.read64 (l.regs.read 24#5 + l.regs.read 9#5) = r.mem.read64 (r.regs.read 24#5 + r.regs.read 9#5) := by
      rw [← h24, ← h9]; exact ht.memZ.read64 hz
    rw [exec_ldr_d_reg l 2#5 (by decide) (by decide) hrdL] at hinv
    have stR := hwStep_of_fetch (s := r) ht.liveR (fetchMem_of_loaded ht.loadRH ((ht.pcEq ▸ hpc) ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_ldr_d_reg r 2#5 (by decide) (by decide) hrdR] at stR
    refine ⟨_, stR, ?_⟩; subst hinv
    exact {
      pcEq := by simp [State.advancePC, ht.pcEq], pcIn := by simp [State.advancePC, hpc]
      liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
      loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
      r2Eq := ht.r2Eq, r8Eq := ht.r8Eq, r9Eq := fun _ => h9
      r10Eq := fun h => by simp [State.advancePC, hpc] at h
      r11Eq := fun h => by simp [State.advancePC, hpc] at h
      r12Eq := fun h => by simp [State.advancePC, hpc] at h
      r13Eq := ht.r13Eq, r19Eq := ht.r19Eq, r20to30 := ht.r20to30
      psEq := fun h => by simp [State.advancePC, hpc] at h
      d0Eq := fun _ => by simp [readVReg64_setD_ne _ (by decide : (0#5 : BitVec 5) ≠ 2#5), hd0]
      d1Eq := fun _ => by simp [readVReg64_setD_ne _ (by decide : (1#5 : BitVec 5) ≠ 2#5), hd1]
      d2Eq := fun _ => by simp [hvEq]
      d3Eq := fun h => by simp [State.advancePC, hpc] at h }
  -- 0x19ef4bc: fmadd d0, d1, d2, d0
  · obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dec_L4bc
    obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp (dec_H_tail (by rw [← hpc]; exact hin.1) (by decide) dec_L4bc)
    have hinv := hwStep_inv_fetch (fetchMem_of_loaded ht.loadL (hpc ▸ hfL) hdL) (by intro h; cases h) hst
    rw [exec_fmadd64 l 0#5 1#5 2#5 0#5] at hinv
    have stR := hwStep_of_fetch (s := r) ht.liveR (fetchMem_of_loaded ht.loadRH ((ht.pcEq ▸ hpc) ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_fmadd64 r 0#5 1#5 2#5 0#5] at stR
    refine ⟨_, stR, ?_⟩; subst hinv
    have h9 := ht.r9Eq (by simp [hpc])
    have hd0 := ht.d0Eq (by simp [hpc]); have hd1 := ht.d1Eq (by simp [hpc]); have hd2 := ht.d2Eq (by simp [hpc])
    exact {
      pcEq := by simp [State.advancePC, ht.pcEq], pcIn := by simp [State.advancePC, hpc]
      liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
      loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
      r2Eq := ht.r2Eq, r8Eq := ht.r8Eq, r9Eq := fun _ => h9
      r10Eq := fun h => by simp [State.advancePC, hpc] at h
      r11Eq := fun h => by simp [State.advancePC, hpc] at h
      r12Eq := fun h => by simp [State.advancePC, hpc] at h
      r13Eq := ht.r13Eq, r19Eq := ht.r19Eq, r20to30 := ht.r20to30
      psEq := fun h => by simp [State.advancePC, hpc] at h
      d0Eq := fun _ => by simp [hd0, hd1, hd2]
      d1Eq := fun h => by simp [State.advancePC, hpc] at h
      d2Eq := fun h => by simp [State.advancePC, hpc] at h
      d3Eq := fun h => by simp [State.advancePC, hpc] at h }
  -- 0x19ef4c0: str d0, [x22, x9]
  · obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dec_L4c0
    obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp (dec_H_tail (by rw [← hpc]; exact hin.1) (by decide) dec_L4c0)
    have hinv := hwStep_inv_fetch (fetchMem_of_loaded ht.loadL (hpc ▸ hfL) hdL) (by intro h; cases h) hst
    have hz : ∀ k < 8, ¬ Z (l.regs.read 22#5 + l.regs.read 9#5 + BitVec.ofNat 64 k) :=
      ht.avoidsZ l (.refl _) _ (by simp [tailDataAddr, hpc])
    have hwrL : l.mem.canWrite (l.regs.read 22#5 + l.regs.read 9#5) 8 = true :=
      canWrite_of_strD_reg_running (by decide) (by decide) (hinv ▸ hlive')
    have h22 := ht.r20to30 22#5 (by decide); have h9 := ht.r9Eq (by simp [hpc]); have hd0 := ht.d0Eq (by simp [hpc])
    have hwrR : r.mem.canWrite (r.regs.read 22#5 + r.regs.read 9#5) 8 = true := by
      rw [← h22, ← h9, ← permEqZ_canWrite ht.permEq hz]; exact hwrL
    rw [exec_str_d_reg l 0#5 (by decide) (by decide) hwrL] at hinv
    have stR := hwStep_of_fetch (s := r) ht.liveR (fetchMem_of_loaded ht.loadRH ((ht.pcEq ▸ hpc) ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_str_d_reg r 0#5 (by decide) (by decide) hwrR] at stR
    refine ⟨_, stR, ?_⟩; subst hinv
    exact {
      pcEq := by simp [State.advancePC, ht.pcEq], pcIn := by simp [State.advancePC, hpc]
      liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq
      memZ := by simp [State.advancePC, State.setMem, ← h22, ← h9, ← hd0]; exact ht.memZ.write64 _ _
      permEq := by simp [State.advancePC, State.setMem, ← h22, ← h9, ← hd0]; exact permEqZ_write64 ht.permEq _ _
      loadL := loadedA_write64 ht.loadL hwrL
      loadRH := loadedA_write64 ht.loadRH hwrR
      avoidsZ := hav'
      r2Eq := ht.r2Eq, r8Eq := ht.r8Eq
      r9Eq := fun h => by simp [State.advancePC, hpc] at h
      r10Eq := fun h => by simp [State.advancePC, hpc] at h
      r11Eq := fun h => by simp [State.advancePC, hpc] at h
      r12Eq := fun h => by simp [State.advancePC, hpc] at h
      r13Eq := ht.r13Eq, r19Eq := ht.r19Eq, r20to30 := ht.r20to30
      psEq := fun h => by simp [State.advancePC, hpc] at h
      d0Eq := fun h => by simp [State.advancePC, hpc] at h
      d1Eq := fun h => by simp [State.advancePC, hpc] at h
      d2Eq := fun h => by simp [State.advancePC, hpc] at h
      d3Eq := fun h => by simp [State.advancePC, hpc] at h }
  -- 0x19ef4c4: ldr x19, [x21, #80]
  · obtain ⟨_, hfL, hdL⟩ := Option.bind_eq_some_iff.mp dec_L4c4
    obtain ⟨_, hfR, hdR⟩ := Option.bind_eq_some_iff.mp (dec_H_tail (by rw [← hpc]; exact hin.1) (by decide) dec_L4c4)
    have hinv := hwStep_inv_fetch (fetchMem_of_loaded ht.loadL (hpc ▸ hfL) hdL) (by intro h; cases h) hst
    have hz : ∀ k < 8, ¬ Z (l.regs.read 21#5 + 80#64 + BitVec.ofNat 64 k) :=
      ht.avoidsZ l (.refl _) _ (by simp [tailDataAddr, hpc])
    have hrdL : l.mem.canRead (l.regs.read 21#5 + 80#64) 8 = true :=
      canRead_of_ldr64_off_running (by decide) (hinv ▸ hlive')
    have h21 := ht.r20to30 21#5 (by decide)
    have hrdR : r.mem.canRead (r.regs.read 21#5 + 80#64) 8 = true := by
      rw [← h21, ← permEqZ_canRead ht.permEq hz]; exact hrdL
    have hvEq : l.mem.read64 (l.regs.read 21#5 + 80#64) = r.mem.read64 (r.regs.read 21#5 + 80#64) := by
      rw [← h21]; exact ht.memZ.read64 hz
    rw [exec_ldr64_off l (by decide) (by decide) 80#64 hrdL] at hinv
    have stR := hwStep_of_fetch (s := r) ht.liveR (fetchMem_of_loaded ht.loadRH ((ht.pcEq ▸ hpc) ▸ hfR) hdR) (by intro h; cases h)
    rw [exec_ldr64_off r (by decide) (by decide) 80#64 hrdR] at stR
    refine ⟨_, stR, ?_⟩; subst hinv
    exact {
      pcEq := by simp [State.advancePC, ht.pcEq], pcIn := by simp [State.advancePC, hpc]
      liveL := ht.liveL, liveR := ht.liveR, spEq := ht.spEq, memZ := ht.memZ, permEq := ht.permEq
      loadL := ht.loadL, loadRH := ht.loadRH, avoidsZ := hav'
      r2Eq := by simp [setR, read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 19#5), ht.r2Eq]
      r8Eq := by simp [setR, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 19#5), ht.r8Eq]
      r9Eq := fun h => by simp [State.advancePC, hpc] at h
      r10Eq := fun h => by simp [State.advancePC, hpc] at h
      r11Eq := fun h => by simp [State.advancePC, hpc] at h
      r12Eq := fun h => by simp [State.advancePC, hpc] at h
      r13Eq := by simp [setR, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 19#5), ht.r13Eq]
      r19Eq := by simp [setR, hvEq]
      r20to30 := fun j hj => by
        have hne : j ≠ 19#5 := by intro h; subst h; simp at hj
        simp [setR, read_write_ne _ hne, ht.r20to30 j hj]
      psEq := fun h => by simp [State.advancePC, hpc] at h
      d0Eq := fun h => by simp [State.advancePC, hpc] at h
      d1Eq := fun h => by simp [State.advancePC, hpc] at h
      d2Eq := fun h => by simp [State.advancePC, hpc] at h
      d3Eq := fun h => by simp [State.advancePC, hpc] at h }
  -- 0x19ef4c8: cbnz x19, 0x19ef470
  · exact tail_lockstep_4c8 ht hin hst hpc
  -- 3 Exit PCs contradict `hin.1 : DL.mem l.pc`
  · have h1 := hin.1; rw [hpc] at h1; exact absurd h1 (by decide)
  · have h1 := hin.1; rw [hpc] at h1; exact absurd h1 (by decide)
  · have h1 := hin.1; rw [hpc] at h1; exact absurd h1 (by decide)

/-- Helper: if `l` reaches a finished state `f` with `f.status = .Running`, every intermediate
    state along a `Core.Run HwS (InD DL) l f` is `.Running` (since non-Running states stop immediately). -/
private theorem run_next_running {D : Dom} {s' f : State}
    (hr : Core.Run HwS (InD D) s' f) (hf : f.status = .Running) : s'.status = .Running := by
  cases hr with
  | done _ => exact hf
  | step hin _ _ => exact hin.2

/-- **Universal Lockstep Fallback Theorem**:
    From any `TailRel Z l r`, ANY normal/assertion-terminating run `Core.Run HwS (InD DL) l f`
    (`f.status = .Running`) is matched step-for-step by `r` in `DR`, ending in `ExitObs Z f g`! -/
theorem match_tail_lockstep {Z : Word → Prop} {l r f : State}
    (ht : TailRel Z l r) (runL : Core.Run HwS (InD DL) l f) (hrunF : f.status = .Running) :
    ∃ g, Core.Run HwS (InD DR) r g ∧ ExitObs Z f g := by
  induction runL generalizing r with
  | done hnot =>
    have houtR : ¬ InD DR r := by
      intro hR
      rcases ht.pcIn with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc |
        hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc |
        hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
      all_goals first
        | exact hnot ⟨memDL_of _ hpc (by decide), ht.liveL⟩
        | (have h1 := hR.1; rw [← ht.pcEq, hpc] at h1; exact absurd h1 (by decide))
    refine ⟨r, .done houtR, ?_⟩
    rcases ht.pcIn with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc |
      hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc |
      hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
    all_goals first
      | exact absurd ⟨memDL_of _ hpc (by decide), ht.liveL⟩ hnot
      | (left; refine ⟨hpc, ht.pcEq.symm.trans hpc, ht.liveL, ht.liveR, ht.spEq, ht.memZ, fun j hj _ => ?_⟩
         by_cases h19 : j = 19#5
         · subst h19; exact ht.r19Eq
         · exact ht.r20to30 j (by have : j.toNat ≠ 19 := fun h => h19 (BitVec.eq_of_toNat_eq (by simpa using h)); omega))
      | (right; refine ⟨by simp [hpc], ht.pcEq.symm, ht.liveL, ht.liveR, ht.spEq, ht.memZ, ht.r2Eq, ht.r13Eq, fun j hj => ?_⟩
         by_cases h19 : j = 19#5
         · subst h19; exact ht.r19Eq
         · exact ht.r20to30 j (by have : j.toNat ≠ 19 := fun h => h19 (BitVec.eq_of_toNat_eq (by simpa using h)); omega))
  | step hin hst rest ih =>
    have hlive' := run_next_running rest hrunF
    obtain ⟨r', stR, ht'⟩ := tail_lockstep_one ht hin hst hlive'
    obtain ⟨g, runR', hobs⟩ := ih ht' hrunF
    exact ⟨g, .step ⟨ht.pcEq ▸ memDR_of_DL hin.1, ht.liveR⟩ stR runR', hobs⟩

/-! ## 5. Fast-Path Original Scalar Loop & 2-Way NEON Vector Loop on `HwS` -/

/-- One scalar iteration of `TripleBandLinearOp::apply` (`0x19ef478..0x19ef4c8` back to `0x19ef478`),
    valid for BOTH `tbApplyOrigCode` (on `DL`) and `tbApplyHookCode` (on `DR`)! -/
theorem scalar_iter_from_478 {D : Dom} {c : Code} {Z : Word → Prop}
    (hc : ∀ pc, DL.mem pc → pc ≠ 0x19ef468#64 → c.fetch pc = tbApplyOrigCode.fetch pc)
    (hD : ∀ a, DL.mem a → D.mem a)
    {s : State} {x20 x21 mesher layout : Word} {p : TbApplyPtrs} {n i : Nat}
    (hpc : s.pc = 0x19ef478#64) (hrun : s.status = .Running) (hl : c.LoadedA s.mem)
    (hn32 : n < 2 ^ 32) (hi : i < n) (hmnz : mesher ≠ 0#64) (hlnz : layout ≠ 0#64)
    (hmeta : tbApplyMetaGuards p.ret x21 mesher layout x20 n = true)
    (hmok : FastMemOk Z x20 x21 mesher layout p n s.mem)
    (hx8 : s.regs.read 8#5 = layout) (hx19 : s.regs.read 19#5 = mesher)
    (hx20 : s.regs.read 20#5 = x20) (hx21 : s.regs.read 21#5 = x21)
    (hx22 : s.regs.read 22#5 = p.ret) (hx23 : s.regs.read 23#5 = p.i0)
    (hx24 : s.regs.read 24#5 = p.up) (hx25 : s.regs.read 25#5 = p.i2)
    (hx26 : s.regs.read 26#5 = BitVec.ofNat 64 i)
    (hx27 : s.regs.read 27#5 = p.lo) (hx28 : s.regs.read 28#5 = p.di) :
    ∃ (r8 r9 r10 r11 r12 : Word) (v0 v1 v2 v3 : BitVec 128) (f' : BitVec 32) (ps' : PState),
      r8 = layout ∧
      Core.Steps HwS (InD D) s
        { s with
          pc := 0x19ef478#64
          regs := (((((s.regs.write 9#5 r9).write 8#5 r8).write 10#5 r10).write 26#5 (BitVec.ofNat 64 (i + 1))).write 11#5 r11).write 12#5 r12
          vregs := (((s.vregs.write 0#5 v0).write 1#5 v1).write 2#5 v2).write 3#5 v3
          pstate := ps'
          fpsr := f'
          mem := tbApplyScalarStep p s.mem i } := by
  have dec : ∀ {pc : Word} {inst : Instr}, DL.mem pc → pc ≠ 0x19ef468#64 →
      (tbApplyOrigCode.fetch pc).bind Arm64.decode = some inst →
      (c.fetch pc).bind Arm64.decode = some inst := fun hm hne hd => by rw [hc _ hm hne]; exact hd
  obtain ⟨_, hf78, hd78⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L478)
  obtain ⟨_, hf7c, hd7c⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L47c)
  obtain ⟨_, hf80, hd80⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L480)
  obtain ⟨_, hf84, hd84⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L484)
  obtain ⟨_, hf88, hd88⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L488)
  obtain ⟨_, hf8c, hd8c⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L48c)
  obtain ⟨_, hf90, hd90⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L490)
  obtain ⟨_, hf94, hd94⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L494)
  obtain ⟨_, hf98, hd98⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L498)
  obtain ⟨_, hf9c, hd9c⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L49c)
  obtain ⟨_, hfa0, hda0⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L4a0)
  obtain ⟨_, hfa4, hda4⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L4a4)
  obtain ⟨_, hfa8, hda8⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L4a8)
  obtain ⟨_, hfac, hdac⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L4ac)
  obtain ⟨_, hfb0, hdb0⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L4b0)
  obtain ⟨_, hfb4, hdb4⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L4b4)
  obtain ⟨_, hfb8, hdb8⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L4b8)
  obtain ⟨_, hfbc, hdbc⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L4bc)
  obtain ⟨_, hfc0, hdc0⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L4c0)
  obtain ⟨_, hfc4, hdc4⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L4c4)
  obtain ⟨_, hfc8, hdc8⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L4c8)
  obtain ⟨_, hf70, hd70⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L470)
  obtain ⟨_, hf74, hd74⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L474)
  let off := off8 i
  let idx0 := s.mem.read64 (p.i0 + off)
  let r_i  := s.mem.read64 (p.r + off)
  let d_i  := s.mem.read64 (p.di + off)
  let idx2 := s.mem.read64 (p.i2 + off)
  let r_0  := s.mem.read64 (p.r + (idx0 <<< 3))
  let l_i  := s.mem.read64 (p.lo + off)
  let acc0 := fpMul64 r_i d_i
  let r_2  := s.mem.read64 (p.r + (idx2 <<< 3))
  let acc1 := fpFma64 acc0 r_0 l_i
  let u_i  := s.mem.read64 (p.up + off)
  let acc2 := fpFma64 acc1 r_2 u_i
  let m' := s.mem.write64 (p.ret + off) acc2
  let ps := (AddWithCarry64 (BitVec.ofNat 64 n) (~~~(BitVec.ofNat 64 i)) true).2
  let f1 := s.fpsr ||| evalFp2OpFlags64 0#4 r_i d_i
  let f2 := f1 ||| evalFp3OpFlags64 false false r_0 l_i acc0
  let f3 := f2 ||| evalFp3OpFlags64 false false r_2 u_i acc1
  let rf1 := s.regs.write 9#5 (BitVec.ofNat 64 n)
  let rf2 := rf1.write 8#5 (BitVec.ofNat 64 i)
  let rf3 := rf2.write 9#5 off
  let rf4 := rf3.write 10#5 p.r
  let rf5 := rf4.write 26#5 (BitVec.ofNat 64 (i + 1))
  let rf6 := rf5.write 11#5 idx0
  let rf7 := rf6.write 12#5 idx2
  let rf8 := rf7.write 19#5 mesher
  let rf9 := rf8.write 8#5 layout
  let vr1 := s.vregs.write 0#5 (r_i.zeroExtend 128)
  let vr2 := vr1.write 1#5 (d_i.zeroExtend 128)
  let vr3 := vr2.write 2#5 (r_0.zeroExtend 128)
  let vr4 := vr3.write 3#5 (l_i.zeroExtend 128)
  let vr5 := vr4.write 0#5 (acc0.zeroExtend 128)
  let vr6 := vr5.write 1#5 (r_2.zeroExtend 128)
  let vr7 := vr6.write 0#5 (acc1.zeroExtend 128)
  let vr8 := vr7.write 2#5 (u_i.zeroExtend 128)
  let vr9 := vr8.write 0#5 (acc2.zeroExtend 128)
  -- Flat states (`s1..s23`)
  let s1  : State := { s with pc := 0x19ef47c#64, regs := rf1 }
  let s2  : State := { s with pc := 0x19ef480#64, regs := rf2 }
  let s3  : State := { s with pc := 0x19ef484#64, regs := rf2, pstate := ps }
  let s4  : State := { s with pc := 0x19ef488#64, regs := rf2, pstate := ps }
  let s5  : State := { s with pc := 0x19ef48c#64, regs := rf3, pstate := ps }
  let s6  : State := { s with pc := 0x19ef490#64, regs := rf4, pstate := ps }
  let s7  : State := { s with pc := 0x19ef494#64, regs := rf5, pstate := ps }
  let s8  : State := { s with pc := 0x19ef498#64, regs := rf6, pstate := ps }
  let s9  : State := { s with pc := 0x19ef49c#64, regs := rf6, vregs := vr1, pstate := ps }
  let s10 : State := { s with pc := 0x19ef4a0#64, regs := rf6, vregs := vr2, pstate := ps }
  let s11 : State := { s with pc := 0x19ef4a4#64, regs := rf7, vregs := vr2, pstate := ps }
  let s12 : State := { s with pc := 0x19ef4a8#64, regs := rf7, vregs := vr3, pstate := ps }
  let s13 : State := { s with pc := 0x19ef4ac#64, regs := rf7, vregs := vr4, pstate := ps }
  let s14 : State := { s with pc := 0x19ef4b0#64, regs := rf7, vregs := vr5, pstate := ps, fpsr := f1 }
  let s15 : State := { s with pc := 0x19ef4b4#64, regs := rf7, vregs := vr6, pstate := ps, fpsr := f1 }
  let s16 : State := { s with pc := 0x19ef4b8#64, regs := rf7, vregs := vr7, pstate := ps, fpsr := f2 }
  let s17 : State := { s with pc := 0x19ef4bc#64, regs := rf7, vregs := vr8, pstate := ps, fpsr := f2 }
  let s18 : State := { s with pc := 0x19ef4c0#64, regs := rf7, vregs := vr9, pstate := ps, fpsr := f3 }
  let s19 : State := { s with pc := 0x19ef4c4#64, regs := rf7, vregs := vr9, pstate := ps, fpsr := f3, mem := m' }
  let s20 : State := { s with pc := 0x19ef4c8#64, regs := rf8, vregs := vr9, pstate := ps, fpsr := f3, mem := m' }
  let s21 : State := { s with pc := 0x19ef470#64, regs := rf8, vregs := vr9, pstate := ps, fpsr := f3, mem := m' }
  let s22 : State := { s with pc := 0x19ef474#64, regs := rf9, vregs := vr9, pstate := ps, fpsr := f3, mem := m' }
  let s23 : State := { s with pc := 0x19ef478#64, regs := rf9, vregs := vr9, pstate := ps, fpsr := f3, mem := m' }
  have hl' : c.LoadedA m' := loadedA_write64 hl (hmok.wrRet i hi)
  have hmok' : FastMemOk Z x20 x21 mesher layout p n m' := fastMemOk_write64 (by omega) hi hmeta hmok acc2
  have hlsF : ConditionHolds .LS ps = false := by
    rw [cmp_ls_ofNat n i (by omega) (by omega)]; simp; omega
  have st0 : HwS s s1 := by
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hl (hpc ▸ hf78) hd78) (by intro h; cases h)
    rw [exec_ldr64_off s (by decide) (by decide) 0#64 (by simpa [hx8] using hmok.rdSize)] at this
    simpa [s1, rf1, hx8, hmok.valSize, hpc, State.advancePC, setR] using this
  have st1 : HwS s1 s2 := by
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hl hf7c hd7c) (by intro h; cases h)
    rw [exec_mov32 s1 (by decide) (by decide)] at this
    simpa [s1, s2, rf2, rf1, read_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 9#5), hx26,
      trunc32_ext64_ofNat i (by omega), State.advancePC, setR] using this
  have st2 : HwS s2 s3 := by
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hl hf80 hd80) (by intro h; cases h)
    rw [exec_cmp_reg s2 (by decide) (by decide)] at this
    simpa [s2, s3, rf2, rf1, ps, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5), State.advancePC, State.setPState] using this
  have st3 : HwS s3 s4 :=
    hwStep_bCond_fall (s := s3) hrun (fetchMem_of_loaded hl hf84 hd84) (by simpa [s3] using hlsF) rfl
  have st4 : HwS s4 s5 := by
    have := hwStep_of_fetch (s := s4) hrun (fetchMem_of_loaded hl hf88 hd88) (by intro h; cases h)
    rw [exec_lsl3_64 s4 (by decide) (by decide)] at this
    simpa [s4, s5, rf3, rf2, off, ofNat_lsl3, State.advancePC, setR] using this
  have st5 : HwS s5 s6 := by
    have h20 : s5.regs.read 20#5 = x20 := by
      simp [s5, rf3, rf2, rf1, read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 9#5),
        read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 8#5), hx20]
    have := hwStep_of_fetch (s := s5) hrun (fetchMem_of_loaded hl hf8c hd8c) (by intro h; cases h)
    rw [exec_ldr64_off s5 (by decide) (by decide) 0#64 (by simpa [s5, h20] using hmok.rdRPtr)] at this
    simpa [s5, s6, rf4, h20, hmok.valRPtr, State.advancePC, setR] using this
  have st6 : HwS s6 s7 := by
    have h8 : s6.regs.read 8#5 = BitVec.ofNat 64 i := by
      simp [s6, rf4, rf3, rf2, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5),
        read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5)]
    have := hwStep_of_fetch (s := s6) hrun (fetchMem_of_loaded hl hf90 hd90) (by intro h; cases h)
    rw [exec_add_imm32 s6 (by decide) (by decide) 1#12] at this
    simpa [s6, s7, rf5, h8, add32_ofNat i (by omega), State.advancePC, setR] using this
  have hrf5_9 : rf5.read 9#5 = off := by
    simp [rf5, rf4, rf3, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 26#5),
      read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5)]
  have hrf5_10 : rf5.read 10#5 = p.r := by simp [rf5, rf4, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 26#5)]
  have hrf5_other : ∀ r : BitVec 5, r ≠ 8#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 26#5 → rf5.read r = s.regs.read r := by
    intro r h8 h9 h10 h26; simp [rf5, rf4, rf3, rf2, rf1, read_write_ne _ h26, read_write_ne _ h10, read_write_ne _ h9, read_write_ne _ h8]
  have st7 : HwS s7 s8 := by
    have h23 : rf5.read 23#5 = p.i0 := by rw [hrf5_other 23#5 (by decide) (by decide) (by decide) (by decide), hx23]
    have := hwStep_of_fetch (s := s7) hrun (fetchMem_of_loaded hl hf94 hd94) (by intro h; cases h)
    rw [exec_ldr64_reg s7 (by decide) (by decide) (by decide) (by simpa [s7, h23, hrf5_9] using hmok.rdI0 i hi)] at this
    simpa [s7, s8, rf6, idx0, h23, hrf5_9, State.advancePC, setR] using this
  have hrf6_9 : rf6.read 9#5 = off := by simp [rf6, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 11#5), hrf5_9]
  have hrf6_10 : rf6.read 10#5 = p.r := by simp [rf6, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 11#5), hrf5_10]
  have st8 : HwS s8 s9 := by
    have := hwStep_of_fetch (s := s8) hrun (fetchMem_of_loaded hl hf98 hd98) (by intro h; cases h)
    rw [exec_ldr_d_reg s8 0#5 (by decide) (by decide) (by simpa [s8, hrf6_10, hrf6_9] using hmok.rdR i hi)] at this
    simpa [s8, s9, vr1, r_i, hrf6_10, hrf6_9, State.advancePC, setD] using this
  have st9 : HwS s9 s10 := by
    have h28 : rf6.read 28#5 = p.di := by
      simp [rf6, read_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 11#5),
        hrf5_other 28#5 (by decide) (by decide) (by decide) (by decide), hx28]
    have := hwStep_of_fetch (s := s9) hrun (fetchMem_of_loaded hl hf9c hd9c) (by intro h; cases h)
    rw [exec_ldr_d_reg s9 1#5 (by decide) (by decide) (by simpa [s9, h28, hrf6_9] using hmok.rdDi i hi)] at this
    simpa [s9, s10, vr2, d_i, h28, hrf6_9, State.advancePC, setD] using this
  have st10 : HwS s10 s11 := by
    have h25 : rf6.read 25#5 = p.i2 := by
      simp [rf6, read_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 11#5),
        hrf5_other 25#5 (by decide) (by decide) (by decide) (by decide), hx25]
    have := hwStep_of_fetch (s := s10) hrun (fetchMem_of_loaded hl hfa0 hda0) (by intro h; cases h)
    rw [exec_ldr64_reg s10 (by decide) (by decide) (by decide) (by simpa [s10, h25, hrf6_9] using hmok.rdI2 i hi)] at this
    simpa [s10, s11, rf7, idx2, h25, hrf6_9, State.advancePC, setR] using this
  have hrf7_9 : rf7.read 9#5 = off := by simp [rf7, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 12#5), hrf6_9]
  have hrf7_10 : rf7.read 10#5 = p.r := by simp [rf7, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 12#5), hrf6_10]
  have hrf7_11 : rf7.read 11#5 = idx0 := by simp [rf7, rf6, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 12#5)]
  have st11 : HwS s11 s12 := by
    have := hwStep_of_fetch (s := s11) hrun (fetchMem_of_loaded hl hfa4 hda4) (by intro h; cases h)
    rw [exec_ldr_d_reg_lsl3 s11 2#5 (by decide) (by decide) (by simpa [s11, hrf7_10, hrf7_11] using hmok.rdRIdx idx0)] at this
    simpa [s11, s12, vr3, r_0, hrf7_10, hrf7_11, State.advancePC, setD] using this
  have st12 : HwS s12 s13 := by
    have h27 : rf7.read 27#5 = p.lo := by
      simp [rf7, rf6, read_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 12#5),
        read_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 11#5),
        hrf5_other 27#5 (by decide) (by decide) (by decide) (by decide), hx27]
    have := hwStep_of_fetch (s := s12) hrun (fetchMem_of_loaded hl hfa8 hda8) (by intro h; cases h)
    rw [exec_ldr_d_reg s12 3#5 (by decide) (by decide) (by simpa [s12, h27, hrf7_9] using hmok.rdLo i hi)] at this
    simpa [s12, s13, vr4, l_i, h27, hrf7_9, State.advancePC, setD] using this
  have hvr4_0 : s13.readVReg64 0#5 = r_i := by
    show (setD (setD (setD (setD s 0#5 r_i) 1#5 d_i) 2#5 r_0) 3#5 l_i).readVReg64 0#5 = r_i
    rw [readVReg64_setD_ne _ (by decide), readVReg64_setD_ne _ (by decide), readVReg64_setD_ne _ (by decide), readVReg64_setD_eq]
  have hvr4_1 : s13.readVReg64 1#5 = d_i := by
    show (setD (setD (setD (setD s 0#5 r_i) 1#5 d_i) 2#5 r_0) 3#5 l_i).readVReg64 1#5 = d_i
    rw [readVReg64_setD_ne _ (by decide), readVReg64_setD_ne _ (by decide), readVReg64_setD_eq]
  have st13 : HwS s13 s14 := by
    have := hwStep_of_fetch (s := s13) hrun (fetchMem_of_loaded hl hfac hdac) (by intro h; cases h)
    rw [exec_fmul64 s13 0#5 0#5 1#5, hvr4_0, hvr4_1] at this
    simpa [s13, s14, vr5, acc0, f1, State.advancePC, State.orFpsr, setD] using this
  have st14 : HwS s14 s15 := by
    have h12 : rf7.read 12#5 = idx2 := by simp [rf7]
    have := hwStep_of_fetch (s := s14) hrun (fetchMem_of_loaded hl hfb0 hdb0) (by intro h; cases h)
    rw [exec_ldr_d_reg_lsl3 s14 1#5 (by decide) (by decide) (by simpa [s14, hrf7_10, h12] using hmok.rdRIdx idx2)] at this
    simpa [s14, s15, vr6, r_2, hrf7_10, h12, State.advancePC, setD] using this
  have hvr6_0 : s15.readVReg64 0#5 = acc0 := by
    show (setD (setD { s with vregs := vr4 } 0#5 acc0) 1#5 r_2).readVReg64 0#5 = acc0
    rw [readVReg64_setD_ne _ (by decide), readVReg64_setD_eq]
  have hvr6_2 : s15.readVReg64 2#5 = r_0 := by
    show (setD (setD (setD (setD { s with vregs := vr2 } 2#5 r_0) 3#5 l_i) 0#5 acc0) 1#5 r_2).readVReg64 2#5 = r_0
    rw [readVReg64_setD_ne _ (by decide), readVReg64_setD_ne _ (by decide), readVReg64_setD_ne _ (by decide), readVReg64_setD_eq]
  have hvr6_3 : s15.readVReg64 3#5 = l_i := by
    show (setD (setD (setD { s with vregs := vr3 } 3#5 l_i) 0#5 acc0) 1#5 r_2).readVReg64 3#5 = l_i
    rw [readVReg64_setD_ne _ (by decide), readVReg64_setD_ne _ (by decide), readVReg64_setD_eq]
  have st15 : HwS s15 s16 := by
    have := hwStep_of_fetch (s := s15) hrun (fetchMem_of_loaded hl hfb4 hdb4) (by intro h; cases h)
    rw [exec_fmadd64 s15 0#5 2#5 3#5 0#5, hvr6_0, hvr6_2, hvr6_3] at this
    simpa [s15, s16, vr7, acc1, f2, State.advancePC, State.orFpsr, setD] using this
  have st16 : HwS s16 s17 := by
    have h24 : rf7.read 24#5 = p.up := by
      simp [rf7, rf6, read_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 12#5),
        read_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 11#5),
        hrf5_other 24#5 (by decide) (by decide) (by decide) (by decide), hx24]
    have := hwStep_of_fetch (s := s16) hrun (fetchMem_of_loaded hl hfb8 hdb8) (by intro h; cases h)
    rw [exec_ldr_d_reg s16 2#5 (by decide) (by decide) (by simpa [s16, h24, hrf7_9] using hmok.rdUp i hi)] at this
    simpa [s16, s17, vr8, u_i, h24, hrf7_9, State.advancePC, setD] using this
  have hvr8_0 : s17.readVReg64 0#5 = acc1 := by
    show (setD (setD { s with vregs := vr6 } 0#5 acc1) 2#5 u_i).readVReg64 0#5 = acc1
    rw [readVReg64_setD_ne _ (by decide), readVReg64_setD_eq]
  have hvr8_1 : s17.readVReg64 1#5 = r_2 := by
    show (setD (setD (setD { s with vregs := vr5 } 1#5 r_2) 0#5 acc1) 2#5 u_i).readVReg64 1#5 = r_2
    rw [readVReg64_setD_ne _ (by decide), readVReg64_setD_ne _ (by decide), readVReg64_setD_eq]
  have hvr8_2 : s17.readVReg64 2#5 = u_i := by
    show (setD { s with vregs := vr7 } 2#5 u_i).readVReg64 2#5 = u_i; rw [readVReg64_setD_eq]
  have st17 : HwS s17 s18 := by
    have := hwStep_of_fetch (s := s17) hrun (fetchMem_of_loaded hl hfbc hdbc) (by intro h; cases h)
    rw [exec_fmadd64 s17 0#5 1#5 2#5 0#5, hvr8_0, hvr8_1, hvr8_2] at this
    simpa [s17, s18, vr9, acc2, f3, State.advancePC, State.orFpsr, setD] using this
  have hvr9_0 : s18.readVReg64 0#5 = acc2 := by
    show (setD { s with vregs := vr8 } 0#5 acc2).readVReg64 0#5 = acc2; rw [readVReg64_setD_eq]
  have st18 : HwS s18 s19 := by
    have h22 : rf7.read 22#5 = p.ret := by
      simp [rf7, rf6, read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 12#5),
        read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 11#5),
        hrf5_other 22#5 (by decide) (by decide) (by decide) (by decide), hx22]
    have := hwStep_of_fetch (s := s18) hrun (fetchMem_of_loaded hl hfc0 hdc0) (by intro h; cases h)
    rw [exec_str_d_reg s18 0#5 (by decide) (by decide) (by simpa [s18, h22, hrf7_9] using hmok.wrRet i hi)] at this
    simpa [s18, s19, m', h22, hrf7_9, hvr9_0, State.advancePC, State.setMem] using this
  have st19 : HwS s19 s20 := by
    have h21 : rf7.read 21#5 = x21 := by
      simp [rf7, rf6, read_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 12#5),
        read_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 11#5),
        hrf5_other 21#5 (by decide) (by decide) (by decide) (by decide), hx21]
    have := hwStep_of_fetch (s := s19) hrun (fetchMem_of_loaded hl' hfc4 hdc4) (by intro h; cases h)
    rw [exec_ldr64_off s19 (by decide) (by decide) 80#64 (by simpa [s19, h21] using hmok'.rdMesher)] at this
    simpa [s19, s20, rf8, h21, hmok'.valMesher, State.advancePC, setR] using this
  have st20 : HwS s20 s21 :=
    hwStep_cbz64_to (s := s20) (isNZ := true) (r := 19#5) (by decide) hrun (fetchMem_of_loaded hl' hfc8 hdc8)
      (by simp [s20, rf8, hmnz]) (add_sub_cancel_bv _ _)
  have st21 : HwS s21 s22 := by
    have := hwStep_of_fetch (s := s21) hrun (fetchMem_of_loaded hl' hf70 hd70) (by intro h; cases h)
    rw [exec_ldr64_off s21 (by decide) (by decide) 8#64 (by simpa [s21, rf8] using hmok'.rdLayout)] at this
    simpa [s21, s22, rf9, rf8, hmok'.valLayout, State.advancePC, setR] using this
  have st22 : HwS s22 s23 :=
    hwStep_cbz64_fall (s := s22) (isNZ := false) (r := 8#5) (by decide) hrun (fetchMem_of_loaded hl' hf74 hd74)
      (by simp [s22, rf9, hlnz]) rfl
  have hrfEq : rf9 = (((((s.regs.write 9#5 off).write 8#5 layout).write 10#5 p.r).write 26#5 (BitVec.ofNat 64 (i + 1))).write 11#5 idx0).write 12#5 idx2 := by
    apply RegFile.ext; funext r
    by_cases h12 : r = 12#5; · subst h12; simp [rf9, rf8, rf7, RegFile.write]
    by_cases h11 : r = 11#5; · subst h11; simp [rf9, rf8, rf7, rf6, RegFile.write]
    by_cases h26 : r = 26#5; · subst h26; simp [rf9, rf8, rf7, rf6, rf5, RegFile.write]
    by_cases h10 : r = 10#5; · subst h10; simp [rf9, rf8, rf7, rf6, rf5, rf4, RegFile.write]
    by_cases h8  : r = 8#5;  · subst h8;  simp [rf9, RegFile.write]
    by_cases h9  : r = 9#5;  · subst h9;  simp [rf9, rf8, rf7, rf6, rf5, rf4, rf3, RegFile.write]
    by_cases h19 : r = 19#5; · subst h19; simp [rf9, rf8, RegFile.write, ← hx19, RegFile.read]
    simp [rf9, rf8, rf7, rf6, rf5, rf4, rf3, rf2, rf1, RegFile.write, h12, h11, h26, h10, h8, h9, h19]
  have hvrEq : vr9 = (((s.vregs.write 0#5 (acc2.zeroExtend 128)).write 1#5 (r_2.zeroExtend 128)).write 2#5 (u_i.zeroExtend 128)).write 3#5 (l_i.zeroExtend 128) := by
    apply VRegFile.ext; funext v
    by_cases h3 : v = 3#5; · subst h3; simp [vr9, vr8, vr7, vr6, vr5, vr4, VRegFile.write]
    by_cases h2 : v = 2#5; · subst h2; simp [vr9, vr8, VRegFile.write]
    by_cases h1 : v = 1#5; · subst h1; simp [vr9, vr8, vr7, vr6, VRegFile.write]
    by_cases h0 : v = 0#5; · subst h0; simp [vr9, VRegFile.write]
    simp [vr9, vr8, vr7, vr6, vr5, vr4, vr3, vr2, vr1, VRegFile.write, h3, h2, h1, h0]
  have hSteps : Core.Steps HwS (InD D) s s23 :=
    .step ⟨hD _ (memDL_of 0x19ef478#64 hpc (by decide)), hrun⟩ st0
    (.step ⟨hD _ (memDL_of 0x19ef47c#64 rfl (by decide)), hrun⟩ st1
    (.step ⟨hD _ (memDL_of 0x19ef480#64 rfl (by decide)), hrun⟩ st2
    (.step ⟨hD _ (memDL_of 0x19ef484#64 rfl (by decide)), hrun⟩ st3
    (.step ⟨hD _ (memDL_of 0x19ef488#64 rfl (by decide)), hrun⟩ st4
    (.step ⟨hD _ (memDL_of 0x19ef48c#64 rfl (by decide)), hrun⟩ st5
    (.step ⟨hD _ (memDL_of 0x19ef490#64 rfl (by decide)), hrun⟩ st6
    (.step ⟨hD _ (memDL_of 0x19ef494#64 rfl (by decide)), hrun⟩ st7
    (.step ⟨hD _ (memDL_of 0x19ef498#64 rfl (by decide)), hrun⟩ st8
    (.step ⟨hD _ (memDL_of 0x19ef49c#64 rfl (by decide)), hrun⟩ st9
    (.step ⟨hD _ (memDL_of 0x19ef4a0#64 rfl (by decide)), hrun⟩ st10
    (.step ⟨hD _ (memDL_of 0x19ef4a4#64 rfl (by decide)), hrun⟩ st11
    (.step ⟨hD _ (memDL_of 0x19ef4a8#64 rfl (by decide)), hrun⟩ st12
    (.step ⟨hD _ (memDL_of 0x19ef4ac#64 rfl (by decide)), hrun⟩ st13
    (.step ⟨hD _ (memDL_of 0x19ef4b0#64 rfl (by decide)), hrun⟩ st14
    (.step ⟨hD _ (memDL_of 0x19ef4b4#64 rfl (by decide)), hrun⟩ st15
    (.step ⟨hD _ (memDL_of 0x19ef4b8#64 rfl (by decide)), hrun⟩ st16
    (.step ⟨hD _ (memDL_of 0x19ef4bc#64 rfl (by decide)), hrun⟩ st17
    (.step ⟨hD _ (memDL_of 0x19ef4c0#64 rfl (by decide)), hrun⟩ st18
    (.step ⟨hD _ (memDL_of 0x19ef4c4#64 rfl (by decide)), hrun⟩ st19
    (.step ⟨hD _ (memDL_of 0x19ef4c8#64 rfl (by decide)), hrun⟩ st20
    (.step ⟨hD _ (memDL_of 0x19ef470#64 rfl (by decide)), hrun⟩ st21
    (.step ⟨hD _ (memDL_of 0x19ef474#64 rfl (by decide)), hrun⟩ st22 (.refl _)))))))))))))))))))))))
  refine ⟨layout, off, p.r, idx0, idx2, acc2.zeroExtend 128, r_2.zeroExtend 128,
    u_i.zeroExtend 128, l_i.zeroExtend 128, f3, ps, rfl, ?_⟩
  simpa only [s23, hrfEq, hvrEq, m', tbApplyScalarStep] using hSteps

/-- Full scalar loop from `0x19ef478` with `x26 = i` (`i ≤ n`) runs `tbApplyScalarLoop p i (n - i) m`
    and exits at `0x19ef534`! -/
theorem scalar_loop_to_exit {D : Dom} {c : Code} {Z : Word → Prop}
    (hc : ∀ pc, DL.mem pc → pc ≠ 0x19ef468#64 → c.fetch pc = tbApplyOrigCode.fetch pc)
    (hD : ∀ a, DL.mem a → D.mem a)
    {x20 x21 mesher layout : Word} {p : TbApplyPtrs} {n : Nat}
    (hn32 : n < 2 ^ 32) (hmnz : mesher ≠ 0#64) (hlnz : layout ≠ 0#64)
    (hmeta : tbApplyMetaGuards p.ret x21 mesher layout x20 n = true) :
    ∀ (rem i : Nat) (s : State),
      i + rem = n →
      s.pc = 0x19ef478#64 → s.status = .Running → c.LoadedA s.mem →
      FastMemOk Z x20 x21 mesher layout p n s.mem →
      s.regs.read 8#5 = layout → s.regs.read 19#5 = mesher →
      s.regs.read 20#5 = x20 → s.regs.read 21#5 = x21 →
      s.regs.read 22#5 = p.ret → s.regs.read 23#5 = p.i0 →
      s.regs.read 24#5 = p.up → s.regs.read 25#5 = p.i2 →
      s.regs.read 26#5 = BitVec.ofNat 64 i →
      s.regs.read 27#5 = p.lo → s.regs.read 28#5 = p.di →
      ∃ sEnd,
        Core.Steps HwS (InD D) s sEnd ∧
        sEnd.pc = 0x19ef534#64 ∧ sEnd.status = .Running ∧ sEnd.sp = s.sp ∧
        sEnd.mem = tbApplyScalarLoop p i rem s.mem ∧
        (∀ j : BitVec 5, j.toNat ≥ 19 → j ≠ 26#5 → sEnd.regs.read j = s.regs.read j) := by
  intro rem
  induction rem with
  | zero =>
    intro i s hiEq hpc hrun hl hmok hx8 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28
    have hi : i = n := by omega
    subst i
    have dec : ∀ {pc : Word} {inst : Instr}, DL.mem pc → pc ≠ 0x19ef468#64 →
        (tbApplyOrigCode.fetch pc).bind Arm64.decode = some inst →
        (c.fetch pc).bind Arm64.decode = some inst := fun hm hne hd => by rw [hc _ hm hne]; exact hd
    obtain ⟨_, hf78, hd78⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L478)
    obtain ⟨_, hf7c, hd7c⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L47c)
    obtain ⟨_, hf80, hd80⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L480)
    obtain ⟨_, hf84, hd84⟩ := Option.bind_eq_some_iff.mp (dec (by decide) (by decide) dec_L484)
    let rf1 := s.regs.write 9#5 (BitVec.ofNat 64 n)
    let rf2 := rf1.write 8#5 (BitVec.ofNat 64 n)
    let ps := (AddWithCarry64 (BitVec.ofNat 64 n) (~~~(BitVec.ofNat 64 n)) true).2
    let s1 : State := { s with pc := 0x19ef47c#64, regs := rf1 }
    let s2 : State := { s with pc := 0x19ef480#64, regs := rf2 }
    let s3 : State := { s with pc := 0x19ef484#64, regs := rf2, pstate := ps }
    let s4 : State := { s with pc := 0x19ef534#64, regs := rf2, pstate := ps }
    have st0 : HwS s s1 := by
      have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hl (hpc ▸ hf78) hd78) (by intro h; cases h)
      rw [exec_ldr64_off s (by decide) (by decide) 0#64 (by simpa [hx8] using hmok.rdSize)] at this
      simpa [s1, rf1, hx8, hmok.valSize, hpc, State.advancePC, setR] using this
    have st1 : HwS s1 s2 := by
      have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hl hf7c hd7c) (by intro h; cases h)
      rw [exec_mov32 s1 (by decide) (by decide)] at this
      simpa [s1, s2, rf2, rf1, read_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 9#5), hx26,
        trunc32_ext64_ofNat n hn32, State.advancePC, setR] using this
    have st2 : HwS s2 s3 := by
      have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hl hf80 hd80) (by intro h; cases h)
      rw [exec_cmp_reg s2 (by decide) (by decide)] at this
      simpa [s2, s3, rf2, rf1, ps, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5), State.advancePC, State.setPState] using this
    have hlsT : ConditionHolds .LS ps = true := by
      rw [cmp_ls_ofNat n n (by omega) (by omega)]; simp
    have st3 : HwS s3 s4 :=
      hwStep_bCond_to (s := s3) hrun (fetchMem_of_loaded hl hf84 hd84) (by simpa [s3] using hlsT) (add_sub_cancel_bv _ _)
    refine ⟨s4,
      .step ⟨hD _ (memDL_of 0x19ef478#64 hpc (by decide)), hrun⟩ st0
      (.step ⟨hD _ (memDL_of 0x19ef47c#64 rfl (by decide)), hrun⟩ st1
      (.step ⟨hD _ (memDL_of 0x19ef480#64 rfl (by decide)), hrun⟩ st2
      (.step ⟨hD _ (memDL_of 0x19ef484#64 rfl (by decide)), hrun⟩ st3 (.refl _)))),
      rfl, hrun, rfl, rfl, fun j hj _ => by
        have h8 : j ≠ 8#5 := by intro h; subst h; simp at hj
        have h9 : j ≠ 9#5 := by intro h; subst h; simp at hj
        simp [s4, rf2, rf1, read_write_ne _ h8, read_write_ne _ h9]⟩
  | succ rem ih =>
    intro i s hiEq hpc hrun hl hmok hx8 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28
    obtain ⟨r8, r9, r10, r11, r12, v0, v1, v2, v3, f', ps', hr8, st1⟩ :=
      scalar_iter_from_478 hc hD hpc hrun hl hn32 (by omega) hmnz hlnz hmeta hmok
        hx8 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28
    rw [hr8] at st1
    let s' : State :=
      { s with
        pc := 0x19ef478#64
        regs := (((((s.regs.write 9#5 r9).write 8#5 layout).write 10#5 r10).write 26#5 (BitVec.ofNat 64 (i + 1))).write 11#5 r11).write 12#5 r12
        vregs := (((s.vregs.write 0#5 v0).write 1#5 v1).write 2#5 v2).write 3#5 v3
        pstate := ps', fpsr := f', mem := tbApplyScalarStep p s.mem i }
    have hPres : ∀ j : BitVec 5, j.toNat ≥ 19 → j ≠ 26#5 → s'.regs.read j = s.regs.read j := by
      intro j hj h26
      have h8 : j ≠ 8#5 := by intro h; subst h; simp at hj
      have h9 : j ≠ 9#5 := by intro h; subst h; simp at hj
      have h10 : j ≠ 10#5 := by intro h; subst h; simp at hj
      have h11 : j ≠ 11#5 := by intro h; subst h; simp at hj
      have h12 : j ≠ 12#5 := by intro h; subst h; simp at hj
      simp [s', read_write_ne _ h12, read_write_ne _ h11, read_write_ne _ h26,
        read_write_ne _ h10, read_write_ne _ h8, read_write_ne _ h9]
    have hl' : c.LoadedA s'.mem := by
      dsimp only [s', tbApplyScalarStep]; exact loadedA_write64 hl (hmok.wrRet i (by omega))
    have hmok' : FastMemOk Z x20 x21 mesher layout p n s'.mem := by
      dsimp only [s', tbApplyScalarStep]; exact fastMemOk_write64 (n := n) (i := i) (by omega) (by omega) hmeta hmok _
    obtain ⟨sEnd, st2, hpcE, hrunE, hspE, hmemE, hregE⟩ := ih (i + 1) s' (by omega) rfl hrun hl' hmok'
      (by simp [s', read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 12#5),
        read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 11#5),
        read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 26#5),
        read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5), read_write_eq])
      (by rw [hPres 19#5 (by decide) (by decide), hx19])
      (by rw [hPres 20#5 (by decide) (by decide), hx20])
      (by rw [hPres 21#5 (by decide) (by decide), hx21])
      (by rw [hPres 22#5 (by decide) (by decide), hx22])
      (by rw [hPres 23#5 (by decide) (by decide), hx23])
      (by rw [hPres 24#5 (by decide) (by decide), hx24])
      (by rw [hPres 25#5 (by decide) (by decide), hx25])
      (by simp [s', read_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 12#5),
        read_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 11#5), read_write_eq])
      (by rw [hPres 27#5 (by decide) (by decide), hx27])
      (by rw [hPres 28#5 (by decide) (by decide), hx28])
    exact ⟨sEnd, Core.Steps.trans (show Core.Steps HwS (InD D) s s' from st1) st2, hpcE, hrunE, hspE, hmemE,
      fun j hj h26 => (hregE j hj h26).trans (hPres j hj h26)⟩

private theorem fmul_2d_dst_irrel (d vn vm : BitVec 128) :
    (simdFpThreeSame true true 1#2 0b11011#5 d vn vm).1 = neonFmul2d vn vm := by
  unfold neonFmul2d simdFpThreeSame
  simp only [show (0b11011#5 == 0b11001#5) = false by decide,
    show (0b11011#5 == 0b11011#5) = true by decide,
    show ((1#2 : BitVec 2).getLsbD 0) = true by decide,
    Bool.false_eq_true, ↓reduceIte]

private theorem vread_write_eq (vf : VRegFile) (r : BitVec 5) (v : BitVec 128) :
    (vf.write r v).read r = v := by
  simp [VRegFile.read, VRegFile.write]

private theorem vread_write_ne (vf : VRegFile) {r1 r2 : BitVec 5} (hne : r1 ≠ r2) (v : BitVec 128) :
    (vf.write r2 v).read r1 = vf.read r1 := by
  simp [VRegFile.read, VRegFile.write, hne]

/-- One 2-way NEON iteration of `.Ltb_vec` (`0x1f004b8..0x1f0051c`):
    - If `tbApplyBoundsOk p n i s.mem = false`: jumps to `0x1f0052c` (resume scalar at `i`!).
    - If `tbApplyBoundsOk p n i s.mem = true`: writes `tbApplyVecStep p s.mem i` and advances `x16` by 16! -/
private theorem opt_vec_iter {Z : Word → Prop} {x20 x21 mesher layout : Word}
    {p : TbApplyPtrs} {n pairs i : Nat} {s : State}
    (hpc : s.pc = 0x1f004b8#64) (hrun : s.status = .Running)
    (hl : tbApplyOptCode.LoadedA s.mem)
    (hn32 : n < 2 ^ 32) (hi : i + 2 ≤ 2 * pairs) (hpairs : 2 * pairs ≤ n)
    (hmok : FastMemOk Z x20 x21 mesher layout p n s.mem)
    (hx9 : s.regs.read 9#5 = BitVec.ofNat 64 n)
    (hx10 : s.regs.read 10#5 = p.r) (hx16 : s.regs.read 16#5 = off8 i)
    (hx17 : s.regs.read 17#5 = off8 (2 * pairs))
    (hx22 : s.regs.read 22#5 = p.ret) (hx23 : s.regs.read 23#5 = p.i0)
    (hx24 : s.regs.read 24#5 = p.up) (hx25 : s.regs.read 25#5 = p.i2)
    (hx27 : s.regs.read 27#5 = p.lo) (hx28 : s.regs.read 28#5 = p.di) :
    if tbApplyBoundsOk p n i s.mem then
      ∃ s',
        Core.Steps HwS (InD DR) s s' ∧
        s'.pc = (if i + 2 < 2 * pairs then 0x1f004b8#64 else 0x1f00520#64) ∧
        s'.status = .Running ∧ s'.sp = s.sp ∧
        s'.mem = tbApplyVecStep p s.mem i ∧
        s'.regs.read 16#5 = off8 (i + 2) ∧
        (∀ j : BitVec 5, j ≠ 11#5 → j ≠ 12#5 → j ≠ 14#5 → j ≠ 15#5 → j ≠ 16#5 → s'.regs.read j = s.regs.read j)
    else
      ∃ s',
        Core.Steps HwS (InD DR) s s' ∧
        s'.pc = 0x1f0052c#64 ∧ s'.status = .Running ∧ s'.sp = s.sp ∧
        s'.mem = s.mem ∧ s'.regs.read 16#5 = off8 i ∧
        (∀ j : BitVec 5, j ≠ 11#5 → j ≠ 12#5 → j ≠ 14#5 → j ≠ 15#5 → s'.regs.read j = s.regs.read j) := by
  obtain ⟨_, hf4b8, hd4b8⟩ := Option.bind_eq_some_iff.mp dec_O4b8
  obtain ⟨_, hf4bc, hd4bc⟩ := Option.bind_eq_some_iff.mp dec_O4bc
  obtain ⟨_, hf4c0, hd4c0⟩ := Option.bind_eq_some_iff.mp dec_O4c0
  obtain ⟨_, hf4c4, hd4c4⟩ := Option.bind_eq_some_iff.mp dec_O4c4
  obtain ⟨_, hf4dc, hd4dc⟩ := Option.bind_eq_some_iff.mp dec_O4dc
  obtain ⟨_, hf4e0, hd4e0⟩ := Option.bind_eq_some_iff.mp dec_O4e0
  obtain ⟨_, hf4e4, hd4e4⟩ := Option.bind_eq_some_iff.mp dec_O4e4
  obtain ⟨_, hf4e8, hd4e8⟩ := Option.bind_eq_some_iff.mp dec_O4e8
  obtain ⟨_, hf4ec, hd4ec⟩ := Option.bind_eq_some_iff.mp dec_O4ec
  obtain ⟨_, hf4f0, hd4f0⟩ := Option.bind_eq_some_iff.mp dec_O4f0
  obtain ⟨_, hf4f4, hd4f4⟩ := Option.bind_eq_some_iff.mp dec_O4f4
  obtain ⟨_, hf4f8, hd4f8⟩ := Option.bind_eq_some_iff.mp dec_O4f8
  obtain ⟨_, hf4fc, hd4fc⟩ := Option.bind_eq_some_iff.mp dec_O4fc
  obtain ⟨_, hf500, hd500⟩ := Option.bind_eq_some_iff.mp dec_O500
  obtain ⟨_, hf504, hd504⟩ := Option.bind_eq_some_iff.mp dec_O504
  obtain ⟨_, hf508, hd508⟩ := Option.bind_eq_some_iff.mp dec_O508
  obtain ⟨_, hf50c, hd50c⟩ := Option.bind_eq_some_iff.mp dec_O50c
  obtain ⟨_, hf510, hd510⟩ := Option.bind_eq_some_iff.mp dec_O510
  obtain ⟨_, hf514, hd514⟩ := Option.bind_eq_some_iff.mp dec_O514
  obtain ⟨_, hf518, hd518⟩ := Option.bind_eq_some_iff.mp dec_O518
  obtain ⟨_, hf51c, hd51c⟩ := Option.bind_eq_some_iff.mp dec_O51c
  let off := off8 i
  let i0a := s.mem.read64 (p.i0 + off)
  let i0b := s.mem.read64 (p.i0 + off + 8#64)
  let i2a := s.mem.read64 (p.i2 + off)
  let i2b := s.mem.read64 (p.i2 + off + 8#64)
  let rf1 := s.regs.write 11#5 (p.i0 + off)
  let rf2 := (rf1.write 11#5 i0a).write 14#5 i0b
  let rf3 := rf2.write 12#5 (p.i2 + off)
  let rf4 := (rf3.write 12#5 i2a).write 15#5 i2b
  let s1 : State := { s with pc := 0x1f004bc#64, regs := rf1 }
  let s2 : State := { s with pc := 0x1f004c0#64, regs := rf2 }
  let s3 : State := { s with pc := 0x1f004c4#64, regs := rf3 }
  let s4 : State := { s with pc := 0x1f004c8#64, regs := rf4 }
  have hrf4_other : ∀ j : BitVec 5, j ≠ 11#5 → j ≠ 12#5 → j ≠ 14#5 → j ≠ 15#5 → rf4.read j = s.regs.read j := by
    intro j h11 h12 h14 h15
    simp [rf4, rf3, rf2, rf1, read_write_ne _ h15, read_write_ne _ h12, read_write_ne _ h14, read_write_ne _ h11]
  have st0 : HwS s s1 := by
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hl (hpc ▸ hf4b8) hd4b8) (by intro h; cases h)
    rw [exec_add_reg0 s (by decide) (by decide) (by decide)] at this
    simpa [s1, rf1, off, hx23, hx16, hpc, State.advancePC, setR] using this
  have st1 : HwS s1 s2 := by
    have := hwStep_of_fetch (s := s1) hrun (fetchMem_of_loaded hl hf4bc hd4bc) (by intro h; cases h)
    rw [exec_ldp64_off s1 (by decide) (by decide) (by decide) 0#64
      (by simpa [s1, rf1, off] using hmok.rdI0 i (by omega))
      (by simpa [s1, rf1, off, addr_add_off8_8] using hmok.rdI0 (i + 1) (by omega))] at this
    simpa [s1, s2, rf2, rf1, i0a, i0b, State.advancePC, setR] using this
  have st2 : HwS s2 s3 := by
    have h25 : rf2.read 25#5 = p.i2 := by
      simp [rf2, rf1, read_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 14#5),
        read_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 11#5), hx25]
    have h16 : rf2.read 16#5 = off := by
      simp [rf2, rf1, read_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 14#5),
        read_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 11#5), hx16, off]
    have := hwStep_of_fetch (s := s2) hrun (fetchMem_of_loaded hl hf4c0 hd4c0) (by intro h; cases h)
    rw [exec_add_reg0 s2 (by decide) (by decide) (by decide)] at this
    simpa [s2, s3, rf3, h25, h16, State.advancePC, setR] using this
  have st3 : HwS s3 s4 := by
    have := hwStep_of_fetch (s := s3) hrun (fetchMem_of_loaded hl hf4c4 hd4c4) (by intro h; cases h)
    rw [exec_ldp64_off s3 (by decide) (by decide) (by decide) 0#64
      (by simpa [s3, rf3, off] using hmok.rdI2 i (by omega))
      (by simpa [s3, rf3, off, addr_add_off8_8] using hmok.rdI2 (i + 1) (by omega))] at this
    simpa [s3, s4, rf4, rf3, i2a, i2b, State.advancePC, setR] using this
  have hD5 : ∀ k < 5, DR.mem (0x1f004c8#64 + BitVec.ofNat 64 (4 * k)) := fun k hk => by
    have he : 0x1f004c8#64 + BitVec.ofNat 64 (4 * k) = 0x1f00330#64 + BitVec.ofNat 64 (0x198 + 4 * k) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [he]; exact memDR_opt (0x198 + 4 * k) (by omega)
  have stB := steps_bounds_quad (D := DR) (c := tbApplyOptCode) (s := s4) (pc := 0x1f004c8#64) (failPc := 0x1f0052c#64)
    (r1 := 11#5) (r2 := 14#5) (r3 := 12#5) (r4 := 15#5) (rN := 9#5)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hrun hl hD5 rfl rfl rfl rfl rfl
  have hrf4_9  : s4.regs.read 9#5  = BitVec.ofNat 64 n := by rw [show s4.regs = rf4 from rfl, hrf4_other 9#5 (by decide) (by decide) (by decide) (by decide), hx9]
  have hrf4_11 : s4.regs.read 11#5 = i0a := by
    simp [s4, rf4, rf3, rf2, read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 15#5),
      read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 12#5),
      read_write_ne _ (by decide : (11#5 : BitVec 5) ≠ 14#5)]
  have hrf4_14 : s4.regs.read 14#5 = i0b := by
    simp [s4, rf4, rf3, rf2, read_write_ne _ (by decide : (14#5 : BitVec 5) ≠ 15#5),
      read_write_ne _ (by decide : (14#5 : BitVec 5) ≠ 12#5)]
  have hrf4_12 : s4.regs.read 12#5 = i2a := by
    simp [s4, rf4, read_write_ne _ (by decide : (12#5 : BitVec 5) ≠ 15#5)]
  have hrf4_15 : s4.regs.read 15#5 = i2b := by simp [s4, rf4]
  simp only [hrf4_9, hrf4_11, hrf4_14, hrf4_12, hrf4_15] at stB
  have stPre : Core.Steps HwS (InD DR) s s4 :=
    .step ⟨memDR_of 0x1f004b8#64 hpc (by decide), hrun⟩ st0
    (.step ⟨memDR_of 0x1f004bc#64 rfl (by decide), hrun⟩ st1
    (.step ⟨memDR_of 0x1f004c0#64 rfl (by decide), hrun⟩ st2
    (.step ⟨memDR_of 0x1f004c4#64 rfl (by decide), hrun⟩ st3 (.refl _))))
  generalize hpsB :
    (if ConditionHolds .CC
        (if ConditionHolds .CC
            (if ConditionHolds .CC (AddWithCarry64 i0a (~~~(BitVec.ofNat 64 n)) true).2
             then (AddWithCarry64 i0b (~~~(BitVec.ofNat 64 n)) true).2 else PState.ofBits4 2#4)
         then (AddWithCarry64 i2a (~~~(BitVec.ofNat 64 n)) true).2 else PState.ofBits4 2#4)
     then (AddWithCarry64 i2b (~~~(BitVec.ofNat 64 n)) true).2 else PState.ofBits4 2#4) = psB at stB
  have hboEq : tbApplyBoundsOk p n i s.mem = !ConditionHolds .CS psB := by
    rw [← hpsB]; rfl
  cases hb : tbApplyBoundsOk p n i s.mem
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hb' : (!ConditionHolds .CS psB) = false := hboEq.symm.trans hb
    simp only [hb', Bool.false_eq_true, ↓reduceIte] at stB
    refine ⟨_, Core.Steps.trans stPre stB, rfl, hrun, rfl, rfl,
      by show rf4.read 16#5 = off8 i; rw [hrf4_other 16#5 (by decide) (by decide) (by decide) (by decide), hx16],
      fun j h11 h12 h14 h15 => hrf4_other j h11 h12 h14 h15⟩
  · simp only [↓reduceIte]
    have hb' : (!ConditionHolds .CS psB) = true := hboEq.symm.trans hb
    simp only [hb', ↓reduceIte] at stB
    -- Now execute the 17 NEON + loop-control instructions (`0x1f004dc..0x1f0051c`)!
    let vr  := s.mem.read128 (p.r + off)
    let vd  := s.mem.read128 (p.di + off)
    let r0a := s.mem.read64 (p.r + (i0a <<< 3))
    let r0b := s.mem.read64 (p.r + (i0b <<< 3))
    let vr0 := pack2d r0a r0b
    let vl  := s.mem.read128 (p.lo + off)
    let fm0 := simdFpThreeSame true true 1#2 0b11011#5 vr vr vd
    let r2a := s.mem.read64 (p.r + (i2a <<< 3))
    let r2b := s.mem.read64 (p.r + (i2b <<< 3))
    let vr2 := pack2d r2a r2b
    let fa1 := simdFpThreeSame true false 1#2 0b11001#5 fm0.1 vr0 vl
    let vu  := s.mem.read128 (p.up + off)
    let fa2 := simdFpThreeSame true false 1#2 0b11001#5 fa1.1 vr2 vu
    let f1 := s.fpsr ||| fm0.2
    let f2 := f1 ||| fa1.2
    let f3 := f2 ||| fa2.2
    let m' := s.mem.write128 (p.ret + off) fa2.1
    let vf0 := s.vregs.write 0#5 vr
    let vf1 := vf0.write 1#5 vd
    let vf2 := vf1.write 2#5 (r0a.zeroExtend 128)
    let vf3 := vf2.write 4#5 (r0b.zeroExtend 128)
    let vf4 := vf3.write 2#5 vr0
    let vf5 := vf4.write 3#5 vl
    let vf6 := vf5.write 0#5 fm0.1
    let vf7 := vf6.write 1#5 (r2a.zeroExtend 128)
    let vf8 := vf7.write 5#5 (r2b.zeroExtend 128)
    let vf9 := vf8.write 1#5 vr2
    let vf10 := vf9.write 0#5 fa1.1
    let vf11 := vf10.write 2#5 vu
    let vf12 := vf11.write 0#5 fa2.1
    let psCmp := (AddWithCarry64 (off8 (i + 2)) (~~~(off8 (2 * pairs))) true).2
    let s5  : State := { s with pc := 0x1f004dc#64, regs := rf4, pstate := psB }
    let s6  : State := { s with pc := 0x1f004e0#64, regs := rf4, vregs := vf0, pstate := psB }
    let s7  : State := { s with pc := 0x1f004e4#64, regs := rf4, vregs := vf1, pstate := psB }
    let s8  : State := { s with pc := 0x1f004e8#64, regs := rf4, vregs := vf2, pstate := psB }
    let s9  : State := { s with pc := 0x1f004ec#64, regs := rf4, vregs := vf3, pstate := psB }
    let s10 : State := { s with pc := 0x1f004f0#64, regs := rf4, vregs := vf4, pstate := psB }
    let s11 : State := { s with pc := 0x1f004f4#64, regs := rf4, vregs := vf5, pstate := psB }
    let s12 : State := { s with pc := 0x1f004f8#64, regs := rf4, vregs := vf6, pstate := psB, fpsr := f1 }
    let s13 : State := { s with pc := 0x1f004fc#64, regs := rf4, vregs := vf7, pstate := psB, fpsr := f1 }
    let s14 : State := { s with pc := 0x1f00500#64, regs := rf4, vregs := vf8, pstate := psB, fpsr := f1 }
    let s15 : State := { s with pc := 0x1f00504#64, regs := rf4, vregs := vf9, pstate := psB, fpsr := f1 }
    let s16 : State := { s with pc := 0x1f00508#64, regs := rf4, vregs := vf10, pstate := psB, fpsr := f2 }
    let s17 : State := { s with pc := 0x1f0050c#64, regs := rf4, vregs := vf11, pstate := psB, fpsr := f2 }
    let s18 : State := { s with pc := 0x1f00510#64, regs := rf4, vregs := vf12, pstate := psB, fpsr := f3 }
    let s19 : State := { s with pc := 0x1f00514#64, regs := rf4, vregs := vf12, pstate := psB, fpsr := f3, mem := m' }
    let s20 : State := { s with pc := 0x1f00518#64, regs := rf4.write 16#5 (off8 (i + 2)), vregs := vf12, pstate := psB, fpsr := f3, mem := m' }
    let s21 : State := { s with pc := 0x1f0051c#64, regs := rf4.write 16#5 (off8 (i + 2)), vregs := vf12, pstate := psCmp, fpsr := f3, mem := m' }
    let s22 : State := { s with pc := if i + 2 < 2 * pairs then 0x1f004b8#64 else 0x1f00520#64,
                                regs := rf4.write 16#5 (off8 (i + 2)), vregs := vf12, pstate := psCmp, fpsr := f3, mem := m' }
    have hrf4_10 : rf4.read 10#5 = p.r := by rw [hrf4_other 10#5 (by decide) (by decide) (by decide) (by decide), hx10]
    have hrf4_16 : rf4.read 16#5 = off := by rw [hrf4_other 16#5 (by decide) (by decide) (by decide) (by decide), hx16]
    have hrf4_17 : rf4.read 17#5 = off8 (2 * pairs) := by rw [hrf4_other 17#5 (by decide) (by decide) (by decide) (by decide), hx17]
    have hrf4_22 : rf4.read 22#5 = p.ret := by rw [hrf4_other 22#5 (by decide) (by decide) (by decide) (by decide), hx22]
    have hrf4_24 : rf4.read 24#5 = p.up := by rw [hrf4_other 24#5 (by decide) (by decide) (by decide) (by decide), hx24]
    have hrf4_27 : rf4.read 27#5 = p.lo := by rw [hrf4_other 27#5 (by decide) (by decide) (by decide) (by decide), hx27]
    have hrf4_28 : rf4.read 28#5 = p.di := by rw [hrf4_other 28#5 (by decide) (by decide) (by decide) (by decide), hx28]
    have h16R : s.mem.canRead (p.r + off) 16 = true :=
      canRead16_of_pair (hmok.rdR i (by omega)) (by rw [addr_add_off8_8]; exact hmok.rdR (i + 1) (by omega))
    have h16D : s.mem.canRead (p.di + off) 16 = true :=
      canRead16_of_pair (hmok.rdDi i (by omega)) (by rw [addr_add_off8_8]; exact hmok.rdDi (i + 1) (by omega))
    have h16L : s.mem.canRead (p.lo + off) 16 = true :=
      canRead16_of_pair (hmok.rdLo i (by omega)) (by rw [addr_add_off8_8]; exact hmok.rdLo (i + 1) (by omega))
    have h16U : s.mem.canRead (p.up + off) 16 = true :=
      canRead16_of_pair (hmok.rdUp i (by omega)) (by rw [addr_add_off8_8]; exact hmok.rdUp (i + 1) (by omega))
    have h16W : s.mem.canWrite (p.ret + off) 16 = true :=
      canWrite16_of_pair (hmok.wrRet i (by omega)) (by rw [addr_add_off8_8]; exact hmok.wrRet (i + 1) (by omega))
    have hl' : tbApplyOptCode.LoadedA m' := loadedA_write128 hl h16W
    have st5 : HwS s5 s6 := by
      have := hwStep_of_fetch (s := s5) hrun (fetchMem_of_loaded hl hf4dc hd4dc) (by intro h; cases h)
      rw [exec_ldr_q_reg s5 0#5 (by decide) (by decide) (by simpa [s5, hrf4_10, hrf4_16] using h16R)] at this
      simp only [s5, hrf4_10, hrf4_16, State.advancePC] at this; exact this
    have st6 : HwS s6 s7 := by
      have := hwStep_of_fetch (s := s6) hrun (fetchMem_of_loaded hl hf4e0 hd4e0) (by intro h; cases h)
      rw [exec_ldr_q_reg s6 1#5 (by decide) (by decide) (by simpa [s6, hrf4_28, hrf4_16] using h16D)] at this
      simp only [s6, hrf4_28, hrf4_16, State.advancePC] at this; exact this
    have st7 : HwS s7 s8 := by
      have := hwStep_of_fetch (s := s7) hrun (fetchMem_of_loaded hl hf4e4 hd4e4) (by intro h; cases h)
      rw [exec_ldr_d_reg_lsl3 s7 2#5 (by decide) (by decide) (by simpa [s7, hrf4_10, show rf4.read 11#5 = i0a from hrf4_11] using hmok.rdRIdx i0a)] at this
      simp only [s7, hrf4_10, show rf4.read 11#5 = i0a from hrf4_11, State.advancePC] at this; exact this
    have st8 : HwS s8 s9 := by
      have := hwStep_of_fetch (s := s8) hrun (fetchMem_of_loaded hl hf4e8 hd4e8) (by intro h; cases h)
      rw [exec_ldr_d_reg_lsl3 s8 4#5 (by decide) (by decide) (by simpa [s8, hrf4_10, show rf4.read 14#5 = i0b from hrf4_14] using hmok.rdRIdx i0b)] at this
      simp only [s8, hrf4_10, show rf4.read 14#5 = i0b from hrf4_14, State.advancePC] at this; exact this
    have st9 : HwS s9 s10 := by
      have h2 : s9.readVReg64 2#5 = r0a := by
        show (setD (setD { s with vregs := vf1 } 2#5 r0a) 4#5 r0b).readVReg64 2#5 = r0a
        rw [readVReg64_setD_ne _ (by decide), readVReg64_setD_eq]
      have h4 : s9.readVReg64 4#5 = r0b := by
        show (setD { s with vregs := vf2 } 4#5 r0b).readVReg64 4#5 = r0b; rw [readVReg64_setD_eq]
      have := hwStep_of_fetch (s := s9) hrun (fetchMem_of_loaded hl hf4ec hd4ec) (by intro h; cases h)
      rw [exec_zip1_2d s9 2#5 2#5 4#5, h2, h4] at this
      simp only [s9, State.advancePC] at this; exact this
    have st10 : HwS s10 s11 := by
      have := hwStep_of_fetch (s := s10) hrun (fetchMem_of_loaded hl hf4f0 hd4f0) (by intro h; cases h)
      rw [exec_ldr_q_reg s10 3#5 (by decide) (by decide) (by simpa [s10, hrf4_27, hrf4_16] using h16L)] at this
      simp only [s10, hrf4_27, hrf4_16, State.advancePC] at this; exact this
    have st11 : HwS s11 s12 := by
      have hv0 : s11.readVReg128 0#5 = vr := by
        show vf5.read 0#5 = vr
        rw [vread_write_ne _ (by decide), vread_write_ne _ (by decide), vread_write_ne _ (by decide),
            vread_write_ne _ (by decide), vread_write_ne _ (by decide), vread_write_eq]
      have hv1 : s11.readVReg128 1#5 = vd := by
        show vf5.read 1#5 = vd
        rw [vread_write_ne _ (by decide), vread_write_ne _ (by decide), vread_write_ne _ (by decide),
            vread_write_ne _ (by decide), vread_write_eq]
      have := hwStep_of_fetch (s := s11) hrun (fetchMem_of_loaded hl hf4f4 hd4f4) (by intro h; cases h)
      rw [exec_fmul_2d s11 0#5 0#5 1#5, hv0, hv1] at this
      simp only [s11, State.advancePC, State.orFpsr] at this; exact this
    have st12 : HwS s12 s13 := by
      have := hwStep_of_fetch (s := s12) hrun (fetchMem_of_loaded hl hf4f8 hd4f8) (by intro h; cases h)
      rw [exec_ldr_d_reg_lsl3 s12 1#5 (by decide) (by decide) (by simpa [s12, hrf4_10, show rf4.read 12#5 = i2a from hrf4_12] using hmok.rdRIdx i2a)] at this
      simp only [s12, hrf4_10, show rf4.read 12#5 = i2a from hrf4_12, State.advancePC] at this; exact this
    have st13 : HwS s13 s14 := by
      have := hwStep_of_fetch (s := s13) hrun (fetchMem_of_loaded hl hf4fc hd4fc) (by intro h; cases h)
      rw [exec_ldr_d_reg_lsl3 s13 5#5 (by decide) (by decide) (by simpa [s13, hrf4_10, show rf4.read 15#5 = i2b from hrf4_15] using hmok.rdRIdx i2b)] at this
      simp only [s13, hrf4_10, show rf4.read 15#5 = i2b from hrf4_15, State.advancePC] at this; exact this
    have st14 : HwS s14 s15 := by
      have h1 : s14.readVReg64 1#5 = r2a := by
        show (setD (setD { s with vregs := vf6 } 1#5 r2a) 5#5 r2b).readVReg64 1#5 = r2a
        rw [readVReg64_setD_ne _ (by decide), readVReg64_setD_eq]
      have h5 : s14.readVReg64 5#5 = r2b := by
        show (setD { s with vregs := vf7 } 5#5 r2b).readVReg64 5#5 = r2b; rw [readVReg64_setD_eq]
      have := hwStep_of_fetch (s := s14) hrun (fetchMem_of_loaded hl hf500 hd500) (by intro h; cases h)
      rw [exec_zip1_2d s14 1#5 1#5 5#5, h1, h5] at this
      simp only [s14, State.advancePC] at this; exact this
    have st15 : HwS s15 s16 := by
      have hv0 : s15.readVReg128 0#5 = fm0.1 := by
        show vf9.read 0#5 = fm0.1
        rw [vread_write_ne _ (by decide), vread_write_ne _ (by decide), vread_write_ne _ (by decide), vread_write_eq]
      have hv2 : s15.readVReg128 2#5 = vr0 := by
        show vf9.read 2#5 = vr0
        rw [vread_write_ne _ (by decide), vread_write_ne _ (by decide), vread_write_ne _ (by decide),
            vread_write_ne _ (by decide), vread_write_ne _ (by decide), vread_write_eq]
      have hv3 : s15.readVReg128 3#5 = vl := by
        show vf9.read 3#5 = vl
        rw [vread_write_ne _ (by decide), vread_write_ne _ (by decide), vread_write_ne _ (by decide),
            vread_write_ne _ (by decide), vread_write_eq]
      have := hwStep_of_fetch (s := s15) hrun (fetchMem_of_loaded hl hf504 hd504) (by intro h; cases h)
      rw [exec_fmla_2d s15 0#5 2#5 3#5, hv0, hv2, hv3] at this
      simp only [s15, State.advancePC, State.orFpsr] at this; exact this
    have st16 : HwS s16 s17 := by
      have := hwStep_of_fetch (s := s16) hrun (fetchMem_of_loaded hl hf508 hd508) (by intro h; cases h)
      rw [exec_ldr_q_reg s16 2#5 (by decide) (by decide) (by simpa [s16, hrf4_24, hrf4_16] using h16U)] at this
      simp only [s16, hrf4_24, hrf4_16, State.advancePC] at this; exact this
    have st17 : HwS s17 s18 := by
      have hv0 : s17.readVReg128 0#5 = fa1.1 := by
        show vf11.read 0#5 = fa1.1
        rw [vread_write_ne _ (by decide), vread_write_eq]
      have hv1 : s17.readVReg128 1#5 = vr2 := by
        show vf11.read 1#5 = vr2
        rw [vread_write_ne _ (by decide), vread_write_ne _ (by decide), vread_write_eq]
      have hv2 : s17.readVReg128 2#5 = vu := by
        show vf11.read 2#5 = vu; rw [vread_write_eq]
      have := hwStep_of_fetch (s := s17) hrun (fetchMem_of_loaded hl hf50c hd50c) (by intro h; cases h)
      rw [exec_fmla_2d s17 0#5 1#5 2#5, hv0, hv1, hv2] at this
      simp only [s17, State.advancePC, State.orFpsr] at this; exact this
    have st18 : HwS s18 s19 := by
      have hv0 : s18.readVReg128 0#5 = fa2.1 := by
        show vf12.read 0#5 = fa2.1; rw [vread_write_eq]
      have := hwStep_of_fetch (s := s18) hrun (fetchMem_of_loaded hl hf510 hd510) (by intro h; cases h)
      rw [exec_str_q_reg s18 0#5 (by decide) (by decide) (by simpa [s18, hrf4_22, hrf4_16] using h16W), hv0] at this
      simp only [s18, hrf4_22, hrf4_16, State.advancePC, State.setMem] at this; exact this
    have st19 : HwS s19 s20 := by
      have := hwStep_of_fetch (s := s19) hrun (fetchMem_of_loaded hl' hf514 hd514) (by intro h; cases h)
      rw [exec_add_imm64 s19 (by decide) (by decide) 16#12] at this
      have hadd16 : off + (16#12).zeroExtend 64 = off8 (i + 2) := by
        simpa [off] using off8_add16 i
      simp only [s19, hrf4_16, hadd16, State.advancePC] at this; exact this
    have st20 : HwS s20 s21 := by
      have := hwStep_of_fetch (s := s20) hrun (fetchMem_of_loaded hl' hf518 hd518) (by intro h; cases h)
      rw [exec_cmp_reg s20 (by decide) (by decide)] at this
      simp only [s20, read_write_eq, read_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 16#5),
        hrf4_17, State.advancePC, State.setPState] at this; exact this
    have hcc : ConditionHolds .CC psCmp = decide (i + 2 < 2 * pairs) := by
      have h := cmp_lo_ofNat (8 * (i + 2)) (8 * (2 * pairs)) (by omega) (by omega)
      simpa [psCmp, off8, show (8 * (i + 2) < 8 * (2 * pairs)) ↔ (i + 2 < 2 * pairs) by omega] using h
    have st21 : HwS s21 s22 := by
      by_cases hlt : i + 2 < 2 * pairs
      · have hc : ConditionHolds .CC s21.pstate = true := by simp [s21, hcc, hlt]
        have := hwStep_bCond_to (s := s21) hrun (fetchMem_of_loaded hl' hf51c hd51c) hc (add_sub_cancel_bv _ _)
        simpa [s21, s22, hlt] using this
      · have hc : ConditionHolds .CC s21.pstate = false := by simp [s21, hcc, hlt]
        have := hwStep_bCond_fall (s := s21) hrun (fetchMem_of_loaded hl' hf51c hd51c) hc rfl
        simpa [s21, s22, hlt] using this
    have hmemEq : m' = tbApplyVecStep p s.mem i := by
      have hfm : fm0.1 = neonFmul2d vr vd := fmul_2d_dst_irrel vr vr vd
      have hfa1 : fa1.1 = neonFmla2d fm0.1 vr0 vl := rfl
      have hfa2 : fa2.1 = neonFmla2d fa1.1 vr2 vu := rfl
      rw [hfa1, hfm] at hfa2
      show s.mem.write128 (p.ret + off) fa2.1 = tbApplyVecStep p s.mem i
      rw [hfa2]; rfl
    have stBody : Core.Steps HwS (InD DR) s5 s22 :=
      .step ⟨memDR_of 0x1f004dc#64 rfl (by decide), hrun⟩ st5
      (.step ⟨memDR_of 0x1f004e0#64 rfl (by decide), hrun⟩ st6
      (.step ⟨memDR_of 0x1f004e4#64 rfl (by decide), hrun⟩ st7
      (.step ⟨memDR_of 0x1f004e8#64 rfl (by decide), hrun⟩ st8
      (.step ⟨memDR_of 0x1f004ec#64 rfl (by decide), hrun⟩ st9
      (.step ⟨memDR_of 0x1f004f0#64 rfl (by decide), hrun⟩ st10
      (.step ⟨memDR_of 0x1f004f4#64 rfl (by decide), hrun⟩ st11
      (.step ⟨memDR_of 0x1f004f8#64 rfl (by decide), hrun⟩ st12
      (.step ⟨memDR_of 0x1f004fc#64 rfl (by decide), hrun⟩ st13
      (.step ⟨memDR_of 0x1f00500#64 rfl (by decide), hrun⟩ st14
      (.step ⟨memDR_of 0x1f00504#64 rfl (by decide), hrun⟩ st15
      (.step ⟨memDR_of 0x1f00508#64 rfl (by decide), hrun⟩ st16
      (.step ⟨memDR_of 0x1f0050c#64 rfl (by decide), hrun⟩ st17
      (.step ⟨memDR_of 0x1f00510#64 rfl (by decide), hrun⟩ st18
      (.step ⟨memDR_of 0x1f00514#64 rfl (by decide), hrun⟩ st19
      (.step ⟨memDR_of 0x1f00518#64 rfl (by decide), hrun⟩ st20
      (.step ⟨memDR_of 0x1f0051c#64 rfl (by decide), hrun⟩ st21 (.refl _)))))))))))))))))
    refine ⟨s22, Core.Steps.trans (Core.Steps.trans stPre stB) stBody, rfl, hrun, rfl, hmemEq,
      by simp [s22], fun j h11 h12 h14 h15 h16 => by simp [s22, read_write_ne _ h16, hrf4_other j h11 h12 h14 h15]⟩

/-- Resume from `0x1f0052c` (`lsr x26, x16, #3; b 0x19ef478`) and run scalar remainder to `0x19ef534`! -/
private theorem opt_resume_to_exit {Z : Word → Prop} {x20 x21 mesher layout : Word}
    {p : TbApplyPtrs} {n i : Nat} {s : State}
    (hpc : s.pc = 0x1f0052c#64) (hrun : s.status = .Running)
    (hlH : tbApplyHookCode.LoadedA s.mem) (hlO : tbApplyOptCode.LoadedA s.mem)
    (hn32 : n < 2 ^ 32) (hi : i ≤ n) (hmnz : mesher ≠ 0#64) (hlnz : layout ≠ 0#64)
    (hmeta : tbApplyMetaGuards p.ret x21 mesher layout x20 n = true)
    (hmok : FastMemOk Z x20 x21 mesher layout p n s.mem)
    (hx8 : s.regs.read 8#5 = layout) (hx16 : s.regs.read 16#5 = off8 i)
    (hx19 : s.regs.read 19#5 = mesher) (hx20 : s.regs.read 20#5 = x20)
    (hx21 : s.regs.read 21#5 = x21) (hx22 : s.regs.read 22#5 = p.ret)
    (hx23 : s.regs.read 23#5 = p.i0) (hx24 : s.regs.read 24#5 = p.up)
    (hx25 : s.regs.read 25#5 = p.i2) (hx27 : s.regs.read 27#5 = p.lo)
    (hx28 : s.regs.read 28#5 = p.di) :
    ∃ sEnd,
      Core.Steps HwS (InD DR) s sEnd ∧
      sEnd.pc = 0x19ef534#64 ∧ sEnd.status = .Running ∧ sEnd.sp = s.sp ∧
      sEnd.mem = tbApplyScalarLoop p i (n - i) s.mem ∧
      (∀ j : BitVec 5, j.toNat ≥ 19 → j ≠ 26#5 → sEnd.regs.read j = s.regs.read j) := by
  obtain ⟨_, hf52c, hd52c⟩ := Option.bind_eq_some_iff.mp dec_O52c
  obtain ⟨_, hf530, hd530⟩ := Option.bind_eq_some_iff.mp dec_O530
  let s1 : State := { s with pc := 0x1f00530#64, regs := s.regs.write 26#5 (BitVec.ofNat 64 i) }
  let s2 : State := { s with pc := 0x19ef478#64, regs := s.regs.write 26#5 (BitVec.ofNat 64 i) }
  have st0 : HwS s s1 := by
    have := hwStep_of_fetch (s := s) hrun (fetchMem_of_loaded hlO (hpc ▸ hf52c) hd52c) (by intro h; cases h)
    rw [exec_lsr3_64 s (by decide) (by decide), hx16, off8_lsr3 i (by omega)] at this
    simpa [s1, hpc, State.advancePC, setR] using this
  have st1 : HwS s1 s2 :=
    hwStep_b_to (s := s1) hrun (fetchMem_of_loaded hlO hf530 hd530)
  have hHookEq := tbApplyHook_fetch_eq_orig
  obtain ⟨sEnd, stSc, hpcE, hrunE, hspE, hmemE, hregE⟩ :=
    scalar_loop_to_exit (D := DR) (c := tbApplyHookCode) (Z := Z) hHookEq (fun _ h => memDR_of_DL h)
      hn32 hmnz hlnz hmeta (n - i) i s2 (by omega) rfl hrun hlH hmok
      (by simp [s2, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 26#5), hx8])
      (by simp [s2, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 26#5), hx19])
      (by simp [s2, read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 26#5), hx20])
      (by simp [s2, read_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 26#5), hx21])
      (by simp [s2, read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 26#5), hx22])
      (by simp [s2, read_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 26#5), hx23])
      (by simp [s2, read_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 26#5), hx24])
      (by simp [s2, read_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 26#5), hx25])
      (by simp [s2])
      (by simp [s2, read_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 26#5), hx27])
      (by simp [s2, read_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 26#5), hx28])
  exact ⟨sEnd,
    .step ⟨memDR_of 0x1f0052c#64 hpc (by decide), hrun⟩ st0
      (.step ⟨memDR_of 0x1f00530#64 rfl (by decide), hrun⟩ st1 stSc),
    hpcE, hrunE, hspE, hmemE, fun j hj h26 => by
      rw [hregE j hj h26]; simp [s2, read_write_ne _ h26]⟩

/-- Full `.Ltb_vec` loop (`rem` remaining 2-wide pairs starting at `i = 2 * (pairs - rem)`)
    through epilogue / fallback resume, ALWAYS exiting at `0x19ef534` with exact memory
    `tbApplyVecLoop p n i rem s.mem`! -/
private theorem opt_vec_loop_to_exit {Z : Word → Prop} {x20 x21 mesher layout : Word}
    {p : TbApplyPtrs} {n pairs : Nat}
    (hn32 : n < 2 ^ 32) (hpairs : 2 * pairs ≤ n) (hmnz : mesher ≠ 0#64) (hlnz : layout ≠ 0#64)
    (hmeta : tbApplyMetaGuards p.ret x21 mesher layout x20 n = true) :
    ∀ (rem i : Nat) (s : State),
      0 < rem → i + 2 * rem = 2 * pairs →
      s.pc = 0x1f004b8#64 → s.status = .Running →
      tbApplyHookCode.LoadedA s.mem → tbApplyOptCode.LoadedA s.mem →
      FastMemOk Z x20 x21 mesher layout p n s.mem →
      s.regs.read 8#5 = layout → s.regs.read 9#5 = BitVec.ofNat 64 n →
      s.regs.read 10#5 = p.r → s.regs.read 16#5 = off8 i →
      s.regs.read 17#5 = off8 (2 * pairs) → s.regs.read 19#5 = mesher →
      s.regs.read 20#5 = x20 → s.regs.read 21#5 = x21 →
      s.regs.read 22#5 = p.ret → s.regs.read 23#5 = p.i0 →
      s.regs.read 24#5 = p.up → s.regs.read 25#5 = p.i2 →
      s.regs.read 27#5 = p.lo → s.regs.read 28#5 = p.di →
      ∃ sEnd,
        Core.Steps HwS (InD DR) s sEnd ∧
        sEnd.pc = 0x19ef534#64 ∧ sEnd.status = .Running ∧ sEnd.sp = s.sp ∧
        sEnd.mem = tbApplyVecLoop p n i rem s.mem ∧
        (∀ j : BitVec 5, j.toNat ≥ 19 → j ≠ 26#5 → sEnd.regs.read j = s.regs.read j) := by
  intro rem
  induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem ih =>
    intro i s _ hEq hpc hrun hlH hlO hmok hx8 hx9 hx10 hx16 hx17 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx27 hx28
    have hiter := opt_vec_iter (Z := Z) (x20 := x20) (x21 := x21) (mesher := mesher) (layout := layout)
      (p := p) (n := n) (pairs := pairs) (i := i) (s := s)
      hpc hrun hlO hn32 (by omega) hpairs hmok hx9 hx10 hx16 hx17 hx22 hx23 hx24 hx25 hx27 hx28
    unfold tbApplyVecLoop
    cases hb : tbApplyBoundsOk p n i s.mem
    · -- Bounds check failed mid-loop: resume scalar at `i`!
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hiter ⊢
      obtain ⟨s1, st1, hpc1, hrun1, hsp1, hmem1, hx16_1, hreg1⟩ := hiter
      have hPres : ∀ j : BitVec 5, j ≠ 11#5 → j ≠ 12#5 → j ≠ 14#5 → j ≠ 15#5 → j ≠ 16#5 → s1.regs.read j = s.regs.read j := fun j h11 h12 h14 h15 _ => hreg1 j h11 h12 h14 h15
      obtain ⟨sEnd, st2, hpcE, hrunE, hspE, hmemE, hregE⟩ :=
        opt_resume_to_exit (Z := Z) (x20 := x20) (x21 := x21) (mesher := mesher) (layout := layout)
          (p := p) (n := n) (i := i) (s := s1) hpc1 hrun1 (hmem1 ▸ hlH) (hmem1 ▸ hlO) hn32 (by omega) hmnz hlnz hmeta
          (hmem1 ▸ hmok)
          (by rw [hPres 8#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx8]) hx16_1
          (by rw [hPres 19#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx19])
          (by rw [hPres 20#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx20])
          (by rw [hPres 21#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx21])
          (by rw [hPres 22#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx22])
          (by rw [hPres 23#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx23])
          (by rw [hPres 24#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx24])
          (by rw [hPres 25#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx25])
          (by rw [hPres 27#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx27])
          (by rw [hPres 28#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx28])
      refine ⟨sEnd, Core.Steps.trans st1 st2, hpcE, hrunE, hspE.trans hsp1, by rw [hmemE, hmem1], fun j hj h26 => ?_⟩
      rw [hregE j hj h26]
      exact hPres j (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj)
        (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj)
    · -- Bounds check passed: wrote `tbApplyVecStep p s.mem i`!
      simp only [hb, ↓reduceIte] at hiter ⊢
      obtain ⟨s1, st1, hpc1, hrun1, hsp1, hmem1, hx16_1, hreg1⟩ := hiter
      have h16W : s.mem.canWrite (p.ret + off8 i) 16 = true :=
        canWrite16_of_pair (hmok.wrRet i (by omega)) (by rw [addr_add_off8_8]; exact hmok.wrRet (i + 1) (by omega))
      have hlH1 : tbApplyHookCode.LoadedA s1.mem := by rw [hmem1]; exact loadedA_write128 hlH h16W
      have hlO1 : tbApplyOptCode.LoadedA s1.mem := by rw [hmem1]; exact loadedA_write128 hlO h16W
      have hmok1 : FastMemOk Z x20 x21 mesher layout p n s1.mem := by
        rw [hmem1]; exact fastMemOk_write128 (by omega) (by omega) hmeta hmok _
      cases rem with
      | zero =>
        -- Loop finished: `s1.pc = 0x1f00520`, `i + 2 = 2 * pairs`
        have hdone : ¬ (i + 2 < 2 * pairs) := by omega
        have hiEnd : i + 2 = 2 * pairs := by omega
        simp only [hdone, ↓reduceIte] at hpc1
        obtain ⟨_, hf520, hd520⟩ := Option.bind_eq_some_iff.mp dec_O520
        obtain ⟨_, hf524, hd524⟩ := Option.bind_eq_some_iff.mp dec_O524
        obtain ⟨_, hf528, hd528⟩ := Option.bind_eq_some_iff.mp dec_O528
        obtain ⟨_, hf534, hd534⟩ := Option.bind_eq_some_iff.mp dec_O534
        let psEnd := (AddWithCarry64 (BitVec.ofNat 64 (i + 2)) (~~~(BitVec.ofNat 64 n)) true).2
        let s2 : State := { s1 with pc := 0x1f00524#64, regs := s1.regs.write 0#5 (BitVec.ofNat 64 (i + 2)) }
        let s3 : State := { s1 with pc := 0x1f00528#64, regs := s1.regs.write 0#5 (BitVec.ofNat 64 (i + 2)), pstate := psEnd }
        have st2 : HwS s1 s2 := by
          have := hwStep_of_fetch (s := s1) hrun1 (fetchMem_of_loaded hlO1 (hpc1 ▸ hf520) hd520) (by intro h; cases h)
          rw [exec_lsr3_64 s1 (by decide) (by decide), hx16_1, off8_lsr3 (i + 2) (by omega)] at this
          simpa [s2, hpc1, State.advancePC, setR] using this
        have h9_1 : s1.regs.read 9#5 = BitVec.ofNat 64 n := by
          rw [hreg1 9#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx9]
        have st3 : HwS s2 s3 := by
          have := hwStep_of_fetch (s := s2) hrun1 (fetchMem_of_loaded hlO1 hf524 hd524) (by intro h; cases h)
          rw [exec_cmp_reg s2 (by decide) (by decide)] at this
          simpa [s2, s3, psEnd, read_write_eq, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 0#5), h9_1,
            State.advancePC, State.setPState] using this
        by_cases heven : n ≤ i + 2
        · -- Even `n = i + 2`: `b.hs 0x1f00534; b 0x19ef534`!
          have hhs : ConditionHolds .CS s3.pstate = true := by
            simp only [s3, psEnd, cmp_hs_ofNat (i + 2) n (by omega) (by omega)]; simp [heven]
          let s4 : State := { s1 with pc := 0x1f00534#64, regs := s1.regs.write 0#5 (BitVec.ofNat 64 (i + 2)), pstate := psEnd }
          let s5 : State := { s1 with pc := 0x19ef534#64, regs := s1.regs.write 0#5 (BitVec.ofNat 64 (i + 2)), pstate := psEnd }
          have st4 : HwS s3 s4 := hwStep_bCond_to (s := s3) hrun1 (fetchMem_of_loaded hlO1 hf528 hd528) hhs (add_sub_cancel_bv _ _)
          have st5 : HwS s4 s5 := hwStep_b_to (s := s4) hrun1 (fetchMem_of_loaded hlO1 hf534 hd534)
          have hrem0 : n - (i + 2) = 0 := by omega
          refine ⟨s5, Core.Steps.trans st1
            (.step ⟨memDR_of 0x1f00520#64 hpc1 (by decide), hrun1⟩ st2
            (.step ⟨memDR_of 0x1f00524#64 rfl (by decide), hrun1⟩ st3
            (.step ⟨memDR_of 0x1f00528#64 rfl (by decide), hrun1⟩ st4
            (.step ⟨memDR_of 0x1f00534#64 rfl (by decide), hrun1⟩ st5 (.refl _))))),
            rfl, hrun1, hsp1, by simp [s5, hmem1, tbApplyVecLoop, hrem0, tbApplyScalarLoop], fun j hj _ => ?_⟩
          have hj0 : j ≠ 0#5 := by intro h; subst h; simp at hj
          simp only [s5, read_write_ne _ hj0]
          exact hreg1 j (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj)
            (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj)
        · -- Odd `n`: fall through to `0x1f0052c` and run 1 scalar tail iter!
          have hhs : ConditionHolds .CS s3.pstate = false := by
            simp only [s3, psEnd, cmp_hs_ofNat (i + 2) n (by omega) (by omega)]; simp [heven]
          let s4 : State := { s1 with pc := 0x1f0052c#64, regs := s1.regs.write 0#5 (BitVec.ofNat 64 (i + 2)), pstate := psEnd }
          have st4 : HwS s3 s4 := hwStep_bCond_fall (s := s3) hrun1 (fetchMem_of_loaded hlO1 hf528 hd528) hhs rfl
          obtain ⟨sEnd, stRes, hpcE, hrunE, hspE, hmemE, hregE⟩ :=
            opt_resume_to_exit (Z := Z) (x20 := x20) (x21 := x21) (mesher := mesher) (layout := layout)
              (p := p) (n := n) (i := i + 2) (s := s4) rfl hrun1 hlH1 hlO1 hn32 (by omega) hmnz hlnz hmeta hmok1
              (by simp [s4, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 0#5), hreg1 8#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx8])
              (by simp [s4, read_write_ne _ (by decide : (16#5 : BitVec 5) ≠ 0#5), hx16_1])
              (by simp [s4, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 0#5), hreg1 19#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx19])
              (by simp [s4, read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 0#5), hreg1 20#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx20])
              (by simp [s4, read_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 0#5), hreg1 21#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx21])
              (by simp [s4, read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 0#5), hreg1 22#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx22])
              (by simp [s4, read_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 0#5), hreg1 23#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx23])
              (by simp [s4, read_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 0#5), hreg1 24#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx24])
              (by simp [s4, read_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 0#5), hreg1 25#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx25])
              (by simp [s4, read_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 0#5), hreg1 27#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx27])
              (by simp [s4, read_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 0#5), hreg1 28#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx28])
          refine ⟨sEnd, Core.Steps.trans st1
            (.step ⟨memDR_of 0x1f00520#64 hpc1 (by decide), hrun1⟩ st2
            (.step ⟨memDR_of 0x1f00524#64 rfl (by decide), hrun1⟩ st3
            (.step ⟨memDR_of 0x1f00528#64 rfl (by decide), hrun1⟩ st4 stRes))),
            hpcE, hrunE, hspE.trans hsp1, by simpa [s4, hmem1, tbApplyVecLoop] using hmemE, fun j hj h26 => ?_⟩
          rw [hregE j hj h26]
          have hj0 : j ≠ 0#5 := by intro h; subst h; simp at hj
          simp only [s4, read_write_ne _ hj0]
          exact hreg1 j (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj)
            (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj)
      | succ rem' =>
        have hlt : i + 2 < 2 * pairs := by omega
        simp only [hlt, ↓reduceIte] at hpc1
        obtain ⟨sEnd, stRest, hpcE, hrunE, hspE, hmemE, hregE⟩ :=
          ih (i + 2) s1 (by omega) (by omega) hpc1 hrun1 hlH1 hlO1 hmok1
            (by rw [hreg1 8#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx8])
            (by rw [hreg1 9#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx9])
            (by rw [hreg1 10#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx10])
            hx16_1
            (by rw [hreg1 17#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx17])
            (by rw [hreg1 19#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx19])
            (by rw [hreg1 20#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx20])
            (by rw [hreg1 21#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx21])
            (by rw [hreg1 22#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx22])
            (by rw [hreg1 23#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx23])
            (by rw [hreg1 24#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx24])
            (by rw [hreg1 25#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx25])
            (by rw [hreg1 27#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx27])
            (by rw [hreg1 28#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx28])
        refine ⟨sEnd, Core.Steps.trans st1 stRest, hpcE, hrunE, hspE.trans hsp1, by rw [hmemE, hmem1], fun j hj h26 => ?_⟩
        rw [hregE j hj h26]
        exact hreg1 j (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj)
          (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj)

/-! ## 6. Chaining the 10 `CHECK_DISJOINT` Guards (`0x1f00368..0x1f004ac`) -/

private theorem chain_disjoint_tb {s : State} {pc : Word} {b blen : BitVec 5}
    (hb : b ≠ 31#5) (hblen : blen ≠ 31#5)
    (hb0 : b ≠ 0#5) (hb1 : b ≠ 1#5) (hbl0 : blen ≠ 0#5) (hbl1 : blen ≠ 1#5)
    (hpc : s.pc = pc) (hrun : s.status = .Running) (hl : tbApplyOptCode.LoadedA s.mem)
    (hD : ∀ k < 8, DR.mem (pc + BitVec.ofNat 64 (4 * k)))
    (hi0 : (tbApplyOptCode.fetch pc).bind Arm64.decode = some (.addSubShift .W64 .ADDS (.gpr 0#5) (.gpr 22#5) (.gpr 17#5) .LSL 0))
    (hi1 : (tbApplyOptCode.fetch (pc + 4#64)).bind Arm64.decode = some (.bCond .CS (0x1f00530#64 - (pc + 4#64))))
    (hi2 : (tbApplyOptCode.fetch (pc + 8#64)).bind Arm64.decode = some (.addSubShift .W64 .ADDS (.gpr 1#5) (.gpr b) (.gpr blen) .LSL 0))
    (hi3 : (tbApplyOptCode.fetch (pc + 12#64)).bind Arm64.decode = some (.bCond .CS (0x1f00530#64 - (pc + 12#64))))
    (hi4 : (tbApplyOptCode.fetch (pc + 16#64)).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr b) .LSL 0))
    (hi5 : (tbApplyOptCode.fetch (pc + 20#64)).bind Arm64.decode = some (.bCond .LS 12#64))
    (hi6 : (tbApplyOptCode.fetch (pc + 24#64)).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr 22#5) .LSL 0))
    (hi7 : (tbApplyOptCode.fetch (pc + 28#64)).bind Arm64.decode = some (.bCond .HI (0x1f00530#64 - (pc + 28#64)))) :
    ∃ v0 v1 ps,
      Core.Steps HwS (InD DR) s
        { s with
          pc := if checkDisjointPasses (s.regs.read 22#5) (s.regs.read 17#5) (s.regs.read b) (s.regs.read blen)
                then pc + 32#64 else 0x1f00530#64
          pstate := ps
          regs := (s.regs.write 0#5 v0).write 1#5 v1 } := by
  have h := steps_check_disjoint (D := DR) (c := tbApplyOptCode) (s := s) (pc := pc) (failPc := 0x1f00530#64)
    (a := 22#5) (alen := 17#5) (b := b) (blen := blen) (t1 := 0#5) (t2 := 1#5)
    (by decide) (by decide) hb hblen (by decide) (by decide)
    ⟨by decide, by decide, hb0.symm, hbl0.symm, by decide, by decide, hb1.symm, hbl1.symm, by decide⟩
    hpc hrun hl hD hi0 hi1 hi2 hi3 hi4 hi5 hi6 hi7
  obtain ⟨v0, v1, ps, hst⟩ := h
  refine ⟨v0, v1, ps, ?_⟩
  cases hchk : checkDisjointPasses (s.regs.read 22#5) (s.regs.read 17#5) (s.regs.read b) (s.regs.read blen)
  · simp only [hchk, Bool.false_eq_true, ↓reduceIte] at hst ⊢; exact hst
  · simp only [hchk, ↓reduceIte] at hst ⊢; exact hst.2

private def GuardDec (pc : Word) (b blen : BitVec 5) : Prop :=
  (tbApplyOptCode.fetch pc).bind Arm64.decode = some (.addSubShift .W64 .ADDS (.gpr 0#5) (.gpr 22#5) (.gpr 17#5) .LSL 0) ∧
  (tbApplyOptCode.fetch (pc + 4#64)).bind Arm64.decode = some (.bCond .CS (0x1f00530#64 - (pc + 4#64))) ∧
  (tbApplyOptCode.fetch (pc + 8#64)).bind Arm64.decode = some (.addSubShift .W64 .ADDS (.gpr 1#5) (.gpr b) (.gpr blen) .LSL 0) ∧
  (tbApplyOptCode.fetch (pc + 12#64)).bind Arm64.decode = some (.bCond .CS (0x1f00530#64 - (pc + 12#64))) ∧
  (tbApplyOptCode.fetch (pc + 16#64)).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr b) .LSL 0) ∧
  (tbApplyOptCode.fetch (pc + 20#64)).bind Arm64.decode = some (.bCond .LS 12#64) ∧
  (tbApplyOptCode.fetch (pc + 24#64)).bind Arm64.decode = some (.addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr 22#5) .LSL 0) ∧
  (tbApplyOptCode.fetch (pc + 28#64)).bind Arm64.decode = some (.bCond .HI (0x1f00530#64 - (pc + 28#64)))

private theorem g1_dec : GuardDec 0x1f00368#64 15#5 14#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g2_dec : GuardDec 0x1f0038c#64 15#5 14#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g3_dec : GuardDec 0x1f003ac#64 8#5 14#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g4_dec : GuardDec 0x1f003cc#64 20#5 14#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g5_dec : GuardDec 0x1f003ec#64 10#5 17#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g6_dec : GuardDec 0x1f0040c#64 23#5 17#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g7_dec : GuardDec 0x1f0042c#64 25#5 17#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g8_dec : GuardDec 0x1f0044c#64 27#5 17#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g9_dec : GuardDec 0x1f0046c#64 28#5 17#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem g10_dec : GuardDec 0x1f0048c#64 24#5 17#5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem stepG_tb (sCur : State) (pc : Word) (b blen : BitVec 5) {ret len vb vbl : Word}
    (hb : b ≠ 31#5) (hbl : blen ≠ 31#5) (hb0 : b ≠ 0#5) (hb1 : b ≠ 1#5) (hbl0 : blen ≠ 0#5) (hbl1 : blen ≠ 1#5)
    (hpcC : sCur.pc = pc) (hrC : sCur.status = .Running) (hlC : tbApplyOptCode.LoadedA sCur.mem)
    (hD : ∀ k < 8, DR.mem (pc + BitVec.ofNat 64 (4 * k)))
    (h22C : sCur.regs.read 22#5 = ret) (h17C : sCur.regs.read 17#5 = len)
    (hbC : sCur.regs.read b = vb) (hblC : sCur.regs.read blen = vbl)
    (hdec : GuardDec pc b blen) :
    ∃ sNext, Core.Steps HwS (InD DR) sCur sNext ∧
      sNext.pc = (if checkDisjointPasses ret len vb vbl then pc + 32#64 else 0x1f00530#64) ∧
      sNext.status = .Running ∧ sNext.sp = sCur.sp ∧ sNext.mem = sCur.mem ∧ sNext.vregs = sCur.vregs ∧
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → sNext.regs.read j = sCur.regs.read j) := by
  obtain ⟨v0, v1, ps, hst⟩ := chain_disjoint_tb hb hbl hb0 hb1 hbl0 hbl1 hpcC hrC hlC hD
    hdec.1 hdec.2.1 hdec.2.2.1 hdec.2.2.2.1 hdec.2.2.2.2.1 hdec.2.2.2.2.2.1 hdec.2.2.2.2.2.2.1 hdec.2.2.2.2.2.2.2
  rw [h22C, h17C, hbC, hblC] at hst
  exact ⟨_, hst, rfl, hrC, rfl, rfl, rfl, fun j hj0 hj1 => by simp [read_write_ne _ hj1, read_write_ne _ hj0]⟩

private theorem run_10_guards {s : State} {x20 x21 mesher layout : Word} {p : TbApplyPtrs} {n : Nat}
    (hpc : s.pc = 0x1f00368#64) (hrun : s.status = .Running) (hl : tbApplyOptCode.LoadedA s.mem)
    (hx8 : s.regs.read 8#5 = layout) (hx10 : s.regs.read 10#5 = p.r)
    (hx14 : s.regs.read 14#5 = 8#64) (hx15 : s.regs.read 15#5 = x21 + 80#64)
    (hx17 : s.regs.read 17#5 = BitVec.ofNat 64 (8 * n)) (hx19 : s.regs.read 19#5 = mesher)
    (hx20 : s.regs.read 20#5 = x20) (hx22 : s.regs.read 22#5 = p.ret)
    (hx23 : s.regs.read 23#5 = p.i0) (hx24 : s.regs.read 24#5 = p.up)
    (hx25 : s.regs.read 25#5 = p.i2) (hx27 : s.regs.read 27#5 = p.lo)
    (hx28 : s.regs.read 28#5 = p.di) :
    ∃ s1,
      Core.Steps HwS (InD DR) s s1 ∧
      s1.pc = (if tbApplyAllGuards x21 mesher layout x20 p n then 0x1f004ac#64 else 0x1f00530#64) ∧
      s1.status = .Running ∧ s1.sp = s.sp ∧ s1.mem = s.mem ∧ s1.vregs = s.vregs ∧
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 15#5 → s1.regs.read j = s.regs.read j) := by
  unfold tbApplyAllGuards tbApplyMetaGuards tbApplyGuards
  -- Guard 1 (`0x1f00368`): ret vs [x21+80, +8)
  obtain ⟨s1, st1, hpc1, hr1, hsp1, hm1, hv1, hrg1⟩ := stepG_tb s 0x1f00368#64 15#5 14#5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc hrun hl
    (memDR_range 0x38 (by omega)) hx22 hx17 hx15 hx14 g1_dec
  cases hg1 : checkDisjointPasses p.ret (BitVec.ofNat 64 (8 * n)) (x21 + 80#64) 8#64
  · simp only [hg1, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpc1 ⊢
    exact ⟨s1, st1, hpc1, hr1, hsp1, hm1, hv1, fun j hj0 hj1 _ => hrg1 j hj0 hj1⟩
  simp only [hg1, Bool.true_and, ↓reduceIte] at hpc1 ⊢
  -- `0x1f00388: add x15, x19, #8`
  obtain ⟨_, hf388, hd388⟩ := Option.bind_eq_some_iff.mp dec_O388
  let s1b : State := { s1 with pc := 0x1f0038c#64, regs := s1.regs.write 15#5 (mesher + 8#64) }
  have st1b : HwS s1 s1b := by
    have := hwStep_of_fetch (s := s1) hr1 (fetchMem_of_loaded (hm1 ▸ hl) (hpc1 ▸ hf388) hd388) (by intro h; cases h)
    rw [exec_add_imm64 s1 (by decide) (by decide) 8#12, hrg1 19#5 (by decide) (by decide), hx19] at this
    simpa [s1b, hpc1, State.advancePC, setR] using this
  have h1b_reg : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 15#5 → s1b.regs.read j = s.regs.read j :=
    fun j hj0 hj1 hj15 => by simp [s1b, read_write_ne _ hj15, hrg1 j hj0 hj1]
  -- Guard 2 (`0x1f0038c`): ret vs [mesher+8, +8)
  obtain ⟨s2, st2, hpc2, hr2, hsp2, hm2, hv2, hrg2⟩ := stepG_tb s1b 0x1f0038c#64 15#5 14#5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl hr1 (hm1 ▸ hl)
    (memDR_range 0x5c (by omega))
    (by rw [h1b_reg 22#5 (by decide) (by decide) (by decide), hx22])
    (by rw [h1b_reg 17#5 (by decide) (by decide) (by decide), hx17])
    (show s1b.regs.read 15#5 = mesher + 8#64 by simp [s1b])
    (by rw [h1b_reg 14#5 (by decide) (by decide) (by decide), hx14]) g2_dec
  have stTo2 := Core.Steps.trans st1 (.step ⟨memDR_of 0x1f00388#64 hpc1 (by decide), hr1⟩ st1b st2)
  have h2_reg : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 15#5 → s2.regs.read j = s.regs.read j :=
    fun j hj0 hj1 hj15 => (hrg2 j hj0 hj1).trans (h1b_reg j hj0 hj1 hj15)
  have hm2' : s2.mem = s.mem := hm2.trans hm1
  have hsp2' : s2.sp = s.sp := hsp2.trans hsp1
  have hv2' : s2.vregs = s.vregs := hv2.trans hv1
  cases hg2 : checkDisjointPasses p.ret (BitVec.ofNat 64 (8 * n)) (mesher + 8#64) 8#64
  · simp only [hg2, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpc2 ⊢
    exact ⟨s2, stTo2, hpc2, hr2, hsp2', hm2', hv2', h2_reg⟩
  simp only [hg2, Bool.true_and, ↓reduceIte] at hpc2 ⊢
  -- Guard 3 (`0x1f003ac`): ret vs [layout, +8)
  obtain ⟨s3, st3, hpc3, hr3, hsp3, hm3, hv3, hrg3⟩ := stepG_tb s2 0x1f003ac#64 8#5 14#5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc2 hr2 (hm2' ▸ hl)
    (memDR_range 0x7c (by omega))
    (by rw [h2_reg 22#5 (by decide) (by decide) (by decide), hx22])
    (by rw [h2_reg 17#5 (by decide) (by decide) (by decide), hx17])
    (by rw [h2_reg 8#5 (by decide) (by decide) (by decide), hx8])
    (by rw [h2_reg 14#5 (by decide) (by decide) (by decide), hx14]) g3_dec
  have stTo3 := Core.Steps.trans stTo2 st3
  have h3_reg : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 15#5 → s3.regs.read j = s.regs.read j :=
    fun j hj0 hj1 hj15 => (hrg3 j hj0 hj1).trans (h2_reg j hj0 hj1 hj15)
  have hm3' : s3.mem = s.mem := hm3.trans hm2'
  have hsp3' : s3.sp = s.sp := hsp3.trans hsp2'
  have hv3' : s3.vregs = s.vregs := hv3.trans hv2'
  cases hg3 : checkDisjointPasses p.ret (BitVec.ofNat 64 (8 * n)) layout 8#64
  · simp only [hg3, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpc3 ⊢
    exact ⟨s3, stTo3, hpc3, hr3, hsp3', hm3', hv3', h3_reg⟩
  simp only [hg3, Bool.true_and, ↓reduceIte] at hpc3 ⊢
  -- Guard 4 (`0x1f003cc`): ret vs [x20, +8)
  obtain ⟨s4, st4, hpc4, hr4, hsp4, hm4, hv4, hrg4⟩ := stepG_tb s3 0x1f003cc#64 20#5 14#5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc3 hr3 (hm3' ▸ hl)
    (memDR_range 0x9c (by omega))
    (by rw [h3_reg 22#5 (by decide) (by decide) (by decide), hx22])
    (by rw [h3_reg 17#5 (by decide) (by decide) (by decide), hx17])
    (by rw [h3_reg 20#5 (by decide) (by decide) (by decide), hx20])
    (by rw [h3_reg 14#5 (by decide) (by decide) (by decide), hx14]) g4_dec
  have stTo4 := Core.Steps.trans stTo3 st4
  have h4_reg : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 15#5 → s4.regs.read j = s.regs.read j :=
    fun j hj0 hj1 hj15 => (hrg4 j hj0 hj1).trans (h3_reg j hj0 hj1 hj15)
  have hm4' : s4.mem = s.mem := hm4.trans hm3'
  have hsp4' : s4.sp = s.sp := hsp4.trans hsp3'
  have hv4' : s4.vregs = s.vregs := hv4.trans hv3'
  cases hg4 : checkDisjointPasses p.ret (BitVec.ofNat 64 (8 * n)) x20 8#64
  · simp only [hg4, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpc4 ⊢
    exact ⟨s4, stTo4, hpc4, hr4, hsp4', hm4', hv4', h4_reg⟩
  simp only [hg4, Bool.true_and, ↓reduceIte] at hpc4 ⊢
  -- Guard 5 (`0x1f003ec`): ret vs r
  obtain ⟨s5, st5, hpc5, hr5, hsp5, hm5, hv5, hrg5⟩ := stepG_tb s4 0x1f003ec#64 10#5 17#5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc4 hr4 (hm4' ▸ hl)
    (memDR_range 0xbc (by omega))
    (by rw [h4_reg 22#5 (by decide) (by decide) (by decide), hx22])
    (by rw [h4_reg 17#5 (by decide) (by decide) (by decide), hx17])
    (by rw [h4_reg 10#5 (by decide) (by decide) (by decide), hx10])
    (by rw [h4_reg 17#5 (by decide) (by decide) (by decide), hx17]) g5_dec
  have stTo5 := Core.Steps.trans stTo4 st5
  have h5_reg : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 15#5 → s5.regs.read j = s.regs.read j :=
    fun j hj0 hj1 hj15 => (hrg5 j hj0 hj1).trans (h4_reg j hj0 hj1 hj15)
  have hm5' : s5.mem = s.mem := hm5.trans hm4'
  have hsp5' : s5.sp = s.sp := hsp5.trans hsp4'
  have hv5' : s5.vregs = s.vregs := hv5.trans hv4'
  cases hg5 : checkDisjointPasses p.ret (BitVec.ofNat 64 (8 * n)) p.r (BitVec.ofNat 64 (8 * n))
  · simp only [hg5, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpc5 ⊢
    exact ⟨s5, stTo5, hpc5, hr5, hsp5', hm5', hv5', h5_reg⟩
  simp only [hg5, Bool.true_and, ↓reduceIte] at hpc5 ⊢
  -- Guard 6 (`0x1f0040c`): ret vs i0
  obtain ⟨s6, st6, hpc6, hr6, hsp6, hm6, hv6, hrg6⟩ := stepG_tb s5 0x1f0040c#64 23#5 17#5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc5 hr5 (hm5' ▸ hl)
    (memDR_range 0xdc (by omega))
    (by rw [h5_reg 22#5 (by decide) (by decide) (by decide), hx22])
    (by rw [h5_reg 17#5 (by decide) (by decide) (by decide), hx17])
    (by rw [h5_reg 23#5 (by decide) (by decide) (by decide), hx23])
    (by rw [h5_reg 17#5 (by decide) (by decide) (by decide), hx17]) g6_dec
  have stTo6 := Core.Steps.trans stTo5 st6
  have h6_reg : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 15#5 → s6.regs.read j = s.regs.read j :=
    fun j hj0 hj1 hj15 => (hrg6 j hj0 hj1).trans (h5_reg j hj0 hj1 hj15)
  have hm6' : s6.mem = s.mem := hm6.trans hm5'
  have hsp6' : s6.sp = s.sp := hsp6.trans hsp5'
  have hv6' : s6.vregs = s.vregs := hv6.trans hv5'
  cases hg6 : checkDisjointPasses p.ret (BitVec.ofNat 64 (8 * n)) p.i0 (BitVec.ofNat 64 (8 * n))
  · simp only [hg6, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpc6 ⊢
    exact ⟨s6, stTo6, hpc6, hr6, hsp6', hm6', hv6', h6_reg⟩
  simp only [hg6, Bool.true_and, ↓reduceIte] at hpc6 ⊢
  -- Guard 7 (`0x1f0042c`): ret vs i2
  obtain ⟨s7, st7, hpc7, hr7, hsp7, hm7, hv7, hrg7⟩ := stepG_tb s6 0x1f0042c#64 25#5 17#5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc6 hr6 (hm6' ▸ hl)
    (memDR_range 0xfc (by omega))
    (by rw [h6_reg 22#5 (by decide) (by decide) (by decide), hx22])
    (by rw [h6_reg 17#5 (by decide) (by decide) (by decide), hx17])
    (by rw [h6_reg 25#5 (by decide) (by decide) (by decide), hx25])
    (by rw [h6_reg 17#5 (by decide) (by decide) (by decide), hx17]) g7_dec
  have stTo7 := Core.Steps.trans stTo6 st7
  have h7_reg : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 15#5 → s7.regs.read j = s.regs.read j :=
    fun j hj0 hj1 hj15 => (hrg7 j hj0 hj1).trans (h6_reg j hj0 hj1 hj15)
  have hm7' : s7.mem = s.mem := hm7.trans hm6'
  have hsp7' : s7.sp = s.sp := hsp7.trans hsp6'
  have hv7' : s7.vregs = s.vregs := hv7.trans hv6'
  cases hg7 : checkDisjointPasses p.ret (BitVec.ofNat 64 (8 * n)) p.i2 (BitVec.ofNat 64 (8 * n))
  · simp only [hg7, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpc7 ⊢
    exact ⟨s7, stTo7, hpc7, hr7, hsp7', hm7', hv7', h7_reg⟩
  simp only [hg7, Bool.true_and, ↓reduceIte] at hpc7 ⊢
  -- Guard 8 (`0x1f0044c`): ret vs lo
  obtain ⟨s8, st8, hpc8, hr8, hsp8, hm8, hv8, hrg8⟩ := stepG_tb s7 0x1f0044c#64 27#5 17#5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc7 hr7 (hm7' ▸ hl)
    (memDR_range 0x11c (by omega))
    (by rw [h7_reg 22#5 (by decide) (by decide) (by decide), hx22])
    (by rw [h7_reg 17#5 (by decide) (by decide) (by decide), hx17])
    (by rw [h7_reg 27#5 (by decide) (by decide) (by decide), hx27])
    (by rw [h7_reg 17#5 (by decide) (by decide) (by decide), hx17]) g8_dec
  have stTo8 := Core.Steps.trans stTo7 st8
  have h8_reg : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 15#5 → s8.regs.read j = s.regs.read j :=
    fun j hj0 hj1 hj15 => (hrg8 j hj0 hj1).trans (h7_reg j hj0 hj1 hj15)
  have hm8' : s8.mem = s.mem := hm8.trans hm7'
  have hsp8' : s8.sp = s.sp := hsp8.trans hsp7'
  have hv8' : s8.vregs = s.vregs := hv8.trans hv7'
  cases hg8 : checkDisjointPasses p.ret (BitVec.ofNat 64 (8 * n)) p.lo (BitVec.ofNat 64 (8 * n))
  · simp only [hg8, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpc8 ⊢
    exact ⟨s8, stTo8, hpc8, hr8, hsp8', hm8', hv8', h8_reg⟩
  simp only [hg8, Bool.true_and, ↓reduceIte] at hpc8 ⊢
  -- Guard 9 (`0x1f0046c`): ret vs di
  obtain ⟨s9, st9, hpc9, hr9, hsp9, hm9, hv9, hrg9⟩ := stepG_tb s8 0x1f0046c#64 28#5 17#5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc8 hr8 (hm8' ▸ hl)
    (memDR_range 0x13c (by omega))
    (by rw [h8_reg 22#5 (by decide) (by decide) (by decide), hx22])
    (by rw [h8_reg 17#5 (by decide) (by decide) (by decide), hx17])
    (by rw [h8_reg 28#5 (by decide) (by decide) (by decide), hx28])
    (by rw [h8_reg 17#5 (by decide) (by decide) (by decide), hx17]) g9_dec
  have stTo9 := Core.Steps.trans stTo8 st9
  have h9_reg : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 15#5 → s9.regs.read j = s.regs.read j :=
    fun j hj0 hj1 hj15 => (hrg9 j hj0 hj1).trans (h8_reg j hj0 hj1 hj15)
  have hm9' : s9.mem = s.mem := hm9.trans hm8'
  have hsp9' : s9.sp = s.sp := hsp9.trans hsp8'
  have hv9' : s9.vregs = s.vregs := hv9.trans hv8'
  cases hg9 : checkDisjointPasses p.ret (BitVec.ofNat 64 (8 * n)) p.di (BitVec.ofNat 64 (8 * n))
  · simp only [hg9, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpc9 ⊢
    exact ⟨s9, stTo9, hpc9, hr9, hsp9', hm9', hv9', h9_reg⟩
  simp only [hg9, Bool.true_and, ↓reduceIte] at hpc9 ⊢
  -- Guard 10 (`0x1f0048c`): ret vs up
  obtain ⟨s10, st10, hpc10, hr10, hsp10, hm10, hv10, hrg10⟩ := stepG_tb s9 0x1f0048c#64 24#5 17#5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc9 hr9 (hm9' ▸ hl)
    (memDR_range 0x15c (by omega))
    (by rw [h9_reg 22#5 (by decide) (by decide) (by decide), hx22])
    (by rw [h9_reg 17#5 (by decide) (by decide) (by decide), hx17])
    (by rw [h9_reg 24#5 (by decide) (by decide) (by decide), hx24])
    (by rw [h9_reg 17#5 (by decide) (by decide) (by decide), hx17]) g10_dec
  cases hg10 : checkDisjointPasses p.ret (BitVec.ofNat 64 (8 * n)) p.up (BitVec.ofNat 64 (8 * n))
  · simp only [hg10, Bool.false_eq_true, ↓reduceIte] at hpc10 ⊢
    exact ⟨s10, Core.Steps.trans stTo9 st10, hpc10, hr10, hsp10.trans hsp9',
      hm10.trans hm9', hv10.trans hv9',
      fun j hj0 hj1 hj15 => (hrg10 j hj0 hj1).trans (h9_reg j hj0 hj1 hj15)⟩
  · simp only [hg10, ↓reduceIte] at hpc10 ⊢
    exact ⟨s10, Core.Steps.trans stTo9 st10, hpc10, hr10, hsp10.trans hsp9',
      hm10.trans hm9', hv10.trans hv9',
      fun j hj0 hj1 hj15 => (hrg10 j hj0 hj1).trans (h9_reg j hj0 hj1 hj15)⟩

/-! ## 7. Main Run-Matching Theorem & Standard NoCompiler Equivalence Theorems -/

/-- Helper: memory-zone congruence of `tbApplyScalarStep` and `tbApplyScalarLoop` when all reads avoid `Z`. -/
private theorem tbApplyScalarLoop_memZ {Z : Word → Prop} {x20 x21 mesher layout : Word}
    {p : TbApplyPtrs} {n : Nat}
    (hmeta : tbApplyMetaGuards p.ret x21 mesher layout x20 n = true) (hn : 8 * n < 2 ^ 64) :
    ∀ (rem i : Nat) (m1 m2 : Memory), i + rem ≤ n →
      MemZ Z m1 m2 → FastMemOk Z x20 x21 mesher layout p n m1 →
      MemZ Z (tbApplyScalarLoop p i rem m1) (tbApplyScalarLoop p i rem m2) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ hm _; exact hm
  | succ rem ih =>
    intro i m1 m2 hle hm hmok
    unfold tbApplyScalarLoop
    have hstep : MemZ Z (tbApplyScalarStep p m1 i) (tbApplyScalarStep p m2 i) := by
      unfold tbApplyScalarStep
      have hi0 := hm.read64 (hmok.zI0 i (by omega))
      have hr  := hm.read64 (hmok.zR i (by omega))
      have hd  := hm.read64 (hmok.zDi i (by omega))
      have hi2 := hm.read64 (hmok.zI2 i (by omega))
      have hr0 := hm.read64 (hmok.zRIdx (m1.read64 (p.i0 + off8 i)))
      have hl  := hm.read64 (hmok.zLo i (by omega))
      have hr2 := hm.read64 (hmok.zRIdx (m1.read64 (p.i2 + off8 i)))
      have hu  := hm.read64 (hmok.zUp i (by omega))
      dsimp only; rw [hr0, hr2, hi0, hi2, hr, hd, hl, hu]
      exact hm.write64 _ _
    exact ih (i + 1) _ _ (by omega) hstep (fastMemOk_write64 hn (by omega) hmeta hmok _)

/-- **Core Run-Matching Theorem** for `TripleBandLinearOp::apply` directly on `HwS`:
    connects entry `0x19ef468` across ALL 3 exits (`0x19ef4cc`, `0x19ef4fc`, `0x19ef534`),
    handling ALL pre-write fallbacks via universal lockstep and the fast 2-way NEON path via
    `Stencils.tbApply_full_equiv`! -/
theorem tbApply_match_run {Z : Word → Prop} (l r f : State) (he : EntryRel Z l r)
    (runL : Core.Run HwS (InD DL) l f) (hrunF : f.status = .Running) :
    ∃ g, Core.Run HwS (InD DR) r g ∧ ExitObs Z f g := by
  obtain ⟨_, hfH468, hdH468⟩ := Option.bind_eq_some_iff.mp dec_H468
  obtain ⟨_, hfL468, hdL468⟩ := Option.bind_eq_some_iff.mp dec_L468
  obtain ⟨_, hfL46c, hdL46c⟩ := Option.bind_eq_some_iff.mp dec_L46c
  obtain ⟨_, hfL470, hdL470⟩ := Option.bind_eq_some_iff.mp dec_L470
  obtain ⟨_, hfL474, hdL474⟩ := Option.bind_eq_some_iff.mp dec_L474
  obtain ⟨_, hfL478, hdL478⟩ := Option.bind_eq_some_iff.mp dec_L478
  obtain ⟨_, hfL47c, hdL47c⟩ := Option.bind_eq_some_iff.mp dec_L47c
  obtain ⟨_, hfL480, hdL480⟩ := Option.bind_eq_some_iff.mp dec_L480
  obtain ⟨_, hfL484, hdL484⟩ := Option.bind_eq_some_iff.mp dec_L484
  obtain ⟨_, hfO330, hdO330⟩ := Option.bind_eq_some_iff.mp dec_O330
  obtain ⟨_, hfO334, hdO334⟩ := Option.bind_eq_some_iff.mp dec_O334
  obtain ⟨_, hfO338, hdO338⟩ := Option.bind_eq_some_iff.mp dec_O338
  obtain ⟨_, hfO33c, hdO33c⟩ := Option.bind_eq_some_iff.mp dec_O33c
  obtain ⟨_, hfO340, hdO340⟩ := Option.bind_eq_some_iff.mp dec_O340
  obtain ⟨_, hfO344, hdO344⟩ := Option.bind_eq_some_iff.mp dec_O344
  obtain ⟨_, hfO348, hdO348⟩ := Option.bind_eq_some_iff.mp dec_O348
  obtain ⟨_, hfO34c, hdO34c⟩ := Option.bind_eq_some_iff.mp dec_O34c
  obtain ⟨_, hfO350, hdO350⟩ := Option.bind_eq_some_iff.mp dec_O350
  obtain ⟨_, hfO354, hdO354⟩ := Option.bind_eq_some_iff.mp dec_O354
  obtain ⟨_, hfO358, hdO358⟩ := Option.bind_eq_some_iff.mp dec_O358
  obtain ⟨_, hfO35c, hdO35c⟩ := Option.bind_eq_some_iff.mp dec_O35c
  obtain ⟨_, hfO360, hdO360⟩ := Option.bind_eq_some_iff.mp dec_O360
  obtain ⟨_, hfO364, hdO364⟩ := Option.bind_eq_some_iff.mp dec_O364
  obtain ⟨_, hfO4ac, hdO4ac⟩ := Option.bind_eq_some_iff.mp dec_O4ac
  obtain ⟨_, hfO4b0, hdO4b0⟩ := Option.bind_eq_some_iff.mp dec_O4b0
  obtain ⟨_, hfO4b4, hdO4b4⟩ := Option.bind_eq_some_iff.mp dec_O4b4
  obtain ⟨_, hfO530, hdO530⟩ := Option.bind_eq_some_iff.mp dec_O530
  obtain ⟨_, hfO534, hdO534⟩ := Option.bind_eq_some_iff.mp dec_O534
  obtain ⟨_, hfO538, hdO538⟩ := Option.bind_eq_some_iff.mp dec_O538
  obtain ⟨_, hfO53c, hdO53c⟩ := Option.bind_eq_some_iff.mp dec_O53c
  -- Step 1: `ldr x19, [x21, #80]` on both sides (after right jumps `0x19ef468 -> 0x1f00330`)
  let x20 := l.regs.read 20#5
  let x21 := l.regs.read 21#5
  let mesher := l.mem.read64 (x21 + 80#64)
  have hMesherEq : l.mem.read64 (x21 + 80#64) = r.mem.read64 (r.regs.read 21#5 + 80#64) := by
    rw [← he.regsEq]; exact he.memZ.read64 he.zMesher
  have hrdMR : r.mem.canRead (r.regs.read 21#5 + 80#64) 8 = true := by
    rw [← he.regsEq, ← permEqZ_canRead he.permEq he.zMesher]; exact he.rdMesherL
  let l1 : State := { l with pc := 0x19ef46c#64, regs := l.regs.write 19#5 mesher }
  let r0 : State := { r with pc := 0x1f00330#64 }
  let r1 : State := { r with pc := 0x1f00334#64, regs := r.regs.write 19#5 mesher }
  have stL0 : HwS l l1 := by
    have := hwStep_of_fetch (s := l) he.liveL (fetchMem_of_loaded he.loadL (he.pcL ▸ hfL468) hdL468) (by intro h; cases h)
    rw [exec_ldr64_off l (by decide) (by decide) 80#64 he.rdMesherL] at this
    simpa [l1, mesher, x21, he.pcL, State.advancePC, setR] using this
  have stRb : HwS r r0 := hwStep_b_to (s := r) he.liveR (by rw [he.pcR]; exact fetchMem_of_loaded he.loadRH hfH468 hdH468)
  have stR0 : HwS r0 r1 := by
    have := hwStep_of_fetch (s := r0) he.liveR (fetchMem_of_loaded he.loadRO hfO330 hdO330) (by intro h; cases h)
    rw [exec_ldr64_off r0 (by decide) (by decide) 80#64 (by simpa [r0] using hrdMR)] at this
    simpa [r0, r1, mesher, hMesherEq, State.advancePC, setR] using this
  have runL1 := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL))
    (.step ⟨memDL_of 0x19ef468#64 he.pcL (by decide), he.liveL⟩ stL0 (.refl _)) runL
  by_cases hm0 : mesher = 0#64
  · -- **EXIT 1**: `mesher == 0` -> both exit at `0x19ef4cc`!
    let l2 : State := { l with pc := 0x19ef4cc#64, regs := l.regs.write 19#5 mesher }
    let r2 : State := { r with pc := 0x1f00538#64, regs := r.regs.write 19#5 mesher }
    let r3 : State := { r with pc := 0x19ef4cc#64, regs := r.regs.write 19#5 mesher }
    have stL1 : HwS l1 l2 := hwStep_cbz64_to (s := l1) (isNZ := false) (r := 19#5) (by decide) he.liveL
      (fetchMem_of_loaded he.loadL hfL46c hdL46c) (by simp [l1, hm0]) (add_sub_cancel_bv _ _)
    have stR1 : HwS r1 r2 := hwStep_cbz64_to (s := r1) (isNZ := false) (r := 19#5) (by decide) he.liveR
      (fetchMem_of_loaded he.loadRO hfO334 hdO334) (by simp [r1, hm0]) (add_sub_cancel_bv _ _)
    have stR2 : HwS r2 r3 := hwStep_b_to (s := r2) he.liveR (fetchMem_of_loaded he.loadRO hfO538 hdO538)
    have hfEq : f = l2 := run_end_of_not_mem
      (run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) (.step ⟨memDL_of (s := l1) 0x19ef46c#64 rfl (by decide), he.liveL⟩ stL1 (.refl _)) runL1)
      (by show ¬ DL.mem 0x19ef4cc#64; decide)
    refine ⟨r3,
      .step ⟨memDR_of 0x19ef468#64 he.pcR (by decide), he.liveR⟩ stRb
      (.step ⟨memDR_of 0x1f00330#64 rfl (by decide), he.liveR⟩ stR0
      (.step ⟨memDR_of 0x1f00334#64 rfl (by decide), he.liveR⟩ stR1
      (.step ⟨memDR_of 0x1f00538#64 rfl (by decide), he.liveR⟩ stR2
      (.done (fun h => absurd h.1 (by show ¬ DR.mem 0x19ef4cc#64; decide)))))),
      .inr ?_⟩
    rw [hfEq]; exact ⟨.inl rfl, rfl, he.liveL, he.liveR, he.spEq, he.memZ,
      by simp [l2, r3, he.regsEq], by simp [l2, r3, he.regsEq], fun j _ => by simp [l2, r3, he.regsEq]⟩
  · -- `mesher ≠ 0`: advance to `0x19ef470` / `0x1f00338` and load `x8 = [x19, #8]`
    let l2 : State := { l with pc := 0x19ef470#64, regs := l.regs.write 19#5 mesher }
    let r2 : State := { r with pc := 0x1f00338#64, regs := r.regs.write 19#5 mesher }
    have stL1 : HwS l1 l2 := hwStep_cbz64_fall (s := l1) (isNZ := false) (r := 19#5) (by decide) he.liveL
      (fetchMem_of_loaded he.loadL hfL46c hdL46c) (by simp [l1, hm0]) rfl
    have stR1 : HwS r1 r2 := hwStep_cbz64_fall (s := r1) (isNZ := false) (r := 19#5) (by decide) he.liveR
      (fetchMem_of_loaded he.loadRO hfO334 hdO334) (by simp [r1, hm0]) rfl
    have stToL2 : Core.Steps HwS (InD DL) l l2 :=
      .step ⟨memDL_of 0x19ef468#64 he.pcL (by decide), he.liveL⟩ stL0
      (.step ⟨memDL_of 0x19ef46c#64 rfl (by decide), he.liveL⟩ stL1 (.refl _))
    have runL2 := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) stToL2 runL
    have hzL8 : ∀ k < 8, ¬ Z (mesher + 8#64 + BitVec.ofNat 64 k) :=
      he.avoidsZ l2 stToL2 _ (by simp [tailDataAddr, l2])
    have hrdLayL : l.mem.canRead (mesher + 8#64) 8 = true := by
      have aux : ∀ s, s = l2 → Core.Run HwS (InD DL) s f → l.mem.canRead (mesher + 8#64) 8 = true := by
        intro s hs hrunS
        cases hrunS with
        | done hnot => exact absurd ⟨memDL_of 0x19ef470#64 (hs ▸ rfl) (by decide), hs ▸ he.liveL⟩ hnot
        | step _ hst rest =>
          subst hs
          have hlive3 := run_next_running rest hrunF
          have hinv := hwStep_inv_fetch (s := l2) (fetchMem_of_loaded he.loadL hfL470 hdL470) (by intro h; cases h) hst
          simpa [l2] using canRead_of_ldr64_off_running (s := l2) (rd := 8#5) (rn := 19#5) (imm := 8#64) (by decide) (hinv ▸ hlive3)
      exact aux l2 rfl runL2
    have hrdLayR : r.mem.canRead (mesher + 8#64) 8 = true := by
      rw [← permEqZ_canRead he.permEq hzL8]; exact hrdLayL
    let layout := l.mem.read64 (mesher + 8#64)
    have hLayEq : layout = r.mem.read64 (mesher + 8#64) := he.memZ.read64 hzL8
    let l3 : State := { l with pc := 0x19ef474#64, regs := (l.regs.write 19#5 mesher).write 8#5 layout }
    let r3 : State := { r with pc := 0x1f0033c#64, regs := (r.regs.write 19#5 mesher).write 8#5 layout }
    have stL2 : HwS l2 l3 := by
      have := hwStep_of_fetch (s := l2) he.liveL (fetchMem_of_loaded he.loadL hfL470 hdL470) (by intro h; cases h)
      rw [exec_ldr64_off l2 (by decide) (by decide) 8#64 (by simpa [l2] using hrdLayL)] at this
      simpa [l2, l3, layout, State.advancePC, setR] using this
    have stR2 : HwS r2 r3 := by
      have := hwStep_of_fetch (s := r2) he.liveR (fetchMem_of_loaded he.loadRO hfO338 hdO338) (by intro h; cases h)
      rw [exec_ldr64_off r2 (by decide) (by decide) 8#64 (by simpa [r2] using hrdLayR)] at this
      simpa [r2, r3, layout, hLayEq, State.advancePC, setR] using this
    have stToL3 : Core.Steps HwS (InD DL) l l3 :=
      Core.Steps.trans stToL2 (.step ⟨memDL_of 0x19ef470#64 rfl (by decide), he.liveL⟩ stL2 (.refl _))
    have runL3 := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) stToL3 runL
    by_cases hl0 : layout = 0#64
    · -- **EXIT 2**: `layout == 0` -> both exit at `0x19ef4fc`!
      let l4 : State := { l with pc := 0x19ef4fc#64, regs := l3.regs }
      let r4 : State := { r with pc := 0x1f0053c#64, regs := r3.regs }
      let r5 : State := { r with pc := 0x19ef4fc#64, regs := r3.regs }
      have stL3 : HwS l3 l4 := hwStep_cbz64_to (s := l3) (isNZ := false) (r := 8#5) (by decide) he.liveL
        (fetchMem_of_loaded he.loadL hfL474 hdL474) (by simp [l3, hl0]) (add_sub_cancel_bv _ _)
      have stR3 : HwS r3 r4 := hwStep_cbz64_to (s := r3) (isNZ := false) (r := 8#5) (by decide) he.liveR
        (fetchMem_of_loaded he.loadRO hfO33c hdO33c) (by simp [r3, hl0]) (add_sub_cancel_bv _ _)
      have stR4 : HwS r4 r5 := hwStep_b_to (s := r4) he.liveR (fetchMem_of_loaded he.loadRO hfO53c hdO53c)
      have hfEq : f = l4 := run_end_of_not_mem
        (run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) (.step ⟨memDL_of (s := l3) 0x19ef474#64 rfl (by decide), he.liveL⟩ stL3 (.refl _)) runL3)
        (by show ¬ DL.mem 0x19ef4fc#64; decide)
      refine ⟨r5,
        .step ⟨memDR_of 0x19ef468#64 he.pcR (by decide), he.liveR⟩ stRb
        (.step ⟨memDR_of 0x1f00330#64 rfl (by decide), he.liveR⟩ stR0
        (.step ⟨memDR_of 0x1f00334#64 rfl (by decide), he.liveR⟩ stR1
        (.step ⟨memDR_of 0x1f00338#64 rfl (by decide), he.liveR⟩ stR2
        (.step ⟨memDR_of 0x1f0033c#64 rfl (by decide), he.liveR⟩ stR3
        (.step ⟨memDR_of 0x1f0053c#64 rfl (by decide), he.liveR⟩ stR4
        (.done (fun h => absurd h.1 (by show ¬ DR.mem 0x19ef4fc#64; decide)))))))),
        .inr ?_⟩
      rw [hfEq]; exact ⟨.inr rfl, rfl, he.liveL, he.liveR, he.spEq, he.memZ,
        by simp [l4, r5, l3, r3, he.regsEq], by simp [l4, r5, l3, r3, he.regsEq],
        fun j _ => by simp [l4, r5, l3, r3, he.regsEq]⟩
    · -- `layout ≠ 0`: both reach `0x19ef478` / `0x1f00340` and load `x9 = [x8]` (`n`)!
      let l4 : State := { l with pc := 0x19ef478#64, regs := l3.regs }
      let r4 : State := { r with pc := 0x1f00340#64, regs := r3.regs }
      have stL3 : HwS l3 l4 := hwStep_cbz64_fall (s := l3) (isNZ := false) (r := 8#5) (by decide) he.liveL
        (fetchMem_of_loaded he.loadL hfL474 hdL474) (by simp [l3, hl0]) rfl
      have stR3 : HwS r3 r4 := hwStep_cbz64_fall (s := r3) (isNZ := false) (r := 8#5) (by decide) he.liveR
        (fetchMem_of_loaded he.loadRO hfO33c hdO33c) (by simp [r3, hl0]) rfl
      have stToL4 : Core.Steps HwS (InD DL) l l4 :=
        Core.Steps.trans stToL3 (.step ⟨memDL_of 0x19ef474#64 rfl (by decide), he.liveL⟩ stL3 (.refl _))
      have stToR4 : Core.Steps HwS (InD DR) r r4 :=
        .step ⟨memDR_of 0x19ef468#64 he.pcR (by decide), he.liveR⟩ stRb
        (.step ⟨memDR_of 0x1f00330#64 rfl (by decide), he.liveR⟩ stR0
        (.step ⟨memDR_of 0x1f00334#64 rfl (by decide), he.liveR⟩ stR1
        (.step ⟨memDR_of 0x1f00338#64 rfl (by decide), he.liveR⟩ stR2
        (.step ⟨memDR_of 0x1f0033c#64 rfl (by decide), he.liveR⟩ stR3 (.refl _)))))
      have runL4 := run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) stToL4 runL
      -- Helper to finish ANY pre-write fallback from `0x1f00530` via universal `match_tail_lockstep`!
      have finishFb : ∀ (rFb : State),
          rFb.pc = 0x1f00530#64 → rFb.status = .Running → rFb.sp = r.sp → rFb.mem = r.mem →
          rFb.regs.read 2#5 = r.regs.read 2#5 → rFb.regs.read 8#5 = layout →
          rFb.regs.read 13#5 = r.regs.read 13#5 → rFb.regs.read 19#5 = mesher →
          (∀ j : BitVec 5, j.toNat ≥ 20 → rFb.regs.read j = r.regs.read j) →
          ∃ g, Core.Run HwS (InD DR) rFb g ∧ ExitObs Z f g := by
        intro rFb hpcFb hrunFb hspFb hmemFb hr2Fb hr8Fb hr13Fb hr19Fb hr20Fb
        let rAt478 : State := { rFb with pc := 0x19ef478#64 }
        have stB : HwS rFb rAt478 :=
          hwStep_b_to (s := rFb) hrunFb (by rw [hpcFb, hmemFb]; exact fetchMem_of_loaded he.loadRO hfO530 hdO530)
        have hTail : TailRel Z l4 rAt478 := {
          pcEq := rfl, pcIn := by right; right; left; rfl
          liveL := he.liveL, liveR := hrunFb, spEq := he.spEq.trans hspFb.symm
          memZ := hmemFb ▸ he.memZ, permEq := hmemFb ▸ he.permEq
          loadL := he.loadL, loadRH := hmemFb ▸ he.loadRH
          avoidsZ := fun s'' hst'' => he.avoidsZ s'' (Core.Steps.trans stToL4 hst'')
          r2Eq := by simp [l4, l3, rAt478, hr2Fb, he.regsEq,
            read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 8#5),
            read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 19#5)]
          r8Eq := by simp [l4, l3, rAt478, hr8Fb]
          r9Eq := fun h => by simp [l4] at h
          r10Eq := fun h => by simp [l4] at h
          r11Eq := fun h => by simp [l4] at h
          r12Eq := fun h => by simp [l4] at h
          r13Eq := by simp [l4, l3, rAt478, hr13Fb, he.regsEq,
            read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 8#5),
            read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 19#5)]
          r19Eq := by simp [l4, l3, rAt478, hr19Fb, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 8#5)]
          r20to30 := fun j hj => by
            have h8 : j ≠ 8#5 := by intro h; subst h; simp at hj
            have h19 : j ≠ 19#5 := by intro h; subst h; simp at hj
            simp [l4, l3, rAt478, hr20Fb j hj, he.regsEq, read_write_ne _ h8, read_write_ne _ h19]
          psEq := fun h => by simp [l4] at h
          d0Eq := fun h => by simp [l4] at h
          d1Eq := fun h => by simp [l4] at h
          d2Eq := fun h => by simp [l4] at h
          d3Eq := fun h => by simp [l4] at h }
        obtain ⟨g, runR', hobs⟩ := match_tail_lockstep hTail runL4 hrunF
        exact ⟨g, .step ⟨memDR_of 0x1f00530#64 hpcFb (by decide), hrunFb⟩ stB runR', hobs⟩
      -- Read size `nw = [layout]` on right (`0x1f00340`)
      have hzSz : ∀ k < 8, ¬ Z (layout + BitVec.ofNat 64 k) :=
        he.avoidsZ l4 stToL4 _ (by simp [tailDataAddr, l4, l3])
      have hrdSzL : l.mem.canRead layout 8 = true := by
        have aux : ∀ s, s = l4 → Core.Run HwS (InD DL) s f → l.mem.canRead layout 8 = true := by
          intro s hs hrunS
          cases hrunS with
          | done hnot => exact absurd ⟨memDL_of 0x19ef478#64 (hs ▸ rfl) (by decide), hs ▸ he.liveL⟩ hnot
          | step _ hst rest =>
            subst hs
            have hlive5 := run_next_running rest hrunF
            have hinv := hwStep_inv_fetch (s := l4) (fetchMem_of_loaded he.loadL hfL478 hdL478) (by intro h; cases h) hst
            simpa [l4, l3] using canRead_of_ldr64_off_running (s := l4) (rd := 9#5) (rn := 8#5) (imm := 0#64) (by decide) (hinv ▸ hlive5)
        exact aux l4 rfl runL4
      have hrdSzR : r.mem.canRead layout 8 = true := by
        rw [← permEqZ_canRead he.permEq hzSz]; exact hrdSzL
      let nw := l.mem.read64 layout
      let n := nw.toNat
      have hnwEq : nw = r.mem.read64 layout := he.memZ.read64 hzSz
      have hnwNat : nw = BitVec.ofNat 64 n := by apply BitVec.eq_of_toNat_eq; simp [n]
      let r5 : State := { r with pc := 0x1f00344#64, regs := r3.regs.write 9#5 nw }
      have stR4 : HwS r4 r5 := by
        have := hwStep_of_fetch (s := r4) he.liveR (fetchMem_of_loaded he.loadRO hfO340 hdO340) (by intro h; cases h)
        rw [exec_ldr64_off r4 (by decide) (by decide) 0#64 (by simpa [r4, r3] using hrdSzR)] at this
        simpa [r4, r5, r3, nw, hnwEq, State.advancePC, setR] using this
      by_cases hn0 : nw = 0#64
      · -- `n == 0`: both exit immediately at `0x19ef534`!
        let l5 : State := { l with pc := 0x19ef47c#64, regs := l3.regs.write 9#5 0#64 }
        let l6 : State := { l with pc := 0x19ef480#64, regs := (l3.regs.write 9#5 0#64).write 8#5 0#64 }
        let ps0 := (AddWithCarry64 0#64 (~~~0#64) true).2
        let l7 : State := { l with pc := 0x19ef484#64, regs := l6.regs, pstate := ps0 }
        let l8 : State := { l with pc := 0x19ef534#64, regs := l6.regs, pstate := ps0 }
        have stL4 : HwS l4 l5 := by
          have := hwStep_of_fetch (s := l4) he.liveL (fetchMem_of_loaded he.loadL hfL478 hdL478) (by intro h; cases h)
          rw [exec_ldr64_off l4 (by decide) (by decide) 0#64 (by simpa [l4, l3] using hrdSzL)] at this
          simpa [l4, l5, l3, show l.mem.read64 layout = 0#64 from hn0, State.advancePC, setR] using this
        have stL5 : HwS l5 l6 := by
          have := hwStep_of_fetch (s := l5) he.liveL (fetchMem_of_loaded he.loadL hfL47c hdL47c) (by intro h; cases h)
          rw [exec_mov32 l5 (by decide) (by decide)] at this
          have h26 : l5.regs.read 26#5 = 0#64 := by
            simp [l5, l3, read_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 9#5),
              read_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 8#5),
              read_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 19#5), he.x26Zero]
          simpa [l5, l6, h26, State.advancePC, setR] using this
        have stL6 : HwS l6 l7 := by
          have := hwStep_of_fetch (s := l6) he.liveL (fetchMem_of_loaded he.loadL hfL480 hdL480) (by intro h; cases h)
          rw [exec_cmp_reg l6 (by decide) (by decide)] at this
          simpa [l6, l7, ps0, read_write_eq, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 8#5),
            State.advancePC, State.setPState] using this
        have stL7 : HwS l7 l8 :=
          hwStep_bCond_to (s := l7) he.liveL (fetchMem_of_loaded he.loadL hfL484 hdL484)
            (by show ConditionHolds .LS ps0 = true; decide) (add_sub_cancel_bv _ _)
        have hfEq : f = l8 := run_end_of_not_mem (run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL))
          (.step ⟨memDL_of (s := l4) 0x19ef478#64 rfl (by decide), he.liveL⟩ stL4
          (.step ⟨memDL_of (s := l5) 0x19ef47c#64 rfl (by decide), he.liveL⟩ stL5
          (.step ⟨memDL_of (s := l6) 0x19ef480#64 rfl (by decide), he.liveL⟩ stL6
          (.step ⟨memDL_of (s := l7) 0x19ef484#64 rfl (by decide), he.liveL⟩ stL7 (.refl _))))) runL4)
          (by show ¬ DL.mem 0x19ef534#64; decide)
        let r6 : State := { r with pc := 0x1f00534#64, regs := r5.regs }
        let r7 : State := { r with pc := 0x19ef534#64, regs := r5.regs }
        have stR5 : HwS r5 r6 := hwStep_cbz64_to (s := r5) (isNZ := false) (r := 9#5) (by decide) he.liveR
          (fetchMem_of_loaded he.loadRO hfO344 hdO344) (by simp [r5, hn0]) (add_sub_cancel_bv _ _)
        have stR6 : HwS r6 r7 := hwStep_b_to (s := r6) he.liveR (fetchMem_of_loaded he.loadRO hfO534 hdO534)
        refine ⟨r7, steps_trans_run (Core.Steps.trans stToR4
          (.step ⟨memDR_of 0x1f00340#64 rfl (by decide), he.liveR⟩ stR4
          (.step ⟨memDR_of 0x1f00344#64 rfl (by decide), he.liveR⟩ stR5
          (.step ⟨memDR_of 0x1f00534#64 rfl (by decide), he.liveR⟩ stR6 (.refl _)))))
          (.done (fun h => absurd h.1 (by show ¬ DR.mem 0x19ef534#64; decide))), .inl ?_⟩
        rw [hfEq]
        refine ⟨rfl, rfl, he.liveL, he.liveR, he.spEq, he.memZ, fun j hj _ => ?_⟩
        have h8 : j ≠ 8#5 := by intro h; subst h; simp at hj
        have h9 : j ≠ 9#5 := by intro h; subst h; simp at hj
        simp [l8, l6, l3, r7, r5, r3, he.regsEq, read_write_ne _ h8, read_write_ne _ h9]
      · -- `n ≠ 0`: check `cmp x9, #2; b.lo .Ltb_fb` and `lsr x10, x9, #32; cbnz x10, .Ltb_fb`
        let ps2 := (AddWithCarry64 nw (~~~(2#12).zeroExtend 64) true).2
        let r6 : State := { r with pc := 0x1f00348#64, regs := r5.regs }
        let r7 : State := { r with pc := 0x1f0034c#64, regs := r5.regs, pstate := ps2 }
        have stR5 : HwS r5 r6 := hwStep_cbz64_fall (s := r5) (isNZ := false) (r := 9#5) (by decide) he.liveR
          (fetchMem_of_loaded he.loadRO hfO344 hdO344) (by simp [r5, hn0]) rfl
        have stR6 : HwS r6 r7 := by
          have := hwStep_of_fetch (s := r6) he.liveR (fetchMem_of_loaded he.loadRO hfO348 hdO348) (by intro h; cases h)
          rw [exec_cmp_imm64 r6 (by decide) 2#12] at this
          simpa [r6, r7, r5, ps2, State.advancePC, State.setPState] using this
        have stToR7 : Core.Steps HwS (InD DR) r r7 := Core.Steps.trans stToR4
          (.step ⟨memDR_of 0x1f00340#64 rfl (by decide), he.liveR⟩ stR4
          (.step ⟨memDR_of 0x1f00344#64 rfl (by decide), he.liveR⟩ stR5
          (.step ⟨memDR_of 0x1f00348#64 rfl (by decide), he.liveR⟩ stR6 (.refl _))))
        have hlo2 : ConditionHolds .CC ps2 = decide (n < 2) := by
          have h := cmp_lo_ofNat n 2 nw.isLt (by decide)
          simpa [ps2, ← hnwNat] using h
        by_cases hn2 : n < 2
        · -- `n < 2` (`n = 1`): fallback via `finishFb`!
          let rFb : State := { r7 with pc := 0x1f00530#64 }
          have stR7 : HwS r7 rFb := hwStep_bCond_to (s := r7) he.liveR (fetchMem_of_loaded he.loadRO hfO34c hdO34c)
            (by simp [r7, hlo2, hn2]) (add_sub_cancel_bv _ _)
          obtain ⟨g, runFb, hobs⟩ := finishFb rFb rfl he.liveR rfl rfl
            (by simp [rFb, r7, r5, r3, read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 9#5), read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 19#5)])
            (by simp [rFb, r7, r5, r3, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5)])
            (by simp [rFb, r7, r5, r3, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 9#5), read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 19#5)])
            (by simp [rFb, r7, r5, r3, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 9#5), read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 8#5)])
            (fun j hj => by
              have h8 : j ≠ 8#5 := by intro h; subst h; simp at hj
              have h9 : j ≠ 9#5 := by intro h; subst h; simp at hj
              have h19 : j ≠ 19#5 := by intro h; subst h; simp at hj
              simp [rFb, r7, r5, r3, read_write_ne _ h9, read_write_ne _ h8, read_write_ne _ h19])
          exact ⟨g, steps_trans_run (Core.Steps.trans stToR7 (.step ⟨memDR_of 0x1f0034c#64 rfl (by decide), he.liveR⟩ stR7 (.refl _))) runFb, hobs⟩
        · -- `n ≥ 2`: check `n < 2^32`
          let r8 : State := { r7 with pc := 0x1f00350#64 }
          let r9 : State := { r with pc := 0x1f00354#64, regs := r5.regs.write 10#5 (nw >>> 32), pstate := ps2 }
          have stR7 : HwS r7 r8 := hwStep_bCond_fall (s := r7) he.liveR (fetchMem_of_loaded he.loadRO hfO34c hdO34c)
            (by simp [r7, hlo2, hn2]) rfl
          have stR8 : HwS r8 r9 := by
            have := hwStep_of_fetch (s := r8) he.liveR (fetchMem_of_loaded he.loadRO hfO350 hdO350) (by intro h; cases h)
            rw [exec_lsr32_64 r8 (by decide) (by decide)] at this
            simpa [r8, r9, r7, r5, State.advancePC, setR] using this
          have stToR9 := Core.Steps.trans stToR7
            (.step ⟨memDR_of 0x1f0034c#64 rfl (by decide), he.liveR⟩ stR7
            (.step ⟨memDR_of 0x1f00350#64 rfl (by decide), he.liveR⟩ stR8 (.refl _)))
          have hhi32 : (nw >>> 32 = 0#64) ↔ n < 2 ^ 32 := by
            constructor
            · intro hz
              have := congrArg BitVec.toNat hz
              simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at this
              omega
            · intro hlt
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
              exact Nat.div_eq_of_lt hlt
          by_cases hn32 : n < 2 ^ 32
          · -- `2 ≤ n < 2^32`: `FastMemOk` holds! Load `x10 = [x20]`, compute `x17 = 8*n`, `x14 = 8`, `x15 = x21 + 80`, run 10 guards!
            let p : TbApplyPtrs :=
              { r := l.mem.read64 x20, i0 := l.regs.read 23#5, i2 := l.regs.read 25#5,
                lo := l.regs.read 27#5, di := l.regs.read 28#5, up := l.regs.read 24#5, ret := l.regs.read 22#5 }
            obtain ⟨hmokL, hmokR⟩ := he.fastOk mesher layout n rfl hm0 rfl hl0 hnwNat (by omega) hn32
            have hRPtrEq : r.mem.read64 (r.regs.read 20#5) = p.r := hmokR.valRPtr
            have hshr0 : nw >>> 32 = 0#64 := hhi32.mpr hn32
            let rf10 := r5.regs.write 10#5 0#64
            let rf11 := rf10.write 10#5 p.r
            let rf12 := rf11.write 17#5 (BitVec.ofNat 64 (8 * n))
            let rf13 := rf12.write 14#5 8#64
            let rf14 := rf13.write 15#5 (x21 + 80#64)
            let r10 : State := { r with pc := 0x1f00358#64, regs := rf10, pstate := ps2 }
            let r11 : State := { r with pc := 0x1f0035c#64, regs := rf11, pstate := ps2 }
            let r12 : State := { r with pc := 0x1f00360#64, regs := rf12, pstate := ps2 }
            let r13 : State := { r with pc := 0x1f00364#64, regs := rf13, pstate := ps2 }
            let r14 : State := { r with pc := 0x1f00368#64, regs := rf14, pstate := ps2 }
            have stR9 : HwS r9 r10 := by
              have := hwStep_cbz64_fall (s := r9) (isNZ := true) (r := 10#5) (by decide) he.liveR
                (fetchMem_of_loaded he.loadRO hfO354 hdO354) (by simp [r9, hshr0]) rfl
              simpa [r9, r10, rf10, hshr0] using this
            have stR10 : HwS r10 r11 := by
              have h20 : r10.regs.read 20#5 = x20 := by
                simp [r10, rf10, r5, r3, read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 10#5),
                  read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 9#5),
                  read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 8#5),
                  read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 19#5), ← he.regsEq, x20]
              have := hwStep_of_fetch (s := r10) he.liveR (fetchMem_of_loaded he.loadRO hfO358 hdO358) (by intro h; cases h)
              rw [exec_ldr64_off r10 (by decide) (by decide) 0#64 (by simpa [r10, h20, ← he.regsEq, x20] using hmokR.rdRPtr)] at this
              simpa [r10, r11, rf11, h20, show r.mem.read64 x20 = p.r by simpa [← he.regsEq, x20] using hRPtrEq, State.advancePC, setR] using this
            have stR11 : HwS r11 r12 := by
              have h9 : r11.regs.read 9#5 = BitVec.ofNat 64 n := by
                simp [r11, rf11, rf10, r5, read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5), hnwNat]
              have := hwStep_of_fetch (s := r11) he.liveR (fetchMem_of_loaded he.loadRO hfO35c hdO35c) (by intro h; cases h)
              rw [exec_lsl3_64 r11 (by decide) (by decide), h9, ofNat_lsl3] at this
              simpa [r11, r12, rf12, off8, State.advancePC, setR] using this
            have stR12 : HwS r12 r13 := by
              have := hwStep_of_fetch (s := r12) he.liveR (fetchMem_of_loaded he.loadRO hfO360 hdO360) (by intro h; cases h)
              rw [exec_movz_imm64 r12 (by decide) 8#16] at this
              simpa [r12, r13, rf13, State.advancePC, setR] using this
            have stR13 : HwS r13 r14 := by
              have h21 : r13.regs.read 21#5 = x21 := by
                simp [r13, rf13, rf12, rf11, rf10, r5, r3,
                  read_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 14#5),
                  read_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 17#5),
                  read_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 10#5),
                  read_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 9#5),
                  read_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 8#5),
                  read_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 19#5), ← he.regsEq, x21]
              have := hwStep_of_fetch (s := r13) he.liveR (fetchMem_of_loaded he.loadRO hfO364 hdO364) (by intro h; cases h)
              rw [exec_add_imm64 r13 (by decide) (by decide) 80#12, h21] at this
              simpa [r13, r14, rf14, State.advancePC, setR] using this
            have stToR14 := Core.Steps.trans stToR9
              (.step ⟨memDR_of 0x1f00354#64 rfl (by decide), he.liveR⟩ stR9
              (.step ⟨memDR_of 0x1f00358#64 rfl (by decide), he.liveR⟩ stR10
              (.step ⟨memDR_of 0x1f0035c#64 rfl (by decide), he.liveR⟩ stR11
              (.step ⟨memDR_of 0x1f00360#64 rfl (by decide), he.liveR⟩ stR12
              (.step ⟨memDR_of 0x1f00364#64 rfl (by decide), he.liveR⟩ stR13 (.refl _))))))
            have hr14_other : ∀ j : BitVec 5, j ≠ 8#5 → j ≠ 9#5 → j ≠ 10#5 → j ≠ 14#5 → j ≠ 15#5 → j ≠ 17#5 → j ≠ 19#5 →
                r14.regs.read j = r.regs.read j := by
              intro j h8 h9 h10 h14 h15 h17 h19
              simp [r14, rf14, rf13, rf12, rf11, rf10, r5, r3,
                read_write_ne _ h15, read_write_ne _ h14, read_write_ne _ h17,
                read_write_ne _ h10, read_write_ne _ h9, read_write_ne _ h8, read_write_ne _ h19]
            have hr14_8 : r14.regs.read 8#5 = layout := by
              simp [r14, rf14, rf13, rf12, rf11, rf10, r5, r3,
                read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 15#5), read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 14#5),
                read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 17#5), read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5),
                read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5)]
            have hr14_9 : r14.regs.read 9#5 = BitVec.ofNat 64 n := by
              simp [r14, rf14, rf13, rf12, rf11, rf10, r5,
                read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 15#5), read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 14#5),
                read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 17#5), read_write_ne _ (by decide : (9#5 : BitVec 5) ≠ 10#5), hnwNat]
            have hr14_10 : r14.regs.read 10#5 = p.r := by
              simp [r14, rf14, rf13, rf12, rf11, read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 15#5),
                read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 14#5), read_write_ne _ (by decide : (10#5 : BitVec 5) ≠ 17#5)]
            have hr14_14 : r14.regs.read 14#5 = 8#64 := by
              simp [r14, rf14, rf13, read_write_ne _ (by decide : (14#5 : BitVec 5) ≠ 15#5)]
            have hr14_17 : r14.regs.read 17#5 = BitVec.ofNat 64 (8 * n) := by
              simp [r14, rf14, rf13, rf12, read_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 15#5),
                read_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 14#5)]
            have hr14_19 : r14.regs.read 19#5 = mesher := by
              simp [r14, rf14, rf13, rf12, rf11, rf10, r5, r3,
                read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 15#5), read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 14#5),
                read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 17#5), read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 10#5),
                read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 9#5), read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 8#5)]
            obtain ⟨sG, stG, hpcG, hrG, hspG, hmG, _, hrgG⟩ :=
              run_10_guards (s := r14) (x20 := x20) (x21 := x21) (mesher := mesher) (layout := layout) (p := p) (n := n)
                rfl he.liveR he.loadRO hr14_8 hr14_10 hr14_14 (by simp [r14, rf14]) hr14_17 hr14_19
                (by rw [hr14_other 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ← he.regsEq])
                (by rw [hr14_other 22#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ← he.regsEq])
                (by rw [hr14_other 23#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ← he.regsEq])
                (by rw [hr14_other 24#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ← he.regsEq])
                (by rw [hr14_other 25#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ← he.regsEq])
                (by rw [hr14_other 27#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ← he.regsEq])
                (by rw [hr14_other 28#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ← he.regsEq])
            cases hAll : tbApplyAllGuards x21 mesher layout x20 p n
            · -- One of the 10 `CHECK_DISJOINT` guards failed: fallback via universal `finishFb`!
              simp only [hAll, Bool.false_eq_true, ↓reduceIte] at hpcG
              obtain ⟨g, runFb, hobs⟩ := finishFb sG hpcG hrG hspG hmG
                (by rw [hrgG 2#5 (by decide) (by decide) (by decide), hr14_other 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
                (by rw [hrgG 8#5 (by decide) (by decide) (by decide), hr14_8])
                (by rw [hrgG 13#5 (by decide) (by decide) (by decide), hr14_other 13#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
                (by rw [hrgG 19#5 (by decide) (by decide) (by decide), hr14_19])
                (fun j hj => by
                  rw [hrgG j (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj)]
                  exact hr14_other j (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj)
                    (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj)
                    (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj)
                    (by intro h; subst h; simp at hj))
              exact ⟨g, steps_trans_run (Core.Steps.trans stToR14 stG) runFb, hobs⟩
            · -- **FAST PATH**: ALL 10 guards passed! Connect `orig` vs `opt` via `Stencils.tbApply_full_equiv`!
              simp only [hAll, ↓reduceIte] at hpcG
              have hAll' := hAll
              unfold tbApplyAllGuards at hAll'
              simp only [Bool.and_eq_true] at hAll'
              obtain ⟨hMeta, hArrG⟩ := hAll'
              -- Original side runs `scalar_loop_to_exit` from `l4` (`0x19ef478`, `i = 0`) to `0x19ef534`!
              obtain ⟨lEnd, stLEnd, hpcLE, hrunLE, hspLE, hmemLE, hregLE⟩ :=
                scalar_loop_to_exit (D := DL) (c := tbApplyOrigCode) (Z := Z) (fun _ _ _ => rfl) (fun _ h => h)
                  hn32 hm0 hl0 hMeta n 0 l4 (by omega) rfl he.liveL he.loadL hmokL
                  (by simp [l4, l3])
                  (by simp [l4, l3, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 8#5)])
                  (by simp [l4, l3, read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (20#5 : BitVec 5) ≠ 19#5), x20])
                  (by simp [l4, l3, read_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (21#5 : BitVec 5) ≠ 19#5), x21])
                  (by simp [l4, l3, read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (22#5 : BitVec 5) ≠ 19#5), p])
                  (by simp [l4, l3, read_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (23#5 : BitVec 5) ≠ 19#5), p])
                  (by simp [l4, l3, read_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (24#5 : BitVec 5) ≠ 19#5), p])
                  (by simp [l4, l3, read_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (25#5 : BitVec 5) ≠ 19#5), p])
                  (by simp [l4, l3, read_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (26#5 : BitVec 5) ≠ 19#5), he.x26Zero])
                  (by simp [l4, l3, read_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (27#5 : BitVec 5) ≠ 19#5), p])
                  (by simp [l4, l3, read_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (28#5 : BitVec 5) ≠ 19#5), p])
              have hfEq : f = lEnd := run_end_of_not_mem (run_drop_steps (hwStep_det Arm64.noSyscalls (InD DL)) stLEnd runL4)
                (by rw [hpcLE]; decide)
              -- Right side executes 3 loop-init instructions (`0x1f004ac..0x1f004b4`) + `opt_vec_loop_to_exit`!
              let rfV1 := sG.regs.write 17#5 (BitVec.ofNat 64 (2 * (n / 2)))
              let rfV2 := sG.regs.write 17#5 (off8 (2 * (n / 2)))
              let rfV3 := rfV2.write 16#5 0#64
              let sV1 : State := { sG with pc := 0x1f004b0#64, regs := rfV1 }
              let sV2 : State := { sG with pc := 0x1f004b4#64, regs := rfV2 }
              let sV3 : State := { sG with pc := 0x1f004b8#64, regs := rfV3 }
              have hG9 : sG.regs.read 9#5 = BitVec.ofNat 64 n := by rw [hrgG 9#5 (by decide) (by decide) (by decide), hr14_9]
              have stV0 : HwS sG sV1 := by
                have := hwStep_of_fetch (s := sG) hrG (fetchMem_of_loaded (hmG ▸ he.loadRO) (hpcG ▸ hfO4ac) hdO4ac) (by intro h; cases h)
                rw [exec_and_imm64 sG (by decide) (by decide), hG9, and_neg2_eq n hn32] at this
                simpa [sV1, rfV1, hpcG, State.advancePC, setR] using this
              have stV1 : HwS sV1 sV2 := by
                have := hwStep_of_fetch (s := sV1) hrG (fetchMem_of_loaded (hmG ▸ he.loadRO) hfO4b0 hdO4b0) (by intro h; cases h)
                rw [exec_lsl3_64 sV1 (by decide) (by decide)] at this
                simpa [sV1, sV2, rfV1, rfV2, ofNat_lsl3, State.advancePC, setR, reg_write_same] using this
              have stV2 : HwS sV2 sV3 := by
                have := hwStep_of_fetch (s := sV2) hrG (fetchMem_of_loaded (hmG ▸ he.loadRO) hfO4b4 hdO4b4) (by intro h; cases h)
                rw [exec_movz64_reg sV2 (by decide)] at this
                simpa [sV2, sV3, rfV3, State.advancePC, setR] using this
              have hV3_reg : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 15#5 → j ≠ 16#5 → j ≠ 17#5 → sV3.regs.read j = r14.regs.read j :=
                fun j hj0 hj1 hj15 hj16 hj17 => by
                  simp [sV3, rfV3, rfV2, read_write_ne _ hj16, read_write_ne _ hj17, hrgG j hj0 hj1 hj15]
              obtain ⟨rEnd, stREnd, hpcRE, hrunRE, hspRE, hmemRE, hregRE⟩ :=
                opt_vec_loop_to_exit (Z := Z) (x20 := x20) (x21 := x21) (mesher := mesher) (layout := layout)
                  (p := p) (n := n) (pairs := n / 2) hn32 (by omega) hm0 hl0 hMeta
                  (n / 2) 0 sV3 (by omega) (by omega) rfl hrG (hmG ▸ he.loadRH) (hmG ▸ he.loadRO)
                  (by simpa [sV3, hmG, ← he.regsEq, x20, x21, p] using hmokR)
                  (by rw [hV3_reg 8#5 (by decide) (by decide) (by decide) (by decide) (by decide), hr14_8])
                  (by rw [hV3_reg 9#5 (by decide) (by decide) (by decide) (by decide) (by decide), hr14_9])
                  (by rw [hV3_reg 10#5 (by decide) (by decide) (by decide) (by decide) (by decide), hr14_10])
                  (by simp [sV3, rfV3, off8])
                  (by simp [sV3, rfV3, rfV2, read_write_ne _ (by decide : (17#5 : BitVec 5) ≠ 16#5)])
                  (by rw [hV3_reg 19#5 (by decide) (by decide) (by decide) (by decide) (by decide), hr14_19])
                  (by rw [hV3_reg 20#5 (by decide) (by decide) (by decide) (by decide) (by decide), hr14_other 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ← he.regsEq])
                  (by rw [hV3_reg 21#5 (by decide) (by decide) (by decide) (by decide) (by decide), hr14_other 21#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ← he.regsEq])
                  (by rw [hV3_reg 22#5 (by decide) (by decide) (by decide) (by decide) (by decide), hr14_other 22#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ← he.regsEq])
                  (by rw [hV3_reg 23#5 (by decide) (by decide) (by decide) (by decide) (by decide), hr14_other 23#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ← he.regsEq])
                  (by rw [hV3_reg 24#5 (by decide) (by decide) (by decide) (by decide) (by decide), hr14_other 24#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ← he.regsEq])
                  (by rw [hV3_reg 25#5 (by decide) (by decide) (by decide) (by decide) (by decide), hr14_other 25#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ← he.regsEq])
                  (by rw [hV3_reg 27#5 (by decide) (by decide) (by decide) (by decide) (by decide), hr14_other 27#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ← he.regsEq])
                  (by rw [hV3_reg 28#5 (by decide) (by decide) (by decide) (by decide) (by decide), hr14_other 28#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ← he.regsEq])
              have stRAll : Core.Steps HwS (InD DR) r rEnd :=
                Core.Steps.trans (Core.Steps.trans stToR14 stG)
                  (.step ⟨memDR_of 0x1f004ac#64 hpcG (by decide), hrG⟩ stV0
                  (.step ⟨memDR_of 0x1f004b0#64 rfl (by decide), hrG⟩ stV1
                  (.step ⟨memDR_of 0x1f004b4#64 rfl (by decide), hrG⟩ stV2 stREnd)))
              -- Connect final memories via `Stencils.tbApply_full_equiv`!
              have hVecEqSc : tbApplyVecLoop p n 0 (n / 2) r.mem = tbApplyScalarLoop p 0 n r.mem := by
                have hfull := tbApply_full_equiv p n r.mem
                unfold tbApplyOpt at hfull
                have hcond : (decide (n ≥ 2) && decide (n < 2 ^ 32) && tbApplyGuards p n) = true := by
                  simp [show n ≥ 2 by omega, hn32, hArrG]
                simpa [hcond] using hfull
              have hMemZ : MemZ Z f.mem rEnd.mem := by
                rw [hfEq, hmemLE, hmemRE, show sV3.mem = r.mem from hmG, hVecEqSc]
                exact tbApplyScalarLoop_memZ hMeta (by omega) n 0 l.mem r.mem (by omega) he.memZ hmokL
              refine ⟨rEnd, steps_trans_run stRAll (.done (fun h => absurd (hpcRE ▸ h.1) (by decide))), .inl ?_⟩
              refine ⟨hfEq ▸ hpcLE, hpcRE, hfEq ▸ hrunLE, hrunRE,
                by rw [hfEq, hspLE, hspRE, show sV3.sp = r.sp from hspG]; exact he.spEq, hMemZ, fun j hj h26 => ?_⟩
              rw [hfEq, hregLE j hj h26, hregRE j hj h26]
              by_cases h19 : j = 19#5
              · subst h19
                rw [hV3_reg 19#5 (by decide) (by decide) (by decide) (by decide) (by decide), hr14_19]
                simp [l4, l3, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 8#5)]
              · have h8 : j ≠ 8#5 := by intro h; subst h; simp at hj
                rw [hV3_reg j (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj)
                  (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj)]
                rw [hr14_other j h8 (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj)
                  (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj)
                  (by intro h; subst h; simp at hj) h19]
                simp [l4, l3, read_write_ne _ h8, read_write_ne _ h19, he.regsEq]
          · -- `n ≥ 2^32`: fallback via universal `finishFb`!
            have hshrNz : (nw >>> 32 != 0#64) = true := by
              have hne : nw >>> 32 ≠ 0#64 := fun hz => hn32 (hhi32.mp hz)
              simp [hne]
            let rFb : State := { r9 with pc := 0x1f00530#64 }
            have stR9 : HwS r9 rFb := hwStep_cbz64_to (s := r9) (isNZ := true) (r := 10#5) (by decide) he.liveR
              (fetchMem_of_loaded he.loadRO hfO354 hdO354) (by simp [r9, hshrNz]) (add_sub_cancel_bv _ _)
            obtain ⟨g, runFb, hobs⟩ := finishFb rFb rfl he.liveR rfl rfl
              (by simp [rFb, r9, r5, r3, read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 10#5), read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 9#5), read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (2#5 : BitVec 5) ≠ 19#5)])
              (by simp [rFb, r9, r5, r3, read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 10#5), read_write_ne _ (by decide : (8#5 : BitVec 5) ≠ 9#5)])
              (by simp [rFb, r9, r5, r3, read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 10#5), read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 9#5), read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 8#5), read_write_ne _ (by decide : (13#5 : BitVec 5) ≠ 19#5)])
              (by simp [rFb, r9, r5, r3, read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 10#5), read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 9#5), read_write_ne _ (by decide : (19#5 : BitVec 5) ≠ 8#5)])
              (fun j hj => by
                have h8 : j ≠ 8#5 := by intro h; subst h; simp at hj
                have h9 : j ≠ 9#5 := by intro h; subst h; simp at hj
                have h10 : j ≠ 10#5 := by intro h; subst h; simp at hj
                have h19 : j ≠ 19#5 := by intro h; subst h; simp at hj
                simp [rFb, r9, r5, r3, read_write_ne _ h10, read_write_ne _ h9, read_write_ne _ h8, read_write_ne _ h19])
            exact ⟨g, steps_trans_run (Core.Steps.trans stToR9 (.step ⟨memDR_of 0x1f00354#64 rfl (by decide), he.liveR⟩ stR9 (.refl _))) runFb, hobs⟩

/-- Strengthened entry relation requiring normal / non-faulting termination of original run
    (needed only to discharge `Core.RelSim`/`Core.RegionRefines` without faulting traces). -/
def SafeEntryRel (Z : Word → Prop) (l r : State) : Prop :=
  EntryRel Z l r ∧ ∀ f, Core.Run HwS (InD DL) l f → f.status = .Running

/-- **Standard NoCompiler Region Contract** for `TripleBandLinearOp::apply`. -/
def tbApplyContract (Z : Word → Prop) : Core.RegionContract State where
  Rin l r := SafeEntryRel Z l r
  Rout _ _ l r := ExitObs Z l r

/-- **Standard NoCompiler `Core.RelSim`** for `TripleBandLinearOp::apply`. -/
theorem tbApply_relSim (Z : Word → Prop) (l0 r0 : State) :
    Core.RelSim HwS HwS (InD DL) (InD DR)
      (relSimInv (InD DL) (InD DR) (SafeEntryRel Z) (fun _ _ => ExitObs Z) l0 r0)
      (ExitObs Z) :=
  relSim_of_run_match
    (fun _ _ h => ⟨⟨memDL_of 0x19ef468#64 h.1.pcL (by decide), h.1.liveL⟩,
                   ⟨memDR_of 0x19ef468#64 h.1.pcR (by decide), h.1.liveR⟩⟩)
    (fun l r f h runL => tbApply_match_run l r f h.1 runL (h.2 f runL))
    l0 r0

/-- **Standard NoCompiler `Core.RegionRefines`** for `TripleBandLinearOp::apply`. -/
theorem tbApply_regionRefines (Z : Word → Prop) :
    Core.RegionRefines HwS HwS (InD DL) (InD DR) (tbApplyContract Z) :=
  regionRefines_of_run_match (hwStep_det Arm64.noSyscalls (InD DR))
    (fun _ _ h => ⟨⟨memDL_of 0x19ef468#64 h.1.pcL (by decide), h.1.liveL⟩,
                   ⟨memDR_of 0x19ef468#64 h.1.pcR (by decide), h.1.liveR⟩⟩)
    (fun l r f h runL => tbApply_match_run l r f h.1 runL (h.2 f runL))

/-- **Standard NoCompiler `Core.PartialEquiv`** for `TripleBandLinearOp::apply`. -/
theorem tbApply_partialEquiv (Z : Word → Prop) (l0 r0 : State) (h0 : SafeEntryRel Z l0 r0) :
    Core.PartialEquiv HwS (InD DL) HwS (InD DR)
      (fun _ => l0) (fun _ => r0) (fun _ => True) (fun _ => ExitObs Z) :=
  (tbApply_regionRefines Z l0 r0 h0).1

/-- **Standard NoCompiler `Core.CondTotalRefine`** for `TripleBandLinearOp::apply`. -/
theorem tbApply_condTotalRefine (Z : Word → Prop) (l0 r0 : State) (h0 : SafeEntryRel Z l0 r0) :
    Core.CondTotalRefine HwS HwS (InD DL) (InD DR) (ExitObs Z) l0 r0 :=
  (tbApply_relSim Z l0 r0).condTotalRefine (hwStep_det Arm64.noSyscalls (InD DR)) (.inl ⟨rfl, rfl, h0⟩)

#print axioms tbApply_regionRefines
#print axioms tbApply_partialEquiv
#print axioms tbApply_condTotalRefine

end QuantLib.TbApplyEquiv
