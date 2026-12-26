import QuantLib.Function
import QuantLib.TbMultEquiv
import QuantLib.TbApplyEquiv
import QuantLib.NpApplyEquiv
import QuantLib.ThomasDirectEquiv
import QuantLib.ThomasIndirectEquiv

/-! Lift each normal computational path from the symbol entry to the caller.
The path-specific facts below are arithmetic and data access hypotheses at
the first cut. Register agreement, code loads and normal exits are derived. -/
namespace QuantLib
open NoCompiler NoCompiler.Core NoCompiler.ISA.AArch64 Arm64
open NoCompiler.Deployment.ELF.Image Binding Epilogue Code Steps Guards Stencils Thomas

set_option genSizeOf false
set_option maxHeartbeats 1200000

namespace TbMultEquiv

structure DataOk (Z : Word → Prop) (l r : State) : Prop where
  x9Zero : l.regs.read 9#5 = 0#64
  nPos   : 1 ≤ (l.regs.read 8#5).toNat
  nLt32  : (l.regs.read 8#5).toNat < 2 ^ 32
  memOkL : MemOk Z { ptrsOf l with ru := l.mem.read64 (l.regs.read 19#5 + 56#64) } (l.regs.read 19#5) (l.regs.read 8#5).toNat l.mem
  memOkR : MemOk Z { ptrsOf r with ru := r.mem.read64 (r.regs.read 19#5 + 56#64) } (r.regs.read 19#5) (r.regs.read 8#5).toNat r.mem

theorem tbMult_totalRefineFunction {L R : Image} {s t a l : State}
    (p : Path L R s t a l 0xa3af10 0xa3af70 0xa3afac DL DR multReturn mult)
    (data : ∀ b, Run HwS (front (s.regs.read 30) 0xa3af70) t b → DataOk (zone L) a b) :
    TotalRefine HwS HwS (whole (s.regs.read 30)) (whole (s.regs.read 30))
      (Output (zone L) (s.regs.read 30)) s t := by
  apply p.lift mult_dec (tbMult_regionRefines _)
  · intro b hb ag
    obtain ⟨ol, or'⟩ := loaded p.checked p.left (p.right b hb)
    specialize data b hb
    have h : EntryRel (zone L) a b :=
      ⟨p.atCut,
       ag.pc.symm.trans p.atCut,
       p.live,
       ag.status.symm.trans p.live,
       ag.regs,
       ag.sp,
       ag.mem,
       ol _ (by simp [originals]),
       or' _ (by simp [replacements]),
       or' _ (by simp [replacements]),
       data.x9Zero,
       data.nPos,
       data.nLt32,
       data.memOkL,
       data.memOkR⟩
    exact h
  · intro b r post
    change ExitObs (zone L) l r at post
    obtain ⟨_, pc, _, live, sp, mem, regs⟩ := post
    refine ⟨pc, live, sp, mem, ?_⟩
    intro j hj
    change j ≠ 20#5 ∧ j ≠ 19#5 ∧ j ≠ 22#5 ∧ j ≠ 21#5 ∧ j ≠ 23#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 ∧
      19 ≤ j.toNat ∧ j.toNat ≤ 30 at hj
    apply regs <;> simp only [Ne, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at hj ⊢ <;> omega

end TbMultEquiv

namespace TbApplyEquiv

structure DataOk (Z : Word → Prop) (l r : State) : Prop where
  x26Zero : l.regs.read 26#5 = 0#64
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

theorem tbApply_totalRefineFunction {L R : Image} {s t a l : State}
    (p : Path L R s t a l 0xa3b418 0xa3b4b0 0xa3b57c DL DR tripleReturn triple)
    (data : ∀ b, Run HwS (front (s.regs.read 30) 0xa3b4b0) t b → DataOk (zone L) a b) :
    TotalRefine HwS HwS (whole (s.regs.read 30)) (whole (s.regs.read 30))
      (Output (zone L) (s.regs.read 30)) s t := by
  apply p.lift triple_dec (tbApply_regionRefines _)
  · intro b hb ag
    obtain ⟨ol, or'⟩ := loaded p.checked p.left (p.right b hb)
    specialize data b hb
    have h : EntryRel (zone L) a b :=
      ⟨p.atCut,
       ag.pc.symm.trans p.atCut,
       p.live,
       ag.status.symm.trans p.live,
       ag.regs,
       ag.vec,
       ag.sp,
       data.x26Zero,
       ag.mem,
       fun i _ => ag.perms i id,
       ol _ (by simp [originals]),
       or' _ (by simp [replacements]),
       or' _ (by simp [replacements]),
       data.rdMesherL,
       data.zMesher,
       data.avoidsZ,
       data.fastOk⟩
    refine ⟨h, ?_⟩
    intro f hf
    cases Run.det (hwStep_det noSyscalls _) p.body hf
    exact p.normal.2
  · intro b r post
    change ExitObs (zone L) l r at post
    rcases post with post | cold
    case inr =>
      have pc := p.normal.1
      rcases cold.1 with e | e <;> rw [pc] at e <;> contradiction
    obtain ⟨_, pc, _, live, sp, mem, regs⟩ := post
    refine ⟨pc, live, sp, mem, ?_⟩
    intro j hj
    change j ≠ 20#5 ∧ j ≠ 19#5 ∧ j ≠ 22#5 ∧ j ≠ 21#5 ∧ j ≠ 24#5 ∧ j ≠ 23#5 ∧ j ≠ 26#5 ∧ j ≠ 25#5 ∧ j ≠ 28#5 ∧ j ≠ 27#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 ∧
      19 ≤ j.toNat ∧ j.toNat ≤ 30 at hj
    apply regs <;> simp only [Ne, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at hj ⊢ <;> omega

end TbApplyEquiv

namespace NpApplyEquiv

structure DataOk (Z : Word → Prop) (l : State) : Prop where
  r8Zero : l.regs.read 8#5 = 0#64
  nPos : (l.regs.read 22#5).toNat ≥ 1
  avoidsZ : ∀ s', Core.Steps HwS (InD DL) l s' →
    ∀ a, tailDataAddr s' = some a → ∀ k < 8, ¬ Z (a + BitVec.ofNat 64 k)
  fastMem :
    let n := (l.regs.read 22#5).toNat
    let p := makePtrs l.regs (l.mem.read64 (l.regs.read 20#5))
    n ≥ 2 → n < 2 ^ 32 → npApplyGuards p n = true → FastMemOk Z p n l.mem

theorem npApply_totalRefineFunction {L R : Image} {s t a l : State}
    (p : Path L R s t a l 0xa35aa0 0xa35b3c 0xa35be0 DL DR nineReturn nine)
    (data : DataOk (zone L) a) :
    TotalRefine HwS HwS (whole (s.regs.read 30)) (whole (s.regs.read 30))
      (Output (zone L) (s.regs.read 30)) s t := by
  apply p.lift nine_dec (npApply_regionRefines _)
  · intro b hb ag
    obtain ⟨ol, or'⟩ := loaded p.checked p.left (p.right b hb)
    have h : EntryRel (zone L) a b :=
      ⟨p.atCut,
       ag.pc.symm.trans p.atCut,
       p.live,
       ag.status.symm.trans p.live,
       ag.sp,
       ag.regs,
       ag.mem,
       fun i _ => ag.perms i id,
       ol _ (by simp [originals]),
       or' _ (by simp [replacements]),
       or' _ (by simp [replacements]),
       data.r8Zero,
       data.nPos,
       data.avoidsZ,
       data.fastMem⟩
    refine ⟨h, ?_⟩
    intro f hf
    cases Run.det (hwStep_det noSyscalls _) p.body hf
    exact p.normal.2
  · intro b r post
    change ExitObs (zone L) l r at post
    obtain ⟨_, pc, _, live, sp, mem, _, _, _, regs⟩ := post
    refine ⟨pc, live, sp, mem, ?_⟩
    intro j hj
    change j ≠ 20#5 ∧ j ≠ 19#5 ∧ j ≠ 22#5 ∧ j ≠ 21#5 ∧ j ≠ 28#5 ∧ j ≠ 23#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 ∧
      19 ≤ j.toNat ∧ j.toNat ≤ 30 at hj
    apply regs <;> simp only [Ne, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at hj ⊢ <;> omega

end NpApplyEquiv

namespace ThomasDirectEquiv

structure DataOk (Z : Word → Prop) (l : State) : Prop where
  avoidsZ : ∀ s', Core.Steps HwS (InD DL) l s' →
    ∀ a k, origDirectMemAccess s' = some (a, k) → ∀ j < k, ¬ Z (a + BitVec.ofNat 64 j)
  rdPtrs : let n := (l.regs.read 24#5).toNat
    8 ≤ n → n % 4 = 0 → n < 2 ^ 32 →
    l.mem.canRead (l.regs.read 23#5) 8 = true ∧
    l.mem.canRead (l.regs.read 22#5 + 64#64) 8 = true ∧
    (∀ k < 8, ¬ Z (l.regs.read 23#5 + BitVec.ofNat 64 k) ∧ ¬ Z (l.regs.read 22#5 + 64#64 + BitVec.ofNat 64 k))
  fastMem : let n := (l.regs.read 24#5).toNat
    let p : DirectPtrs := ⟨l.regs.read 19#5, l.mem.read64 (l.regs.read 22#5 + 64#64),
      l.mem.read64 (l.regs.read 23#5), l.regs.read 25#5, l.regs.read 26#5, l.regs.read 27#5⟩
    8 ≤ n → n % 4 = 0 → n < 2 ^ 32 → directGuards p n = true →
    DirectFastMemOk Z (l.regs.read 22#5) (l.regs.read 23#5) p n l.mem

theorem thomasDirect_totalRefineFunction {L R : Image} {s t a l : State}
    (p : Path L R s t a l 0xa3b8d4 0xa3bc84 0xa3bd74 DL DR solverReturn solver)
    (data : DataOk (zone L) a) :
    TotalRefine HwS HwS (whole (s.regs.read 30)) (whole (s.regs.read 30))
      (Output (zone L) (s.regs.read 30)) s t := by
  apply p.lift solver_dec (thomasDirect_regionRefines _)
  · intro b hb ag
    obtain ⟨ol, or'⟩ := loaded p.checked p.left (p.right b hb)
    have h : EntryRel (zone L) a b :=
      ⟨p.atCut,
       ag.pc.symm.trans p.atCut,
       p.live,
       ag.status.symm.trans p.live,
       ag.sp,
       ag.mem,
       fun i _ => ag.perms i id,
       ol _ (by simp [originals]),
       or' _ (by simp [replacements]),
       or' _ (by simp [replacements]),
       fun _ _ _ => by rw [ag.regs],
       by simp only [State.readVReg64, State.readVReg128, ag.vec],
       by simp only [State.readVReg64, State.readVReg128, ag.vec],
       data.avoidsZ,
       data.rdPtrs,
       data.fastMem⟩
    refine ⟨h, ?_⟩
    intro f hf
    cases Run.det (hwStep_det noSyscalls _) p.body hf
    exact p.normal
  · intro b r post
    change ExitObs (zone L) l r at post
    obtain ⟨_, pc, _, live, sp, mem, regs, _, _⟩ := post
    refine ⟨pc, live, sp, mem, ?_⟩
    intro j hj
    change j = 20#5 ∨ j = 21#5 ∨ j = 24#5 ∨
      j ≠ 20#5 ∧ j ≠ 19#5 ∧ j ≠ 22#5 ∧ j ≠ 21#5 ∧ j ≠ 24#5 ∧ j ≠ 23#5 ∧ j ≠ 26#5 ∧ j ≠ 25#5 ∧ j ≠ 28#5 ∧ j ≠ 27#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 ∧
      19 ≤ j.toNat ∧ j.toNat ≤ 30 at hj
    apply regs <;> simp only [Ne, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at hj ⊢ <;> omega

end ThomasDirectEquiv

namespace ThomasIndirectEquiv

structure DataOk (Z : Word → Prop) (l : State) : Prop where
  avoidsZ : ∀ s', Core.Steps HwS (InD DL) l s' →
    ∀ a k, origIndirectMemAccess s' = some (a, k) → ∀ j < k, ¬ Z (a + BitVec.ofNat 64 j)
  rdPtrs : let n := (l.regs.read 24#5).toNat
    8 ≤ n → n < 2 ^ 32 →
    l.mem.canRead (l.regs.read 23#5) 8 = true ∧
    l.mem.canRead (l.regs.read 22#5 + 64#64) 8 = true ∧
    (∀ k < 8, ¬ Z (l.regs.read 23#5 + BitVec.ofNat 64 k) ∧ ¬ Z (l.regs.read 22#5 + 64#64 + BitVec.ofNat 64 k))
  fastMem : let n := (l.regs.read 24#5).toNat
    let p : IndirectPtrs := ⟨l.regs.read 20#5, l.mem.read64 (l.regs.read 22#5 + 64#64),
      l.mem.read64 (l.regs.read 23#5), l.regs.read 25#5, l.regs.read 26#5, l.regs.read 27#5,
      l.mem.read64 (l.regs.read 22#5 + 32#64)⟩
    8 ≤ n → n < 2 ^ 32 → indirectGuards p n = true →
    IndirectFastMemOk Z (l.regs.read 22#5) (l.regs.read 23#5) p n l.mem

theorem thomasIndirect_totalRefineFunction {L R : Image} {s t a l : State}
    (p : Path L R s t a l 0xa3b8d4 0xa3b968 0xa3bd74 DL DR solverReturn solver)
    (data : DataOk (zone L) a) :
    TotalRefine HwS HwS (whole (s.regs.read 30)) (whole (s.regs.read 30))
      (Output (zone L) (s.regs.read 30)) s t := by
  apply p.lift solver_dec (thomasIndirect_regionRefines _)
  · intro b hb ag
    obtain ⟨ol, or'⟩ := loaded p.checked p.left (p.right b hb)
    have h : EntryRel (zone L) a b :=
      ⟨p.atCut,
       ag.pc.symm.trans p.atCut,
       p.live,
       ag.status.symm.trans p.live,
       ag.sp,
       ag.mem,
       fun i _ => ag.perms i id,
       ol _ (by simp [originals]),
       ol _ (by simp [originals]),
       or' _ (by simp [replacements]),
       or' _ (by simp [replacements]),
       or' _ (by simp [replacements]),
       fun _ _ _ => by rw [ag.regs],
       by simp only [State.readVReg64, State.readVReg128, ag.vec],
       by simp only [State.readVReg64, State.readVReg128, ag.vec],
       data.avoidsZ,
       data.rdPtrs,
       data.fastMem⟩
    refine ⟨h, ?_⟩
    intro f hf
    cases Run.det (hwStep_det noSyscalls _) p.body hf
    exact p.normal
  · intro b r post
    change ExitObs (zone L) l r at post
    obtain ⟨_, pc, _, live, sp, mem, regs, _, _⟩ := post
    refine ⟨pc, live, sp, mem, ?_⟩
    intro j hj
    change j = 20#5 ∨ j = 21#5 ∨ j = 24#5 ∨
      j ≠ 20#5 ∧ j ≠ 19#5 ∧ j ≠ 22#5 ∧ j ≠ 21#5 ∧ j ≠ 24#5 ∧ j ≠ 23#5 ∧ j ≠ 26#5 ∧ j ≠ 25#5 ∧ j ≠ 28#5 ∧ j ≠ 27#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 ∧
      19 ≤ j.toNat ∧ j.toNat ≤ 30 at hj
    apply regs <;> simp only [Ne, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at hj ⊢ <;> omega

end ThomasIndirectEquiv

end QuantLib
