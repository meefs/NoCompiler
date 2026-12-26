import NoCompiler.ISA.Armv7EM.Lowering
import NoCompiler.Machine.MOp.Transfer

namespace NoCompiler.ISA.Armv7EM
open Machine

namespace Lowering

structure Flow where
  pc : Addr32
  it : BitVec 8

namespace Flow

def advance (it : BitVec 8) : BitVec 8 :=
  if (it.toNat &&& 0xF) != 0 then NoCompiler.ISA.Armv7EM.State.itAdvance it else it

/-- The typed policy treats an inactive IT block as canonical zero. -/
def entry (pc : Addr32) (it : BitVec 8) : Flow :=
  ⟨pc, if (it.toNat &&& 0xF) != 0 then it else 0#8⟩

end Flow

structure BranchFlow extends Flow where
  scratch : Word32 := 0

namespace BranchFlow

private def knownReg (q : BranchFlow) : Reg → Option Word32
  | none => some q.scratch
  | some _ => none

private def knownFlag : FlagBit → Option Bool := fun _ => none

private def image (s : State) (q : BranchFlow) : MState 32 Reg Aux :=
  (view { s with pc := q.pc, itState := q.it }).setReg none q.scratch

def holds (s : State) (q : BranchFlow) (m : MState 32 Reg Aux) : Prop := m = image s q

private theorem reg_sound (s : State) (q : BranchFlow) :
    ∀ r x, knownReg q r = some x → (image s q).reg r = x := by
  intro r x hx
  cases r
  · simpa [knownReg, image, MState.setReg] using hx
  · simp [knownReg] at hx

private def test (zero : Reg → Option Bool) (q : BranchFlow) (c : CExp 32 Reg) : Option Bool :=
  (Known.cond (knownReg q) q.pc knownFlag c).orElse fun _ => Known.zeroCond zero c

private theorem test_sound (s : State) (q : BranchFlow) {zero : Reg → Option Bool}
    (hz : ∀ r b, zero r = some b → ((image s q).reg r == 0) = b)
    {c : CExp 32 Reg} {b : Bool} (h : test zero q c = some b) : c.eval (image s q) = b := by
  cases he : Known.cond (knownReg q) q.pc knownFlag c with
  | none =>
    apply Known.zeroCond_sound hz
    simpa [test, he] using h
  | some v =>
    apply Known.cond_sound (pc := q.pc) (flag := knownFlag) (reg_sound s q) rfl (by simp [knownFlag])
    simpa [test, he] using h

private def decideIT (entryIT : BitVec 8) (isBranch : Bool) (it : BitVec 8) : Option Word32 :=
  let mask := it.toNat &&& 0xF
  if mask = 0 then some 0
  else if isBranch && mask != 8 then some 2
  else if it = entryIT then some 0 else none

private def step (entryIT : BitVec 8) (knownCond : Cond → Option Bool) (zero : Reg → Option Bool) (q : BranchFlow) : Op → Option BranchFlow
  | .setPc e => (Known.eval (knownReg q) q.pc knownFlag e).map fun pc => { q with pc }
  | .setReg none e =>
    (Known.eval (knownReg q) q.pc knownFlag e).map fun scratch => { q with scratch }
  | .guard c => if test zero q c = some true then some q else none
  | .opaque .advanceIT [] [] => some { q with it := NoCompiler.ISA.Armv7EM.Lowering.Flow.advance q.it }
  | .opaque (.setIT bits) [] [] => some { q with it := bits }
  | .opaque .itActive [none] [] =>
    some { q with scratch := if q.it.toNat &&& 0xF = 0 then 0 else 1 }
  | .opaque (.condValue cond) [none] [] =>
    (knownCond cond).map fun b => { q with scratch := if b then 1 else 0 }
  | .opaque (.itDecision branch) [none] [] =>
    (decideIT entryIT branch q.it).map fun scratch => { q with scratch }
  | _ => none

def transfer (entryIT : BitVec 8) (knownCond : Cond → Option Bool := fun _ => none)
    (zero : Reg → Option Bool := fun _ => none) :
    Transfer 32 Reg Opaque BranchFlow where
  step := step entryIT knownCond zero
  assume q c taken := if test zero q c = some (!taken) then none else some q

private theorem decision_sound {entryIT it : BitVec 8} {flags : Flags} {halted : Bool × Bool × Bool}
    (htaken : it = entryIT → (it.toNat &&& 0xF) != 0 →
      condHolds (BitVec.ofNat 4 (it.toNat >>> 4)) flags.n flags.z flags.c flags.v = true)
    {branch : Bool} {v : Word32} (h : decideIT entryIT branch it = some v) :
    (sem.opSem (.itDecision branch) [] flags (it, halted)).1 = [v] := by
  by_cases hz : it.toNat &&& 15 = 0
  · simpa [decideIT, sem, hz] using h
  by_cases hb : branch = true ∧ it.toNat &&& 15 ≠ 8
  · simpa [decideIT, sem, hz, hb] using h
  by_cases he : it = entryIT
  · subst entryIT
    simpa [decideIT, sem, hz, hb, htaken rfl (by simp [hz])] using h
  · simp [decideIT, hz, hb, he] at h

theorem sound (P : Perm32) (s : State) (entryIT : BitVec 8) (hit : s.itState = entryIT)
    (htaken : s.inITBlock = true → condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = true)
    (knownCond : Cond → Option Bool)
    (hknown : ∀ c b, knownCond c = some b → condHolds c s.flagN s.flagZ s.flagC s.flagV = b)
    (zero : Reg → Option Bool)
    (hz : ∀ q r b, zero r = some b → ((image s q).reg r == 0) = b) :
    Transfer.Sound (transfer entryIT knownCond zero) sem P (holds s) := by
  constructor
  · intro q q' op m hc hm
    unfold holds at hm
    subst m
    cases op <;> try simp [transfer, step] at hc
    case setPc e =>
      cases hv : Known.eval (knownReg q) q.pc knownFlag e <;> simp [transfer, step, hv] at hc
      subst q'
      have he := Known.eval_sound (s := image s q) (reg_sound s q) rfl (by simp [knownFlag]) hv
      refine ⟨_, [], ?_, rfl, by simp⟩
      change (Out.ok { image s q with pc := e.eval (image s q) }, []) = _
      rw [he]
      rfl
    case setReg r e =>
      cases r <;> simp [transfer, step] at hc
      cases hv : Known.eval (knownReg q) q.pc knownFlag e <;> simp [hv] at hc
      subst q'
      have he := Known.eval_sound (s := image s q) (reg_sound s q) rfl (by simp [knownFlag]) hv
      refine ⟨image s _, [], ?_, rfl, by simp⟩
      change (Out.ok ((image s q).setReg none (e.eval (image s q))), []) = _
      rw [he]
      simp [image, MState.setReg]
      funext r
      cases r <;> simp
    case guard c =>
      obtain ⟨hb, rfl⟩ := hc
      exact ⟨image s q, [], by simp [MOp.step, test_sound s q (hz q) hb], rfl, by simp⟩
    case «opaque» x ds srcs =>
      cases x
      case data operation => simp [transfer, step] at hc
      case wideMultiply signed accumulate => simp [transfer, step] at hc
      case wideHalfMultiply nTop mTop => simp [transfer, step] at hc
      case wideDualMultiply swap => simp [transfer, step] at hc
      case boundedData bound operation => simp [transfer, step] at hc
      case setExclusive on => simp [transfer, step] at hc
      case exclusiveStatus => simp [transfer, step] at hc
      case readPrimask => simp [transfer, step] at hc
      case setPrimask => simp [transfer, step] at hc
      case setPrimaskTo on => simp [transfer, step] at hc
      case condValue cond =>
        cases ds with
        | nil => simp [transfer, step] at hc
        | cons r rest =>
          cases r <;> cases rest <;> cases srcs <;> simp [transfer, step] at hc
          cases hv : knownCond cond <;> (try cases ‹Bool›) <;> simp [hv] at hc <;>
          subst q' <;>
          refine ⟨_, [], ?_, rfl, by simp⟩ <;>
          simp [MOp.step, sem, image, view, MState.setRegs, MState.setReg, hknown _ _ hv] <;>
          funext r <;> cases r <;> simp
      case itActive =>
        cases ds with
        | nil => simp [transfer, step] at hc
        | cons r rest =>
          cases r <;> cases rest <;> cases srcs <;> simp [transfer, step] at hc
          subst q'
          refine ⟨_, [], ?_, rfl, by simp⟩
          simp [MOp.step, sem, image, view, MState.setRegs, MState.setReg]
          funext r
          cases r <;> simp
      case setIT bits =>
        cases ds <;> cases srcs <;> simp [transfer, step] at hc
        subst q'
        exact ⟨_, [], rfl, rfl, by simp⟩
      case advanceIT =>
        cases ds <;> cases srcs <;> simp [transfer, step] at hc
        subst q'
        exact ⟨_, [], rfl, rfl, by simp⟩
      case itDecision branch =>
        cases ds with
        | nil => simp [transfer, step] at hc
        | cons r rest =>
          cases r <;> cases rest <;> cases srcs <;> simp [transfer, step] at hc
          cases hv : decideIT entryIT branch q.it <;> simp [hv] at hc
          subst q'
          have hcond : q.it = entryIT → (q.it.toNat &&& 0xF) != 0 →
              condHolds (BitVec.ofNat 4 (q.it.toNat >>> 4)) s.flagN s.flagZ s.flagC s.flagV = true := by
            intro he hn
            rw [← hit] at he
            rw [he] at hn ⊢
            have hh := htaken hn
            simpa [NoCompiler.ISA.Armv7EM.State.currentCond, show s.inITBlock = true from hn] using hh
          have hd : (sem.opSem (.itDecision branch) [] (image s q).flags (image s q).aux).1 = [_] :=
            decision_sound hcond hv
          refine ⟨image s _, [], ?_, rfl, by simp⟩
          simp only [MOp.step, List.map_nil, hd, MState.setRegs]
          simp [image, MState.setReg, sem]
          funext r
          cases r <;> simp
  · intro q c m h
    unfold holds at h
    subst m
    by_cases hc : test zero q c = some (!c.eval (image s q))
    · have he := test_sound s q (hz q) hc
      cases hb : c.eval (image s q) <;> simp [hb] at he
    · exact ⟨q, by simp [transfer, hc], rfl⟩

end BranchFlow

def checkFlow (i : Instr) (pc : Addr32) (it : BitVec 8)
    (knownCond : Cond → Option Bool) (zero : Reg → Option Bool) (post : Flow → Bool) : Bool :=
  let initial := NoCompiler.ISA.Armv7EM.Lowering.Flow.entry pc it
  (isa .base).checkTransfer i fun ops =>
    (NoCompiler.ISA.Armv7EM.Lowering.BranchFlow.transfer initial.it knownCond zero).check ops ⟨initial, 0⟩ (fun q => post q.toFlow)

theorem checkFlow_sound (prof : Profile) (P : Perm32) {s : State} {pc : Addr32} {it : BitVec 8}
    {i : Instr} {post : Flow → Bool} (hpc : s.pc = pc) (hit : s.itState = it)
    (hwf : !s.inITBlock → s.itState = 0#8)
    (htaken : s.inITBlock = true → condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = true)
    {knownCond : Cond → Option Bool}
    (hknown : ∀ c b, knownCond c = some b → condHolds c s.flagN s.flagZ s.flagC s.flagV = b)
    {zero : Reg → Option Bool}
    (hz : ∀ q r b, zero r = some b → ((BranchFlow.image s q).reg r == 0) = b)
    (hc : checkFlow i pc it knownCond zero post = true) :
    ∃ q, InstrOk prof P i s ∧
      exec prof i s = some { s with pc := q.pc, itState := q.it } ∧ post q = true := by
  let initial := NoCompiler.ISA.Armv7EM.Lowering.Flow.entry pc it
  have hsi : s.itState = initial.it := by
    simp only [initial, NoCompiler.ISA.Armv7EM.Lowering.Flow.entry]
    split
    · exact hit
    · rename_i hn
      apply hwf
      simp [NoCompiler.ISA.Armv7EM.State.inITBlock, hit] at hn ⊢
      exact hn
  have hsp : s.pc = initial.pc := hpc
  have hs : NoCompiler.ISA.Armv7EM.Lowering.BranchFlow.holds s ⟨initial, 0⟩ (view s) := by
    unfold NoCompiler.ISA.Armv7EM.Lowering.BranchFlow.holds BranchFlow.image
    change view s = (view { s with pc := initial.pc, itState := initial.it }).setReg none 0
    rw [← hsi, ← hsp]
    simp [view, MState.setReg]
    funext r
    cases r <;> simp
  have hc' : (isa prof).checkTransfer i
      (fun ops => (NoCompiler.ISA.Armv7EM.Lowering.BranchFlow.transfer initial.it knownCond zero).check ops ⟨initial, 0⟩
        (fun q => post q.toFlow)) = true := by
    by_cases hbase : NoCompiler.ISA.Armv7EM.Profile.base.allowsFeature i.feature = true
    · have hp : prof.allowsFeature i.feature = true := by
        cases hf : i.feature <;> simp [hf, NoCompiler.ISA.Armv7EM.Profile.base, NoCompiler.ISA.Armv7EM.Profile.allowsFeature] at hbase ⊢
      simpa [checkFlow, IsaLowering.checkTransfer, isa, lowerFor, initial, hbase, hp] using hc
    · simp [checkFlow, IsaLowering.checkTransfer, isa, lowerFor, hbase] at hc
  obtain ⟨s', q, hp, he, hs', hpost⟩ := Transfer.checkInstruction_sound (isa prof)
    (NoCompiler.ISA.Armv7EM.Lowering.BranchFlow.transfer initial.it knownCond zero)
    (NoCompiler.ISA.Armv7EM.Lowering.BranchFlow.sound P s initial.it hsi htaken knownCond hknown zero hz) hs hc'
  have heq := congrArg unview hs'
  have heq' : s' = { s with pc := q.pc, itState := q.it } := heq
  exact ⟨q.toFlow, hp, heq' ▸ he, hpost⟩

abbrev checkTaken (i : Instr) (pc : Addr32) (it : BitVec 8) (post : Flow → Bool) : Bool :=
  checkFlow i pc it (fun _ => none) (fun _ => none) post

theorem checkTaken_sound (prof : Profile) (P : Perm32) {s : State} {pc : Addr32} {it : BitVec 8}
    {i : Instr} {post : Flow → Bool} (hpc : s.pc = pc) (hit : s.itState = it)
    (hwf : !s.inITBlock → s.itState = 0#8)
    (htaken : s.inITBlock = true → condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = true)
    (hc : checkTaken i pc it post = true) :
    ∃ q, InstrOk prof P i s ∧
      exec prof i s = some { s with pc := q.pc, itState := q.it } ∧ post q = true :=
  checkFlow_sound prof P hpc hit hwf htaken (by simp) (by simp) hc

def checkConditional (cond : Cond) (imm : Int) (width : Nat) (pc : Addr32)
    (taken : Bool) (post : Flow → Bool) : Bool :=
  checkFlow (.bCond cond imm width) pc 0 (fun c => if c = cond then some taken else none) (fun _ => none) post

theorem checkConditional_sound (prof : Profile) (P : Perm32) {s : State} {pc : Addr32}
    {cond : Cond} {imm : Int} {width : Nat} {taken : Bool} {post : Flow → Bool}
    (hpc : s.pc = pc) (hit : s.itState = 0)
    (hcond : condHolds cond s.flagN s.flagZ s.flagC s.flagV = taken)
    (hc : checkConditional cond imm width pc taken post = true) :
    ∃ q, InstrOk prof P (.bCond cond imm width) s ∧
      exec prof (.bCond cond imm width) s = some { s with pc := q.pc, itState := q.it } ∧ post q = true := by
  apply checkFlow_sound prof P hpc hit (fun _ => hit) ?_ ?_ (by simp) hc
  · simp [NoCompiler.ISA.Armv7EM.State.inITBlock, hit]
  · intro c b hb
    split at hb
    · rename_i h
      cases hb
      simpa [h] using hcond
    · cases hb

private def zeroHint (rn : Reg4) (isZero : Bool) (r : Reg) : Option Bool :=
  if rn ≠ NoCompiler.ISA.Armv7EM.Reg4.pc ∧ r = some rn then some isZero else none

def checkCompareBranch (nz : Bool) (rn : Reg4) (imm : Nat) (pc : Addr32)
    (taken : Bool) (post : Flow → Bool) : Bool :=
  checkFlow (.cbz nz rn imm) pc 0 (fun _ => none) (zeroHint rn (if nz then !taken else taken)) post

theorem checkCompareBranch_sound (prof : Profile) (P : Perm32) {s : State} {pc : Addr32}
    {nz : Bool} {rn : Reg4} {imm : Nat} {taken : Bool} {post : Flow → Bool}
    (hpc : s.pc = pc) (hit : s.itState = 0)
    (hcnd : (if nz then !(s.reg rn == 0) else s.reg rn == 0) = taken)
    (hc : checkCompareBranch nz rn imm pc taken post = true) :
    ∃ q, InstrOk prof P (.cbz nz rn imm) s ∧
      exec prof (.cbz nz rn imm) s = some { s with pc := q.pc, itState := q.it } ∧ post q = true := by
  apply checkFlow_sound prof P hpc hit (fun _ => hit) ?_ (by simp) ?_ hc
  · simp [NoCompiler.ISA.Armv7EM.State.inITBlock, hit]
  · intro q r b hb
    unfold zeroHint at hb
    split at hb
    · rename_i hh
      obtain ⟨hn, rfl⟩ := hh
      cases hb
      cases nz <;> cases taken <;> simp [BranchFlow.image, MState.setReg, view, State.reg, hn] at hcnd ⊢ <;>
        exact hcnd
    · cases hb

abbrev checkBranch (imm : Int) (width : Nat) :=
  checkTaken (.b imm width)

namespace Flow

abbrev checkNop (width : Nat) := checkTaken (.nop width)

theorem checkNop_eq (width : Nat) (pc : Addr32) (it : BitVec 8) (post : Flow → Bool) :
    checkNop width pc it post =
      post ⟨pc + BitVec.ofNat 32 width, if (it.toNat &&& 0xF) != 0 then NoCompiler.ISA.Armv7EM.State.itAdvance it else 0#8⟩ := by
  change post ⟨pc + BitVec.ofNat 32 width, advance (entry pc it).it⟩ = _
  simp [entry, advance]
  split <;> simp_all

end Flow
end Lowering
end NoCompiler.ISA.Armv7EM
