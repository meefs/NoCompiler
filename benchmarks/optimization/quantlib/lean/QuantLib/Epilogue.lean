import QuantLib.ContextCode
import QuantLib.InstrLemmas

/-! The four C++ epilogues share the same stack reloads. Track the live general
registers backwards through them, and check the actual decoded words forwards. -/
namespace QuantLib.Epilogue
open NoCompiler NoCompiler.ISA.AArch64 Arm64 QuantLib.Steps QuantLib.Code

set_option genSizeOf false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

abbrev R := BitVec 5
set_option genCtorIdx false in
inductive Op where
  | add (n : BitVec 12)
  | load (x : R) (n : Word)
  | pair (x y : R) (n : Word)
  | pop (n : Word)
  | popD
  | result

def Op.instr : Op → Instr
  | .add n => .addSubImm .W64 .ADD .sp .sp n false
  | .load x n => .ldr .W64 .X64 false (.gpr x) (.Offset .sp n)
  | .pair x y n => .ldp .W64 false (.gpr x) (.gpr y) (.Offset .sp n)
  | .pop n => .ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp n)
  | .popD => .ldpSimd .D64 9 8 (.PostIndex .sp 112)
  | .result => .stp .W64 (.gpr 20) (.gpr 24) (.Offset (.gpr 21) 0)

def pairRegs (s : State) (x y : R) (a : Word) : State :=
  setR (setR s x (s.mem.read64 a)) y (s.mem.read64 (a + 8))

def Op.next (s : State) : Op → State
  | .add n => {s with sp := s.sp + n.zeroExtend 64}.advancePC
  | .load x n => (setR s x (s.mem.read64 (s.sp + n))).advancePC
  | .pair x y n => (pairRegs s x y (s.sp + n)).advancePC
  | .pop n => {pairRegs s 29 30 s.sp with sp := s.sp + n}.advancePC
  | .popD => {setD (setD s 9 (s.mem.read64 s.sp)) 8 (s.mem.read64 (s.sp + 8)) with
               sp := s.sp + 112}.advancePC
  | .result =>
    let a := s.regs.read 21#5
    (s.setMem ((s.mem.write64 a (s.regs.read 20)).write64 (a + 8) (s.regs.read 24))).advancePC

def Readable (Z : Word → Prop) (s : State) (a : Word) : Prop :=
  s.mem.canRead a 8 = true ∧ ∀ j < 8, ¬ Z (a + BitVec.ofNat 64 j)

def Op.safe (Z : Word → Prop) (s : State) : Op → Prop
  | .add _ => True
  | .load x n => x ≠ 31 ∧ s.spAligned = true ∧ Readable Z s (s.sp+n)
  | .pair x y n => x ≠ 31 ∧ y ≠ 31 ∧ s.spAligned = true ∧
    Readable Z s (s.sp+n) ∧ Readable Z s (s.sp+n+8)
  | .pop _ | .popD => s.spAligned = true ∧ Readable Z s s.sp ∧ Readable Z s (s.sp+8#64)
  | .result => s.mem.canWrite (s.regs.read 21#5) 8 = true ∧
               s.mem.canWrite (s.regs.read 21#5 + 8#64) 8 = true

theorem Op.effect {Z : Word → Prop} {s : State} {op : Op} (h : op.safe Z s) :
    NoCompiler.ISA.AArch64.exec op.instr s = op.next s := by
  cases op with
  | add n => exact exec_add_sp_imm s n
  | load x n => exact exec_ldr64_sp s h.1 n h.2.1 h.2.2.1
  | pair x y n => exact exec_ldp64_sp s h.1 h.2.1 n h.2.2.1 h.2.2.2.1.1 h.2.2.2.2.1
  | pop n => exact exec_ldp64_sp_post s (by decide) (by decide) n h.1 h.2.1.1 h.2.2.1
  | popD =>
    simp (config := { decide := true }) [Op.instr, Op.next, NoCompiler.ISA.AArch64.exec,
      execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      State.readReg64, Memory.readSimdSized, SimdMemSize.bytes, State.writeVReg128,
      State.writeReg64, h.1, h.2.1.1, h.2.2.1]
  | result =>
    simp (config := { decide := true }) [Op.instr, Op.next, NoCompiler.ISA.AArch64.exec,
      execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      State.readReg64, Memory.writeSized, MemWidth.bytes, h.1, h.2]

def decoded (c : Code) : List Op → Word → Prop
  | [], pc => instrAt c pc = some (.ret (.gpr 30#5))
  | op :: ops, pc => instrAt c pc = some op.instr ∧ decoded c ops (pc+4)

def finish : List Op → State → State
  | [], s => s
  | op :: ops, s => finish ops (op.next s)

def safe (Z : Word → Prop) (lr : Word) : List Op → State → Prop
  | [], s => s.pc ≠ lr
  | op :: ops, s => s.pc ≠ lr ∧ op.safe Z s ∧ safe Z lr ops (op.next s)

def whole (lr : Word) (s : State) := s.pc ≠ lr ∧ s.status = .Running

theorem run {Z : Word → Prop} {lr : Word} {c : Code} {ops : List Op} {s : State}
    (dec : decoded c ops s.pc) (load : c.LoadedA s.mem) (live : s.status = .Running)
    (ok : safe Z lr ops s) (ret : (finish ops s).regs.read 30#5 = lr) :
    Core.Run HwS (whole lr) s ((finish ops s).setPC lr) := by
  induction ops generalizing s with
  | nil =>
    change s.regs.read 30#5 = lr at ret
    have h := hwStep_of_fetch (s := s) live (fetchMem_of_instrAt load dec) (by intro h; cases h)
    rw [exec_ret, ret] at h
    exact .step ⟨ok, live⟩ h (.done fun p => p.1 rfl)
  | cons op ops ih =>
    have h := hwStep_of_fetch (s := s) live (fetchMem_of_instrAt load dec.1)
      (by cases op <;> intro h <;> cases h)
    rw [Op.effect ok.2.1] at h
    refine .step ⟨ok.1, live⟩ h (ih (s := op.next s) ?_ ?_ ?_ ok.2.2 ret)
    · have ep : (op.next s).pc = s.pc + 4 := by cases op <;> rfl
      rw [ep]; exact dec.2
    · have hs := ok.2.1
      cases op <;> try exact load
      exact loadedA_write64 (loadedA_write64 load hs.1) (canWrite_write64 hs.2)
    · cases op <;> exact live

def mult : List Op := [.pair 20#5 19#5 48, .pair 22#5 21#5 32, .load 23#5 16, .pop 64]
def nine : List Op := [.add 496, .pair 20#5 19#5 48, .pair 22#5 21#5 32, .pair 28#5 23#5 16, .pop 64]
def triple : List Op := [.add 512, .pair 20#5 19#5 80, .pair 22#5 21#5 64, .pair 24#5 23#5 48,
  .pair 26#5 25#5 32, .pair 28#5 27#5 16, .pop 96]
def solver : List Op := [.result, .add 496, .pair 20#5 19#5 96, .pair 22#5 21#5 80, .pair 24#5 23#5 64,
  .pair 26#5 25#5 48, .pair 28#5 27#5 32, .pair 29#5 30#5 16, .popD]

theorem mult_dec : decoded multReturn mult 0xa3afac := by repeat' constructor
theorem nine_dec : decoded nineReturn nine 0xa35be0 := by repeat' constructor
theorem triple_dec : decoded tripleReturn triple 0xa3b57c := by repeat' constructor
theorem solver_dec : decoded solverReturn solver 0xa3bd74 := by repeat' constructor

def need : List Op → R → Prop
  | [], j => 19 ≤ j.toNat ∧ j.toNat ≤ 30
  | .load x _ :: ops, j => j ≠ x ∧ need ops j
  | .pair x y _ :: ops, j => j ≠ x ∧ j ≠ y ∧ need ops j
  | .pop _ :: ops, j => j ≠ 29#5 ∧ j ≠ 30#5 ∧ need ops j
  | .result :: ops, j => j = 20#5 ∨ j = 21#5 ∨ j = 24#5 ∨ need ops j
  | _ :: ops, j => need ops j

def Same (Z : Word → Prop) (ops : List Op) (l r : State) :=
  l.sp = r.sp ∧ MemZ Z l.mem r.mem ∧ ∀ j, need ops j → l.regs.read j = r.regs.read j

private theorem pairSame {l r : State} {Z : Word → Prop} {a : Word} {x y j : R}
    (m : MemZ Z l.mem r.mem) (u : Readable Z l a) (v : Readable Z l (a+8))
    (old : j ≠ x → j ≠ y → l.regs.read j = r.regs.read j) :
    (pairRegs l x y a).regs.read j = (pairRegs r x y a).regs.read j := by
  simp only [pairRegs, setR, m.read64 u.2, m.read64 v.2]
  by_cases hy : j = y
  · subst j; simp
  rw [read_write_ne _ hy, read_write_ne _ hy]
  by_cases hx : j = x
  · subst j; simp
  rw [read_write_ne _ hx, read_write_ne _ hx, old hx hy]

theorem finish_same {Z : Word → Prop} {lr : Word} {ops : List Op} {l r : State}
    (ok : safe Z lr ops l) (ag : Same Z ops l r) :
    Same Z [] (finish ops l) (finish ops r) := by
  induction ops generalizing l r with
  | nil => exact ag
  | cons op ops ih =>
    apply ih ok.2.2
    obtain ⟨sp, m, reg⟩ := ag
    have h := ok.2.1
    cases op with
    | add n | popD => exact ⟨congrArg (· + _) sp, m, reg⟩
    | load x n =>
      refine ⟨sp, m, ?_⟩
      intro j hj
      simp only [Op.next, State.advancePC, ← sp, m.read64 h.2.2.2]
      by_cases hx : j = x
      · subst j; simp
      rw [read_write_ne _ hx, read_write_ne _ hx]
      exact reg j ⟨hx, hj⟩
    | pair x y n =>
      refine ⟨sp, m, ?_⟩
      intro j hj
      change (pairRegs l x y (l.sp+n)).regs.read j = (pairRegs r x y (r.sp+n)).regs.read j
      rw [← sp]
      exact pairSame m h.2.2.2.1 h.2.2.2.2 (fun a b => reg j ⟨a,b,hj⟩)
    | pop n =>
      refine ⟨congrArg (· + n) sp, m, ?_⟩
      intro j hj
      change (pairRegs l 29 30 l.sp).regs.read j = (pairRegs r 29 30 r.sp).regs.read j
      rw [← sp]
      exact pairSame m h.2.1 h.2.2 (fun a b => reg j ⟨a,b,hj⟩)
    | result =>
      refine ⟨sp, ?_, fun j hj => reg j (.inr (.inr (.inr hj)))⟩
      simp only [Op.next, State.advancePC, State.setMem, reg 20 (.inl rfl),
        reg 21#5 (.inr (.inl rfl)), reg 24 (.inr (.inr (.inl rfl)))]
      exact (m.write64 _ _).write64 _ _

theorem finish_live (ops : List Op) (s : State) :
    (finish ops s).status = s.status := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih => rw [finish, ih]; cases op <;> rfl

def Output (Z : Word → Prop) (lr : Word) (f g : State) :=
  f.pc = lr ∧ g.pc = lr ∧ f.status = .Running ∧ g.status = .Running ∧ Same Z [] f g

end QuantLib.Epilogue
