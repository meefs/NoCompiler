import NoCompiler.ISA.AArch64.Model.Spec
import NoCompiler.ISA.AArch64.Ext.Lemmas
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.SimdStep
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.SimdMem
import NoCompiler.Machine.Word64

/-
What an AArch64 `Exec` proof says about the machine (B-13; RISC-V's NoCompiler/Adequacy.lean).

The machine `NoCompiler.ISA.AArch64.HwStep svc` is upstream's step relation (`Arm64.Step`, in the upstream file
`Arm64/Trusted/ISA/Semantics.lean`, not vendored) for a program without hooks (`HwStepUp`):
fetch the word at pc from memory (4-byte aligned, executable, decodable: upstream's
`Program.fetchMem`), execute it with upstream's evaluator and a supervisor-call handler `svc`,
or halt when nothing can be fetched; and, where the word is an instruction of nocompiler's
extension layer (`fetchExt`, docs/implementation/isa.md), the extension's execution instead of
the halt. The decoded FCVTN/FCVTL binary32/binary64 forms use the local conversion evaluator.
It checks no permission of nocompiler's and knows no image.
The step is restated here so that upstream's Linux syscall model stays out of the trusted base;
the restatement is checked against upstream's (scripts/arm64/upstream-step/).

Given that memory holds the code image, executable (`Code.LoadedA`, the loader's job) and that
nothing `P` lets the program write overlaps the code (`Protected`, a hypothesis of every
`VerifiedImg*`), every machine execution from the starting state that has not yet left the
region `D`:

* `Exec.hw_safe`: can take a step, and every step it can take is a step `NoCompiler.ISA.AArch64.Step c P`
  allows: an instruction of the profile, its accesses in `P`, no fault, no halt;
* `Exec.hw_final`: satisfies the postcondition when it leaves `D`;
* `Exec.hw_terminates`: cannot stay in `D` forever;

for every supervisor-call handler `svc` that keeps to the system-call contract (`HandlerOk`:
where a call the contract admits is made, the handler's result is one it allows).
`VerifiedImg.hw` instantiates them for a function specification.

Proved once, here, for every program. Not part of the trusted base: the definitions a reader
checks are `HwStep`, `fetchMem` and `Code.LoadedA`, and they mirror upstream's.
-/
namespace NoCompiler.ISA.AArch64
open NoCompiler.ISA.AArch64.Typed
open Arm64

-- BEGIN upstream-step (scripts/arm64/upstream-step/check.sh proves these equal to upstream's)
/-- The instruction the machine fetches at `pc`: the little-endian word in memory, when `pc`
    is 4-byte aligned and its 4 bytes are executable (upstream's `Program.fetchMem`, no hooks). -/
def fetchMem (m : Arm64.Memory) (pc : Word) : Option Arm64.Instr :=
  if pc.toNat % 4 ≠ 0 then none
  else if !m.canExec pc 4 then none
  else Arm64.decode (m.read32 pc)

/-- The machine (upstream's `Arm64.Step` without hooks): with the status `Running`, execute the
    fetched instruction (a fault sets the status), or halt when nothing can be fetched. -/
inductive HwStepUp (svc : Arm64.State → Arm64.State) : Arm64.State → Arm64.State → Prop
  | exec {s : Arm64.State} {i : Arm64.Instr} :
      s.status = .Running → fetchMem s.mem s.pc = some i →
      HwStepUp svc s (Arm64.execInstWithSvc svc i s)
  | halt {s : Arm64.State} :
      s.status = .Running → fetchMem s.mem s.pc = none →
      HwStepUp svc s { s with status := .Halted }
-- END upstream-step

/-- The extension instruction the machine fetches at `pc`: as `fetchMem`, for a word upstream
    does not decode and the extension layer does (`decodeAll`). -/
def fetchExt (m : Arm64.Memory) (pc : Word) : Option NoCompiler.ISA.AArch64.Ext.Instr :=
  if pc.toNat % 4 ≠ 0 then none
  else if !m.canExec pc 4 then none
  else match decodeAll (m.read32 pc) with
    | some (.inr i) => some i
    | _ => none

/-- Execute a decoded instruction, supplying a handler for SVC #0. -/
def execHardware (svc : Arm64.State → Arm64.State) (i : Arm64.Instr)
    (s : Arm64.State) : Arm64.State :=
  match i with
  | .system false 0#16 => svc s
  | _ => exec i s

/-- The machine with the extension layer (docs/implementation/isa.md). -/
inductive HwStep (svc : Arm64.State → Arm64.State) : Arm64.State → Arm64.State → Prop
  | decoded {s : Arm64.State} {i : Arm64.Instr} :
      s.status = .Running → fetchMem s.mem s.pc = some i → HwStep svc s (execHardware svc i s)
  | halt {s : Arm64.State} :
      s.status = .Running → fetchMem s.mem s.pc = none → fetchExt s.mem s.pc = none →
      HwStep svc s { s with status := .Halted }
  | ext {s : Arm64.State} {i : NoCompiler.ISA.AArch64.Ext.Instr} :
      s.status = .Running → fetchExt s.mem s.pc = some i → HwStep svc s (NoCompiler.ISA.AArch64.Ext.exec i s)

/-- Memory holds the image (`Code`, the `.text` words), executable, from a 4-byte aligned base:
    what the loader establishes before the first instruction runs. -/
def _root_.NoCompiler.Code.LoadedA (c : Code) (m : Arm64.Memory) : Prop :=
  aligned c.base 4 ∧ ∀ pc w, c.fetch pc = some w → m.read32 pc = w ∧ m.canExec pc 4 = true

/-- A machine execution from `s` to `t` whose every state before `t` is in `D`. -/
inductive HwRun (svc : Arm64.State → Arm64.State) (D : Dom) : Arm64.State → Arm64.State → Prop
  | refl {s : Arm64.State} : HwRun svc D s s
  | step {s s₁ t : Arm64.State} : InD D s → HwStep svc s s₁ → HwRun svc D s₁ t → HwRun svc D s t

namespace Adequacy

/-! ## Instructions of the profile -/

@[simp] theorem mem_writeReg64 (s : Arm64.State) (r v) : (s.writeReg64 r v).mem = s.mem := rfl
@[simp] theorem mem_writeReg32 (s : Arm64.State) (r v) : (s.writeReg32 r v).mem = s.mem := rfl
@[simp] theorem mem_writeReg (s : Arm64.State) (w r v) : (s.writeReg w r v).mem = s.mem := rfl
@[simp] theorem mem_advancePC (s : Arm64.State) : s.advancePC.mem = s.mem := rfl
@[simp] theorem mem_setPC (s : Arm64.State) (p) : (s.setPC p).mem = s.mem := rfl
@[simp] theorem mem_setPState (s : Arm64.State) (p) : (s.setPState p).mem = s.mem := rfl
@[simp] theorem mem_setStatus (s : Arm64.State) (p) : (s.setStatus p).mem = s.mem := rfl
@[simp] theorem mem_writeVReg128 (s : Arm64.State) (v x) : (s.writeVReg128 v x).mem = s.mem := rfl
@[simp] theorem mem_setMem (s : Arm64.State) (m) : (s.setMem m).mem = m := rfl

theorem access_lane (isLoad q post : Bool) (rm : BitVec 5) (opcode : BitVec 3) (sBit : Bool)
    (size : BitVec 2) (rn : Arm64.Reg) (vt : BitVec 5) (s : Arm64.State) :
    access (.simdLdSt1Single isLoad q post rm opcode sBit size rn vt) s =
      if isLoad then .rd (s.readReg64 rn) (laneBytes opcode size) else .none := by
  cases isLoad <;> rfl

theorem access_interleaved (isLoad q : Bool) (size : BitVec 2) (n : Nat) (rn : Arm64.Reg)
    (post : Bool) (rm vt : BitVec 5) (s : Arm64.State) :
    access (.simdLdStMulti isLoad q size n rn post rm vt) s =
      if (size == 3#2 && !q) || !(n == 2 || n == 3 || n == 4) then .none
      else if isLoad then .rd (s.readReg64 rn) (n * (SimdMemSize.ofQ q).bytes)
      else .wr (s.readReg64 rn) (n * (SimdMemSize.ofQ q).bytes) := rfl

set_option maxHeartbeats 4000000 in
/-- The supervisor-call handler matters only to SVC, which is outside the profile. -/
theorem exec_svc {i : Arm64.Instr} {s : Arm64.State} (h : access i s ≠ .none) (svc : Arm64.State → Arm64.State) :
    execHardware svc i s = exec i s := by
  cases i
  all_goals first | (exact absurd rfl h) | rfl

set_option maxHeartbeats 4000000 in
/-- An instruction that accesses no memory, or only reads it, leaves the memory as it was. (The
    case split over upstream's `Instr` needs more than the default heartbeats.) -/
theorem exec_mem_pure {i : Arm64.Instr} {s : Arm64.State} (h : access i s = .pure) : (exec i s).mem = s.mem := by
  cases i
  all_goals first | (cases h; done) | (rw [access_ld1] at h; split at h <;> cases h) | skip
  case simdLdSt1Single isLoad q post rm opcode sBit size rn vt =>
    rw [access_lane] at h; split at h <;> cases h
  case simdLdStMulti =>
    rw [access_interleaved] at h
    split at h
    · cases h
    · split at h <;> cases h
  all_goals first
    | exact threeSame_mem _ _ _ _ _ _ _ _ | exact twoReg_mem _ _ _ _ _ _ _ | exact across_mem _ _ _ _ _ _ _
    | exact permute_mem _ _ _ _ _ _ _ | exact ext_mem _ _ _ _ _ _ | exact tbl_mem _ _ _ _ _ _ _
    | exact addp_mem _ _ _ | exact faddp_mem _ _ _ _ | exact fpElem_mem _ _ _ _ _ _ _ _ | exact dupS_mem _ _ _ _ | exact pmull_mem _ _ _ _ _ _
    | exact threeDiff_mem _ _ _ _ _ _ _ _ | exact fp1_mem _ _ _ _ _ | exact fp2_mem _ _ _ _ _ _
    | exact fpImm_mem _ _ _ _ | exact fpSel_mem _ _ _ _ _ _ | exact fp3_mem _ _ _ _ _ _ _ _
    | exact fcmp_mem _ _ _ _ _ _ | exact fccmp_mem _ _ _ _ _ _ _ | exact fmov_mem _ _ _ _ _ _ _
    | exact fcvt_mem _ _ _ _ _ _ _ _ | exact insDup_mem _ _ _ _ _ _ _ | exact immShift_mem _ _ _ _ _ _ _ _
    | skip
  all_goals simp [exec, execInstWithSvc]
  all_goals repeat' (first | (simp; done) | split)

set_option maxHeartbeats 4000000 in
theorem exec_mem_rd {i : Arm64.Instr} {s : Arm64.State} {a : Word} {n : Nat} (h : access i s = .rd a n) :
    (exec i s).mem = s.mem := by
  cases i
  all_goals first | (cases h; done) | (rw [access_immShift] at h; split at h <;> cases h) | skip
  case simdLdSt1Single isLoad q post rm opcode sBit size rn vt =>
    rw [access_lane] at h
    cases isLoad
    · simp at h
    simp [exec, execInstWithSvc]
    repeat' (first | (simp; done) | split)
  case simdLdSt1Multi isLoad q size n rn post rm vt =>
    rw [access_ld1] at h
    cases isLoad
    · simp at h
    by_cases hb : checkRegSPAligned s rn = true
    · by_cases hr : s.mem.canRead (s.readReg64 rn) (n * (SimdMemSize.ofQ q).bytes) = true
      · rw [exec_ld1_eq hb hr]; unfold ld1Fin
        split <;> simp only [mem_advancePC, mem_writeReg64, simdLoadRegs_mem]
      · simp [exec, execInstWithSvc, hb, hr]
    · simp [exec, execInstWithSvc, hb]
  case simdLdStMulti isLoad q size n rn post rm vt =>
    rw [access_interleaved] at h
    split at h
    · cases h
    · rename_i valid
      cases isLoad
      · simp at h
      · rw [show exec (.simdLdStMulti true q size n rn post rm vt) s =
            execInstWithSvc noSyscalls (.simdLdStMulti true q size n rn post rm vt) s by rfl]
        simp only [execInstWithSvc, valid, ↓reduceIte]
        repeat' (first | (simp; done) | split)
  all_goals simp [exec, execInstWithSvc]
  all_goals repeat' (first | (simp; done) | split)

theorem memMono_write8 (m : Arm64.Memory) (b : Word) (v : BitVec 8) :
    (∀ a, (m.write8 b v).perm a = m.perm a) := by
  intro a
  unfold Arm64.Memory.perm Arm64.Memory.write8
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, Arm64.Memory.rawPerm]
    cases hc : m.cells a with
    | none => rfl
    | some p =>
      obtain ⟨po, x⟩ := p
      cases po <;> simp [Arm64.Perm.rwx]
  · simp [hab]

theorem perm_writeSized (m : Arm64.Memory) (sz : Arm64.MemWidth) (ea v : Word) (a : Word) :
    (m.writeSized sz ea v).perm a = m.perm a := by
  cases sz <;> simp only [Arm64.Memory.writeSized, Arm64.Memory.write16, Arm64.Memory.write32, Arm64.Memory.write64,
    memMono_write8]

theorem read8_write8 (m : Arm64.Memory) (a b : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 b = if b = a then v else m.read8 b := by
  unfold Arm64.Memory.read8 Arm64.Memory.write8
  by_cases h : b = a <;> simp [h]

theorem read8_writeSized (m : Arm64.Memory) (sz : Arm64.MemWidth) (ea v b : Word)
    (h : ∀ j < sz.bytes, b ≠ ea + BitVec.ofNat 64 j) : (m.writeSized sz ea v).read8 b = m.read8 b := by
  have h0 := h 0 (by cases sz <;> decide)
  cases sz
  · simp [Arm64.Memory.writeSized, read8_write8, show b ≠ ea by simpa using h0]
  · have h1 := h 1 (by decide)
    simp only [Arm64.Memory.writeSized, Arm64.Memory.write16, read8_write8]
    simp_all
  · have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
    simp only [Arm64.Memory.writeSized, Arm64.Memory.write32, read8_write8]
    simp_all
  · have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
    have h4 := h 4 (by decide); have h5 := h 5 (by decide); have h6 := h 6 (by decide)
    have h7 := h 7 (by decide)
    simp only [Arm64.Memory.writeSized, Arm64.Memory.write64, read8_write8]
    simp_all

set_option maxHeartbeats 4000000 in
/-- What a store does to the memory: one or two sized writes inside its access. -/
theorem exec_mem_wr {i : Arm64.Instr} {s : Arm64.State} {a : Word} {n : Nat} (h : access i s = .wr a n) :
    (exec i s).mem = s.mem ∨
    (∃ sz v, sz.bytes ≤ n ∧ (exec i s).mem = s.mem.writeSized sz a v) ∨
    (∃ sz v₁ v₂, 2 * sz.bytes ≤ n ∧
      (exec i s).mem = (s.mem.writeSized sz a v₁).writeSized sz (a + BitVec.ofNat 64 sz.bytes) v₂) ∨
    -- SIMD stores: any writes inside the access
    ((∀ x, (∀ j < n, x ≠ a + BitVec.ofNat 64 j) → (exec i s).mem.read8 x = s.mem.read8 x) ∧
      MemMono s.mem (exec i s).mem) := by
  cases i
  all_goals first | (cases h; done) | (rw [access_immShift] at h; split at h <;> cases h) | skip
  case simdLdSt1Single isLoad q post rm opcode sBit size rn vt =>
    rw [access_lane] at h; split at h <;> cases h
  case simdLdSt1Multi isLoad q size n rn post rm vt =>
    rw [access_ld1] at h
    cases isLoad
    rotate_left; · simp at h
    simp only [Bool.false_eq_true, ↓reduceIte, Access.wr.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    by_cases hb : checkRegSPAligned s rn = true
    · by_cases hw : s.mem.canWrite (s.readReg64 rn) (n * (SimdMemSize.ofQ q).bytes) = true
      · rw [exec_st1_eq hb hw]
        refine .inr (.inr (.inr ⟨fun x hx => ?_, ?_⟩))
        · unfold ld1Fin
          split <;> simp only [mem_advancePC, mem_writeReg64, mem_setMem] <;>
            exact simdStoreRegs_out _ _ _ _ _ _ x hx
        · unfold ld1Fin
          split <;> simp only [mem_advancePC, mem_writeReg64, mem_setMem] <;>
            exact simdStoreRegs_mono _ _ _ _ _ _
      · left; simp [exec, execInstWithSvc, hb, hw]
    · left; simp [exec, execInstWithSvc, hb]
  case simdLdStMulti isLoad q size n rn post rm vt =>
    rw [access_interleaved] at h
    split at h
    · cases h
    · rename_i valid
      cases isLoad
      · simp only [Bool.false_eq_true, ↓reduceIte, Access.wr.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [exec, execInstWithSvc, if_neg valid]
        by_cases ha : checkRegSPAligned s rn = true
        · by_cases hw : s.mem.canWrite (s.readReg64 rn) (n * (SimdMemSize.ofQ q).bytes) = true
          · refine .inr (.inr (.inr ⟨fun x hx => ?_, ?_⟩))
            · cases post <;> simpa [ha, hw] using
                (simdStoreRegs_out (SimdMemSize.ofQ q)
                  (simdInterleaveChunk q size n vt s.readVReg128) n vt (s.readReg64 rn) s.mem x hx)
            · cases post <;> simpa [ha, hw] using
                (simdStoreRegs_mono (SimdMemSize.ofQ q)
                  (simdInterleaveChunk q size n vt s.readVReg128) n vt (s.readReg64 rn) s.mem)
          · left; simp [ha, hw]
        · left; simp [ha]
      · simp at h
  case strSimd sz vt addr =>
    cases h
    by_cases hb : checkAddrSPAligned s addr = true
    · by_cases hw : s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true
      · rw [exec_strSimd_eq hb hw]
        refine .inr (.inr (.inr ⟨fun x hx => ?_, ?_⟩))
        · simp only [State.advancePC, wbState_mem, State.setMem]
          exact writeSimd_out _ _ _ _ x hx
        · simp only [State.advancePC, wbState_mem, State.setMem]
          exact writeSimd_mono _ _ _ _
      · left; simp [exec, execInstWithSvc, hb, hw]
    · left; simp [exec, execInstWithSvc, hb]
  case stpSimd sz vt1 vt2 addr =>
    cases h
    by_cases hb : checkAddrSPAligned s addr = true
    · by_cases hw : s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true ∧
          s.mem.canWrite ((evalAddrMode s addr).1 + simdStep sz) sz.bytes = true
      · rw [exec_stpSimd_eq hb hw.1 hw.2]
        refine .inr (.inr (.inr ⟨fun x hx => ?_, ?_⟩))
        · simp only [State.advancePC, wbState_mem, mem_setMem]
          simp only [ea] at hx
          rw [writeSimd_out (sz := sz) _ ((evalAddrMode s addr).1 + simdStep sz) _ x
              (fun j hj e => hx (sz.bytes + j) (by omega) (by rw [e, simdStep_eq, pair_shift])),
            writeSimd_out (sz := sz) _ (evalAddrMode s addr).1 _ x (fun j hj => hx j (by omega))]
        · simp only [State.advancePC, wbState_mem, State.setMem]
          exact (writeSimd_mono _ _ _ _).trans (writeSimd_mono _ _ _ _)
      · left
        have hf : s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = false ∨
            s.mem.canWrite ((evalAddrMode s addr).1 + simdStep sz) sz.bytes = false := by
          cases h1 : s.mem.canWrite (evalAddrMode s addr).1 sz.bytes <;>
            cases h2 : s.mem.canWrite ((evalAddrMode s addr).1 + simdStep sz) sz.bytes <;> simp_all
        cases sz <;> simp only [simdStep, SimdMemSize.bytes] at hf <;> simp [exec, execInstWithSvc, hb, hf]
    · left; simp [exec, execInstWithSvc, hb]
  · -- str
    rename_i sz rt addr
    cases h
    simp only [exec, execInstWithSvc, execStr, ea]
    split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · refine .inr (.inl ⟨sz, s.readReg64 rt, Nat.le_refl _, ?_⟩)
        split <;> rfl
  · -- stp
    rename_i w rt1 rt2 addr
    cases h
    cases w
    all_goals simp only [exec, execInstWithSvc, execStp, ea]
    · split
      · exact .inl rfl
      · split
        · exact .inl rfl
        · refine .inr (.inr (.inl ⟨.W32, s.readReg64 rt1, s.readReg64 rt2, Nat.le_refl _, ?_⟩))
          split <;> rfl
    · split
      · exact .inl rfl
      · split
        · exact .inl rfl
        · refine .inr (.inr (.inl ⟨.X64, s.readReg64 rt1, s.readReg64 rt2, Nat.le_refl _, ?_⟩))
          split <;> rfl

/-- The machine's supervisor-call handler keeps to the contract the proofs assume (`sysEnv`,
    Env.lean): for a call the contract admits, its result is one the contract allows. What a
    result says of the machine holds for such handlers; Linux's is assumed to be one
    (docs/trust.md). -/
def HandlerOk (svc : Arm64.State → Arm64.State) : Prop :=
  ∀ s, (∃ c ∈ sysEnv.calls, xr s 8 = c.num) → sysEnv.step s (svc s)

theorem execHardware_svc (svc : Arm64.State → Arm64.State) (s : Arm64.State) :
    execHardware svc (.system false 0#16) s = svc s := rfl

/-- What `svc` may change: the bytes of a buffer it writes (writable under `P`), and nothing of
    the permissions. -/
theorem svc_frame {P : NoCompiler.Perm} {s s' : Arm64.State} (hok : sysEnv.Ok P s)
    (hst : sysEnv.step s s') :
    (∀ x, ¬ P.writable x → s'.mem.read8 x = s.mem.read8 x) ∧ (∀ x, s'.mem.perm x = s.mem.perm x) := by
  obtain ⟨c, hc, hn, hcok⟩ := hok
  obtain ⟨c', hc', hn', hal⟩ := sysEnv.sound s s' hst
  have hcc : c' = c := by
    have := sysEnv.nodup
    exact nodup_map_inj this hc' hc (hn'.symm.trans hn)
  subst hcc
  unfold NoCompiler.ISA.AArch64.SysCall.Allowed at hal
  split at hal
  · subst hal; exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  · obtain ⟨-, -, -, -, -, -, hm, hp, -⟩ := hal
    refine ⟨fun x hx => hm x fun ⟨hw, hb⟩ => hx ?_, hp⟩
    have := hcok x hb
    rw [if_pos hw] at this
    exact this

/-- A step changes no byte `P` does not let it write, and no byte's permission. -/
theorem step_frame {c : Code} {P : NoCompiler.Perm} {s s' : Arm64.State} (h : NoCompiler.ISA.AArch64.Step c P s s') :
    (∀ x, ¬ P.writable x → s'.mem.read8 x = s.mem.read8 x) ∧ (∀ x, s'.mem.perm x = s.mem.perm x) := by
  cases h with
  | exec _ _ hok _ =>
    rename_i i _
    unfold InstrOk at hok
    split at hok
    · exact hok.elim
    · rename_i hp; rw [exec_mem_pure hp]; exact ⟨fun _ _ => rfl, fun _ => rfl⟩
    · rename_i hp; rw [exec_mem_rd hp]; exact ⟨fun _ _ => rfl, fun _ => rfl⟩
    · rename_i a n hp
      rcases exec_mem_wr hp with he | ⟨sz, v, hn, he⟩ | ⟨sz, v₁, v₂, hn, he⟩ | ⟨hout, hmono⟩
      rotate_right
      · exact ⟨fun x hx => hout x (fun j hj e => hx (e ▸ hok j hj)), hmono.1⟩
      all_goals rw [he]
      · exact ⟨fun _ _ => rfl, fun _ => rfl⟩
      · refine ⟨fun x hx => read8_writeSized _ _ _ _ _ fun j hj e => hx ?_,
          fun x => perm_writeSized _ _ _ _ _⟩
        rw [e]; exact hok j (by omega)
      · refine ⟨fun x hx => ?_, fun x => by rw [perm_writeSized, perm_writeSized]⟩
        have hsz : sz.bytes ≤ 8 := by cases sz <;> decide
        rw [read8_writeSized _ _ _ _ _ fun j hj e => hx ?_,
          read8_writeSized _ _ _ _ _ fun j hj e => hx ?_]
        · rw [e]; exact hok j (by omega)
        · rw [e, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact hok (sz.bytes + j) (by omega)
  | ext _ _ _ _ =>
    rw [(Ext.exec_fields _ _).1]; exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | svc _ _ hok hst => exact svc_frame hok hst

/-! ## The machine and the step relation -/

theorem canExec_congr {m m' : Arm64.Memory} (h : ∀ x, m'.perm x = m.perm x) (a : Word) (n : Nat) :
    m'.canExec a n = m.canExec a n := by
  unfold Arm64.Memory.canExec
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Arm64.Memory.allPerm, h, ih]

theorem fetch_aligned {c : Code} (hb : aligned c.base 4) {pc : Word} {w : BitVec 32}
    (h : c.fetch pc = some w) : pc.toNat % 4 = 0 := by
  unfold Code.fetch at h
  dsimp only at h
  split at h
  · rename_i hal
    unfold aligned at hb
    have e : pc = (pc - c.base) + c.base := by bv_omega
    rw [e, BitVec.toNat_add]; omega
  · cases h

/-- With the image loaded, the machine fetches what the image says. -/
theorem fetchMem_eq {c : Code} {m : Arm64.Memory} (hl : c.LoadedA m) {pc : Word} {w : BitVec 32}
    (h : c.fetch pc = some w) : fetchMem m pc = Arm64.decode w := by
  obtain ⟨hr, hx⟩ := hl.2 pc w h
  unfold fetchMem
  rw [ite_eq_right_iff.2 (fun e => absurd (fetch_aligned hl.1 h) e), hx, hr]
  rfl

/-- With the image loaded, the machine's extension fetch is the image's. -/
theorem fetchExt_eq {c : Code} {m : Arm64.Memory} (hl : c.LoadedA m) {pc : Word} {w : BitVec 32}
    (h : c.fetch pc = some w) :
    fetchExt m pc = match decodeAll w with | some (.inr i) => some i | _ => none := by
  obtain ⟨hr, hx⟩ := hl.2 pc w h
  unfold fetchExt
  rw [ite_eq_right_iff.2 (fun e => absurd (fetch_aligned hl.1 h) e), hx, hr]
  rfl

theorem extAt_fetch {c : Code} {pc : Word} {i : NoCompiler.ISA.AArch64.Ext.Instr} (h : extAt c pc = some i) :
    ∃ w, c.fetch pc = some w ∧ (match decodeAll w with | some (.inr i) => some i | _ => none) = some i := by
  unfold extAt at h
  cases hf : c.fetch pc with
  | none => rw [hf] at h; cases h
  | some w => rw [hf] at h; exact ⟨w, rfl, h⟩

theorem decodeAll_up {w : BitVec 32} {i : Arm64.Instr} (h : Arm64.decode w = some i) :
    (match decodeAll w with | some (.inr i) => some i | _ => none) = (none : Option NoCompiler.ISA.AArch64.Ext.Instr) := by
  simp only [decodeAll, h]

theorem decode_none_of_ext {w : BitVec 32} {i : NoCompiler.ISA.AArch64.Ext.Instr}
    (h : (match decodeAll w with | some (.inr i) => some i | _ => none) = some i) :
    Arm64.decode w = none := by
  cases hd : Arm64.decode w with
  | none => rfl
  | some j => rw [decodeAll_up hd] at h; cases h

theorem instrAt_fetch {c : Code} {pc : Word} {i : Arm64.Instr} (h : instrAt c pc = some i) :
    ∃ w, c.fetch pc = some w ∧ Arm64.decode w = some i := by
  unfold instrAt at h
  cases hf : c.fetch pc with
  | none => rw [hf] at h; cases h
  | some w => rw [hf] at h; exact ⟨w, rfl, h⟩

/-- A machine step from a state where `P` allows a step is that `P`-step. -/
theorem hwStep_toStep {c : Code} {P : NoCompiler.Perm} {svc : Arm64.State → Arm64.State} {s s₁ s' : Arm64.State}
    (hsvc : HandlerOk svc) (hl : c.LoadedA s.mem) (hP : NoCompiler.ISA.AArch64.Step c P s s₁) (h : HwStep svc s s') :
    NoCompiler.ISA.AArch64.Step c P s s' := by
  cases hP with
  | exec hr hi hok hx =>
    rename_i i
    obtain ⟨w, hfw, hdw⟩ := instrAt_fetch hi
    have hm := fetchMem_eq hl hfw
    cases h with
    | decoded _ hf =>
      rw [hm, hdw] at hf; cases hf
      have hne : access i s ≠ .none := by
        intro e; unfold InstrOk at hok; rw [e] at hok; exact hok
      rw [exec_svc hne]; exact .exec hr hi hok hx
    | halt _ hf _ => rw [hm, hdw] at hf; cases hf
    | ext _ hf => rw [fetchExt_eq hl hfw, decodeAll_up hdw] at hf; cases hf
  | ext hr hi hok hx =>
    obtain ⟨w, hfw, hdw⟩ := extAt_fetch hi
    cases h with
    | decoded _ hf => rw [fetchMem_eq hl hfw, decode_none_of_ext hdw] at hf; cases hf
    | halt _ _ hf => rw [fetchExt_eq hl hfw, hdw] at hf; cases hf
    | ext _ hf => rw [fetchExt_eq hl hfw, hdw] at hf; cases hf; exact .ext hr hi hok hx
  | svc hr hi hok _ =>
    obtain ⟨w, hfw, hdw⟩ := instrAt_fetch hi
    have hm := fetchMem_eq hl hfw
    cases h with
    | decoded _ hf =>
      rw [hm, hdw] at hf; cases hf
      rw [execHardware_svc]
      exact .svc hr hi hok (hsvc s (by obtain ⟨c, hc, hn, -⟩ := hok; exact ⟨c, hc, hn⟩))
    | halt _ hf _ => rw [hm, hdw] at hf; cases hf
    | ext _ hf => rw [fetchExt_eq hl hfw, decodeAll_up hdw] at hf; cases hf

/-- Where a `P`-step exists, the machine can step, under every supervisor-call handler. -/
theorem step_toHw {c : Code} {P : NoCompiler.Perm} (svc : Arm64.State → Arm64.State) {s s' : Arm64.State}
    (hl : c.LoadedA s.mem) (h : NoCompiler.ISA.AArch64.Step c P s s') : ∃ t, HwStep svc s t := by
  cases h with
  | exec hr hi _ _ =>
    obtain ⟨w, hfw, hdw⟩ := instrAt_fetch hi
    exact ⟨_, .decoded hr (by rw [fetchMem_eq hl hfw, hdw])⟩
  | ext hr hi _ _ =>
    obtain ⟨w, hfw, hdw⟩ := extAt_fetch hi
    exact ⟨_, .ext hr (by rw [fetchExt_eq hl hfw, hdw])⟩
  | svc hr hi _ _ =>
    obtain ⟨w, hfw, hdw⟩ := instrAt_fetch hi
    exact ⟨_, .decoded hr (by rw [fetchMem_eq hl hfw, hdw])⟩

/-- A `P`-step keeps the image loaded: it writes no code byte (`Protected`) and changes no
    permission. -/
theorem step_loaded {c : Code} {P : NoCompiler.Perm} {s s' : Arm64.State} (h : NoCompiler.ISA.AArch64.Step c P s s')
    (hp : Protected c P) (hl : c.LoadedA s.mem) : c.LoadedA s'.mem := by
  obtain ⟨hrd, hpm⟩ := step_frame h
  refine ⟨hl.1, fun pc w hf => ?_⟩
  obtain ⟨hr, hx⟩ := hl.2 pc w hf
  refine ⟨?_, by rw [canExec_congr hpm]; exact hx⟩
  rw [← hr]
  unfold Arm64.Memory.read32
  have hb := Code.fetch_mem hf
  have k : ∀ k, k < 4 → s'.mem.read8 (pc + BitVec.ofNat 64 k) = s.mem.read8 (pc + BitVec.ofNat 64 k) :=
    fun k hk => hrd _ fun hw => hp _ hw (hb k hk)
  have := k 0 (by decide); have := k 1 (by decide); have := k 2 (by decide); have := k 3 (by decide)
  simp_all

end Adequacy

open Adequacy

section
variable {c : Code} {P : NoCompiler.Perm} {D : Dom} {Q : Arm64.State → Prop} {svc : Arm64.State → Arm64.State}
  (hsvc : HandlerOk svc)
include hsvc

/-- Every state a machine execution reaches inside `D` still satisfies `Exec`. -/
theorem Exec.hw_run {s t : Arm64.State} (h : NoCompiler.ISA.AArch64.Exec c P D Q s) (hl : c.LoadedA s.mem)
    (hp : Protected c P) (hr : HwRun svc D s t) : NoCompiler.ISA.AArch64.Exec c P D Q t ∧ c.LoadedA t.mem := by
  induction hr with
  | refl => exact ⟨h, hl⟩
  | step hd hs _ ih =>
    cases h with
    | done hq => exact absurd hd hq.1
    | step _ hex hall =>
      obtain ⟨s₁, h₁⟩ := hex
      have hstep := hwStep_toStep hsvc hl h₁ hs
      exact ih (hall _ hstep) (step_loaded hstep hp hl)

/-- No fault and memory safety: inside `D`, the machine can always step, and every step it can
    take is one `NoCompiler.ISA.AArch64.Step c P` allows (so the instruction is of the profile, its accesses are in
    `P`, and it neither faults nor halts). -/
theorem Exec.hw_safe {s t : Arm64.State} (h : NoCompiler.ISA.AArch64.Exec c P D Q s) (hl : c.LoadedA s.mem)
    (hp : Protected c P) (hr : HwRun svc D s t) (hd : InD D t) :
    (∃ t', HwStep svc t t') ∧ ∀ t', HwStep svc t t' → NoCompiler.ISA.AArch64.Step c P t t' := by
  obtain ⟨ht, hlt⟩ := Exec.hw_run hsvc h hl hp hr
  cases ht with
  | done hq => exact absurd hd hq.1
  | step _ hex _ =>
    obtain ⟨t₁, h₁⟩ := hex
    exact ⟨step_toHw svc hlt h₁, fun t' h' => hwStep_toStep hsvc hlt h₁ h'⟩

/-- Leaving `D` (returning), the postcondition holds. -/
theorem Exec.hw_final {s t : Arm64.State} (h : NoCompiler.ISA.AArch64.Exec c P D Q s) (hl : c.LoadedA s.mem)
    (hp : Protected c P) (hr : HwRun svc D s t) (hf : ¬ InD D t) : Q t := by
  obtain ⟨ht, _⟩ := Exec.hw_run hsvc h hl hp hr
  cases ht with
  | done hq => exact hq.2
  | step hd _ _ => exact absurd hd hf

/-- Termination: no machine execution stays in `D` forever. -/
theorem Exec.hw_terminates {s : Arm64.State} (h : NoCompiler.ISA.AArch64.Exec c P D Q s) (hl : c.LoadedA s.mem)
    (hp : Protected c P) :
    ¬ ∃ f : Nat → Arm64.State, f 0 = s ∧ ∀ n, InD D (f n) ∧ HwStep svc (f n) (f (n + 1)) := by
  rintro ⟨f, hf0, hf⟩
  suffices ∀ u, NoCompiler.ISA.AArch64.Exec c P D Q u → ∀ k, f k = u → c.LoadedA u.mem → False from
    this s h 0 hf0 hl
  intro u hu
  induction hu with
  | done hq =>
    intro k hk _
    obtain ⟨hd, _⟩ := hf k
    rw [hk] at hd
    exact hq.1 hd
  | step _ hex _ ih =>
    intro k hk hl'
    obtain ⟨_, h₁⟩ := hex
    obtain ⟨_, hs⟩ := hf k
    rw [hk] at hs
    have hstep := hwStep_toStep hsvc hl' h₁ hs
    exact ih _ hstep (k + 1) rfl (step_loaded hstep hp hl')

end

/-- A verified function on the machine: entered as `Entry` says, with the precondition, the
    memory its permission names mapped (`Mapped`), the code loaded and not writable under that
    permission, every machine execution of it (under a supervisor-call handler that keeps to the contract, `HandlerOk`) can step and
    steps as the permission allows while in `D`, ends in `Done` when it leaves `D`, and leaves
    `D` in finitely many steps. -/
theorem VerifiedImg.hw {α : Type} {c : Code} {D : Dom} {entry : Word} {sp : Spec α}
    (hv : VerifiedImg c D entry sp) (svc : Arm64.State → Arm64.State) (hsvc : HandlerOk svc)
    {a : α} {s : Arm64.State}
    (he : Entry D entry s) (hpre : sp.pre a s) (hm : Mapped (sp.perm a s) s.mem)
    (hp : Protected c (sp.perm a s)) (hl : c.LoadedA s.mem) :
    (∀ t, HwRun svc D s t → InD D t →
      (∃ t', HwStep svc t t') ∧ ∀ t', HwStep svc t t' → NoCompiler.ISA.AArch64.Step c (sp.perm a s) t t') ∧
    (∀ t, HwRun svc D s t → ¬ InD D t → sp.Done a s t) ∧
    ¬ ∃ f : Nat → Arm64.State, f 0 = s ∧ ∀ n, InD D (f n) ∧ HwStep svc (f n) (f (n + 1)) :=
  have h := hv a s he hpre hm hp
  ⟨fun _ hr hd => Exec.hw_safe hsvc h hl hp hr hd, fun _ hr hf => Exec.hw_final hsvc h hl hp hr hf,
    Exec.hw_terminates hsvc h hl hp⟩

end NoCompiler.ISA.AArch64
