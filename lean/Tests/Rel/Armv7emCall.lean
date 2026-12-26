import Tests.Rel.Elf.CortexM4Kernels
import Tests.Rel.Elf.CortexM7Kernels
import NoCompiler.ISA.Armv7EM.Rel.CallProof
open NoCompiler.ISA.Armv7EM

/-! A real `bl` on the linked Cortex-M4 and Cortex-M7 ELFs (`tests/fixtures/armv7em`, SHA256SUMS),
composed through the shared `Core.CallContract` interface by `thumbTarget`.

Range (identical bytes in both ELFs, bound by `Tests.Rel.Elf.CortexM{4,7}Kernels`):
`reset` 0x8000034–0x800004a sets the arguments (`movw`/`movt` r0 = `buf_dst` 0x20000008,
r1 = `buf_src` 0x20000000), `bl copy_pair` at 0x8000044 (lr = 0x8000049), and continues at the
return 0x8000048 with `movs r0, #15`. The callee `copy_pair` (0x800000c, 10 bytes:
`ldrd r2, r1, [r1]`; `strd r2, r1, [r0]`; `bx lr`) is proved here, not assumed: under the
delegated loans alone (read 8 bytes at 0x20000000, write 8 bytes at 0x20000008) it copies
the two words and returns to the checked link.

Checked: the call site and the callee execute from the bound ELF bytes; the entry passes
`contract.check` (target, link 0x8000048 with the Thumb bit and outside the callee, the two
argument values, 8-byte `sp`, empty frame, loans covered by `P`); the callee's memory effect
is exactly the two 4-byte writes; the caller continues with `r0 = 15`.

`resetCall` holds for any image that binds these instructions; `m4Call`/`m7Call` instantiate it
with the images generated from the two ELFs. Residual entry hypotheses (their parameters):
entry pc 0x8000034, running, outside an IT block; 8-byte aligned `sp`; `NoCompiler.Machine.checkLoans loans P`.
Negative cases: `contract.check` refuses a parent without the loans, a read-only destination,
a wrong target, a wrong return address, swapped arguments, an ungranted frame and a callee
domain containing the return; `abiThumbOk` refuses an `lr` without the Thumb bit and an
`EXC_RETURN` value. -/
namespace Tests.Rel.Armv7emCall
open NoCompiler NoCompiler.ISA.Armv7EM

set_option maxRecDepth 8192

/-- The call site and callee instructions; the same bytes in both ELFs. -/
def siteEntries : List (Addr32 × RawInstr) :=
  [(0x8000034#32, .wide 0xf240#16 0x0008#16),   -- movw r0, #8
   (0x8000038#32, .wide 0xf240#16 0x0100#16),   -- movw r1, #0
   (0x800003c#32, .wide 0xf2c2#16 0x0000#16),   -- movt r0, #0x2000
   (0x8000040#32, .wide 0xf2c2#16 0x0100#16),   -- movt r1, #0x2000
   (0x8000044#32, .wide 0xf7ff#16 0xffe2#16),   -- bl copy_pair
   (0x8000048#32, .narrow 0x200f#16),           -- movs r0, #15
   (0x800000c#32, .wide 0xe9d1#16 0x2100#16),   -- ldrd r2, r1, [r1]
   (0x8000010#32, .wide 0xe9c0#16 0x2100#16),   -- strd r2, r1, [r0]
   (0x8000014#32, .narrow 0x4770#16)]           -- bx lr

theorem m4Site {c : Code} (h : CortexM4Kernels.binds c) : c.Binds siteEntries := by
  unfold Code.Binds
  simp only [siteEntries, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨CortexM4Kernels.bound_16 h, CortexM4Kernels.bound_17 h, CortexM4Kernels.bound_18 h,
    CortexM4Kernels.bound_19 h, CortexM4Kernels.bound_20 h, CortexM4Kernels.bound_21 h,
    CortexM4Kernels.bound_4 h, CortexM4Kernels.bound_5 h, CortexM4Kernels.bound_6 h⟩

theorem m7Site {c : Code} (h : CortexM7Kernels.binds c) : c.Binds siteEntries := by
  unfold Code.Binds
  simp only [siteEntries, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨CortexM7Kernels.bound_18 h, CortexM7Kernels.bound_19 h, CortexM7Kernels.bound_20 h,
    CortexM7Kernels.bound_21 h, CortexM7Kernels.bound_22 h, CortexM7Kernels.bound_23 h,
    CortexM7Kernels.bound_4 h, CortexM7Kernels.bound_5 h, CortexM7Kernels.bound_6 h⟩

def calleeDom : Dom32 := [(0x800000c#32, 10)]
def callerDom : Dom32 := [(0x8000034#32, 0x18), (0x800000c#32, 10)]

def src : Addr32 := 0x20000000#32
def dst : Addr32 := 0x20000008#32

def loans : Perm32 := ⟨[⟨src, 8⟩], [⟨dst, 8⟩]⟩

def contract : Core.CallContract (thumbTarget prof) where
  target := 0x800000c#32
  returnAddr := some 0x8000048#32
  callee := calleeDom
  arguments := [(0, dst), (1, src)]
  stackBytes := 0
  loans := loans

/-- The memory `copy_pair` leaves: the two source words written to the destination. -/
def copied (m : Addr32 → Byte) : Addr32 → Byte :=
  writeLE (writeLE m dst (read32 m src).toNat 4) (dst + 4#32) (read32 m (src + 4#32)).toNat 4

/-! ### One checked step at a time -/

theorem run {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {Q : State → Prop}
    {pc : Addr32} {raw : RawInstr} {i : Instr} {s t : State}
    (f : c.fetchRaw pc = some raw) (d : decodeRaw raw = some i) (hpc : s.pc = pc)
    (hD : D.mem pc) (hl : s.halted = false) (ok : InstrOk prof P i s)
    (e : exec prof i s = some t) (k : Reach prof c P D Q t) : Reach prof c P D Q s :=
  Core.Reach.trans (step_of_raw f d hpc hD hl ok e).1 fun _ h => h ▸ k

private theorem fetch {c : Code} (site : c.Binds siteEntries) {pc : Addr32} {raw : RawInstr}
    (h : (pc, raw) ∈ siteEntries := by decide) : c.fetchRaw pc = some raw := site.fetchRaw h

private theorem d0 : decodeRaw (.wide 0xf240#16 0x0008#16) =
    some (.movImm 0 8#32 false false none 4) := by decide +kernel
private theorem d1 : decodeRaw (.wide 0xf240#16 0x0100#16) =
    some (.movImm 1 0#32 false false none 4) := by decide +kernel
private theorem d2 : decodeRaw (.wide 0xf2c2#16 0x0000#16) = some (.movt 0 0x2000#16) := by
  decide +kernel
private theorem d3 : decodeRaw (.wide 0xf2c2#16 0x0100#16) = some (.movt 1 0x2000#16) := by
  decide +kernel
private theorem d4 : decodeRaw (.wide 0xf7ff#16 0xffe2#16) = some (.bl (-60)) := by decide +kernel
private theorem d5 : decodeRaw (.narrow 0x200f#16) = some (.movImm 0 15#32 true true none 2) := by
  decide +kernel
private theorem d6 : decodeRaw (.wide 0xe9d1#16 0x2100#16) = some (.ldrd 2 1 1 (.off 0)) := by
  decide +kernel
private theorem d7 : decodeRaw (.wide 0xe9c0#16 0x2100#16) = some (.strd 2 1 0 (.off 0)) := by
  decide +kernel
private theorem d8 : decodeRaw (.narrow 0x4770#16) = some (.bx 14) := by decide +kernel

/-! ### State updates as the semantics writes them -/

@[simp] theorem setReg_itState (s : State) (r : Reg4) (v : Word32) :
    (s.setReg r v).itState = s.itState := by unfold State.setReg; split <;> rfl
@[simp] theorem setReg_halted (s : State) (r : Reg4) (v : Word32) :
    (s.setReg r v).halted = s.halted := by unfold State.setReg; split <;> rfl
@[simp] theorem setReg_pc (s : State) (r : Reg4) (v : Word32) :
    (s.setReg r v).pc = s.pc := by unfold State.setReg; split <;> rfl
@[simp] theorem setReg_mem (s : State) (r : Reg4) (v : Word32) :
    (s.setReg r v).mem = s.mem := by unfold State.setReg; split <;> rfl
@[simp] theorem setPc_itState (s : State) (p : Addr32) : (s.setPc p).itState = s.itState := rfl
@[simp] theorem setPc_halted (s : State) (p : Addr32) : (s.setPc p).halted = s.halted := rfl
@[simp] theorem setPc_pc (s : State) (p : Addr32) : (s.setPc p).pc = p := rfl
@[simp] theorem setPc_mem (s : State) (p : Addr32) : (s.setPc p).mem = s.mem := rfl
@[simp] theorem reg_setPc (s : State) (p : Addr32) {r : Reg4} (hr : r ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) :
    (s.setPc p).reg r = s.reg r := by simp [State.reg, State.setPc, hr]
@[simp] theorem setMem_itState (s : State) m : (s.setMem m).itState = s.itState := rfl
@[simp] theorem setMem_halted (s : State) m : (s.setMem m).halted = s.halted := rfl
@[simp] theorem setMem_pc (s : State) m : (s.setMem m).pc = s.pc := rfl
@[simp] theorem setMem_mem (s : State) m : (s.setMem m).mem = m := rfl
@[simp] theorem reg_setMem (s : State) m (r : Reg4) : (s.setMem m).reg r = s.reg r := rfl

/-- Outside an IT block `advanceIT` is the identity. -/
@[simp] theorem advanceIT_of_zero {s : State} (h : s.itState = 0#8) : s.advanceIT = s := by
  simp [NoCompiler.ISA.Armv7EM.State.advanceIT, NoCompiler.ISA.Armv7EM.State.inITBlock, h]

def s1 (s : State) : State := (s.setReg 0 8#32).setPc 0x8000038#32
def s2 (s : State) : State := ((s1 s).setReg 1 0#32).setPc 0x800003c#32
def s3 (s : State) : State := ((s2 s).setReg 0 dst).setPc 0x8000040#32
def s4 (s : State) : State := ((s3 s).setReg 1 src).setPc 0x8000044#32
/-- State at the `copy_pair` entry, from the state at 0x8000034. -/
def atCallee (s : State) : State := ((s4 s).setReg NoCompiler.ISA.Armv7EM.Reg4.lr 0x8000049#32).setPc 0x800000c#32

theorem atCallee_itState (s : State) : (atCallee s).itState = s.itState := by
  simp [atCallee, s4, s3, s2, s1]
theorem atCallee_halted (s : State) : (atCallee s).halted = s.halted := by
  simp [atCallee, s4, s3, s2, s1]
theorem atCallee_mem (s : State) : (atCallee s).mem = s.mem := by
  simp [atCallee, s4, s3, s2, s1]
theorem atCallee_pc (s : State) : (atCallee s).pc = 0x800000c#32 := rfl

/-! ### Transfer: argument setup and `bl` -/

section
variable {prof : Profile} (s : State) (it0 : s.itState = 0#8)
include it0

theorem z1 : (s1 s).itState = 0#8 := by simp [s1, it0]
theorem z2 : (s2 s).itState = 0#8 := by simp [s2, z1 s it0]
theorem z3 : (s3 s).itState = 0#8 := by simp [s3, z2 s it0]
theorem z4 : (s4 s).itState = 0#8 := by simp [s4, z3 s it0]

theorem e0 (pc : s.pc = 0x8000034#32) :
    exec prof (.movImm 0 8#32 false false none 4) s = some (s1 s) := by
  simp +decide [exec, spWriteGuard, itIllegal, NoCompiler.ISA.Armv7EM.State.inITBlock, it0, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature,
    Instr.width, s1, pc]
theorem e1 : exec prof (.movImm 1 0#32 false false none 4) (s1 s) = some (s2 s) := by
  simp +decide [exec, spWriteGuard, itIllegal, NoCompiler.ISA.Armv7EM.State.inITBlock, it0, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature,
    Instr.width, s2, s1]
theorem e2 : exec prof (.movt 0 0x2000#16) (s2 s) = some (s3 s) := by
  simp +decide [exec, spWriteGuard, itIllegal, NoCompiler.ISA.Armv7EM.State.inITBlock, it0, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature,
    Instr.width, s3, s2, s1, dst]
theorem e3 : exec prof (.movt 1 0x2000#16) (s3 s) = some (s4 s) := by
  simp +decide [exec, spWriteGuard, itIllegal, NoCompiler.ISA.Armv7EM.State.inITBlock, it0, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature,
    Instr.width, s4, s3, s2, s1, src]
theorem e4 : exec prof (.bl (-60)) (s4 s) = some (atCallee s) := by
  have hpc : (s4 s).pc = 0x8000044#32 := rfl
  have tgt : (0x8000044#32 + 4#32) + BitVec.ofInt 32 (-60) = 0x800000c#32 := by rfl
  have ret : (0x8000044#32 + 4#32) ||| 1#32 = 0x8000049#32 := by rfl
  have lsb : (0x800000c#32).getLsbD 0 = false := by rfl
  have z := z4 s it0
  simp only [exec, spWriteGuard, itIllegal, NoCompiler.ISA.Armv7EM.State.inITBlock, z, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature,
    Instr.isBranch, hpc, tgt, ret, lsb, atCallee]
  simp [NoCompiler.ISA.Armv7EM.State.advanceIT, NoCompiler.ISA.Armv7EM.State.inITBlock, z]
end

/-- Instructions without a memory operand. -/
def isMem : Instr → Bool
  | .ldr .. | .str .. | .ldrLit .. | .ldrd .. | .strd .. | .push .. | .pop .. | .ldm ..
  | .stm .. | .ldrex .. | .strex .. | .fpUnsupported .. | .sysUnsupported .. => true
  | _ => false

theorem pureOk {prof : Profile} {P : Perm32} {i : Instr} {t : State} (ht : t.itState = 0#8)
    (hi : i.feature = .base) (hp : isMem i = false) : InstrOk prof P i t := by
  have : access prof i t = .pure := by
    unfold access
    simp only [hi, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, NoCompiler.ISA.Armv7EM.State.inITBlock, ht]
    cases i <;> simp_all [isMem]
  unfold InstrOk; rw [this]; trivial

theorem transfer {prof : Profile} (c : Code) (P : Perm32) (s : State)
    (site : c.Binds siteEntries) (pc : s.pc = 0x8000034#32) (live : s.halted = false)
    (it0 : s.itState = 0#8) :
    Reach prof c P callerDom (· = atCallee s) s := by
  have ok {i : Instr} {t : State} (ht : t.itState = 0#8) (hi : i.feature = .base)
      (hp : isMem i = false := by rfl) : InstrOk prof P i t := pureOk ht hi hp
  exact run (fetch (pc := 0x8000034#32) site) d0 pc (by decide) live (ok it0 rfl) (e0 s it0 pc) <|
    run (fetch (pc := 0x8000038#32) site) d1 rfl (by decide) (by simp [s1, live])
      (ok (z1 s it0) rfl) (e1 s it0) <|
    run (fetch (pc := 0x800003c#32) site) d2 rfl (by decide) (by simp [s2, s1, live])
      (ok (z2 s it0) rfl) (e2 s it0) <|
    run (fetch (pc := 0x8000040#32) site) d3 rfl (by decide) (by simp [s3, s2, s1, live])
      (ok (z3 s it0) rfl) (e3 s it0) <|
    run (fetch (pc := 0x8000044#32) site) d4 rfl (by decide) (by simp [s4, s3, s2, s1, live])
      (ok (z4 s it0) rfl) (e4 s it0) <| .done rfl

@[simp] theorem n0 : ¬ (0 : Reg4) = NoCompiler.ISA.Armv7EM.Reg4.pc := by decide
@[simp] theorem n1 : ¬ (1 : Reg4) = NoCompiler.ISA.Armv7EM.Reg4.pc := by decide
@[simp] theorem n2 : ¬ (2 : Reg4) = NoCompiler.ISA.Armv7EM.Reg4.pc := by decide

/-! ### The callee `copy_pair`, under the delegated loans only -/

def w1 (u : State) : State :=
  ((u.setReg 2 (read32 u.mem src)).setReg 1 (read32 u.mem (src + 4#32))).setPc 0x8000010#32
def w2 (u : State) : State := ((w1 u).setMem (copied u.mem)).setPc 0x8000014#32
def w3 (u : State) : State := (w2 u).setPc 0x8000048#32

theorem loans_read : loans.canRead src 8 := fun i hi =>
  ⟨⟨src, 8⟩, by simp [loans], by
    show ((_ + BitVec.ofNat 32 i) - _).toNat < 8
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega⟩
theorem loans_write : loans.canWrite dst 8 := fun i hi =>
  ⟨⟨dst, 8⟩, by simp [loans], by
    show ((_ + BitVec.ofNat 32 i) - _).toNat < 8
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega⟩

section
variable {prof : Profile} (u : State) (it0 : u.itState = 0#8)
include it0

theorem eLdrd (pc : u.pc = 0x800000c#32) (r1 : u.reg 1 = src) :
    exec prof (.ldrd 2 1 1 (.off 0)) u = some (w1 u) := by
  have ea : u.reg 1 + BitVec.ofInt 32 0 = src := by rw [r1]; rfl
  have al : aligned32 src 4 := by unfold aligned32; rfl
  simp only [exec, spWriteGuard, itIllegal, NoCompiler.ISA.Armv7EM.State.inITBlock, it0, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature,
    evalDualMode, ea]
  simp [al, NoCompiler.ISA.Armv7EM.State.advanceIT, NoCompiler.ISA.Armv7EM.State.inITBlock, it0, w1, Instr.width, pc, n1, n2]

omit it0 in
theorem w1_reg0 : (w1 u).reg 0 = u.reg 0 := by simp [w1]
omit it0 in
theorem w1_reg1 : (w1 u).reg 1 = read32 u.mem (src + 4#32) := by simp [w1]
omit it0 in
theorem w1_reg2 : (w1 u).reg 2 = read32 u.mem src := by
  simp [w1, NoCompiler.ISA.Armv7EM.State.reg_setReg_ne _ n2 (by decide : (2 : Reg4) ≠ 1)]

theorem eStrd (pc : u.pc = 0x800000c#32) (r0 : u.reg 0 = dst) :
    exec prof (.strd 2 1 0 (.off 0)) (w1 u) = some (w2 u) := by
  have z : (w1 u).itState = 0#8 := by simp [w1, it0]
  have ea : (w1 u).reg 0 + BitVec.ofInt 32 0 = dst := by rw [w1_reg0, r0]; rfl
  have al : aligned32 dst 4 := by unfold aligned32; rfl
  have hpc : (w1 u).pc = 0x8000010#32 := rfl
  simp only [exec, spWriteGuard, itIllegal, NoCompiler.ISA.Armv7EM.State.inITBlock, z, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature,
    evalDualMode, ea]
  simp [al, NoCompiler.ISA.Armv7EM.State.advanceIT, NoCompiler.ISA.Armv7EM.State.inITBlock, z, w2, Instr.width, hpc, w1_reg1, w1_reg2, copied]
  rfl

theorem eBx (ret : bxWritePC (u.reg NoCompiler.ISA.Armv7EM.Reg4.lr) = some 0x8000048#32) :
    exec prof (.bx 14) (w2 u) = some (w3 u) := by
  have z : (w2 u).itState = 0#8 := by simp [w2, w1, it0]
  have r : (w2 u).reg 14 = u.reg NoCompiler.ISA.Armv7EM.Reg4.lr := by
    simp [w2, w1, NoCompiler.ISA.Armv7EM.State.reg_setReg_ne _ (by decide : (14 : Reg4) ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) (by decide : (14 : Reg4) ≠ 1),
      NoCompiler.ISA.Armv7EM.State.reg_setReg_ne _ (by decide : (14 : Reg4) ≠ NoCompiler.ISA.Armv7EM.Reg4.pc) (by decide : (14 : Reg4) ≠ 2)]
    rfl
  simp only [exec, spWriteGuard, itIllegal, NoCompiler.ISA.Armv7EM.State.inITBlock, z, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, r, ret]
  simp [NoCompiler.ISA.Armv7EM.State.advanceIT, NoCompiler.ISA.Armv7EM.State.inITBlock, z, w3, Instr.isBranch]

end

theorem notInD (u : State) : ¬ InD calleeDom (w3 u) := fun h => by
  have : calleeDom.mem 0x8000048#32 := h.1
  revert this; decide

/-- `copy_pair` from any checked entry outside an IT block: under the two loans alone it copies
    the source words and returns to the checked link. -/
theorem copyPair {prof : Profile} (c : Code) (P : Perm32) (u : State)
    (site : c.Binds siteEntries) (holds : (contract (prof := prof)).Holds P u)
    (it0 : u.itState = 0#8) :
    Exec prof c loans calleeDom (fun v => v.pc = 0x8000048#32 ∧ v = w3 u) u := by
  have pc : u.pc = 0x800000c#32 := holds.target
  have live : u.halted = false := holds.live
  have r0 : u.reg 0 = dst := holds.arguments 0 dst (by simp [contract])
  have r1 : u.reg 1 = src := holds.arguments 1 src (by simp [contract])
  have link : linkTarget (u.reg NoCompiler.ISA.Armv7EM.Reg4.lr) = 0x8000048#32 := holds.link _ rfl
  have ret : bxWritePC (u.reg NoCompiler.ISA.Armv7EM.Reg4.lr) = some 0x8000048#32 := link ▸ holds.abi.bxReturn
  have ea1 : u.reg 1 + BitVec.ofInt 32 0 = src := by rw [r1]; rfl
  have ea0 : (w1 u).reg 0 + BitVec.ofInt 32 0 = dst := by rw [w1_reg0, r0]; rfl
  have z1 : (w1 u).itState = 0#8 := by simp [w1, it0]
  have z2 : (w2 u).itState = 0#8 := by simp [w2, w1, it0]
  have okLd : InstrOk prof loans (.ldrd 2 1 1 (.off 0)) u := by
    have : access prof (.ldrd 2 1 1 (.off 0)) u = .rd src 8 := by
      simp [access, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, NoCompiler.ISA.Armv7EM.State.inITBlock, it0, evalDualMode, r1]
    unfold InstrOk; rw [this]; exact loans_read
  have okSt : InstrOk prof loans (.strd 2 1 0 (.off 0)) (w1 u) := by
    have : access prof (.strd 2 1 0 (.off 0)) (w1 u) = .wr dst 8 := by
      simp [access, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, NoCompiler.ISA.Armv7EM.State.inITBlock, z1, evalDualMode, w1_reg0, r0]
    unfold InstrOk; rw [this]; exact loans_write
  exact run (fetch (pc := 0x800000c#32) site) d6 pc (by decide) live okLd (eLdrd u it0 pc r1) <|
    run (fetch (pc := 0x8000010#32) site) d7 rfl (by decide) (by simp [w1, live]) okSt
      (eStrd u it0 pc r0) <|
    run (fetch (pc := 0x8000014#32) site) d8 rfl (by decide) (by simp [w2, w1, live])
      (pureOk z2 rfl rfl) (eBx u it0 ret) <| .done ⟨notInD u, rfl, rfl⟩

/-! ### Checked entry -/

theorem atCallee_reg0 (s : State) : (atCallee s).reg 0 = dst := by
  simp [atCallee, s4, s3, s2, s1, NoCompiler.ISA.Armv7EM.State.reg_setReg_ne _ n0 (by decide : (0 : Reg4) ≠ 1),
    NoCompiler.ISA.Armv7EM.State.reg_setReg_ne _ n0 (by decide : (0 : Reg4) ≠ NoCompiler.ISA.Armv7EM.Reg4.lr)]
theorem atCallee_reg1 (s : State) : (atCallee s).reg 1 = src := by
  simp [atCallee, s4, s3, s2, s1, NoCompiler.ISA.Armv7EM.State.reg_setReg_ne _ n1 (by decide : (1 : Reg4) ≠ NoCompiler.ISA.Armv7EM.Reg4.lr)]
theorem atCallee_lr (s : State) : (atCallee s).reg NoCompiler.ISA.Armv7EM.Reg4.lr = 0x8000049#32 := by
  simp [atCallee, NoCompiler.ISA.Armv7EM.State.reg_setReg_eq _ (by decide : NoCompiler.ISA.Armv7EM.Reg4.lr ≠ NoCompiler.ISA.Armv7EM.Reg4.pc)]
theorem atCallee_sp (s : State) : (atCallee s).reg NoCompiler.ISA.Armv7EM.Reg4.sp = s.reg NoCompiler.ISA.Armv7EM.Reg4.sp := by
  have h (r : Reg4) (hr : r ≠ NoCompiler.ISA.Armv7EM.Reg4.sp := by decide) : NoCompiler.ISA.Armv7EM.Reg4.sp ≠ r := fun e => hr e.symm
  have p : NoCompiler.ISA.Armv7EM.Reg4.sp ≠ NoCompiler.ISA.Armv7EM.Reg4.pc := by decide
  simp [atCallee, s4, s3, s2, s1, NoCompiler.ISA.Armv7EM.State.reg_setReg_ne _ p (h NoCompiler.ISA.Armv7EM.Reg4.lr),
    NoCompiler.ISA.Armv7EM.State.reg_setReg_ne _ p (h 0), NoCompiler.ISA.Armv7EM.State.reg_setReg_ne _ p (h 1)]

theorem entryChecked {prof : Profile} (P : Perm32) (s : State) (live : s.halted = false)
    (spAligned : aligned32 (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp) 8) (delegated : NoCompiler.Machine.checkLoans loans P = true) :
    (contract (prof := prof)).check P (atCallee s) = true := by
  have lr := atCallee_lr s
  simp only [Core.CallContract.check, contract, thumbTarget, abiThumbOk_eq, NoCompiler.Machine.checkStack, NoCompiler.Machine.checkStack,
    List.all_cons, List.all_nil, atCallee_reg0, atCallee_reg1, atCallee_sp, lr, atCallee_pc,
    atCallee_halted, live, spAligned, delegated, beq_self_eq_true, Bool.true_or, Bool.and_true]
  decide +kernel

/-! ### Caller continuation and the composed call -/

def fin (v : State) : State := ((v.setReg 0 15#32).setNZC false false v.flagC).setPc 0x800004a#32

theorem fin_reg0 (v : State) : (fin v).reg 0 = 15#32 := by
  have : ((v.setReg 0 15#32).setNZC false false v.flagC).reg 0 = (v.setReg 0 15#32).reg 0 := rfl
  simp only [fin, reg_setPc _ _ n0, this, NoCompiler.ISA.Armv7EM.State.reg_setReg_eq _ n0]

theorem eMovs {prof : Profile} (v : State) (pc : v.pc = 0x8000048#32) (it0 : v.itState = 0#8) :
    exec prof (.movImm 0 15#32 true true none 2) v = some (fin v) := by
  have msb : (15#32).msb = false := rfl
  have zN : (v.setReg 0 15#32).itState = 0#8 := by simp [it0]
  simp [msb, NoCompiler.ISA.Armv7EM.State.setNZC, zN, exec, spWriteGuard, itIllegal, NoCompiler.ISA.Armv7EM.State.inITBlock, it0, Instr.feature, NoCompiler.ISA.Armv7EM.Profile.allowsFeature, Instr.width,
    fin, pc, NoCompiler.ISA.Armv7EM.State.advanceIT]

theorem inside : calleeDom.sub callerDom := fun x h => by
  simp only [Machine.Dom.mem, calleeDom, callerDom, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_true] at h ⊢
  exact .inr h

/-- What the caller sees after the call: the continuation ran, `r0 = 15`, and memory is
    the entry memory with the two source words copied to `buf_dst`. -/
def Post (s : State) (w : State) : Prop :=
  w.pc = 0x800004a#32 ∧ w.reg 0 = 15#32 ∧ w.mem = copied s.mem

/-- `reset`'s `bl copy_pair` on the linked Cortex-M4/M7 image, composed through
    `Core.CallTarget.checkedCallReturn` at `thumbTarget`: argument setup, checked entry, the
    proved callee under its loans only, the return to `lr & ~1 = 0x8000048`, and the caller's
    `movs r0, #15`. -/
theorem resetCall {prof : Profile} (c : Code) (P : Perm32) (s : State)
    (site : c.Binds siteEntries) (pc : s.pc = 0x8000034#32) (live : s.halted = false)
    (it0 : s.itState = 0#8) (spAligned : aligned32 (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp) 8)
    (delegated : NoCompiler.Machine.checkLoans loans P = true) :
    Reach prof c P callerDom (Post s) s := by
  have tr : Reach prof c P callerDom
      (fun u => (contract (prof := prof)).check P u = true ∧ u = atCallee s) s :=
    (transfer c P s site pc live it0).mono fun u h => by
      subst h; exact ⟨entryChecked P s live spAligned delegated, rfl⟩
  have body : ∀ u, (contract (prof := prof)).Holds P u → u = atCallee s →
      Exec prof c loans calleeDom (fun v => v.pc = 0x8000048#32 ∧ v = w3 u) u :=
    fun u holds hu => copyPair c P u site holds (by rw [hu, atCallee_itState, it0])
  refine checkedCallReturn (contract := contract) (ra := 0x8000048#32)
    (extra := (· = atCallee s)) (returned := fun u v => v = w3 u) rfl tr inside body ?_
  · intro u v _ hu _ hpc hv
    subst hu hv
    have z : (w3 (atCallee s)).itState = 0#8 := by
      simp [w3, w2, w1, atCallee_itState, it0]
    have l : (w3 (atCallee s)).halted = false := by
      simp [w3, w2, w1, atCallee_halted, live]
    refine run (fetch (pc := 0x8000048#32) site) d5 hpc (by decide) l (pureOk z rfl rfl)
      (eMovs _ hpc z) (.done ⟨rfl, ?_, ?_⟩)
    · exact fin_reg0 _
    · simp [fin, NoCompiler.ISA.Armv7EM.State.setNZC, w3, w2, atCallee_mem]

theorem m4Call {prof : Profile} (P : Perm32) (s : State) (pc : s.pc = 0x8000034#32)
    (live : s.halted = false) (it0 : s.itState = 0#8) (spAligned : aligned32 (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp) 8)
    (delegated : NoCompiler.Machine.checkLoans loans P = true) :
    Reach prof CortexM4Kernels.image P callerDom (Post s) s :=
  resetCall _ P s (m4Site CortexM4Kernels.imageBinds) pc live it0 spAligned delegated

theorem m7Call {prof : Profile} (P : Perm32) (s : State) (pc : s.pc = 0x8000034#32)
    (live : s.halted = false) (it0 : s.itState = 0#8) (spAligned : aligned32 (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp) 8)
    (delegated : NoCompiler.Machine.checkLoans loans P = true) :
    Reach prof CortexM7Kernels.image P callerDom (Post s) s :=
  resetCall _ P s (m7Site CortexM7Kernels.imageBinds) pc live it0 spAligned delegated

/-! ### Rejected entries: `contract.check` refuses -/

section
variable {prof : Profile} (s : State) (live : s.halted = false)
  (spAligned : aligned32 (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp) 8)
include live spAligned

/-- No loans delegated by the parent. -/
example : (contract (prof := prof)).check ⟨[], []⟩ (atCallee s) = false := by
  simp only [Core.CallContract.check, contract, thumbTarget, abiThumbOk_eq, NoCompiler.Machine.checkStack, NoCompiler.Machine.checkStack,
    List.all_cons, List.all_nil, atCallee_reg0, atCallee_reg1, atCallee_sp, atCallee_lr,
    atCallee_pc, atCallee_halted, live, spAligned, beq_self_eq_true, Bool.true_or, Bool.and_true]
  decide +kernel

/-- Destination only readable in the parent: the write loan is not covered. -/
example : (contract (prof := prof)).check ⟨[⟨src, 8⟩, ⟨dst, 8⟩], []⟩ (atCallee s) = false := by
  simp only [Core.CallContract.check, contract, thumbTarget, abiThumbOk_eq, NoCompiler.Machine.checkStack, NoCompiler.Machine.checkStack,
    List.all_cons, List.all_nil, atCallee_reg0, atCallee_reg1, atCallee_sp, atCallee_lr,
    atCallee_pc, atCallee_halted, live, spAligned, beq_self_eq_true, Bool.true_or, Bool.and_true]
  decide +kernel

/-- Wrong call target (`sat_add` instead of `copy_pair`). -/
example : ({ contract (prof := prof) with target := 0x8000000#32 }).check loans (atCallee s) =
    false := by
  simp only [Core.CallContract.check, contract, thumbTarget, atCallee_pc]
  simp +decide [dst, src]

/-- Wrong return address (the `bl` itself). -/
example : ({ contract (prof := prof) with returnAddr := some 0x8000044#32 }).check loans
    (atCallee s) = false := by
  simp only [Core.CallContract.check, contract, thumbTarget, atCallee_pc, atCallee_lr,
    atCallee_halted, live]
  simp +decide [dst, src]

/-- Swapped arguments. -/
example : ({ contract (prof := prof) with arguments := [(0, src), (1, dst)] }).check loans
    (atCallee s) = false := by
  simp only [Core.CallContract.check, contract, thumbTarget, List.all_cons, List.all_nil,
    atCallee_reg0, atCallee_reg1, atCallee_pc, atCallee_lr, atCallee_halted, live]
  simp +decide [dst, src]

/-- A 16-byte callee frame that the parent does not grant as writable. -/
example : ({ contract (prof := prof) with stackBytes := 16 }).check loans (atCallee s) = false := by
  simp only [Core.CallContract.check, contract, thumbTarget, abiThumbOk_eq, NoCompiler.Machine.checkStack, NoCompiler.Machine.checkStack,
    List.all_cons, List.all_nil, atCallee_reg0, atCallee_reg1, atCallee_sp, atCallee_lr,
    atCallee_pc, atCallee_halted, live, spAligned, NoCompiler.Machine.covers, loans]
  simp

/-- A callee domain that contains the return address. -/
example : ({ contract (prof := prof) with callee := [(0x800000c#32, 0x40)] }).check loans
    (atCallee s) = false := by
  simp only [Core.CallContract.check, contract, thumbTarget, abiThumbOk_eq, NoCompiler.Machine.checkStack, NoCompiler.Machine.checkStack,
    List.all_cons, List.all_nil, atCallee_reg0, atCallee_reg1, atCallee_sp, atCallee_lr,
    atCallee_pc, atCallee_halted, live, spAligned, beq_self_eq_true, Bool.true_or, Bool.and_true]
  decide +kernel
end

/-- A link register without the Thumb bit fails the ABI check (`bx` to it would fault). -/
example (P : Perm32) (sp : Word32) : abiThumbOk calleeDom P 0 sp 0x8000048#32 = false := by
  simp [abiThumbOk_eq]
/-- An `EXC_RETURN` value in `lr` is refused. -/
example (P : Perm32) (sp : Word32) : abiThumbOk calleeDom P 0 sp 0xFFFFFFF9#32 = false := by
  simp [abiThumbOk_eq]

#print axioms m4Call
#print axioms m7Call

end Tests.Rel.Armv7emCall
