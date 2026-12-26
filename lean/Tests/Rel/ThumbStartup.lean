import Tests.Deployment.Elf
import NoCompiler.Deployment.BareMetal.Armv7EM.Startup
import NoCompiler.Deployment.BareMetal.Armv7EM.Flash
open NoCompiler.Deployment.BareMetal.Armv7EM.Reset
open NoCompiler.ISA.Armv7EM

set_option maxRecDepth 32000

namespace NoCompiler.Deployment.BareMetal.Armv7EM.Reset.Fixture

open NoCompiler.ISA.Armv7EM NoCompiler.ISA.Armv7EM.Typed

def bytes : ByteArray := deployment_elf "thumb-reset.elf"

def img : NoCompiler.Deployment.ELF.Image.Image :=
  (NoCompiler.Deployment.ELF.Image.parse bytes).getD ⟨ByteArray.empty, .elf32, .exec, 0, 0, []⟩

def board : Board := ⟨0x08000000, 0x20000000, 0x20004000⟩

def seed : NoCompiler.ISA.Armv7EM.State :=
  ⟨fun _ => 0, 0, false, false, false, false, false, 0, fun _ => 0, false, false, false⟩

def bootBody : Dom32 := [(0x08000008, 4)]
def leafBody : Dom32 := [(0x0800000e, 2)]
def leaf : NoCompiler.ISA.Armv7EM.Code := ⟨0x0800000e, #[0x4770]⟩

theorem legal : (target board img).legal bytes seed := by
  change NoCompiler.Deployment.ELF.Image.parse bytes = some img ∧ check board img = true
  exact ⟨rfl, by decide +kernel⟩

theorem bound : NoCompiler.Deployment.Binding.thumbBind img 0x0800000e leaf = true := by decide +kernel

/-- The actual vector pair reaches the leaf and supplies its AAPCS32 entry. -/
theorem reaches_leaf :
    ∃ s, CallHandoff NoCompiler.ISA.Armv7EM.Profile.base bootBody leafBody (initial board img seed) leaf.base leaf s ∧
      leaf.Loaded s.mem := by
  obtain ⟨s, handoff⟩ := directCallHandoff (prof := NoCompiler.ISA.Armv7EM.Profile.base) (c := leaf)
    (bootBody := bootBody) (body := leafBody) (callee := leaf.base)
    (raw := .wide 0xf000 0xf801) (imm := 2) (seed := seed)
    legal.2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact ⟨s, handoff, handoff.codePreserved (loaded legal bound rfl)⟩

def flashBoard : NoCompiler.Deployment.BareMetal.Armv7EM.Flash.Board :=
  ⟨board, 0x08000000, 0x08010000, 0x20000000, 0x20004000, 256⟩

theorem coldChecked : NoCompiler.Deployment.BareMetal.Armv7EM.Flash.check flashBoard img = true := by decide +kernel

/-- The Flash image contains the initializer at its LMA, and SRAM still holds
the power-on bytes at both the .data and .bss virtual addresses. -/
theorem coldMemory (powerOn : Addr32 → NoCompiler.ISA.Armv7EM.Byte) :
    NoCompiler.ISA.Armv7EM.read32 (NoCompiler.Deployment.BareMetal.Armv7EM.Flash.memory img seed.mem) 0x08000010 = 0x12345678 ∧
    (∀ a : Addr32, 0x20000000 ≤ a.toNat → a.toNat < 0x20004000 →
      NoCompiler.Deployment.BareMetal.Armv7EM.Flash.memory img powerOn a = powerOn a) := by
  exact ⟨by decide +kernel, fun _ lo hi =>
    NoCompiler.Deployment.BareMetal.Armv7EM.Flash.memory_in_sram (NoCompiler.Deployment.BareMetal.Armv7EM.Flash.layout_of_check coldChecked) powerOn lo hi⟩

theorem cold_reaches_leaf :
    ∃ s, CallHandoff NoCompiler.ISA.Armv7EM.Profile.base bootBody leafBody
      (NoCompiler.Deployment.BareMetal.Armv7EM.Flash.initial flashBoard img seed) leaf.base leaf s ∧ leaf.Loaded s.mem := by
  obtain ⟨s, handoff⟩ := callHandoffOfBL (prof := NoCompiler.ISA.Armv7EM.Profile.base) (c := leaf)
    (bootBody := bootBody) (body := leafBody) (callee := leaf.base)
    (boot := NoCompiler.Deployment.BareMetal.Armv7EM.Flash.initial flashBoard img seed) (raw := .wide 0xf000 0xf801) (imm := 2)
    ⟨by decide +kernel, rfl⟩ rfl (NoCompiler.Deployment.BareMetal.Armv7EM.Flash.stack_aligned coldChecked)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨s, handoff, handoff.codePreserved
    (NoCompiler.Deployment.BareMetal.Armv7EM.Flash.loaded (NoCompiler.Deployment.BareMetal.Armv7EM.Flash.layout_of_check coldChecked) bound rfl)⟩

end NoCompiler.Deployment.BareMetal.Armv7EM.Reset.Fixture
