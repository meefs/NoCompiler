import NoCompiler.ISA.AArch64.Model.Machine

namespace QuantLib.Code
open NoCompiler

/-- Shared function continuation (3 words at `0x9fe7a4`). -/
def sobolJoin : Code := ⟨0x9fe7a4#64, #[
  0xf9400268#32, 0xb4fff8e8#32, 0x5280030a#32
]⟩

/-- Shared function continuation (5 words at `0xa3afac`). -/
def multReturn : Code := ⟨0xa3afac#64, #[
  0xa9434ff4#32, 0xa94257f6#32, 0xf9400bf7#32, 0xa8c47bfd#32, 0xd65f03c0#32
]⟩

/-- Shared function continuation (8 words at `0xa3b57c`). -/
def tripleReturn : Code := ⟨0xa3b57c#64, #[
  0x910803ff#32, 0xa9454ff4#32, 0xa94457f6#32, 0xa9435ff8#32, 0xa94267fa#32, 0xa9416ffc#32, 0xa8c67bfd#32, 0xd65f03c0#32
]⟩

/-- Shared function continuation (6 words at `0xa35be0`). -/
def nineReturn : Code := ⟨0xa35be0#64, #[
  0x9107c3ff#32, 0xa9434ff4#32, 0xa94257f6#32, 0xa9415ffc#32, 0xa8c47bfd#32, 0xd65f03c0#32
]⟩

/-- Shared function continuation (10 words at `0xa3bd74`). -/
def solverReturn : Code := ⟨0xa3bd74#64, #[
  0xa90062b4#32, 0x9107c3ff#32, 0xa9464ff4#32, 0xa94557f6#32, 0xa9445ff8#32, 0xa94367fa#32, 0xa9426ffc#32, 0xa9417bfd#32,
  0x6cc723e9#32, 0xd65f03c0#32
]⟩

end QuantLib.Code
