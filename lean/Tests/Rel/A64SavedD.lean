import NoCompiler.ISA.AArch64.Rel.ExactVec

namespace Tests.Rel.A64SavedD
open NoCompiler NoCompiler.Rel NoCompiler.ISA.AArch64.Rel.ExactVec

-- movi vN.2d, #0 followed by ret. Even identical implementations must fail
-- preservation if they both overwrite d8.
private def clears (reg : Nat) : Code := ⟨0, #[BitVec.ofNat 32 (0x6f00e400 + reg), 0xd65f03c0]⟩
private def accepts (reg : Nat) : Bool :=
  checkSaved (clears reg) [(0,8)] 0 (clears reg) [(0,8)] 0 { outs := [], zone := 0 }

example : accepts 7 = true := by native_decide
example : accepts 8 = false := by native_decide
example : accepts 15 = false := by native_decide
example : accepts 16 = true := by native_decide

end Tests.Rel.A64SavedD
