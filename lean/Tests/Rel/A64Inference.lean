import NoCompiler.ISA.AArch64.Rel.Infer

namespace Tests.Rel.A64Inference
open NoCompiler NoCompiler.Rel NoCompiler.ISA.AArch64.Rel

-- A jump over a dead self-loop and an external call.
def skip : Code := ⟨0x1000, #[0x14000003, 0x14000000, 0x94000100, 0xd65f03c0]⟩
def domain : Dom := [(0x1000, 16)]
#guard reachablePcs skip domain 0x1000 == [0x1000, 0x100c]
#guard (loopCands skip domain (some 0x1000)).isEmpty
#guard (loopCands skip domain (some 0x1004)).length == 1

def report (left right : BitVec 32) (fuel : Nat := 8) :=
  explain ⟨0x1000, #[left]⟩ [(0x1000, 4)] 0x1000
    ⟨0x2000, #[right]⟩ [(0x2000, 4)] 0x2000 { outs := [0], zone := 0, fuel }

#guard report 0xd65f03c0 0xd65f03c0 == []
#guard (report 0x14000002 0xd65f03c0).any (·.contains "left exploration failed: 0x1008 outside the domain")
#guard (report 0xd65f03c0 0x14000002).any (·.contains "right exploration failed after left end return: 0x2008 outside the domain")
#guard (report 0x14000000 0xd65f03c0 2).any (·.contains "out of fuel at 0x1000")
#guard (report 0xd61f0000 0xd65f03c0).any (·.contains "unresolved indirect branch at 0x1000")

end Tests.Rel.A64Inference
