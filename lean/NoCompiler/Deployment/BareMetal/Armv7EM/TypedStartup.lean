import NoCompiler.Deployment.BareMetal.Armv7EM.Flash
import NoCompiler.Deployment.BareMetal.Armv7EM.BootPrefix
import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness
open NoCompiler.ISA.Armv7EM NoCompiler.ISA.Armv7EM.Typed

namespace NoCompiler.Deployment.BareMetal.Armv7EM.Flash
open NoCompiler.Deployment.BareMetal.Armv7EM.Flash

open NoCompiler.ISA.Armv7EM NoCompiler.ISA.Armv7EM.Typed

/-- Check the reset prefix and the closed typed program on the same ELF code
image. The application precondition is evaluated on the state reached by
the prefix, after its initialization writes and real BL. -/
theorem check_after_boot {prof : Profile} {board : Board} {img : NoCompiler.Deployment.ELF.Image.Image}
    {bytes : ByteArray} {seed out : NoCompiler.ISA.Armv7EM.State} {prefixDom body : Dom32}
    {c : NoCompiler.ISA.Armv7EM.Code} {base fuel : Nat} {perm : Perm32} {fs : List Fn}
    {callee : Addr32} {sig : Typed.Sig} {T : TokEnv32} {args : Logic.Val} {F : TokFp32}
    (legal : (target board img).legal bytes seed)
    (bound : NoCompiler.Deployment.Binding.thumbBind img base c = true) (address : c.base = BitVec.ofNat 32 base)
    (boot : NoCompiler.Deployment.BareMetal.Armv7EM.BootPrefix.run prof c perm prefixDom fuel (initial board img seed) = some out)
    (bootProtected : NoCompiler.ISA.Armv7EM.Protected c perm)
    (checked : NoCompiler.ISA.Armv7EM.Typed.Prog.check prof c [] fs = true)
    (registered : (NoCompiler.ISA.Armv7EM.Typed.Prog.lib [] fs).lookup callee = some (sig, body))
    (total : sig.isPartial = false)
    (entry : NoCompiler.ISA.Armv7EM.Entry body callee out) (pre : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre sig T args F out)
    (bodyProtected : NoCompiler.ISA.Armv7EM.Protected c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec sig T).perm (args, F) out)) :
    NoCompiler.ISA.Armv7EM.HwRun prof prefixDom (initial board img seed) out ∧
    c.Loaded out.mem ∧
    NoCompiler.ISA.Armv7EM.Exec prof c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec sig T).perm (args, F) out) body
      ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec sig T).Done (args, F) out) out := by
  have initialLoaded := loaded (layout_of_check legal.2) bound address (seed := seed)
  obtain ⟨bootRun, outLoaded⟩ := (NoCompiler.Deployment.BareMetal.Armv7EM.BootPrefix.sound boot).2 bootProtected initialLoaded
  have verified := Prog.meets_of_mem (T := T) (fun _ _ _ h => by cases h) checked registered
  exact ⟨bootRun, outLoaded, (verified.total total).meets _ _ entry pre bodyProtected⟩

end NoCompiler.Deployment.BareMetal.Armv7EM.Flash
