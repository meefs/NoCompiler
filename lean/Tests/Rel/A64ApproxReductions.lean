import NoCompiler.ISA.AArch64.Rel.ApproxSeq

namespace Tests.Rel.A64ApproxReductions
open NoCompiler.Rel NoCompiler.Rel.Approx
open NoCompiler.ISA.AArch64.Rel.ApproxRms

-- A two-element step may permute lanes but cannot use the first element twice.
private def block2 := EPoly.block [(1, [0])] (fun j _ => .var j) 2
private def ranges : List (Tm × Range) := [(.var 0, Range.sym 1), (.var 1, Range.sym 1)]
example : (sumStep ranges false [] block2 [.var 1, .var 0]).isSome = true := by native_decide
example : (sumStep ranges false [] block2 [.var 0, .var 0]).isSome = false := by native_decide

-- A finite square-root error budget needs representable intermediate bounds.
example : (sqrtLockB false 1 1 1).isSome = true := by native_decide
example : (sqrtLockB false 1 (2^512) 1).isSome = false := by native_decide

end Tests.Rel.A64ApproxReductions
