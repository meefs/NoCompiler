import NoCompiler.Tactic.Packed
import NoCompiler.Tactic.Safe
import NoCompiler.Tactic.Equiv
import NoCompiler.Tactic.Symbolic
import NoCompiler.Tactic.AArch64
import NoCompiler.Tactic.Armv7EM
import NoCompiler.Tactic.SegmentVC

/-!
# NoCompiler as a Lean library: tactics

* `nocompiler_safe f [assuming qs]`: typed safety (`ISA.RV64.Typed.Meets` / `MeetsP`) of an RV64 function
  record `f` (the certificate), point by point in the kernel (`Tactic/Safe.lean`).
* `nocompiler_check`: `Fn.check f c = true` the same way.
* `nocompiler_equiv X [assuming hs]`: `Rel.PartialEquiv` from a relational certificate `X`
  (`Tactic/Equiv.lean`).
* residual goals are named `residual_0`, `residual_1`, … (`Tactic/Symbolic.lean`).
* the same on AArch64 and ARMv7E-M (`Tactic/AArch64.lean`, `Tactic/Armv7EM.lean`): the goal's
  head (`NoCompiler.ISA.AArch64.Typed.Meets`, `NoCompiler.ISA.Armv7EM.Typed.Meets`, `NoCompiler.ISA.AArch64.Rel.PartialEquiv`, …) picks the ISA.
* `nocompiler_safe f assuming qs using h`: the residual proof `h` given beforehand.
* `set_option nocompiler.native true`: each part by `native_decide` instead of the kernel.
-/
