# QuantLib verification

[Benchmark results](README.md) · [Replay instructions](REPRODUCING.md) ·
[Function contracts](#function-entry-to-return) · [Trust model](#trust-model) ·
[TbMult path checker](#tbmult-with-the-aarch64-path-checker)

## Proof scope

[QuantLib.All](lean/QuantLib/All.lean) imports the seven proofs. Each exposes
`Core.RelSim`, `Core.RegionRefines`, `Core.PartialEquiv` and
`Core.CondTotalRefine` for its region. The statements relate runs under the
module's entry conditions. Conditional termination depends on an original run.
They do not establish whole-library equivalence, loader correctness or pricing accuracy.

| Region | Original entry | Observation and boundaries |
| --- | --- | --- |
| [Sobol trailing ones](lean/QuantLib/SobolEquiv.lean) | `0x9fe69c` | At `0x9fe7a4`, x9, all GPRs except x8/x10, memory, SP, vector registers, PSTATE and FPSR agree. |
| [PathIndependentCache get](lean/QuantLib/CacheEquiv.lean) | `0xd2d598` | Fast return preserves x0, x18–x30 and SP, excluding the 64 bytes of saved registers in `InFrame` and the code zone. Cold paths match at their transfer points. |
| [TripleBand mult](lean/QuantLib/TbMultEquiv.lean) | `0xa3af70` | Loop exit, SP, x18–x30 and memory outside the excluded zone. |
| [TripleBand apply](lean/QuantLib/TbApplyEquiv.lean) | `0xa3b4b0` | Normal exit excludes dead x26. Two null-pointer assertion transfers have separate exit observations. |
| [NinePoint apply](lean/QuantLib/NpApplyEquiv.lean) | `0xa35b3c` | Exit, SP, memory and x0, x19, x22, x24–x27, x29 and x30. |
| [Direct Thomas](lean/QuantLib/ThomasDirectEquiv.lean) | `0xa3bc84` | Normal exit at `0xa3bd74`, SP, x19–x30, d8/d9 and memory including scratch. |
| [Indirect Thomas](lean/QuantLib/ThomasIndirectEquiv.lean) | `0xa3b968` | Same normal exit with x20–x30. The following epilogue overwrites x19 before use. |

Sobol uses the AArch64 `Step` relation with the two code slices and `Perm.top`.
The six hooks use [HwStep with noSyscalls](lean/QuantLib/Steps.lean) and
`Code.LoadedA` hypotheses. The linked modules specify register, memory access,
permission, separation and termination assumptions. `MemZ Z` compares bytes
outside the excluded code zone Z. The function theorems use `Binding.zone L` for Z. The apply proofs require non-faulting
original exits. The Thomas proofs restrict original exits to normal returns.
They cover guard failure and recomputation after scratch writes, including
the indirect transpose check. See `orig_direct_overwrites_scratch` and
`orig_indirect_overwrites_scratch`. A zero-pivot throw is tested empirically.
C++ exception propagation and unwinding are outside the region proofs.

Floating-point equality concerns the observed bit patterns under the modeled
AArch64 operations. The floating-point kernels exclude FPSR from their exit
observations. Code that reads cumulative flags, enables traps or depends on
other floating-point environments needs additional analysis.

### Function entry to return

Each `*_totalRefineFunction` theorem uses `Core.RegionRefines.totalRefineFunction`
to prove `Core.TotalRefine` for hardware execution up to the incoming link
register. This is directional refinement for the indicated paths. It proves
candidate termination and matching observations given the original trace and
the stated safety conditions. It does not prove termination on arbitrary
inputs or coverage of every path through the six C++ functions.

| Function and symbol entry | Covered path and return observation |
| --- | --- |
| [Sobol](lean/QuantLib/SobolFunction.lean) `0x9fe65c` | Pure bit search with positive dimension. Three shared instructions overwrite x8 and x10. The remainder returns with `AgreeExcept` including x0 and memory outside Z. |
| [Cache](lean/QuantLib/CacheFunction.lean) `0xd2d598` | Normal return of the search. Compares x0, x18–x30, original SP and memory outside Z and the 64-byte save area. The separate conversion to standard `Obs.Eq` for empty Z allows the full 560-byte frame. |
| [TripleBand mult and apply, NinePoint apply](lean/QuantLib/Functions.lean) `0xa3af10`, `0xa3b418`, `0xa35aa0` | Normal computational paths through the respective cuts. Compares SP, x19–x30 and all bytes outside Z, including indirect result storage. |
| [TripleBand solve_splitting](lean/QuantLib/Functions.lean) `0xa3b8d4` | Separate direct and indirect paths with the same observation as the stencils. The shared epilogue includes the final result store. |

[Path](lean/QuantLib/Function.lean) specifies the original prefix, normal
region exit, saved return address, code loading and stack access conditions.
[UnchangedStep](../../../lean/NoCompiler/ISA/AArch64/Model/Unchanged.lean)
requires a successful lowered trace on the original, including any calls
through the PLT. Fetches and reads on that trace must miss Z. Agreement
requires identical memory metadata, including permissions inside Z.
The proof constructs the other trace by lowering congruence. The arithmetic,
aliasing and data-access facts at the cut remain premises. Some involve all
reachable original accesses or require safety for any candidate run.
[Epilogue](lean/QuantLib/Epilogue.lean) checks the shared instructions and
propagates live GPR requirements backwards. The stencil and solver return
observations omit vector registers, caller-saved registers and FPSR.

[Binding](lean/QuantLib/Binding.lean) checks parsed AArch64 images using
`sameOutsideZFast` and per-slice `rvBind`. Z includes the converted program
header, overwritten instruction words and the new segment with padding.
[BoundRegions](lean/QuantLib/BoundRegions.lean) derives loaded code and
byte agreement from image mappings and equal non-executable data outside Z.
The proofs use link-time addresses with zero load bias. Dynamic relocation,
the allocator and the operating system are outside this verification.

## Trust model

The [library audit](../../../crates/nocompiler-proof/examples/audit_library.rs)
uses NoCompiler's native policy, replays native equations and checks dependencies
of 44 public results. It trusts the machine model and its imports. Contracts
are reviewed in source, with no independently supplied expected statement.
Dependencies include `propext`, `Classical.choice`, `Quot.sound` and generated
`_native.bv_decide.ax_*` equations. This requires native evaluation.

## TbMult with the AArch64 path checker

### Arbitrary fast-path lengths and array addresses

[TbMultLoop.lean](lean/QuantLib/TbMultLoop.lean) covers every
`2 ≤ n < 2^32` satisfying the kernel's 15 separation checks. Each of the
seven arrays has its own base. Input arrays may overlap one another.
The path checker explores one iteration of each loop on the ELF words
in `QuantLib.Code`, retaining each load's position in the sequence of
stores. This lets the proof reuse `Stencils.tbMult_full_equiv` for
separation and store reordering without repeated alias queries.

The Lean invariant relates the scalar element index to x9 and the NEON
byte offset to x0. It tracks pointers, the loop limit and memory after
each iteration. The checker also verifies the exit dispatch at
`0x1f00318` and the shared scalar tail in the patched image for odd n.
Changing the first vector FMUL to FADD fails the symbolic check.

* `TbMultLoop.hybrid` proves equal output bytes from a shared initial byte
  view. `hybridZ` allows distinct images agreeing outside Z and uses the
  existing `MemOk` witness to keep input reads outside Z. Both prove
  running status at `0xa3afac` and equality of x18–x30 and SP.
* Both loop lemmas start after the guards and take completed
  `Step c Perm.top` runs. [TbMultEquiv.lean](lean/QuantLib/TbMultEquiv.lean)
  supplies these runs on the fast path. Each `Traced` step records hardware
  execution and its decoded instruction. `hardware` projects the progress
  proof and `replay` derives the checker runs up to the segment exits.
  The fast path uses `hybridZ` to establish `ExitObs` for both parities.
  Hardware execution also preserves the unused raw register slot 31,
  which the checker observes as SP in its architectural numbering.
* `tbMult_regionRefines` and `tbMult_totalRefineFunction` use this result
  through `tbMult_match_run`. The hardware proof still handles entry
  checks, fallback and candidate progress. The region contract requires
  no new return-address alignment or candidate termination assumption.
  The CLI certificate below remains bounded.
* The three checker results (`checked_ok`, `hook_ok`, `last_ok`) use only
  the standard three axioms. The two composed results also use four native
  `bv_decide` equations from `Guards` and `IEEE`.

### Four elements with a hand-written cut

The bounded experiment compares four scalar iterations with two NEON
iterations. The seven arrays occupy consecutive 32-byte slices in x10 through
x16 order. Their base and all input bits are symbolic.

* [TbMultHybrid.lean](lean/QuantLib/TbMultHybrid.lean) runs the AArch64
  path checker directly on the two loop bodies from `QuantLib.Code`.
  `Gen.sideRun_sound` connects each symbolic result to a completed
  `Step c Perm.top` run. The proof handles the different exit PCs
  (`0xa3afac` and `0x1f00318`) separately and checks running status,
  x18–x30, SP and every memory byte. The audit of `TbMultHybrid.hybrid`
  reports only `propext`, `Classical.choice` and `Quot.sound`.
* [tb_mult_hybrid.py](tb_mult_hybrid.py) extracts the same loop words from
  the built libraries and wraps them with register setup and a return for
  the CLI. [tb_mult.cert](tb_mult.cert) checks the midpoint. Counting the
  initial arrival, visit 3 on the left and visit 2 on the right coincide
  after two elements. The CLI proves partial equivalence in kernel mode.
  Changing the first vector FMUL to FADD causes rejection at that cut
  (`unknown`). This negative test checks the verdict only.

Run from the repository root after building the release CLI and the two
libraries, using AArch64 GNU as and ld for the wrappers.

```sh
(cd lean && lake build QuantLib.BoundRegions)
python3 -B benchmarks/optimization/quantlib/tb_mult_hybrid.py --work /tmp/ql-work
```

Both results assume a shared initial data state and completed runs.
The general hardware proof in `TbMultEquiv` still handles arbitrary lengths,
the runtime separation guards, fallback, odd tails and distinct code images.
On the raw loop ranges a certificate with 15 separation conditions timed
out at 45 seconds. The two fall-through exits also require an explicit
endpoint relation. The bounded checks needed no extra `--lemmas` goals.

## Exploratory CLI runs

[probe.py](probe.py) runs exploratory `equiv check --strategy path` on the
linked ranges with `--infer rust` or `--infer lean`. The default CLI observation
and contiguous ranges omit some hooks and disjoint paths. These runs use the
release build of this branch. On upstream `07ea1b546` the six placed ranges
are rejected before inference because they lie outside `.text`.

The Rust sampler now skips the unreachable Sobol call and accepts lifted FP
operations. Sobol has one loop on the left and none on the right. Indirect
Thomas has two and six, respectively. Direct Thomas exceeds the 256-instruction
sampling limit. Cache, mult and both apply regions produced no complete matching
sample pairs. NinePoint took about 186 seconds for 220 cut choices in Rust,
including 2,402 solver queries. A sample that jumps out of the selected range
cannot stand in for a return to the caller.

Lean reported the first out-of-domain PC on the original side for Cache
(`0xd2d798`), TripleBand apply (`0xa3b514`), direct Thomas (`0xa3bdb0`) and
indirect Thomas (`0xa3ba80`). Sobol, mult and NinePoint reached the 120-second
process timeout. These probes do not establish a counterexample or replace the
proofs above.
