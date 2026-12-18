# What a result depends on

A NoCompiler result is a Lean theorem, or a verdict of a fast Rust checker. This page says what each kind of result trusts, which components are trusted, tested or untrusted, and which assumptions a theorem keeps as hypotheses.

```mermaid
flowchart TD
  thm["Lean theorem (VerifiedImg / Meets, PartialEquiv, TotalRefine)"]
  kernel["Lean kernel"]
  compiler["Lean compiler + runtime (native mode only)"]
  defs["definitions read by people: machine step, system-call model, Spec, ⟦σ⟧, PartialEquiv, TotalRefine"]
  isa["ISA models: decode + semantics"]
  hyps["hypotheses of the theorem (listed in the report)"]
  oracles["tested against QEMU, Sail, LLVM, upstream Arm model"]
  untrusted["untrusted: Rust checkers, inference, SMT solvers, compilers, assemblers, ELF readers, disassemblers"]
  thm --> kernel
  thm --> compiler
  thm --> defs
  defs --> isa
  isa -.->|"tested, not proved"| oracles
  thm --> hyps
  untrusted -.->|"produce certificates that Lean re-checks"| thm
```

## 1. Where a result comes from

| Source | Trusts |
| --- | --- |
| **Checker-accepted** (Rust checker only) | the Rust checker's implementation and rules, plus any assumed contracts or lemmas. Not a proof. |
| **Proved** (Lean) | the trusted base below, the theorem's hypotheses, and its axioms. In native mode also the Lean compiler. |
| **Proved by hand** (Lean) | the trusted base below. |
| **Assumed** (unsafe contract) | nothing is checked; every caller's guarantee is conditional on it. |

A Rust checker, an inference procedure or a solver only proposes certificates: a Lean checker that is proved sound (`check_sound`) re-checks them, and a wrong certificate is rejected, not believed. Proved results are therefore independent of the Rust code.

## 2. Proof modes

A checker verdict becomes a theorem by evaluating a Boolean checker on the program and its certificate (`Fn.check f code = true`, `ISA.RV64.Rel.checkVH … = true`, the ELF binding checks). Two modes:

| Mode | Selected by | The check runs as | Axioms accepted |
| --- | --- | --- | --- |
| **Native** (default) | nothing | `native_decide` / `bv_decide` | `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and the per-call `*._native.native_decide.ax_*` / `*._native.bv_decide.ax_*` |
| **Kernel-only** (high assurance) | `--kernel-only` on any command, or `NOCOMPILER_KERNEL_ONLY=1` | kernel reduction (`decide +kernel`, split into parts) | `propext`, `Classical.choice`, `Quot.sound` only |

Native mode trusts, beyond the kernel, the Lean compiler and runtime: the compiled code of the checker must compute what its definition says. It takes seconds to minutes where kernel reduction takes tens of minutes and gigabytes. Both modes refuse `sorryAx` and every user axiom, and every result lists the axioms its theorem uses; the report's `proof.trust` is `native` when any axiom beyond the standard three appears. Lean library users choose the mode with `set_option nocompiler.native true` (the CLI writes it into generated files).

Native evaluation is sound only for definitions whose compiled code is their definition. A check run by `native_decide` must therefore not reach an `@[implemented_by]` or `@[extern]` definition outside Lean's core. The library tactics refuse such a goal before evaluating it, and a test checks every checker the tools evaluate natively. The certificate searches (inference, the SMT bridge) do use `implemented_by`; they run only to produce certificates, never inside a native check.

### Hand-written facts

Local search compiles named path goals and RV64 rewrites in a separate
module and checks the final theorem's reported axioms. These results depend
on the local proof code and tools. A local report is unsuitable as a
third-party attestation.

For independent verification, rerun the proof with `NOCOMPILER_AUDIT_HAND=1`
in a clean, evaluator-controlled build. This is also the path taken by
explicit rewrite checks and kernel-only proofs. It derives an expected
proposition from the parsed
literals or rewrite patterns. The audit imports both as data with extensions
disabled and asks the kernel for definitional equality. A matching statement
does not by itself authorize an axiom. The audit checks the transitive axiom
list and scans untrusted modules for changes to elaboration. In native mode
it also checks the form of native Boolean equations declared there and runs
the computations again with Lean. Kernel-only mode skips native evaluation
and rejects dependencies on native axioms.

This is a proof check, not a process sandbox. Compiling submitted Lean and
running native computations can execute code. Use an isolated builder with
trusted tools, a clean module search path and an evaluator-owned input
contract. A locally computed hash records identity. Approval comes from
whoever controls the pin and the build environment.

## 3. Trusted base

| Component | RV64 | AArch64 | ARMv7E-M (Thumb-2) | How it is checked |
| --- | --- | --- | --- | --- |
| Lean kernel | ✓ | ✓ | ✓ | — |
| Lean compiler (native mode) | ✓ | ✓ | ✓ | — |
| Instruction decoding | own decoder | vendored DeepMind Arm model, unmodified | own decoder | RV64: `decode_encode` proved, compared with llvm-mc over a word sweep. AArch64: upstream's proofs and differential tests (LLVM, Unicorn, Sail). Thumb-2: compared with llvm-mc and an independent audit ([audit](audit/thumb2-isa.md)) |
| Instruction semantics | own model (RV64IM + Zba + Zbb, compressed) | vendored model; local extensions for dot product, integer multiply by element and binary32/binary64 SIMD conversion | own model | tested, not proved: random programs against QEMU and the Sail emulator (RV64), QEMU and LLVM (AArch64 extension, Thumb-2) |
| The machine step | fetch, decode, execute or system call | `HwStepUp` = upstream's `Arm64.Step` without hooks (proved equal against a pinned upstream) | `ISA.Armv7EM.Step` | by reading |
| System-call model | Linux `read`/`write`/`exit` with a trace | `SysContract`, Linux an instance | none | by reading ([memory-safety.md](specification/memory-safety.md)) |
| Result definitions | `Reach`, `Exec`, `Spec`, `VerifiedImg`, ⟦σ⟧ (`Meets`), `PartialEquiv`, `TotalRefine` | same shape | same shape | by reading ([specification/](specification/memory-safety.md)) |
| Shared memory and capability meaning | bytes little-endian, wrapping; regions and permissions byte by byte; one capability meaning parameterised by address width | same | same | by reading |
| Token definitions (`TokDef`) of an unsafe module | each is a claim about what the token's memory holds | | | by reading |

### 3.1 Trusted files

The rows above are these Lean files. Everything under `lean/isa/` is model: read it. Outside it, only the
definitions named here are trusted; the lemmas in the same files are checked by the kernel.

| Files | What to read |
| --- | --- |
| `lean/isa/shared/NoCompiler/Machine/Memory/Basic.lean`, `Machine/Memory/Access.lean` | bytes, little-endian `readLE`/`writeLE`, `Region`/`Perm`/`Dom` for an address width |
| `lean/isa/shared/NoCompiler/Machine/Word64.lean` | 64-bit `Word`/`Byte`/`Reg`, the operation vocabulary and its meaning (`evalR` … `loadVal`; also the vocabulary of the relational checker's terms), 64-bit `Region`/`Perm`/`Dom`/`Code`, `fetchMem` |
| `lean/isa/rv64/NoCompiler/ISA/RV64/{Isa,Machine}.lean` | RV64 instructions, decoder, state and `exec` |
| `lean/isa/armv7em/NoCompiler/ISA/Armv7EM/Isa.lean` | Thumb-2 instructions and decoder |
| `lean/isa/aarch64/Arm64/Trusted/ISA/*` | vendored Arm model (unmodified, pinned commit) |
| `lean/isa/aarch64/NoCompiler/ISA/AArch64/Ext/{Dot,Instr}.lean` | the AArch64 extension layer |
| `lean/NoCompiler/ISA/RV64/{Step,Env}.lean` | `Code.instr`, `Step`, `Final`, `Exec`; the system calls (`Sys`) |
| `lean/NoCompiler/ISA/AArch64/Model/{Machine,Adequacy,Env}.lean` | `Step`, `Exec`, `HwStep`, `SysContract`, and the lane and FPSR semantics of `simdFpCvt64` |
| `lean/NoCompiler/ISA/Armv7EM/Model/Machine.lean` | `Step`, `Exec` |
| `lean/NoCompiler/Core/{Reach,Equiv,Refine}.lean` | `Reach`, `Exec`, `Run`, `PartialEquiv`, `TotalRefine` for any step relation |
| `lean/NoCompiler/ISA/<ISA>/Spec.lean` | `Spec`, `VerifiedImg` |
| `lean/NoCompiler/ISA/<ISA>/Typed/Sem.lean`, `lean/NoCompiler/Typed/Semantics/CapabilityW.lean` | `Meets` (⟦σ⟧), the meaning of capabilities, `TokDef` |
| `lean/NoCompiler/ISA/RV64/Rel/Equiv.lean`, `ISA/{AArch64,Armv7EM}/Rel/Spec.lean` | RV64 `Run`, `Obs.Eq`, `PartialEquiv`; the AArch64 and Thumb-2 forms |
| `lean/NoCompiler/Deployment/Linux/RV64/Process.lean` (+ `Linux/Common/Effects.lean`) | the Linux process step, for deployment theorems only |

Not in the list, so not trusted: `Rel/` (checkers, symbolic execution, certificates, reordering, summaries), `Typed/` checkers,
`ISA/<ISA>/{Lowering,Typed,Rel}` apart from the files above, and `Deployment/` apart from the process model: each is
used only through a soundness theorem whose statement is in the trusted definitions.

## 4. Not trusted

- **Compilers and assemblers** (clang/LLVM, rustc, GNU as): results are about the instructions in the image, whatever produced them.
- **Annotations and whoever wrote them**: the checker re-checks them; a wrong one causes rejection.
- **Rust checkers and inference** (typed checker, relational checker, certificate search, Presburger and linear-algebra searches): their output is a certificate checked by a Lean checker proved sound. They are trusted only for checker-accepted verdicts.
- **SMT solvers** (z3, Bitwuzla): used to find certificates and refute candidates; nothing they say enters a proof.
- **ELF readers and disassemblers**: the tools find functions and symbols with their own readers, but the theorem is about bytes that a Lean check binds to the file (the binding check parses the ELF file inside Lean).
- **The program logic, checker soundness and adequacy theorems**: proved from the definitions.
- **The binary analysis toolkit** (`nocompiler analyze`): nothing it computes is an input to a proof.

## 5. Assumptions a theorem keeps

What a theorem cannot prove it states as hypotheses, and the report lists each one with its kind and Lean statement:

| Kind | Meaning | Examples |
| --- | --- | --- |
| `input-precondition` | what the caller guarantees about the inputs | a signature's precondition at each entry, the entry state |
| `deployment` | how the binary is loaded and launched | the image is loaded (`Code.Loaded`), nothing writable overlaps it (`Protected`, W^X), memory is mapped (`Mapped`), both processes are launched alike |
| `environment` | the system the process runs in | the kernel's answer depends only on what a call reads; one thread, no signals, no MMIO |
| `original-program-obligation` | a property of the original program's own run, not proved here | it never faults, it terminates, it never jumps into a replaced region except at its entry |
| `candidate-obligation` | a property of the candidate not proved here | the bytes it reads miss the replaced region |
| `checked-by-tool` | a Boolean check over the ELF bytes that the Rust tool ran instead of Lean | the whole-binary image scans of a replacement (CFI, call sites, region words, dead maps); `--kernel-scans` decides them in Lean instead |

Obligations about the programs (`original-program-obligation`, `candidate-obligation`) can be discharged by further proofs, for example from a typed certificate of the original; `checked-by-tool` hypotheses can be re-checked in Lean; the rest are assumptions about the world. [replacement.md](specification/replacement.md) lists the hypotheses of whole-program theorems in detail.

## 6. Known gaps

- Checker-accepted results trust the Rust implementation, and so do `checked-by-tool` hypotheses (image scans of whole-program replacement, unless `--kernel-scans`).
- The ISA semantics are tested against QEMU, Sail and LLVM, not proved equal to an official specification.
- That the processor implements the model (and the ISA extensions used) is outside NoCompiler.
- AArch64 and Thumb-2: no exceptions, interrupts or MMIO. The AArch64 model accepts unaligned ordinary loads and stores ([memory-safety.md](specification/memory-safety.md)).
- RV64 partial (`MeetsP`) proofs are exported for leaf functions only; the Lean theorem also covers calls whose callee hypotheses hold.
