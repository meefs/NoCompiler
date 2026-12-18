# NoCompiler

NoCompiler is a typed assembly framework that enables AI agents to directly edit and optimize compiled binaries, with formal verification in Lean 4.

**Motivation**

- **Why limit AI agents to source code?**
	- AI agents can directly edit and modify machine code, regardless of the original programming language.
- **Why stop at compiler optimizations?**
	- AI agents can discover machine-code optimizations that conventional compilers miss.
- **Why trust AI-generated machine code?**
	- Formal verification can prove the correctness of AI-generated machine-code transformations.

**Our Answer: *Not Only Compiler***

- **Binary analysis toolkit**: Disassemble, decompile, and analyze existing binaries.
- **Typed assembly:** Assembly with function signatures, memory permissions, and loop invariants.
- **Formally verification in Lean 4:** Prove the correctness of binaries edited and optimized by AI agents.
	- **Mmemory safety:** Prove that the resulting machine code accesses memory safely.
	- **Functional equivalence:** Prove that the optimized machine code preserves the behavior of the original.
- **Verifiable compilation target:** Generate typed assembly from C, C++, and Rust.

**Architecture Support** ([matrix](docs/reference/support-matrix.md))

| Feature | RISC-V (RV64) | AArch64 | Thumb-2 (ARMv7E-M) |
|---|:---:|:---:|:---:|
| Typed assembly | ✅ | ✅ | ✅ |
| Memory safety verification | ✅ | ✅ | ✅ |
| Functional equivalence verification | ✅ | ✅ | ✅ (partial: finished runs) |
| Compilation from C/C++ | ✅ | ✅ | ✅ |
| Compilation from Rust | ✅ | ✅ | ✅ |

Below is an example of a typed RV64 function (grammar: [docs/reference/syntax.md](docs/reference/syntax.md)):

```asm
#: fn sum [ρ, n]
#:   in     a0: int(ρ), a1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  8 ∣ ρ
#:   out    a0: int
#:   stack  0
sum:
	li	a2, 0
	beqz	a1, .LBB0_2
.LBB0_1:
	#: inv [k] a0: int(ρ + 8n − 8k), a1: int(k), a2: int where 1 ≤ k ≤ n decreases k
	ld	a3, 0(a0)
	add	a2, a3, a2
	addi	a1, a1, -1
	addi	a0, a0, 8
	bnez	a1, .LBB0_1
.LBB0_2:
	mv	a0, a2
	ret
```

## 1. Install

Quick install (CLI and prebuilt Lean project):

```sh
curl -fsSL https://nocompiler.dev/install.sh | sh
```

Via Cargo:

```sh
cargo install nocompiler-cli
curl -fsSL https://nocompiler.dev/install.sh | sh -s -- --lean-only
```

From source:

```sh
cargo build --release -p nocompiler-cli
export PATH="$PWD/target/release:$PATH"
(cd lean && lake build NoCompiler)
```

## 2. Lean 4 Library

Write memory-safety and equivalence theorems about machine code directly in Lean 4 ([examples/lean](examples/lean)).

```lean
import NoCompiler.Tactic

-- Memory safety: `sum` (examples/typed/sum.s) meets its signature. Every run from an
-- admitted entry is memory safe, terminates and returns with the callee-saved registers.
theorem sum_meets (T : TokEnv) : Meets code [(0x1000#64, 36)] 0x1000#64 T sig := by
  nocompiler_safe fn        -- fn: the checker's per-point types (untrusted certificate)

-- Equivalence of two RV64 functions, given as machine words at 0x11120:
def codeL : Code := ⟨0x11120#64, #[0x02a50533#32,   -- mul  a0, a0, a0
                                   0x00157513#32,   -- andi a0, a0, 1
                                   0x00008067#32]⟩  -- ret
def codeR : Code := ⟨0x11120#64, #[0x00157513#32,   -- andi a0, a0, 1
                                   0x00008067#32]⟩  -- ret
-- Both return the same a0 and memory. The checker cannot decide "low bit of x·x =
-- low bit of x", so it is left as `residual_0` and proved by hand.
theorem parity_equiv : PartialEquiv codeL DL eL codeR DR eR
    (fun s => cert.Pre s ∧ cert.Uni codeL DL codeR DR eR s) cert.obs := by
  nocompiler_equiv cert assuming [hg_low_bit]
  case residual_0 =>
    goal_unfold
    rw [← low_bit_sq] at h
    ...
```

## 3. CLI

Main commands:

- `nocompiler compile`: build C, C++ or Rust into typed assembly and check it
- `nocompiler safe check`: check that typed assembly is memory safe
- `nocompiler safe prove`: prove memory safety of typed assembly in Lean
- `nocompiler equiv prove`: prove equivalence of two functions or binaries in Lean
- `nocompiler analyze`: disassemble, decompile and diff ELF, PE and Mach-O binaries

```sh
########## From Source Code (RV64) ######################
# Source → checked RV64 binary (checker only); add --prove for a Lean proof. Needs clang (C/C++)
# or nightly-2026-09-17 (Rust, see examples/typed/rust/README.md). Writes out/current/linked.elf, out/current/annotated.s, out/current/report.json.
nocompiler compile examples/typed/src/sum.c --function sum -o out/
nocompiler compile --manifest-path examples/typed/rust/fixtures/word_ops/Cargo.toml \
    --bin word_ops --function word_ops::read_word -o out/ --prove

########## Memory Safety Verification ###################
# `check`: checker-accepted (Rust checker). `prove`: Lean theorem (native_decide by default;
# --kernel-only on any command: kernel checking, standard axioms only; docs/trust.md).
nocompiler safe check examples/typed/sum.s
nocompiler safe prove examples/typed/sum.s
nocompiler safe check A.s B.s
# A compiled function as checkable text, tied to the object's bytes (docs/reference/cli.md)
nocompiler typed skeleton foo.o --function foo -o foo.s    # then add #: lines (typed annotate)
nocompiler typed verify-text foo.s foo.o

########## Functional Equivalence Verification ##########
# Request a Lean equivalence proof for two functions.
nocompiler equiv prove examples/equivalence/sum.s examples/equivalence/sum_endptr.s --prove --kernel-only
# Prove a linked program with FUNC replaced by a candidate (program scope).
nocompiler equiv prove ORIG.elf CAND.s --function FUNC

########## Binary Analysis Toolkit  #####################
# NoCompiler also provides a binary analysis toolkit supporting ELF,
# PE/COFF, and Mach-O binaries, with disassembly, decompilation,
# function and CFG recovery, IR lifting, and binary differencing.
nocompiler analyze funcs /bin/ls
nocompiler analyze decompile <binary> <symbol|address|all>
nocompiler analyze diff /bin/true /bin/false
```

## 4. Benchmarks

**Memory Safety Verification:** We evaluate NoCompiler on compiler-generated machine code from `musl` libc, verifying memory safety without modifying the original machine instructions.

<p align="center"><img src="media/bench-memory-safety.gif" alt="libc functions accepted by the Rust checker and checked in Lean on linked code: musl 1.2.5 RV64 23 of 29, AArch64 20 of 29; relibc RV64 20 of 29 (18 with the musl contracts as copied)." width="800"></p>

**Machine-Code Equivalence & AI-Driven Optimization:** AI agents can optimize machine code beyond `-O3`, cutting estimated cycles by up to 62%, and NoCompiler formally proves each rewrite equivalent to the original.

<p align="center"><img src="media/bench-equivalence.gif" alt="Estimated cycles relative to Clang 15 -O3 for six functions; AI-generated rewrites are up to 62% faster and proved equivalent in Lean 4" width="800"></p>

## 5. Trust

NoCompiler minimizes the trusted computing base (TCB) by proving the soundness of its checkers in Lean 4.

- **Trusted:** The Lean kernel, formal machine semantics, contract semantics, and user-assumed contracts.
- **Not trusted:** Compilers, assemblers, annotation generators, tactics, and proof authors.
- **RISC-V semantics:** Tested against LLVM, QEMU, and Sail, but not formally proved equivalent to Sail.
- **AArch64 semantics:** Based on [Google DeepMind's formal AArch64 model](https://github.com/google-deepmind/code-verification).

## 6. Citation

Our work-in-progress papers cover [memory safety](https://nocompiler.dev/paper/nocompiler-memory-paper.pdf) and [functional equivalence & AI-driven binary optimization](https://nocompiler.dev/paper/nocompiler-equivalence-paper.pdf). If you find NoCompiler interesting or useful in your research, please consider citing our work.

<details>
<summary>BibTeX</summary>

```bibtex
@misc{takahashi2026nocompiler_memory,
  title  = {Not Only Compilers: Typed {RISC-V} Assembly with Memory Safety Proved in {Lean 4}},
  author = {Takahashi, Hideaki},
  year   = {2026},
  url    = {https://nocompiler.dev/paper/nocompiler-memory-paper.pdf},
  note   = {Preprint}
}

@misc{takahashi2026nocompiler_equivalence,
  title  = {Not Only Compilers, But Also {LLMs}: Optimizing Machine Code Beyond {-O3}, with Equivalence Proved in {Lean 4}},
  author = {Takahashi, Hideaki},
  year   = {2026},
  url    = {https://nocompiler.dev/paper/nocompiler-equivalence-paper.pdf},
  note   = {Preprint}
}
```

</details>

## 7. License

NoCompiler is licensed under the Apache License 2.0. See [LICENSE](LICENSE).
