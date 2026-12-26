# Command line

`nocompiler COMMAND --help` lists the options of each command. The standalone `nocompiler-typed` and `nocompiler-rel` binaries take the same arguments as the unified commands.

## 1. Commands

| Group | Commands | What it does |
| --- | --- | --- |
| `safe` | `check`, `prove` | memory safety of typed assembly (one file, or several linked by direct calls) |
| `equiv` | `check`, `prove`, `cert …` | equivalence or refinement of an original and a candidate at every scope ([scopes](#9-equivalence-scopes)); `cert` works on certificates |
| `typed` | `skeleton`, `annotate`, `verify-text`, `image-proof` | turn a compiled function into typed assembly tied to the object's bytes; `image-proof` exports a linked address range as a Lean module |
| `proof` | `export`, `check`, `inspect` | Lean artifacts: export definitions and open obligations (`-o OUT.lean`: a program's region, and a candidate, bound to the ELF bytes, for proofs written against the library ([guide](../guides/lean-library.md)); `--modules`: the replacement modules unbuilt), check a hand proof, show a theorem's statement and axioms |
| `compile` | | C, C++ or Rust → checked RV64, AArch64 or Thumb-2 code ([guide](../guides/compile.md)) |
| `analyze` | `info`, `funcs`, `disasm`, `decompile`, `diff`, … | the binary analysis toolkit; nothing it computes is an input to a proof |

The verbs mean the same in every group:

- **`check`**: the fast Rust checker. Success is *checker-accepted*: it trusts the checker's implementation and never claims a proof.
- **`cert infer`**: a search for a certificate. Its output is a candidate, checked later.
- **`prove`**: a Lean proof. Exit 0 only when the theorem is established (built, checked, axiom report clean); anything else is a non-zero exit with the reason.
- **`export`**: the Lean definitions and the obligations still open, without proving them.

Shared option names: `--target`, `--image`, `--certificate`, `--timeout`, `--mem`, `--json`. Strategy options (`--strategy auto|dag|path|bitvector`, `--infer`, …) choose how a proof is searched for; the report's theorem and its class (`partial`, `total`, `total-left`) state what was proved.

## 2. Proof modes

Every `prove` command runs the checker's final evaluation with `native_decide` / `bv_decide` by default; the theorem then also trusts the Lean compiler, and its extra axioms are reported. `--kernel-only`, anywhere on the command line (or `NOCOMPILER_KERNEL_ONLY=1`), selects the high-assurance mode: kernel checking, standard axioms only, much slower on large checks. Both modes refuse `sorry` and user axioms. [trust.md](../trust.md) says what each mode trusts.

## 3. Inputs

- `safe check` and `safe prove` read typed assembly ([syntax](syntax.md)); for Thumb-2 also Lean `Armv7em.Fn` modules (`.lean`). The target comes from `--target riscv64|aarch64|thumb` (aliases `thumbv7em`, `armv7em`, `armv7m`, `cortex-m`), else from the ELF header of `--image`, else from the source; RV64 is the fallback.
- Several files are checked as one group: each file is parsed separately (local labels keep their scope), repeated declarations must agree, each safe declaration needs a definition in the group, and duplicate definitions and cycles through safe functions are rejected.
- Against a linked executable: `--image LINKED.elf --export-lean OUT.lean` (all ISAs). `--certs` also checks recorded per-point certificates and writes `OUT.lean.certs.lean`. Without `--image`, `safe prove FILE.s[:F1,F2]` proves each RV64 function on its own.
- `equiv check` / `equiv prove` take two `FILE.s[:FUNCTION]` or linked `FILE.elf:FUNCTION` / `FILE.elf:START:END` inputs (ELF64 RV64/AArch64, ELF32 Thumb-2; the Thumb bit of a function symbol is dropped). `--target` resolves ambiguous assembly. `equiv cert infer --left FILE:ENTRY:SIZE --right …` proposes a certificate for two linked RV64 ranges (decimal or `0x` numbers).

```sh
nocompiler safe check a.s b.s                                            # a group of files
nocompiler safe prove --target thumb caller.s callee.s --image linked.elf --certs --export-lean Linked.lean --timeout 120 --mem 4G
nocompiler safe prove --target aarch64 a.s b.s --image linked.elf --export-lean OUT.lean --certs
```

## 4. Exit codes

| Command | 0 | 1 | 3 | Other |
| --- | --- | --- | --- | --- |
| `safe check` | checker-accepted | rejected | invalid input, artifact I/O error | |
| `safe prove` | the selected proofs succeeded | a proof was not established | unreadable source, unknown function, result-file error | |
| `typed verify-text` | `matches` | `differs` | invalid input | |
| `equiv check` | `checker-accepted` | `unknown` | unreadable sources, linked-range load error | |
| `equiv cert infer` | candidates found | no candidates | linked-range load error | |
| `equiv prove` | `proved` | `unknown`, `not-established`, `proof-mode-mismatch` | unreadable or mismatched inputs, bad output registers, unsupported options | **4** `unsupported`, **5** `resource-limit`, **6** `tool-error` |
| `proof check` | `proved` | `not-established` (with `reason`) | invalid input | **5** timeout/memory, **6** tool error |
| `proof inspect` | `inspected` | Lean did not reach the audit | invalid input | |
| `proof export` | `exported` (`generated` with `--modules`) | | invalid input, no candidate | **4** `unsupported`, **6** `tool-error` (`--modules`) |

Usage errors exit **2**; `--help` exits **0**.

## 5. Output

**`safe check` / `safe prove`**
- `--ledger FILE` writes JSON: `schema_version`, `target`, `checker_status`, `status` (`checker-accepted`, `checker-rejected`, `proved`, `unknown`), and `proof_attempt` when a proof was requested.
- Each function's evidence is `total` or `partial`. Partial evidence (`MeetsP` on RV64, `MeetsFP` on AArch64) gives safe execution for every finite prefix and the postcondition at a final state; only total evidence gives termination ([memory safety](../specification/memory-safety.md)).
- One rejected function makes the command exit 1, but other functions can still be accepted or proved: check each function's evidence and assumptions. An accepted file may rely on assumed contracts, or contain no safe body at all.
- Without `--image`, `safe prove` writes JSON Lines, one row per function (`--out FILE`); `--ledger-from` rebuilds a ledger from such a file without re-checking it.
- For both linked images and per-function proofs, `safe prove --timeout SECONDS --mem SIZE` limits each Lean job individually, including certificate generation. Flags override `KERNEL_TIMEOUT` and `KERNEL_MEM`. Defaults are 3600 seconds and 4 GiB per job.

**`typed verify-text --json`**: `matches` or `differs`, with rules and line numbers. It only ties the text to the object; it proves nothing about the contract.

**`equiv check`**: the checker's verdict on two functions, without a Lean theorem (`checker-accepted` at best). `equiv check --sides` reports the linked images and labels only. **`equiv cert infer --json`** reports a sampled divergence when it sees one; without `--json` it prints certificate text.

**`equiv prove`**: one versioned JSON object.
- Explicit ELF ranges give `region-proved` for a successful slice proof. This is conditional evidence at the selected entry, with no guarantee about the continuation.
- For two matching linked AArch64 ranges or named functions in exact mode, `--scope function` replays the enclosing function under the fixed register, SIMD, NZCV and memory observation contract. Each selection must identify one enclosing function. Named functions may differ in size and address unless `--in-place` is requested. Explicit address ranges always require matching placement and size and agreement outside the selected window. A successful replay reports `function-proved` for changed code and `unchanged` otherwise. The theorem compares finished runs from the function entry. It does not establish termination, memory safety or whole-program correctness.
- For straight-line AArch64 leaf functions, request `--scope function --property refinement` on two linked function symbols or matching edit windows. Lean checks the same fixed observations, the decoded steps from each entry through a return via x30, and exact FPSR preservation. The resulting `RelCheck.contextual_refinement` theorem includes a matching candidate execution for every finished original execution. Both sides must terminate under the modeled common entry and unrestricted memory permissions. A failed return proof cannot fall back to partial equivalence. This route requires each intermediate step to advance by four bytes and preserve x30 and FPSR. The placement checker currently accepts register-only operations and returns. Its theorem quantifies over independent aligned load biases and separate loaded memories. The return address must lie outside both link-time and runtime function domains. Loops, calls and data accesses are unsupported here. Memory safety, timing and redistribution remain unverified.
- For relocation-free AArch64 leaf functions in `.o` and regular `.a` files,
  combine `--in-place --scope function --property refinement`. The path
  checker verifies the canonical function once. Lean transports its runs
  to independent aligned section placements under byte-loading hypotheses.
  The common LR must lie outside both placed and both canonical domains.
  The supported instruction subset excludes external calls and data references.
  With `--keep DIR`, the proof module exposes `ObjectProof.canonical`.
  The Lean theorem `AArch64Canonical.linkRefinement` applies it to linked
  executable bytes at independent virtual addresses and load biases.
  Each execution starts with its own loaded memory. The checked instruction
  subset preserves each memory separately. The result uses `Core.TotalRefine`.
  See `crates/nocompiler-rel/tests/region-context.sh` for a two-ELF and shared
  object example. A successful object proof alone certifies no final link.
  Dynamic symbol resolution and whole-library redistribution remain unverified.
- Compare two independent leaf functions directly with `equiv prove original.o:f edited.a:f`.
  The canonical path requires supported instructions and relocation-free code.
  It checks partial equivalence and leaves bytes outside the functions unconstrained.
  To check a patch window instead, use `equiv prove original.a:f edited.a:f --in-place --object-offset 4 --object-size 4 --scope function`. The offset and size restrict the writable bytes. The proof covers the entire symbol, including the prefix and continuation. The canonical checker supports a subset of AArch64, uncompressed RV64 and Thumb leaf functions with a modeled return. The certificate must observe all general-purpose registers and memory, with no added input conditions. The two placements can differ. The return address must lie outside the placed and canonical functions. The default guarantee is partial and conditional on the modeled placement and entry state. It does not certify a final link or redistribution.
- The ordinary path checker uses the same certificate and soundness rules
  for linked and relocatable input on RV64, Thumb and AArch64. File readers
  supply code, entry addresses and domains. Placement lemmas restrict which
  instruction sequences and contracts can be transported. Annotated typed placement is described below. Floating-point and loop reordering
  proofs do not yet have ET_REL transport.
  For Thumb shared images, select a named, sized Thumb function in `.text`.
  The reader rejects relocation tables and ARM-mode functions. This checks
  the code under the Armv7E-M model at its link-time address.
- Read `status` first: `proved` means a Lean theorem; `checker-accepted` means checker evidence only (that is `equiv check`).
- `scope` (`function`, `region`, `program`, `deployment`) and `property` (`equivalence`, `refinement`) say what the theorem is about ([scopes](#9-equivalence-scopes)); the proof class (`partial`, `total`, `total-left`) and the `mode` (`native` or `kernel`) say how. With `--kernel-only` a theorem not in kernel mode is `proof-mode-mismatch`.
- If the checker accepts but Lean does not establish the theorem, `checker_verdict: accept` and `verdict: not-proved` distinguish the two stages, and `proof_failure` names the stage and reason.
- Memory cap per job: 4 GiB (`--mem` or `REL_MEM`).

### 5.1 What `unknown` means

A rejected certificate, an unsupported path or a failed search leaves the claim unknown. A random sample with differing results is only a candidate counterexample: the input must satisfy the precondition and both runs must be reproducible.

## 6. Lean proofs: `proof export`, `proof check`, `proof inspect`

```sh
nocompiler proof export ORIG.elf:FUNC CAND.s [--name NAME] [--lean-dir DIR] [--overwrite]
nocompiler proof check FILE.lean --theorem NAME [--for ORIG.elf:FUNC --candidate CAND.s] [--kernel-only] [--timeout SECONDS] [--mem 8G] [--json]
nocompiler proof inspect FILE.lean --theorem NAME [--json]
```

`proof export` writes the region's Lean definitions and the obligation a hand proof must give, whatever the checkers say about the pair (RV64; a candidate is required). It proves nothing and reports `exported`.

`proof check` compiles FILE as its own module and audits it in a separate Lean process. It reports `proved` (exit 0) only when NAME is a theorem of FILE, its axioms are `propext`, `Classical.choice`, `Quot.sound` and the compiler axioms of `native_decide` / `bv_decide` (with `--kernel-only`: the first three only), and FILE declares nothing that changes elaboration. With `--for`, NAME must state — up to definitional equality — the statement generated for those ELF bytes and that candidate, and the files must be unchanged when the check ends (their SHA-256 is in `artifacts`). Anything else is `not-established` with a `reason` (`audit-failed`, `build-failed`, `invalid-input`, `timeout`, …).

`proof inspect` runs the same audit and prints its findings (axioms, untrusted modules, violations) without a verdict.

## 7. Compiled objects: `typed skeleton`, `annotate`, `verify-text`

These take a function from a relocatable object (`.o`) to the checkers and keep the text tied to the bytes. `nocompiler compile` runs the whole pipeline for supported C, C++ and Rust.

```sh
clang --target=riscv64-linux-musl -march=rv64im_zba_zbb -mabi=lp64 -mno-relax -O2 \
      -ffunction-sections -fdata-sections -c memchr.c -o memchr.o
nocompiler typed skeleton memchr.o --function memchr -o memchr.skel.s
nocompiler typed annotate memchr.skel.s memchr.ann -o memchr.s     # add the #: lines
nocompiler typed verify-text memchr.s memchr.o --ann memchr.ann    # still the compiled code?
nocompiler safe check memchr.s --object memchr.o
```

**`typed skeleton OBJ.o --function SYM [--target riscv64|aarch64] [-o OUT.s]`** writes the function as assembly that clang re-assembles to the same bytes and relocations.
- Branch targets become labels: `.L<sym>_<offset>` (RISC-V), `.Lo<offset>` (AArch64).
- Relocations are written with their symbols. RISC-V: `call`/`tail`, `%pcrel_hi`/`%pcrel_lo` (with a `.Lpcrel_<offset>` label), branch and `jal` targets. AArch64: `bl`/`b`, `adrp`, `:lo12:`. Any other relocation is an error (exit 3).
- Local data the function references is copied after it with the object's flags and bytes. On AArch64 each copied `.rodata.X`/`.data.X`/`.bss.X` defines a label `X` with dots replaced by `_`.
- Every instruction line ends in `# <offset>: <word>` (RISC-V) or `// <offset>: <word>` (AArch64), in llvm-objdump's spelling.

**`typed annotate SKELETON.s SPEC [-o OUT.s]`** inserts annotation lines from a `.ann` file:

```text
# lines before the first block are the header
#: fn memchr [s, n]
#:   in a0: int(s), a2: int(n)
[at .Lmemchr_1c]
#: inv [p, m] a0: int(p), a2: int(m) where ...
```

`[header]` may start the header explicitly; `[at LABEL]` lines go after that label. A block for a missing label, or a second block for a label, is an error (exit 3).

**`typed verify-text FILE.s OBJ.o [--function SYM] [--ann SPEC]`** checks that the file is exactly the object's function. Each difference is printed as `FILE:LINE: [rule] message` (exit 1); a match exits 0.

| Rule | Checks |
| --- | --- |
| `text-skeleton` | the file is the skeleton plus `#` lines; with `--ann`, exactly `annotate(skeleton, SPEC)` |
| `text-assemble` | clang (`$CLANG`) assembles it |
| `text-bytes` | the function's bytes equal the object's |
| `text-reloc` | same relocations (offset, type, symbol, addend) |
| `text-data` | every data section has the object's type, size and bytes |
| `text-encoding` | every `<offset>: <word>` comment matches the object |

`safe check FILE.s --object OBJ.o` compares only the checked instructions.

## 8. Equivalence: `equiv prove` options

```sh
nocompiler equiv check examples/equivalence/sum.s examples/equivalence/sum_endptr.s            # verdict
nocompiler equiv prove examples/equivalence/sum.s examples/equivalence/sum_endptr.s            # theorems
nocompiler equiv prove examples/equivalence/copysum_l.s examples/equivalence/copysum_r.s --cert examples/equivalence/copysum.rel
nocompiler equiv check examples/equivalence/sum.s examples/equivalence/sum_wrong.s             # why not equal
```

`equiv prove` writes a module stating `partial_equiv`. If both files carry signatures the type checker accepts, it also states `total_equiv`, and `total_equiv_left` when the candidate's signature asks no more than the original's ([equivalence](../specification/equivalence.md)).

| Option | Meaning |
|---|---|
| `LEFT.s[:fn] RIGHT.s[:fn]` | the two functions |
| `--outs a0,a1` | result registers (default `a0` on RV64, `x0` on AArch64; `''` for `void`) |
| `--zone N` | dead stack bytes below the entry `sp` (default: the larger signature `stack`) |
| `--entry-zone N` | the right entry memory may differ from the left one in the N bytes below `sp` (RV64) |
| `--pre TERM` | extra entry fact (repeatable), on every ISA in the certificate notation with entry registers by name (`--pre 'a1 <u 2**32'`, `--pre 'x0 + 8*x1 <=u sp'`) or as a parenthesized Lean `Tm` term |
| `--cert FILE` | use this certificate |
| `--infer rust\|lean` | the certificate proposer (default: Rust; the Lean proposer only with `--infer lean`) |
| `--lemmas FILE.lem` | rewrite lemmas; its `(goal …)` items are path-checker goals proved by hand (`--goal-secs N`, `--goal-rounds N`) |
| `--strategy auto\|dag\|path\|bitvector` | the checker: `auto` (default) tries the shared-graph checker, then the path checker; `dag` only the shared graph; `path` only the path checker; `bitvector` the RV64 loop-free bit-vector checker |
| `--region REG:OFF:LEN[:ro]` | memory regions for the shared-graph checker |
| `--approx EPS` | AArch64: error-bounded equivalence; the `--fp-out` outputs may differ by at most `EPS` (`1e-9`, `3/4`, `2^-30`); every `--fp-*` option needs it (a usage error otherwise). Its Lean jobs run under `--timeout` and `--mem`, like the exact path's |
| `--fp-out ADDR\|dJ\|vJ.I` | with `--approx`: a floating-point output, its address over the entry registers, a register `dJ` (`sJ` with `--fp32`; `d0`: a returned `double`) or a lane `vJ.I` (a returned `float64x2_t` / `float32x4_t`) (repeatable); `OUT@ABS` or `OUT@ABS,REL` gives that output its own tolerance `\|L - R\| <= ABS + REL·\|L\|` |
| `--approx-rel REL` | with `--approx`: the default tolerance becomes `\|L - R\| <= EPS + REL·\|L\|` (relative or mixed). The relative part is checked against the left output's least magnitude over the input ranges (so it suits outputs whose range is narrow against their size); outputs after a loop and output arrays use `EPS` alone |
| `--fp-in TERM:B` | with `--approx`: an input (`d0`, `[x1+8]`) and the bound of its magnitude (repeatable) |
| `--fp32` | with `--approx`: binary32 values (`s0`) instead of binary64 |
| `--fp-trip xR:N` | with `--approx`: one reduction loop; its trip-count register, assumed at most `N` (the bound grows with `N`) |
| `--fp-trip sig` (or `xR:sig`) | a typed pair: `N` is the bound the left signature's precondition gives the trip-count register's value (`where n ≤ 256`); the proof checks that the signature entails it (report: `trip_from_sig`) |
| `--contract FILE` | Use the FP contract bound to a named original ELF function. See below. |
| `#~ fp FUNC OPTIONS` | Fixed specification in the original assembly. Include `--approx EPS` for any default tolerance, including array outputs. The relative default is zero. Typed bounds such as `s0:f32[-1,1]` and `ρ:f32[-1,1]` are supported. |
| `--full-observations` | AArch64 exact path proof with every general register, NZCV, all SIMD bits, and all memory observed at exit. The common entry conditions are fixed. A certificate can provide cuts. For linked inputs the theorem also binds the ELF bytes under the reported loading conditions. The report marks the fixed contract as verified for changed, ELF-bound code. |
| `--fp-near A:B:DELTA` | with `--approx`, straight-line code: the left reads input `A`, the right `B`, `|A − B| ≤ DELTA` (repeatable): a Lipschitz-style contract of a function against itself on a perturbed argument (`lipDiff`, the two terms compared operation by operation); report: `approximate-input-perturbation` property and `input gap` assumptions |
| `--fp-array xR:B` or `xR:LO..HI` | with `--fp-trip`: an array the loop reads (base register), each element a finite float of magnitude at most `B` (in `[LO, HI]`) (repeatable) |
| `--fp-acc J` | with `--fp-trip`: the vector register holding the accumulator (default 0) |
| `--fp-elem B` | with `--fp-trip` and no `--fp-array`: every array the loop reads (the base registers of its floating-point loads, on either side) has elements bounded by `B`; with `--fp-trip N` (no register) the trip-count register is the one the loop's `subs xR, xR, #k` counts down, and without `--fp-acc`/`--fp-lanes` a reduction's accumulator and lanes are read from its `fadd`/`fmla`/`fmadd`. What was inferred is in the report's `inferred` |
| `--fp-aout xR` | with `--fp-trip`: a map loop's output array (base register): each of its trip-count elements finite and within `EPS` of the other side's; every `--fp-array` is assumed to be this array or disjoint from it |
| `--fp-lanes L:R` | with `--fp-trip`: the accumulator's 64-bit lanes on each side (`1:2`: the right side sums two elements per iteration in a `.2d` register, or a `.2s` one with `--fp32`; `1:4` with `--fp32`: a `.4s` register). A hint, it assumes nothing: several elements per iteration need `--fp-trip-multiple`, unless the vector loop is followed by a scalar remainder (a map loop, `1:2`) |
| `--fp-unroll K` | with `--fp-trip`: the right loop unrolled `K` times (K of its lanes' elements one after the other per iteration, its counter the iterations, `n >> log K`; the left loop run K times per iteration); the trip count must be a multiple of K (`--fp-trip-multiple`, or the signature's `where K \| n` with `--fp-trip sig`, reported as `trip_multiple_from_sig`). A hint |
| `--approx-bound` | with `--approx`: also report the least bound the check accepts (`bound`, `bound_exact`; to within 2^-12, a search of many checks, a report and not a proof). Without it the check runs once, at `EPS` |
| `--fp-trip-multiple K` | with `--fp-trip`: the trip count is assumed a multiple of `K` (a power of two). Part of the specification, listed with the other assumptions (trip bound, input and array bounds, disjointness) in the report's `assumptions` |
| `--sext REGS`, `--range r:lo:hi` | sign-extended 32-bit arguments; signed entry ranges |
| `--target riscv64\|aarch64\|thumb` | force the target (otherwise from the ELF or the source) |
| `--keep DIR`, `--mem`, `--timeout` | keep generated files; limits (each checker stage gets a share of `--timeout`) |

#### Typed function comparisons on binary inputs

```sh
nocompiler equiv prove original.a:kernel.o:sum candidate.so:sum \
  --annotations original.s,candidate.s --strategy path
```

Local runs can omit the two digest pins. For independent verification
with `NOCOMPILER_AUDIT_HAND=1`, set `NOCOMPILER_ORIGINAL_SHA256`
to the digest of the complete original file and `NOCOMPILER_ANNOTATIONS_SHA256`
to the digest of the approved original assembly including its signature
and FP contract. Both pins are checked whenever supplied and use lowercase hex SHA-256. Supply these values from
trusted configuration outside the candidate workspace. A digest chosen by
the optimizer establishes no approval. The two assembly snapshots supply
signatures, invariants and labels. Their machine bytes must match the
selected functions. The usual typed
pipeline checks both signatures and the relational certificate. It must
prove the result from the original signature. RV64, AArch64 and Thumb-2 support
this comparison on standalone, sized functions. Thumb-2 uses halfwords
so that narrow and wide instructions can occur in the same function. AArch64 also supports
`--approx` with a fixed assembly contract and a joint witness. Object
sections with unresolved relocations are rejected. Plain `--require-typed`
continues to require exports from the supplied assembly inputs.

The status `typed-code-proved` identifies a Lean proof over instruction
bytes extracted from the selected files. Both typed and relational checks
use each linked symbol's virtual address or entry zero for a relocatable
function. The integer comparison rejects FP/SIMD instructions. For AArch64
approximation, only the approved contract's FP outputs and the checker's
preserved state are observed. Exact signature satisfiability is unchecked. The separate `typed_image_binding` records
both source hashes, file hashes and function byte hashes. Its status
`tool-checked` means that the reader compared the complete instruction
bytes and target of each selected symbol. The typed comparison rejects patch and deployment options.

For integer functions add `--property refinement` to the annotated
comparison to audit `RelCheck.placed_refinement`. This requires the ISA's
placement check to succeed. It transports the typed runs to independent
aligned offsets using each signature's permissions. For AArch64 and Thumb,
the new code must also be protected against writes under those permissions.
The return address must lie outside both the original and relocated domains.
Thumb also proves hardware-fetch refinement for separate memories that
agree outside the code ranges and on bytes accessible under candidate
permissions. Each image must load and protect its own code. The hardware
observation excludes only changed text bytes from data comparison. The theorem
does not establish dynamic relocation or replacement in a caller.

Every successful annotated comparison checks both input snapshots in Lean.
Ordinary exact and approximate proofs audit `RelCheck.bound_typed`, which
pairs both byte checks with the original theorem. The report records
`typed_image_binding.artifact_bytes_verified` independently of placement.
For linked
files it checks executable bytes at the symbol address with `rvBind` or
`thumbBind`. For a relocatable object it parses the selected member's
section and checks that the bytes match outside relocation fields. Rust
still selects symbols and archive member boundaries. No runtime loader
or independent memory maps are certified by these checks.

A Thumb `frame` certificate can be used for an annotated comparison if
Lean establishes the frame condition. For stores through a non-SP base, Lean uses
the reachable instruction's typed borrow capability and stack offset to
check that the write misses the active frame. Unsupported addressing modes
or insufficient capability and stack information fail this check.

Native relational proofs saved with `--keep DIR` include `Stage2.olean`
beside the generated Lean source after a successful axiom audit. The
`audited_module` record names the theorem and lists the axioms and SHA-256
digests of both files. Check those digests before import. Reusing a proof
workspace invalidates the previous module. Import only from a trusted
build and audit the resulting theorem when applying it to another image.
The module alone provides no guarantee about that image's layout.

#### Local iteration and independent verification

With named hand goals, `equiv prove` normally reports `hand_proof_check: local`.
It compiles the submitted module once and checks the generated theorem.
The expensive independent statement check and native Boolean replay are
reserved for verification. No extra hand module is needed without named facts.

For a standalone check of the submitted facts in an isolated environment, use

```sh
nocompiler proof check proof-dir/hand/NcCheck/Proof.lean --theorem submittedGoals
```

This checks the facts as submitted. To validate the actual replacement,
rebuild from the independently approved original, annotations or contract,
candidate and certificate in a clean workspace on the verifier's machine.
Use the same selectors and flags as the original verification, for example

```sh
NOCOMPILER_AUDIT_HAND=1 nocompiler equiv prove original.o:f edited.o:f \
  --annotations left.s,right.s --property refinement --cert f.rel \
  --lemmas f.lem --keep verified
```

Check the verifier's own result and theorem, and require
`hand_proof_check: independent` for named hand facts. The evaluator must
supply the original and annotation pins. Only use a bundle digest from
the verified build. Kernel-only verification also requires independent
checking and disallows native axioms.

#### Bind a typed placement proof

```sh
nocompiler equiv prove original.o:f edited.o:f --annotations left.s,right.s \
  --property refinement --keep proof-dir
# Set NOCOMPILER_PROOF_SHA256 from the approved build's audited_module.bundle_sha256.
nocompiler proof bind proof-dir original.a:f edited.so:f
```

Pass `--keep LINK-DIR` to save the checked `LinkProof.lean`, binary snapshots,
pinned imported modules, their manifest, and `report.json` in a new directory.
The saved directory can serve as the proof input to another `proof bind`
invocation with the same approved digest. To rebuild the link theorem directly,
add the directory and its `hand/` subdirectory to `LEAN_PATH` and compile
`LinkProof.lean` with the reported Lean toolchain and matching NoCompiler
library. The verifier establishes trust in the imported proof digest
independently.


The same command accepts RV64, AArch64 and Thumb functions in objects, archives,
executables and shared objects. Keep the proof directory intact. The trusted
pin covers Stage2 and its recorded proof dependencies. Source the pin
from an independent verifier. Reading it from an untrusted submission allows
the submitter to choose the contract and import arbitrary Lean code.

The checker verifies the bytes and specializes the saved placement theorem
under its original signature, placement and loader assumptions. The link
report identifies the tool version, Lean toolchain, inputs and audited axioms.
Only the Thumb theorem includes hardware execution. The caller must establish
the loading conditions. Symbol selection, dynamic relocation, and deployment
of the whole library are outside this result.

#### Fixed FP contracts

For example, use `nocompiler equiv prove left.elf:f right.elf:f --contract f.contract`.
An independent reviewer or CI policy must pin the contract file's digest.
Independent verification with `NOCOMPILER_AUDIT_HAND=1` requires
`NOCOMPILER_CONTRACT_SHA256` for an external FP contract. The evaluator sets it
to the digest of the approved file
for the invocation. Missing or changed contracts then fail before proof search. The
original ELF digest alone cannot authenticate the choice of specification.
Replace the example digest with the lowercase SHA-256 of the entire original ELF.

```json
{"original_sha256":"<64 hex digits>","function":"f","spec":{"precision":"f64","absolute":"1e-6","exact_outputs":[],"inputs":["d0:1"],"outputs":["d0"]}}
```

Use `exact_outputs: ["x0"]` for an integer return. Optional fields include
`relative`, `near`, `arrays`, `array_output`, `trip` and `trip_multiple`.
For stack spills, `stack_disjoint: {"stack_bytes":16,"buffers":[{"register":"x0","bytes":128}]}` requires non-wrapping buffers disjoint from the specified region immediately below entry SP. This is an original contract condition. A concrete `witness.sp` may supply the entry stack pointer for the satisfiability proof.
Search parameters such as lane counts and unrolling stay outside the spec.
Legacy contracts may supply an `options` string in place of `spec`.

The file fixes the inputs, output set, precision, tolerances and loop domain.
Specify array bases and the trip register explicitly in fixed contracts.
Use `--fp-array xR:B` and `--fp-trip xR:N`. Typed assembly may use
`--fp-trip xR:sig` and named regions. Inference of the input domain via
`--fp-elem` or a bare trip limit is restricted to exploratory CLI runs.
Use `--outs x0,x1` inside the contract for exact integer results or
`--outs none` for no additional integer outputs. All fixed FP contracts
require this explicit choice. Preserved registers remain exact. Repeated
CLI declarations must agree. Mixed input precisions and relative tolerance
on array outputs are unsupported.

For two linked ELF symbols add `--scope function --property refinement`
to require a matching returning execution of a straight-line candidate.
The Lean proof uses the fixed approximate observations, including exact GPR
outputs. It requires candidate progress even without a terminating original
run. A memory operation that might fault can prevent this proof.
The common initial data state remains separate from the ELF loading hypotheses.

`--fp-acc`, `--fp-lanes`, `--fp-unroll` and `--approx-bound` guide search.
FP proofs reject `--pre` and external certificates. The audited theorem uses
the original entry predicate and observations independently of inferred cuts.
The CLI reports the effective `fp_spec`, contract source and, for a file,
`contract_sha256`. Keep the audited `Stage2.lean` with `--keep DIR` to check
`proof_sha256`. CLI-only specifications remain available for exploration.

The audited ELF and assembly contract theorems also require a concrete state satisfying
the entry and FP predicates. The default starts at the original entry PC with zero
registers and bytes, except for the trip counter described below. For a nonzero input you can add, for example,
`"witness":{"simd":[[0,4607182418800017408,0]],"gpr":[[1,8]],"bytes":[[8,1]]}`.
Assembly accepts the same witness object after `#~ witness FUNCTION`.
For typed contracts, `"maps":[[0,4],[4096,4]]` maps two four-byte writable
ranges in the witness before byte assignments. Lean checks both entries,
the original signature, both mappings and code protections, the floating-point
inputs and any positive trip requirement together. The `valuation` array specifies logical parameters by index independently
of `gpr`. Omitted parameters default to zero. Token footprints are empty.
Signatures requiring nontrivial tokens may fail this witness check.
The signature checker requires all declared integer results even with `--outs none`.
SIMD triples give the register number and low and high 64-bit words. The
other pairs assign a register or byte address and an unsigned value.
A failed witness leaves the proof unverified. It does not establish that the
domain is empty. The witness does not constrain the equivalence theorem.
For a loop, the witness must have a positive trip count. Its default is the
specified multiple, or one. Lean verifies the element bounds and output
separation for that count. The report records `positive_trip_verified`.
Zero-trip inputs remain part of the equivalence claim wherever allowed by
the contract. This check concerns the modeled entry predicates and does not
prove reachability from the ELF loader.

The checker rejects known overlapping scalar loads at distinct offsets.
This conservative check can reject compatible overlaps and does not establish
joint satisfiability for arbitrary typed memory predicates. A partial proof
compares finished runs. Only the typed total FP theorem also constructs a
matching candidate run for each original run, subject to its entry, signature
and memory assumptions. Neither result measures speed or certifies deployment.


Certificates: `equiv cert infer` (propose one for two linked ranges), `equiv cert explore CERT --elf ELF --side L|R [--block N] [--exit-cert C2]` (run one side of a replay certificate), `equiv cert replay` (a replay bundle for a linked range, checked in Lean), `equiv cert explain FILE`, `equiv cert convert --to lean|text FILE`, `equiv cert refute FILE`. Developer tools are under the hidden `equiv dev` (`segment`, `link`, `sig`, `solvers`, `lemmas`, `fn-mask`, `addr-origins`, `check-ranges`).

## 9. Equivalence scopes

`equiv prove` relates an original and a candidate at one of several scopes; the report's `scope` field says which was proved.

```sh
nocompiler equiv prove ORIG.s[:FN] CAND.s[:FN]                       # two functions
nocompiler equiv prove ORIG.elf CAND.s --function F[,G…]             # the program with F, G replaced
nocompiler equiv prove ORIG.elf CAND.elf --function F                # F bound to the two files
nocompiler equiv prove ORIG.elf CAND.elf --certificate MODULE        # two programs, launch/reset to exit
nocompiler proof export ORIG.elf CAND.s --function F --modules      # the Lean modules, not built
```

| Option | Meaning |
| --- | --- |
| `--scope function\|region\|program\|deployment` | the least the statement must cover; default: whatever the inputs give. Inputs that cannot give it are `invalid-input` before any proof runs |
| `--function F[,G…]` | the functions of ORIG the candidate replaces, by symbol or `0xSTART:0xEND`; one candidate per function, in order (`CAND1.s,CAND2.s`). With a candidate ELF the same symbol is taken there, or the one after `=` (`F=G`, `F=0xSTART:0xEND` for a stripped file) |
| `--property equivalence\|refinement` | the relation; default `equivalence` where it is defined. Deployment results are refinement; `--property equivalence` refuses them |
| `--region-proof F=Module.theorem` | a hand-written region theorem for F in place of the checker |
| `--in-place` | two ELF files that differ only inside the replaced code (checked outside it). With several functions (`--function F,G`), a theorem per function and one outside the union of their regions; `--cert`, `--lemmas` and `--strategy` then take `F=VALUE,G=VALUE` |
| `--certificate MODULE` | a built Lean module with the replacement certificate (AArch64, Thumb-2) |
| `--name NAME`, `--keep DIR`, `--overwrite` | name of the generated Lean modules; keep generated files; replace existing ones |
| `--kernel-scans` | also generate the whole-binary image scans as Lean modules and decide them in Lean (default: checked by the tool, kept as `checked-by-tool` hypotheses) |

```mermaid
flowchart TD
  IN[equiv prove ORIG CAND] --> Q{two functions?}
  Q -->|yes| REL[relational checker: path, shared-graph or bit-vector]
  REL --> FN[scope function: partial, typed total or leaf refinement]
  Q -->|ELF + --function, --certificate, --in-place, --region-proof| REP[replacement route]
  REP --> R1[region theorems + unchanged context]
  R1 --> DEP[scope program / deployment: refinement under listed assumptions]
```

Two functions go to the relational checker. Anything else goes to the replacement route, which composes a region theorem per replaced function with the unchanged context ([replacement](../specification/replacement.md)). The ISA comes from the ORIG ELF header. `proof export --modules` writes the same generated modules without building them.

The JSON report has:
- `scope`: `function` (two functions, from sources or bound to linked ELFs), `region` (a replaced region in its unchanged context), `program` (the run of the whole linked program) or `deployment` (from launch or reset to exit, under the start-up model);
- `property`: `equivalence` or `refinement`;
- `route`: `region-replacement` (one RV64 function, launch to exit), `multi-region`, `certificate` (AArch64, Thumb-2), `elf-binding` (two functions bound to the files), `in-place`, `in-place-functions` (several functions of one file in place), `typed-replacement` (two typed RV64 functions, `--scope region`);
- `assumptions`: what the theorem still assumes, each `{name, kind, statement}`; `kind` is `input-precondition`, `deployment`, `environment`, `original-program-obligation`, `candidate-obligation` or `checked-by-tool` ([the classes](../specification/replacement.md)), and `statement` is the Lean hypothesis;
- `status`: `proved`, `generated` (`proof export --modules`), or a failure status (`invalid-input`, `not-established`, `unsupported`, …).

On the `typed-replacement` route (two typed RV64 functions with total signatures) the theorem `RelCheck.verified_replacement` assumes only the original's entry condition and gives: the candidate's precondition holds; both runs finish and all finished runs agree; the candidate runs under the original's permissions and meets the original's postcondition. The proof is about the decoded words of the selected symbols; the CLI hashes those bytes and re-checks them before reporting success. Relinking, deployment and the loader are out of scope.

### Check against a verifier-owned Lean statement

Run `nocompiler proof check Proof.lean --theorem NAME --expect Approved.lean`
when the verifier supplies the final specification directly. Put any Lean
imports at the top of `Approved.lean` and define `approvedStatement : Prop`
after them. The checker compiles the specification separately, then compares
the submitted theorem's type against it and audits the theorem's dependencies.
The specification must define the desired contract and bind it to the desired
artifacts. The verifier owns this file and its imports.
