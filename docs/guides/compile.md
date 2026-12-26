# `nocompiler compile`

`nocompiler compile` builds C, C++ or Rust for RV64 (`riscv64`), AArch64 (`aarch64`) or Thumb-2 (`thumb`), links it into one ELF, generates annotations for the selected functions from the compiler output and the machine code, and type-checks that machine code with the checker of `safe check`. With `--prove` the checked functions are also proved in Lean. Each function's result goes to stdout and `report.json`.

```mermaid
flowchart LR
  SRC[C / C++ / Rust] -->|clang or cargo| ELF[linked.elf]
  SRC -.->|MIR, LLVM IR, DWARF: proposals only| ANN[annotated.s + contracts]
  ELF --> ANN
  ANN -->|typed checker| CHK[checked / rejected]
  CHK -->|--prove| THM[Lean theorem about linked.elf]
```

## 1. What a proof assumes

A proof covers the selected functions of `linked.elf`, identified by its SHA-256. Compiler facts (MIR, LLVM IR, DWARF) only propose annotations; the checker re-checks every one. What remains assumed:

- **Entry contracts.** The caller supplies what the generated contract states: buffer permissions, alignment, ranges, type invariants and the stack budget. Whether a contract matches your intended API is for you to review (`entry-contracts.json`, pinned with `--entry-contracts`).
- **External contracts.** Contracts for code outside the selection (`--extern-contracts`, allocators, `noreturn` callees) are assumed; a proof that uses one is `proved_assuming`.
- **Type invariants.** An invariant holds on entry and is proved on exit for mutable borrows. Constructors outside the selection are not checked.

For Thumb, `ledger.json` records each proved function's guarantee in `evidence.kind`. A `total` proof establishes safety and termination. A `partial` proof establishes safety throughout execution and the postcondition on return. It permits nontermination.

When any selected Thumb function calls an assumed contract, Lean proves each function separately. Every caller then has status `proved_assuming` and lists its direct callees in `assumed_callee_contracts`, including callees proved separately in the same run. Leaves can still have status `proved`.

## 2. Usage

```sh
nocompiler compile foo.c --function foo -o out/ --prove
nocompiler compile --target aarch64 foo.c --function foo -o out/ --prove
nocompiler compile --target thumb foo.c --function foo -o out/ --prove
nocompiler compile a.cpp b.cpp --function f --function g
nocompiler compile --bin my_app --function my_app::foo [--target aarch64|thumb] [--manifest-path Cargo.toml] -o out/
```

A `.c` file is C; `.cpp`, `.cc` or `.cxx` is C++; `--bin` selects a Cargo project. Several C or C++ files are linked into one module. To check assembly or an ELF, use `nocompiler safe check`.

| Option | Effect |
| --- | --- |
| `--target ARCH` | `riscv64` (default), `aarch64` or `thumb` |
| `--function F` | function to check (C name or Rust path); repeatable |
| `-o DIR` | artifact directory (default `nocompiler-out/` next to the source or `Cargo.toml`) |
| `--prove` | also prove the checked functions in Lean |
| `--allow-assumptions` | count `proved_assuming` as success |
| `--assume-rejected-callees` | Thumb: a callee rejected for a reason of its own keeps its verdict; its generated contract is assumed by its callers (to a fixpoint), whose entries list it in `assumed_rejected_callees`; every entry lists the assumed contracts it rests on, through the callees checked with it, in `assumed_contracts` |
| `--extern-contracts FILE` | assumed contracts for linked functions outside the checked code (`#: extern fn …`, one per line; `#: partial extern fn … where false` for a Thumb callee that never returns, whose callers are then `partial`). Thumb: a pointer parameter that a function passes on to such a callee is lent what the callee's contract borrows there (a constant length, or a length argument that is a constant at the call) |
| `--entry-contracts FILE` | require each function's contract to match a reviewed one |
| `--deployment-elf FILE` | require a deployed ELF to match `linked.elf` byte for byte |
| `--infer-type-invariants`, `--invariants FILE` | inferred or declared struct length invariants |
| `-I DIR`, `-D MACRO`, `--link FILE` | C/C++ only: passed to clang, or linked into the image |
| `--opt-level 1\|2\|3\|s\|z` | C/C++: Clang optimization level (default `2`). The llc backend stays at `-O3` and honors the size attributes from `s` and `z` |
| `--device-regions FILE` | Thumb, C/C++: memory-mapped device blocks (`NAME BASE SIZE rw\|ro` per line); a function that forms an address in a block with `movw`/`movt`, or calls one that does, is lent the whole block. This bounds memory accesses without modeling peripheral side effects. Static data symbols are lent the same way, without an option, read-only for read-only sections; so are string literals and local constant arrays (LLVM private globals, which Thumb builds emit as local symbols with their size). The `movw`/`movt` halves of a function's address (a callback stored in a handle) become that address with the Thumb bit set, as the linker writes them. A name that two objects of the image define is not resolved. A function that calls an assumed (`--extern-contracts`) callee is also lent the fixed-address ranges that the callee's contract borrows |
| `--cpu cortex-m4\|cortex-m33` | Thumb, C/C++: the processor of the checked build (default `cortex-m4`, ARMv7E-M). `cortex-m33` builds ARMv8-M Mainline code (`thumbv8m.main`), checked against the same model ([isa.md](../implementation/isa.md#31-the-model)) |
| `--cmse` | Thumb, `--cpu cortex-m33`: build a TrustZone secure image (`-mcmse`). Functions with `cmse_nonsecure_entry` or `cmse_nonsecure_call` compile to security-state changes, which are rejected |
| `--profile`, `--features`, `--package`, `--locked` | Rust only: passed to Cargo |
| `--checker`, `--lean-dir` | checker binary and Lean project, when not found automatically |

Requirements: `clang` with the target backend and `nightly-2026-09-17` with `llvm-tools` for C/C++; for Rust, `nightly-2026-09-17` with `rustc-dev` and `llvm-tools` and the bare-metal target: `riscv64imac-unknown-none-elf`, `aarch64-unknown-none-softfloat` (or `aarch64-unknown-none`), `thumbv7em-none-eabihf` (or `thumbv7em-none-eabi`). The static musl release of `nocompiler` cannot run `compile`; build it from source.

## 3. Output

Each run writes its own generation under `DIR/runs/`; once the checker returns a verdict, the `DIR/current` symlink is switched to it atomically, so an interrupted run leaves the previous one in place. For a consistent view across several reads, use the path printed as `Artifacts:`. Old generations are never removed automatically. `DIR/current` and `DIR/runs` are reserved; keep reviewed contracts elsewhere (e.g. `DIR/reviewed.json`).

| File | Content |
| --- | --- |
| `linked.elf` | the linked ELF |
| `annotated.s` | annotated assembly; `nocompiler safe check [--target ARCH] DIR/current/annotated.s --image DIR/current/linked.elf` rechecks it |
| `report.json` | per-function results, assumptions, failure classes, build record, ELF hash |
| `contracts.json`, `entry-contracts.json` | generated contracts and where each condition comes from |
| `Proof.lean`, `Proof.lean.certs.lean` | with `--prove`: the Lean proof |

Stdout has one line per function: `f: checked`, `f: REJECTED FILE:LINE: [rule] ...` or `f: not checked [STATUS] (REASON)`; with `--prove` a `prove:` line follows.

| Exit code | Meaning |
| --- | --- |
| 0 | every function checked (with `--prove`: proved, or `proved_assuming` with `--allow-assumptions`) |
| 1 | a function was rejected, not checked or not proved |
| 2 | bad usage |
| 3 | bad input: unreadable source, failed build, or no verdict from the checker |

A failed function has a `failure.class` in `report.json`: `unsupported/<code>` (signature or linkage outside the supported subset: `argument`, `result`, `not_found`, `internal_linkage`, …), `rejected/<rule>` (the checker rejected the machine code under this rule) or `rejected/call-sig/<kind>` (a callee has no contract: `linked_without_contract`, `not_linked`, `declared`).

## 4. Targets

RV64 is the most complete target; AArch64 and Thumb-2 accept fewer functions.

| `--target` | ABI | Entry parameters | Notes |
| --- | --- | --- | --- |
| `riscv64` | freestanding RV64IMA, LP64 | up to 8 integer/pointer (`a0`–`a7`) | Rust built without compressed instructions |
| `aarch64` | freestanding AAPCS64, general registers only | up to 8 integer/pointer (`x0`–`x7`) | Rust built without NEON/FP |
| `thumb` | freestanding ARMv7E-M (Cortex-M4) or ARMv8-M Mainline (Cortex-M33, `--cpu`), AAPCS32, soft-float | `r0`–`r3`: integers, pointers, small structs by value and an `sret` result pointer; further word arguments on the stack (callers of such functions are not supported) | a `bl` callee must be a safe Thumb function or have an `--extern-contracts` contract (`proved_assuming`); borrows without fields or heap transfers |

## 5. C and C++

- Built freestanding for the target, without jump tables or auto-vectorization.
- An entry returns an integer or void.
- Callees defined in the same module are checked with the selection; other linked functions need `--extern-contracts` (example: [examples/typed/c/libc.contracts](../../examples/typed/c/libc.contracts)).
- A pointer to a complete struct borrows one object of that type, read-only if it is never written through.
- Thumb: a function the compiler marks `noreturn` (`_Noreturn`, `__attribute__((noreturn))`, or found so by LLVM) gets `partial … ensures false`; a function with a loop for which no measure is found (a polling loop such as `while (!(REG & READY));`) gets an `inv` without `decreases` and `partial`; callers of `partial` functions are `partial` too. They are proved as `MeetsFP`: every step is safe, termination is not claimed ([isa.md](../implementation/isa.md#37-functions-that-may-run-forever-partial-ensures-false)). Thumb is built with `llc -disable-tail-calls -trap-unreachable`: a call to another function is a `bl` (tail calls are not checked), and a trap follows a call that never returns. Callees in the same module are checked with the selection, including `static` (internal, `fastcc`) and `noreturn` ones; a linked `noreturn` callee outside the checked code is assumed `partial extern fn … where false`.
- Thumb: code in a section of its own (`__attribute__((section(".X")))`) is checked when the linker places that section directly after `.text` (the checked image is `.text` and the executable sections that continue it without a gap).
- Thumb: a function pointer in static data (a driver table such as CMSIS `Driver_FLASH0`, or a `const` pointer) is lent as a read-only word holding its value in the image, `ADDR |-> bytes[4] ro {0: i32(f + 1)}`, so a `blx` through it calls `f`, which then needs a contract or is checked with the selection. Callers establish the same word, and its value becomes an entry condition at the top of the checked chain. A function that writes such a word, or calls through a pointer it receives as an argument, is rejected ([isa.md](../implementation/isa.md#36a-indirect-calls-blx-rn)).
- Thumb: a struct returned by value through a hidden result pointer (`sret`, in `r0`) is a writable borrow of the struct's size; a struct of up to four words passed by value (clang's `[N x i32]`) is one integer per register, named `x<i>_<word>`. A caller may lend a callee part of its own frame at or above `sp` (the result object, a local whose address it passes); its stack slots in the lent writable bytes are forgotten across the call.
- A weak definition (`__attribute__((weak))`, `nm` type `W`) is checked like any other function when the linked image keeps it. When the deployed image binds the symbol to a strong definition in another unit, pass `--opaque SYMBOL`: the weak body is then neither checked nor assumed, and its callers need the strong definition's contract (`--extern-contracts`), else they are rejected [call-sig].
- Entry conditions can be stated in the source:
  - `__attribute__((annotate("nocompiler.borrow p 8*n ro")))`: `p` points to `8*n` readable bytes;
  - `annotate("nocompiler.borrow fa->fa_dev 16 ro")` (Thumb): the pointer stored in field `fa_dev` of the struct `fa` points to points to 16 readable bytes, a nested borrow (the field's offset comes from the DWARF of the image). Without it, a nested borrow is generated from the accesses through a loaded field pointer, at least the pointee's size when that is a complete struct ([isa.md](../implementation/isa.md), "Nested borrows");
  - `annotate("nocompiler.align p 8")`: `p` is 8-byte aligned;
  - `annotate("nocompiler.inband fdt 40 be32@4 total")`: a 40-byte header whose big-endian field at offset 4 gives the body length `total`. This length is trusted; check it in a wrapper with an ordinary `borrow` contract;
  - `annotate("nocompiler.ensures result = 0 || ...")`: a return condition;
  - `annotate("nocompiler.requires A_limbs >= 1")`: an entry condition over the parameters (ranges, relations between them; any number of them). It is added to the contract's `where`: the function is checked under it and every checked caller must establish it at the call ([call-pre] otherwise);
  - `annotate("nocompiler.disjoint hash_ref ImageValidHashRef")`: the bytes borrowed at a parameter (it needs a `borrow`) do not overlap those of another borrowed parameter or of a static object (Thumb: a data symbol of the image, by name). It becomes the entry condition `p + n <= q || q + m <= p` with the object's address and size from the linked image, so a call that lends both to a callee needing them apart (`memcpy` from a static into the parameter) can be checked. Callers must establish it, as they must for any two regions they lend apart;
  - `annotate("nocompiler.inv 1 r3 <= n, r0 - a = r2 - b decreases r3")`: facts at the head of the function's first loop (loops count from 1 in address order, as the `#: inv` lines of `annotated.s` list them), over the parameters and the registers there (`r0`–`r12`, `lr`). They are conjoined with the generated invariant: a register it binds stands for its value there, another one is bound to a new name. The checker then checks the invariant like any other, so a false fact is rejected ([loop-inv]), never assumed. The loop is named by its order and the facts name registers because the optimized loop need not be the source loop: at `-Os` a source index often becomes a pointer and a down-counter, and the source variable is gone. A loop number the function does not have is reported and the annotation is not used.

## 6. Rust

- Built with the chosen profile (default `release`), without LTO. A selected function must have external linkage in the optimized code.
- Entry types: integers, thin raw pointers, references to integers and integer arrays, and slices of those. Raw-pointer requirements apply only to `unsafe fn` entries.
- Dependency callees without a contract are checked with the selection when their layout is supported (up to 64 functions).
- Struct length invariants come from `--infer-type-invariants` or `--invariants FILE.json`, e.g. `{"heapless::vec::VecInner": {"len": "buffer.buffer"}}`.
- Heap: the global allocator or `--allocator-contracts FILE.json`; `Box<T>` of an integer or integer array; use after free and double free are rejected. Results are `proved_assuming`.
- Bounds-check panics are `noreturn` calls that end the path, so the result is `proved_assuming`.
- Not supported: other allocator types, dynamically sized or zero-sized `Box` contents, indirect calls outside a known finite target set, loops whose progress is not affine.

Walkthrough: [examples/typed/rust/README.md](../../examples/typed/rust/README.md).
