# Typed assembly syntax

A typed file is ordinary assembly with annotations in comments that start with `#:`. The same file assembles unchanged with clang. The annotation language is the same for RISC-V, AArch64 and Thumb-2; only register names and the supported instructions differ ([Targets](#7-targets)).

## 1. Example

```
#: fn sum [ρ, n]
#:   in     a0: int(ρ), a1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  8 ∣ ρ
#:   out    a0: int
#:   stack  0
    .globl sum
sum:
    li   a2, 0
    beqz a1, .LBB0_2
.LBB0_1:                 #: inv [m] a0: int(ρ + 8n − 8m), a1: int(m), a2: int
                         #:     where 1 ≤ m ≤ n   decreases m
    ld   a3, 0(a0)
    add  a2, a3, a2
    addi a1, a1, -1
    addi a0, a0, 8
    bnez a1, .LBB0_1
.LBB0_2:
    mv   a0, a2
    ret
```

`sum` takes a pointer `ρ` to `n` readable 8-byte words and must not touch anything else. The `inv` at the loop head says what holds on every iteration, and `decreases m` proves the loop ends.

## 2. Files

- **Annotations** are comments starting with `#:`. A `#:` inside an ordinary comment is text.
- **Functions** start at a label named by a signature or declared with `.type NAME,@function`, and end at the next such label, a section switch or the end of the file.
- **Checked or trusted:** a function with a plain `fn` signature is checked. `unsafe` and `extern` signatures are contracts: their bodies, if present, are not checked. A `fn` signature without a body declares a function checked elsewhere.
- **Annotation blocks** start with a `#:` line whose first word is `fn`, `unsafe`, `extern`, `partial`, `inv`, `join` or `with`. The block continues over the following `#:` lines.
  - Signatures may be anywhere in the file.
  - `inv` and `join` attach to the label on the same line, just before, or just after.
  - `with` attaches to the next instruction.
- A file with no instructions (contracts only) states its target with `#! target riscv64`, `#! target aarch64` or `#! target thumb`.

## 3. Signatures

```
#: fn NAME [x, y, …] clause …
```

`[x, y, …]` are the index variables. Names used on the entry side (`in`, `borrow`, `take`, entry `where`) must be listed there. Names that first appear on the exit side are results. Prefix with `unsafe`, `extern`, `partial` or `exits` as needed.

| Clause | Meaning |
| --- | --- |
| `in a0: int(e), …` | register types on entry |
| `out a0: int(e), …` | register types on return |
| `borrow c, …` | capabilities lent for the call and returned as they were |
| `take c, …` | capabilities the function consumes |
| `give [ψ ⇒] c, …` | capabilities handed to the caller on return (`rw` bytes or tokens), optionally under a guard |
| `where φ, …` | constraints; before the first `out`/`give` on entry, after it on exit |
| `stack K` | bytes below the entry `sp` the function and its callees may use (default 0) |
| `frame F slots k, … addr [o, o+l), …` | the prologue `addi sp, sp, -F` (F a multiple of 16, F ≤ K), its 8-byte save slots, and stack ranges whose address is taken |
| `frame F split P …` | a split prologue (frames past the 12-bit immediate): `addi sp, sp, -P`, then `addi sp, sp, -(F−P)`; the epilogue in reverse. Slots are offsets in the full frame; at depth `P` they are reached `F−P` lower |
| `partial` | loops need no `decreases`; termination is not proved |
| `exits` | the function may end the process (`exit`/`exit_group`) instead of returning. Without it every run returns, and an exit system call is rejected (rule `syscall`); a function that calls an `exits` function must itself be `exits` (rule `call-exits`) |

### 3.1 Register types

| Type | Meaning |
| --- | --- |
| `int` | some 64-bit value (a fresh variable) |
| `int(e)` | the value is `e` modulo 2^64 |
| `u64(e)` | `int(e)` and `0 ≤ e < 2^64` |
| `i64(e)` | `int(e)` and `−2^63 ≤ e < 2^63` |

### 3.2 Capabilities

```
e ↦ bytes[n] ro|rw [heap] [{fields} [-> {fields}]]
TOKEN
```

- `e ↦ bytes[n] ro` gives read access to `n` bytes at `e`; `rw` adds write access. `heap` marks an allocation unit.
- `@sym` is the address of a data symbol: `borrow @counter ↦ bytes[4] rw`.
- A TOKEN (a name starting with an upper-case letter, e.g. `Heap`) is an opaque resource.
- **Fields** state memory contents:
  - `{k: int(e)}` means the 8-byte word at offset `k` is `e` (mod 2^64).
  - `{k: u8(e)}` means the byte at offset `k` is exactly `e`. Only on read-only entry capabilities.
  - `{k: i32(e)}` means the 4-byte word at offset `k` (4-aligned) is the signed 32-bit integer `e`; `lw` there gives `e`. Only on read-only entry capabilities (RV64; on Thumb also stacked arguments, static pointer words and nested borrows `p ↦ bytes[24] ro {20: i32(q)}, q ↦ bytes[16] ro`, where `q` is a parameter only the field names). On Thumb a writable borrow may carry one too (`p ↦ bytes[24] rw {20: i32(q)}`); a store over the word, or a call that lends it writable, drops the fact.
  - On a `borrow`, `{…} -> {…}` gives entry fields, then exit fields; without `->` they are the same.

## 4. Loops and joins

| Annotation | Where | Says |
| --- | --- | --- |
| `inv [m, …] regs where φ decreases e` | every loop head | the types of the registers the loop changes, the constraint, and the measure (unless `partial`) |
| `join [m, …] regs where φ` | a forward join point | the same, without a measure |
| `with x := e, …` | before an instruction | instantiates a callee's or an `inv`'s variable when it cannot be inferred |

- A **loop head** is a label that dominates a jump to it. Each needs an `inv`. A jump back to a label without an `inv` is accepted only when no run takes it (the facts there are contradictory, e.g. a loop that runs once). Without back edges, the control-flow graph must be acyclic. `--loops interval` instead requires loops to be nested address intervals.
- Registers the loop writes and the `inv` omits become `int`; the others keep their values.
- `[m, …]` are new variables. On each incoming edge they are found from registers or frame slots (`[sp + c]: int(m)`) typed `int(m)`, by solving their equations, or from a `with` (which may use the target's own variables: at a back edge, their values on this iteration).
- **Without a `join`**, registers that differ between incoming edges become `int` and facts not shared by all edges are dropped. An `inv` on a label that heads no loop acts as a `join`.

## 5. Expressions and formulas

- Expressions are linear: `8n`, `ρ + 8(n − m)`, `2^64`. Numbers are decimal or `0x…`, with `_` allowed as a separator.
- Comparisons chain: `1 ≤ m ≤ n`. `k ∣ e` means `k` divides `e`.
- A product fact `z = x * y` (names `x`, `y`) states `z = x·y`. It is checked by product steps (`x + c`, `y`) and by multiplying `≤` facts, not by the linear procedure. A `mul`/`mulw` of `a·b` with `0 ≤ a < X`, `0 ≤ b ≤ Y` for a product fact `z = X * Y` also records `0 ≤ a·b` and `a·b + Y ≤ z` (row-major indices). A query may also use these corners of product facts sharing a factor, when `0 ≤ a < X` holds at the query (a product taken before its index was checked). `lwu` of an `i32(e)` field is `e` modulo 2^32; `divw` of `a ∈ [0, 2^31)` by `b ∈ [1, 2^31)` is 0 when `a < b`, 1 when `a = b`, `a` when `b = 1`.
- Connectives: `∧` (or `,` in `where`), `∨`, `¬`, `⇒`, `true`, `false`, brackets.
- Names may use any script (`ρ`, `β`), digits, `_` and `'`.

| Unicode | ASCII |
| --- | --- |
| `↦` | `\|->` |
| `≤` `≥` `≠` | `<=` `>=` `!=` |
| `∣` (divides) | `\|` |
| `∧` `∨` `¬` `⇒` | `&&` `\|\|` `!` `=>` |
| `−` `·` | `-` `*` |

Reserved words: `in out borrow take give where stack frame partial exits decreases fn unsafe extern inv join with`, and in their positions `bytes ro rw heap int u64 i64 u8 slots addr true false`.

## 6. Grammar

```
sig      ::= ('unsafe' | 'extern' | 'partial' | 'exits')* 'fn' NAME [ '[' names ']' ] clause*
clause   ::= 'in' regty,+ | 'out' regty,+ | 'borrow' cap,+ | 'take' cap,+ | 'give' gcap,+
           | 'where' formula,+ | 'stack' NUM | 'partial' | 'exits'
           | 'frame' NUM ['slots' NUM,+] ['addr' '[' NUM ',' NUM ')' ,+]
regty    ::= REG ':' ( 'int' | 'int' '(' expr ')' | 'u64' '(' expr ')' | 'i64' '(' expr ')' )
cap      ::= TOKEN | expr '↦' 'bytes' '[' expr ']' ('ro' | 'rw') ['heap'] [fields ['->' fields]]
gcap     ::= [formula '⇒'] cap
fields   ::= '{' [ field,+ ] '}'
field    ::= NUM ':' 'int' '(' expr ')' | NUM ':' 'u8' '(' expr ')'
inv      ::= 'inv'  ['[' names ']'] regty,* ['where' formula,+] ['decreases' expr]
join     ::= 'join' ['[' names ']'] regty,* ['where' formula,+]
with     ::= 'with' NAME ':=' expr (',' NAME ':=' expr)*

formula  ::= or ['⇒' formula]
or       ::= and ('∨' and)*
and      ::= unary ('∧' unary)*
unary    ::= '¬' unary | '(' formula ')' | 'true' | 'false' | cmp
cmp      ::= expr (relop expr)+ | NUM '∣' expr
relop    ::= '≤' | '<' | '≥' | '>' | '=' | '≠'
expr     ::= ['-'] term (('+' | '-') term)*
term     ::= factor ('·' factor)* | NUM factor
factor   ::= NUM ['^' NUM] | NAME | '@' SYMBOL | '(' expr ')' | '-' factor
```

`x,+` is one or more `x` separated by commas; `x,*` is zero or more.

## 7. Targets

`nocompiler safe check|prove` picks the target from `--target riscv64|aarch64|thumb`, else from the ELF header of `--image`, else from the file's mnemonics.

### 7.1 RISC-V

- **Instructions:** RV64IM + Zba + Zbb, no C, in LLVM's operand syntax (`ld a3, 0(a0)`).
- **Pseudo-instructions:** `nop`, `li` (32-bit constants), `mv`, `not`, `neg`, `negw`, `sext.w`, `zext.w`, `zext.b`, `seqz`, `snez`, `sltz`, `sgtz`, the `b*z` and swapped branches, `j`, `jal f`, `jr`, `ret`, `call f`, `tail f`. `call`/`tail` are typed as calls. Assemble with `-mno-relax`.
- **Static data:** `auipc rd, %pcrel_hi(sym)` with `%pcrel_lo` in the next `addi`, load or store. Read-only symbols are readable everywhere; writable ones need `@sym` in the signature. Other relocations are rejected (`static-data`).
- **Directives:** `.text`, `.section` (names starting with `.text` are code), alignment directives (padding `nop`s are checked), `.type`. Others are ignored. Data directives in code are rejected.
- **Stack arguments:** `in sp: int(s)` names the entry `sp`, so `borrow s ↦ bytes[8k] ro {0: int(a), 8: int(b), …}` gives the arguments passed on the stack (tests/corpus/typed/stack_args.s). `in` may not type `zero` or `ra`. A function typing `sp` is checked on its own; a call of it is rejected.

### 7.2 AArch64

- Comments are `//` or start with `#`; an immediate is `#8`, never `#:`.
- Assemble with `clang --target=aarch64-unknown-elf -c` and link with `ld.lld --no-relax`, so `adrp`/`add :lo12:` pairs stay as checked.
- Registers in annotations: `x0`–`x30`, `sp`, `lr`, `fp`. `in`/`out` may not type `x30` or `sp`.
- On return (AAPCS64), `sp`, `x19`–`x29` and the low halves of `v8`–`v15` must be as on entry, and control must be at the entry `x30`.

**Instructions and what the checker knows after them:**

| Instructions | Result |
| --- | --- |
| `mov` (all forms), `movk` onto a constant, `add`/`sub`/`adds`/`subs`/`cmp`/`cmn`/`neg` (immediate, `lsl` register; x and w) | exact value |
| `mul`/`madd`/`msub`/`mneg` with a constant factor | exact value |
| 32-bit results | `0 ≤ x < 2^32`, congruent to the 64-bit value |
| `lsl #k` | exact; `lsr #k`/`asr #k`: the quotient by 2^k |
| `ubfx`, `ubfiz`, `uxtb`, `uxth`, `and` with `2^w − 1` or `2^j − 2^k` | the value modulo 2^w (or the masked range) |
| other data processing (logic, register shifts, `sbfx`, `sxt*`, `bfi`, divide, `csel`, `ccmp`) | unknown value |
| `cbz`/`cbnz`, `tbz`/`tbnz`, `b`, `b.<cond>` after `subs`/`cmp`/`adds`/`cmn` | branch facts (`mi`/`pl`/`vs`/`vc` give none) |
| SIMD/FP data processing | general-register results unknown; vector registers untyped; `fcmp`/`fccmp` forget the flags |
| `sdot`/`udot` (assemble with `-march=armv8.2-a+dotprod`) | as SIMD |
| `mul`/`mla`/`mls`, `smull`/`umull`/`smlal`/`umlal`/`smlsl`/`umlsl`(`2`) by element (`v.h[i]`, `v.s[i]`) | as SIMD |

**Memory:**

| Access | Allowed when |
| --- | --- |
| loads of every width and addressing mode (`ldr*`, `ldur*`, register-offset with `lsl`/`uxtw`/`sxtw`) | inside a held capability or the stack |
| stores (`str*`, `stur*`) | inside a `rw` capability, and no capability of the function has fields |
| `ldp`/`stp` of x or w registers (not `ldpsw`) | both words inside one capability (`rw` for `stp`) |
| SIMD/FP `ldr`/`str`/`ldp`/`stp`, `ld1`/`st1` of 1–4 whole registers | loads: a capability or the stack; stores: a `rw` capability, or the stack for d registers |
| `ld1r` | one element from a readable capability or the stack; the Rust checker follows base-only and immediate post-index forms |
| `adrp` + `:lo12:`, `adr` to a data symbol | read-only data anywhere; writable data needs `@sym` in the signature |

**Stack and frames:** `add`/`sub sp, sp, #imm`; accesses inside `[sp₀ − stack, sp₀)` with `sp` 16-byte aligned. An 8-byte store at a known offset is a slot that a later load or `ldp` reads back; d registers saved this way count as preserved.

**Calls:** `bl sym` and tail call `b sym` to a function with a signature, with `sp` 16-byte aligned and the callee's `stack` inside the caller's. After a call, `x19`–`x29` and `sp` are kept, `out` registers have the callee's types, and everything else (`x16`–`x18`, flags) is unknown. A tail call needs `x30`, `x19`–`x29` and `sp` back at their entry values. Calls to allocator-like callees (`malloc`, `free`) move heap units and tokens.

**System calls:** `svc #0` with `x8` a known constant: read 63, write 64, exit 93, exit_group 94 ([the system-call model](../specification/memory-safety.md)). read and write need their buffer in a held capability (`rw` for read).

**Rejected:** capabilities with fields across calls, `br`, single-lane `ld1`/`st1`, `ld2`–`ld4`, vector stores to the stack other than d registers, system instructions other than `svc #0`, pairs of w registers on the stack, and a tail call to an allocator-like callee.

### 7.3 Thumb-2 (ARMv7E-M, experimental)

- Registers in annotations: `r0`–`r12` (`ip`), `sp`, `lr`.
- Supported: affine scalar arithmetic, scalar loads and stores, aligned immediate `sp` adjustments, direct `bl` calls to safe functions of the checked file group or to assumed `extern fn`/`unsafe fn` contracts (the caller is then checked under them: `checked (…, assuming the contracts of …)`, and with `--prove` its theorem takes them as the hypothesis `Fn.CalleesOk` (`Fn.CalleesOkA` when a callee is `partial`), ledger status `proved_assuming`), and loops with an `inv` and a `decreases` measure.
- Stacked arguments (AAPCS32: the 5th and later words at the entry `sp`): `in sp: int(args)` names the caller's argument area, and a read-only borrow of it with `i32` fields names the arguments, e.g. `in …, sp: int(args) borrow args ↦ bytes[8] ro {0: i32(x4), 4: i32(x5)} where 8 ∣ args`. The function's own frame is below `sp`. A call of such a function is not supported.
- A callee borrow is covered by a borrow of the caller, or lies in the caller's frame between the current `sp` and the entry `sp` (an unguarded fieldless borrow: a local such as an `sret` result); stack slots that a writable loan of the frame may overlap are forgotten after the call.
- Around a call, save and restore `lr` explicitly: a 4-byte slot in an 8-byte aligned frame, or `push {r4, lr}` … `pop {r4, pc}`.
- `tst`, and `cmp`/`cmn` with a shifted register operand (`cmp.w r3, r2, lsr #6`), are accepted; the flags they set are not tracked, so a conditional branch after them gives no facts.
- `dmb sy`, `dsb sy` and `isb sy` are accepted and change nothing the checker tracks (the reason: [isa.md](../implementation/isa.md#32-barriers)); other barrier options and other system instructions are rejected.
- A loop may declare the capabilities it owns with `owns [ … ]` in its `inv`: clauses may use the invariant's variables and guards, e.g. `owns [phase = 0 ⇒ Buffer]`; `owns []` requires none; without `owns` the owned set is inferred at the loop entry. Borrowed regions follow the function's borrow contract.
- `partial` contracts (loops without `decreases`) are checked in Lean as `MeetsFP` ([isa.md](../implementation/isa.md#37-functions-that-may-run-forever-partial-ensures-false)). A `partial` function with `ensures false` never returns: a `bl` to it ends the caller's path (the code after it is unreachable, and the call must not be the function's last instruction), and its precondition is still checked at the call. A total function cannot call a `partial` one (rule `call-partial`). `b f` inside `f` branches to its entry, which then needs an `inv`.
- An `inv` or `join` keeps the signature's entry `where` facts (they are over its parameters); only its other facts need stating.
- Guarded byte borrows, `int` fields with checked exit values, read-only `u8` fields, transfers of whole fieldless writable heap ranges and tokens, and explicit loop ownership are accepted by the Rust checker but not yet by the Lean checker (`safe check` only).
