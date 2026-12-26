# The relational checker

How equivalence of two functions is established. The statements are in
[equivalence.md](../specification/equivalence.md); the commands in [cli.md](../reference/cli.md).

The design rule:

- everything that searches is untrusted and only proposes;
- a Lean checker that is proved sound decides;
- a proposal that is wrong is rejected, never believed.

```mermaid
flowchart LR
  pair["two linked functions"] --> route{"route"}
  route -->|"straight-line"| dag["shared-graph checker"]
  route -->|"loop-free with branches (--strategy bitvector)"| bv["path-pair bv_decide"]
  route -->|"otherwise"| inf["certificate inference (Rust or Lean, untrusted)"]
  inf --> cert["certificate: cuts + invariants"]
  cert --> path["general path checker (Lean, proved sound)"]
  types["typed checker: per-point types"] -.->|"unary facts, checked against the type"| path
  hand["hand-proved lemmas and goals"] -.-> path
  hand -.-> dag
  dag --> thm["PartialEquiv / total equivalence"]
  bv --> thm
  path --> thm
```

## 1. Choosing a checker (`--strategy`)

| `--strategy` | Checker |
| --- | --- |
| `auto` (default) | Straight-line pairs go to the shared-graph checker: untyped pairs always, typed ones above 64 instructions each. Everything else goes to the path checker. |
| `dag` | The shared-graph checker only, for typed pairs too |
| `path` | The path checker only |
| `bitvector` | The branch checker |

## 2. Certificates

A certificate says:

- which program points of the two functions correspond (**cuts**);
- what holds between their states there.

```
cut L .LBB0_1 R .LBB0_1         # label, label+offset, or 0x… address
  vars k sum                    # the cut's variables
  L a0 = a0 + 8*a2 - 8*k        # a0 alone is its entry value
  L a2 = k
  L free a4                     # value does not matter here
  R a0 = a0 + 8*a2 - 8*k        # registers not given keep their entry value
  R a2 = k
  fact k != 0                   # proved on arrival, assumed after
```

Other lines:

| Line | Meaning |
| --- | --- |
| `pre` | Entry facts |
| `sep A, LA, B, LB` | The byte ranges `[A, A+LA)` and `[B, B+LB)` neither wrap nor overlap. A precondition of the theorem like `pre`; it lets a load pass a store at a symbolic distance. |
| `slot` | A stack slot's value |
| `uni` | A fact about one side, from its type |
| `k 2 1` | Visits per side, for unrolled loops |

On rejection the reasons come back in the same notation.

### 2.1 Nonlinear lemma hints (`use`)

`use L t1, …` lines are nonlinear lemma hints.

- The arithmetic is linear, so a product of two unknowns is an opaque atom.
- So a row-major bound such as `p·D + oc < P·D` from `p < P` and `oc < D` is out of reach.
- A hint names a lemma proved once in Lean, and its terms.

| Hint | Premises | Conclusions |
|---|---|---|
| `use mulLe a, b, c, d, B, D` | `a ≤ b`, `c ≤ d`, `b ≤ B`, `d ≤ D` | `a·c ≤ b·d` |
| `use rowMajor a, b, c, d, B, D` | `a < b`, `c < d`, `b ≤ B`, `d ≤ D` | `a·d + c < b·d` |
| `use mulBound a, b, A, B` | `a ≤ A`, `b ≤ B` | `a·b ≤ A·B` |
| `maskRem n, m` (`m = 2^64 - u`, `u` = 2, 4; approx loops) | — | `n & m ≤ n`, `n - (n & m) < u` |
| `maskLow n, m` | `n < u` | `n & m = 0` |
| `use addwExact a, b, A, B` | `a ≤ A`, `b ≤ B` | `addw(a, b) = a + b` |
| `use mulwExact a, b, A, B` | `a ≤ A`, `b ≤ B` | `mulw(a, b) = a·b` |

- Comparisons are unsigned.
- The constant bounds' product must be below 2^64, so nothing overflows.
- For `addwExact` (`mulwExact`), their sum (product) is below 2^31, so the 32-bit result is exact.

How a hint is used (`decLem`, `Rel/Symbolic/LemmaSound.lean`):

- The decision leaves a condition open, and a hint's conclusion mentions one of its products.
- The checker proves the hint's premises under the path.
- It retries with the hint's conclusions as facts.
- A wrong hint is just not used.

The Rust inferrer proposes `rowMajor` hints at cuts with two strict bounds on their variables.

## 3. The path checker

### 3.1 What it checks

- It runs every left path from the entry or a cut to a return or a cut.
- It then runs the right side under that path's conditions.
- Paired ends must either:
  - both return, with equal results and memory; or
  - both reach the same cut and establish its invariant.

### 3.2 Comparing terms

Symbolic terms are compared after normalisation:

- linear forms mod 2^64;
- products of atoms are atoms with ordered operands, so `(i + 1)·k` and `i·k + k` meet;
- congruence;
- loads resolved through stores when the footprints are provably disjoint.

### 3.3 Deciding path conditions

- Path conditions are decided by the Presburger procedure of the type checker.
- It produces certificates the Lean side re-checks.
- Searches run beforehand and leave tables Lean re-checks.

Two further points:

- Stack slots in the invariant let `-O0` code meet register-allocated code.
- With many conditional branches, block-level cuts avoid an exponential number of paths.

### 3.4 Non-linear facts

These are decided without leaving the kernel-checkable route. An extended query adds proved facts for atoms
the linear encoding leaves opaque:

- shifts, as quotients by powers of two;
- the range of 32-bit operations and of products of 32-bit values;
- masks, as remainders;
- case splits on `ite`;
- zero tests of `or` / `xor`.

A shift by a variable amount that the path bounds to few values is split into one case per value
(`decSplit_sound`).

### 3.5 Exits (`exit ADDR`)

`exit ADDR` names an address or label outside both regions. A jump there is a path end: a tail call, or a
hot patch's fallback.

- Two ends at the same exit are compared like two returns: registers in `outs`, memory outside the zone.
- Ends at different exits do not pair.
- An exit inside either region is rejected.

For in-place Thumb proofs of explicit numeric address ranges, `--outs` can specify
the live registers at the region's exits instead of the default ABI register `r0`.
Use comma-separated register names for one range. For several ranges, use
`--outs "0x100:0x120=r1 r2,0x200:0x220=r3"`, with spaces between register names
and commas between range entries. Omitted ranges use their defaults.
The certificates can require additional outputs. The resulting theorem compares the selected
registers and memory outside the zone. For a patch within a function, inspect the
unchanged continuation at each exit to confirm that it overwrites omitted registers
before reading them.

References: `Cert.exits`, `checkWith_sound_with`.

### 3.5a Jump tables (`br xN`)

An indirect jump through a table of offsets (a compiled `switch`) is split by value. Reading a table that the
path knows gives a conditional over the index, so the target's only unknowns are comparisons of one term
with constants. The jump then has one case per constant and one case for none of them, each with a literal
target (`Res.cases`). Exactly one case holds in any state, and its target is the jump's target, so every
case is explored separately and is checked as a path end or a cut.

On an AArch64 ELF side without `--cert`, the table's contents come from the file
(`nocompiler_analysis::jumptable`) as facts about the entry memory (`pre`). With a certificate, the
certificate states them. Each path condition is normalised before it is decided, and an undecided
condition is decided again with the path's equalities substituted.

References: `jumpCases_sound` (Rel/Symbolic/Jump.lean), `jumpRes_sound` (AArch64), `decArithWith`; examples
`a64-switch_{l,r,wrong}` in examples/deployment/check.sh.

### 3.5b Calls of an unchanged function (`same`, `frame`)

`same ADDR` lists a callee that both sides call unchanged. The checker does not execute it:

- An explored path ends at a listed entry, as it does at an exit.
- Two ends at the same listed entry need these to agree on both sides: every register but `x30`, and
  the memory. Both return addresses must also be literals.
- Exploration then continues from the two return addresses with fresh variables. Registers other
  than `x30` get a shared variable on both sides; `x30`, the flags and the vector registers get each
  side's own variable; the memory gets a fresh memory variable.
- `frame RET K` names a call site by its return address. A call returning there also keeps the
  callee-saved registers (x19–x29, sp) and the caller's frame `[sp, sp + K)` as they were before the
  call. That is how a caller that saves `x29`/`x30` before the call can return afterwards. The frame
  words are read from the memory before the call under the path (`resolveP`), so a word resolves past
  a store the path's facts place outside the frame (a reference count written through a pointer, with
  `frame F`).

The theorem is stated for every callee transformer `T` of the class `CallT X.same X.frames`, as a hypothesis:
`∀ T, CallT cert.same cert.frames T → PartialEquivC cert.same T …`. The class requires:

- A call is one step that returns to `x30`.
- The registers other than `x30` and the memory after the call are a function of the registers
  other than `x30` and the memory before it (the same function on both sides).
- At a named call site, the callee keeps x19–x29, sp and `[sp, sp + K)` (`CallT.frame`).

`same ADDR reads R.. results R..` narrows this for one callee (`Cert.abi`). Two ends there need to
agree only on sp, the memory and the registers `reads`. Afterwards only the `results` get a shared
variable, and the other registers get each side's own. `CallT.det` then assumes that much and no more:
the results and the memory after the call are a function of sp, the `reads` registers and the memory
before it (`Gen.abiIn` / `Gen.abiOut`). For a C function with `n` arguments that is AAPCS64's
`reads x0..x(n-1)`; the report lists it as `abi@ADDR`.

The report lists these as hypotheses (`sameCallee`, `frame@RET`). That the deployed callee is such a
`T` is not checked: it holds when its bytes are the same in both files, it follows AAPCS64, and it
does not write the caller's frame.

References: `checkWithC_sound` (Rel/Checker/Gen/SameCall.lean), `checkC_sound`
(ISA/AArch64/Rel/SameCall.lean); examples/samecall/check.sh.

### 3.5c Calls of the function itself (`self`)

`self ADDR` lists an entry through which the function calls itself (its own PLT entry). These calls
are stepped over by induction on the nesting depth:

- An explored path ends at a `self` entry, as at a `same` entry. The two sides must agree on every
  register but `x30` and on the memory there.
- After the call, only the result registers (`outs`) get a shared fresh variable. The other registers
  get each side's own variable, and the memory gets a shared fresh memory variable. At a `frame` site,
  x19–x29, sp and `[sp, sp + K)` are kept, as for `same`.
- The two sides start from two entry states that agree on the registers and the memory (the zone
  must be 0). The inner calls start from such states too.
- `self ADDR reads R..` (`Cert.selfReads`) weakens that: the entry states need to agree only on sp,
  x19–x29 and the listed registers. The right side's other registers get their own variables (`64 + r`,
  `Gen.rightS`), so the checker shows that the function does not read them before writing them. A
  self call then needs only those equal (`Gen.selfIn`, `Calls.rel`). This adds no hypothesis: the
  top-level theorem still starts both sides from one state.

The semantics (`StepS`, ISA/AArch64/Rel/SelfCall.lean) runs a self call as the function's own run
from its entry, nested at most `n` deep (`SelfB n`). `checkS_sound` proves `PartialEquivS` for every
`n` by induction on `n`: the calls of depth `n + 1` are runs of depth `n`, which the hypothesis
relates. The theorem's hypotheses are `CallT` for the `same` callees and `SelfABI` for the self
calls (x19–x29, sp and the caller's frame kept at named sites). The report lists them as `selfCall`
and `frame@RET`.

Entry facts are allowed only on read-only bytes: `ld op M0 (lit x) == lit v`, for example a jump
table. Every state of the semantics keeps these bytes (`Ro`). The report lists this as `readOnly`:
the table is in a read-only page, so a write to it faults. The explorer adds the facts about the
current memory term to the path that its loads are resolved under (`Isa.memFacts`, Gen). A table
therefore stays readable after stores through unknown pointers and after calls.

With `frame F` (a private frame, Rel/Checker/Gen/Frame.lean), the self semantics' steps also keep
it (`frameOk`): a load or store through a base other than sp misses `[sp, sp + F)`. In each nested
run, sp is that run's own. A function that writes through object pointers (reference counts) and
then returns through its saved x30 needs this. A store's frame fact stays on the path (a load's
does not), and a later load at a constant offset into the frame skips the stores that the fact
places in the other region, without the decider (`sepCovers` in `resolveP`, Rel/Certificate.lean).
Stage 2 proves a self-call certificate one segment at a time (`checkS_parts`), so a rejection names
the cut whose segment fails. In native mode (untyped) each segment's theorem is its own module,
checked in parallel (`REL_SPLIT_JOBS`, default 4; `REL_SPLIT=0` for one file): `RelSHead` holds the
code and the certificate, `RelSPart{k}` one theorem each, and `Stage2` imports them, assembles
`rel_ok` and audits the axioms of the final theorem, the parts' included.

References: `checkWithS_sound` (Rel/Checker/Gen/SameCall.lean), `checkS_sound`
(ISA/AArch64/Rel/SelfCall.lean); examples `self-call` / `self-call-wrong` in examples/samecall/check.sh.

### 3.6 Partial and total equivalence

The path checker proves partial equivalence: if both sides finish, they agree.

For loop-free code, `runsV` (`Rel/Checker/Total.lean`) adds that a run exists:

- `Gen.exploreP` explores with each instruction's progress conditions (`Lowered.need`): aligned load and
  store addresses and jump targets, no `ecall` / `unimp`.
- It checks that every path's conditions imply them.
- `total_of_checkV` combines `checkV` with `runsV` on both sides: both runs exist and are observably equal.

Write the facts the conditions need as `pre` lines, in the code's own form (`ra & 3 == 0` for a `ret`).

## 4. Reordering loop iterations (`reorder`)

### 4.1 The problem

Two loop nests may compute the same cells in a different order: forward against backward, or a different
tiling. They have no common cut: at a head visit the two sides have done different iterations.

A `reorder` block (`Rel/Reorder/`, `ReorderCert`) proves them equal per cell instead.

### 4.2 The block

Each side is a loop head with:

- a one-sided invariant;
- a rank (which iteration this is);
- a count;
- the cells the iteration writes.

All of these are expressions over the registers at the head.

```
reorder L 0x1004 exit 0x1020 R 0x2004 exit 0x2020
  vars c
  L t0 = c                  # head registers, as in a cut (others kept, `free` ones dropped)
  R t0 = c
  fact L c <u a2            # head facts; `pre` facts hold on both sides
  fact R 1 <=u c
  rank L t0                 # rank R a2 - t0: the backward loop counts down
  count L a2
  cell L a0 + t0            # cell R a0 + t0 - 1
  out a0                    # the iterations write [out, out + len)
  len a2
```

### 4.3 Expressions

Rank, count and cells are built from:

- registers, literals, `+`, `-`, `*`;
- frame words `ld(M0, sp + 120)` (`AExp.slot`): the 8-byte word at a register plus a constant, at the visit.
  A slot the head declares with `slot L|R <address> <width> = <value>` resolves to its value;
- the 32-bit operations `addw(a, b)`, `mulw(a, b)`, … (`AExp.rw`), so a cell can be the address exactly as
  the code computes it.

Ranks and counts may also use the block's `vars` (`AExp.cvar`):

- at this visit, the cut variable;
- at the next visit, the value the path pins it to.

Cells may not use `vars`: a visit's cells are a function of the machine state.

### 4.4 The checks (`ReorderCert.check`)

Per side:

- Every path of one iteration ends either at the head, with the rank one higher and below the count, or at
  the exit after the last one.
- The exit may be the head itself: a nest over the loop's first iterations only, which stops at its head
  at rank count. An end back at the head is then checked twice, as the next visit under rank + 1 ≠ count
  and as the exit under rank + 1 = count (`Spec.endOkWith`; no `buf` invariants;
  `lean/Tests/Rel/Reorder/HeadExit.lean`).
- It stores only to its cells or the stack zone (`Spec.check`).
- The cells lie in `[out, out + len)`, and count · cells = len.
- Two iterations of different rank have disjoint cells (`visitOk`).

Across the sides (`pairCheck`):

- For each pair of explored iterations and each pair of cells, the path proves the cells different or the
  byte written equal.
- Both sides' terms are in one valuation.
- Right-side loads outside out ∪ zone are redirected to the left start memory, and so are one-byte loads at
  the compared cell itself (outside the zone): each side writes a cell only in its own visit, so both start
  memories still hold the cell's first byte (read-modify-write cells, e.g. `out[i] = f(out[i], in[i])`).
- Before that, the right byte's load addresses are rewritten to the cell, a load address of the left byte or
  of the left path, where the path proves them equal (`canon`): both sides then load one byte through one
  term.
- On AArch64 (`checkB`) the decision adds `decBytes` (`Rel/Symbolic/Bytes.lean`): a condition over at most
  two one-byte loads is decided by every value of the bytes on the path's closed literals (after rewriting
  the path's load addresses to the condition's). This decides the byte arithmetic of vector lanes
  (`umax`, masks, wrapping `+1`/`−1`) against the scalar code's branches.

The theorem: `ReorderCert.sound` (`reorder_full`). Two nests started at their first head visits on the same
memory reach their exits with memory equal outside the zone.

Each iteration must be loop-free from head to head. An inner loop needs a summary first (below).

Example: `lean/Tests/Rel/Reorder/Basic.lean`, forward against backward copy.

- Rejections: a read after write across iterations, an overlapping cell, a missing cell, a wrong mapping,
  a wrong rank.
- relcert.rs `reorder_block` pins the Lean literal the test checks.

### 4.5 Hints in a reorder block

- The certificate's `use` lines are also the `reorder` blocks' hints (`ReorderCert.lemmas`), in the
  block's cut-variable names.
- All three checks decide with `decLem`, over the hints and their copies for the second visit's and each
  side's variable names.
- A hint holds at every instance, so a copy is sound anywhere.

Example: `lean/Tests/Rel/Reorder/Hint.lean`, a `mulw` index against a 64-bit one. It is rejected without
the hint, or with an unproved bound.

### 4.6 Inner loops as jumps

A unit may contain inner counter loops. A side's `sum` blocks are its **jumps** (`Spec.jumps`,
`Rel/Summary/SumJump.lean`).

At a jump's loop head, the unit's exploration:

1. stops;
2. checks the loop's head cut there (`jumpOk`):
   - the summary itself is checked as for a `sum` block;
   - the counter is below the bound;
   - the exit cut's registers are over its fixed variables and result;
3. goes on from the loop's exit with:
   - the fixed variables as pinned at the head;
   - the result and the other registers as fresh variables (from `2^20·(d+1)` for the `d`-th jump on a
     path);
   - the head's memory (the loop stores nothing).

`jump_sound` gives a valuation for the continuation:

- it agrees below the fresh variables;
- its result equals the fold (`SumSpec.Fact`).

The unit's ends carry these facts (`Spec.SegEnd`).

Example: `lean/Tests/Rel/Reorder/Jump.lean`, a unit with an inner summing loop. It is rejected without the
jump, or with a wrong exit.

### 4.7 Declarations and links

When a stored value depends on a jump's result, the two sides' results must be related.

**Declarations.** Each side may declare a jump's summary over the unit's start valuation (`SumDecl`,
`Rel/Reorder/Declarations.lean`):

```
declare L|R <jump> counter i from <A0> at <k0> count <cnt> term <term>
```

The checker checks the declaration on every end:

- the head's accumulator and counter equal `A0` and `k0` under the end's path;
- the count is `N − k0`;
- the loop's term at a symbolic counter in range equals `term`.

**Links.** `link sum L i == sum R j` lines are literals over the joint valuation. The per-cell comparison
assumes them.

`ReorderCert.sound` takes one hypothesis, `LinksOk`:

- Given the declared facts, start memories that agree outside out ∪ zone, and the heads' facts, the links
  hold.
- It is a statement about the declared terms only (no code).
- It is proved by hand; trivial without links (`linksOk_nil`).

Example: `lean/Tests/Rel/Reorder/Link.lean`. Both sides add the same inner sum; `rk_links` proves the link.
It is rejected without the link, or with a wrong declaration.

### 4.8 Frame slots above `sp` (`zone-hi`)

The zone may also cover `[sp, sp + N)` (`zone-hi N`, `Spec.zoneHi`, region `zoneR`). These are frame slots
that the units write above `sp`.

- Both sides must declare the same zone.
- Cells must lie outside it.
- Right loads are redirected to the left start memory only outside it.

Example: `lean/Tests/Rel/Reorder/ZoneHi.lean`. A unit stores its counter to `8(sp)`; it is rejected without
`zone-hi`.

### 4.9 Sum summaries (`sum`)

An inner loop whose only effect is an accumulation gets a sum summary first (`Rel/Summary/Sum.lean`,
`SumSpec`):

```
sum L 0x1008 exit 0x101c
  vars k a s
  head t0 = k               # the head's registers (one-sided cut), `head free …` dropped
  head a3 = a
  exit a3 = s               # the exit's registers
  fact k <u a2
  counter k                 # the counter, the accumulator, the exit's result
  acc a
  result s
  fixed …                   # head variables every iteration keeps
  term lbu(M1, a1 + k)      # what one iteration adds (fixed variables, k, entry registers, memory)
  bound a2
  w32                       # an `addw` accumulator
```

`SumSpec.check` explores one iteration. There is no store, and it ends either:

- at the head again, with `k + 1 < N`, the fixed variables kept and `a' = a + term` (`addw`); or
- at the exit, with `s = a + term` and `k + 1 = N`.

`sum_sound`: from a head visit with `k < N`, the run reaches the exit with `s` the fold of the update over
`term[k := k + i]`, `i < N − k`.

- `wfold_add`: `a + Σ`.
- `wfold_addw`: the sign extension of the 32-bit sum.

Example: `lean/Tests/Rel/Summary/SumRule.lean`, byte sums with `add` and `addw`.

- Rejections: the wrong width, summand, and bound.
- relcert.rs `sum_block` pins the literal it checks.

### 4.10 Map summaries (`map`)

An inner loop that fills a buffer gets a map summary (`Rel/Summary/Map.lean`, `MapSpec`).

- Iteration `j` has counter `k0 + j`.
- It stores `h` at `base + 8j`. `h` is a word over the fixed variables, the counter and the head's memory.
- The block is written like a `sum` block, with `start <k0>`, `base <b>` and `store <h>` in place of
  `acc` / `result` / `term`.

`MapSpec.check` explores one iteration: one 8-byte store at `base + 8(k − k0)`, and `h`'s loads miss the
buffer.

`map_sound`: the exit's memory is the head's outside the buffer, and the stored words inside it.

As a jump in a unit (`Rel/Summary/MapJump.lean`):

- The continuation's memory is the head's stores over a fresh memory variable.
- The jump's fact describes it.
- The buffer must lie in the zone (`writesOk`, `bufZone`).

Example: `lean/Tests/Rel/Reorder/Map.lean`.

### 4.11 Buffer invariants (`buf`)

A head may carry buffer invariants (`Spec.bufs`, `Rel/Summary/Buffer.lean`):

```
buf L|R index j base <b> count <n> word <h>
```

- The words at `b + 8j`, `j < n`, are `h`.
- They are part of the head invariant.
- They are premises of `LinksOk`, so a hand-proved link can read a buffer in the zone.

At every end back at the head, the checker shows that the end memory's word at a fresh index `j < n'` equals
the end's `h`. Two instances are known at that index:

- the start's invariant;
- each map jump's stored word.

Loads of a jump's fresh memory outside its buffer read the head's memory.

Example: `lean/Tests/Rel/Reorder/Buffer.lean`. It is rejected with a wrong word, or with a bound past the
filled part.

### 4.12 A reorder block as one cut step of the general checker

`Rel/Checker/Gen/ReorderBlock.lean`, `checkWithBlocks`:

- At a cut whose pcs are a block's start points, the general checker checks the block instead of a segment.
- It then goes on from the block's exit cut.
- `checkWithBlocks_sound` has the general checker's conclusion, given each block's `LinksOk`.

A `reorder` block with `block` becomes a `Reorder.Block` (`Rel/Reorder/Block.lean`):

```
  block
  bind sp = sp - 2384       # a block variable as a term over the entry registers (else fresh)
  keep R sp - 8 = s0        # an 8-byte frame word R keeps (saved register), over entry registers
  wzone R 0 2296            # where the side writes, within the zone (below sp, above sp)
  prelude R at 0x10e2f0     # code from the block's start to the first head visit:
  prelude R free t0 t1      #   its start cut (registers, `slot`, `fact`, `fuel`), rank 0 of 1
  exit vars n               # the exit cuts' own variables
  exit L sp = sp + 2032     # each side's exit cut (`Spec.exitC`): registers, `slot`, `fact`
  exit R ra = ra
```

Entry:

- The block's variables (`var i`, `i < 32`) are the registers at the start, not the entry registers.
- The entry link renames them: `bind`, else fresh variables pinned at the cut (`Block.entryOk`).
- It checks both start cuts and the kept words against the general cut's sides.

Memory:

- Each side leaves its memory unchanged outside its write zone and the out region.
- So a kept word outside the write zone still holds at the exit.

Exit cut (`Block.exitCut`, `exit_holds`) carries:

- the exit cuts, renamed;
- the kept words;
- the right side's zone, as fresh words over the left memory.

Example: `lean/Tests/Rel/Reorder/Block.lean`, `fwd` / `bwd` as whole functions.

- Rejections: without the block, or with a wrong cell.
- relcert.rs `reorder_gen_block` pins its `BT`.

## 5. Certificate inference

There are two proposers, selected with `--infer rust|lean`. The same Lean check decides whatever
either proposes.

By default (and with `--infer rust`) only Rust proposes, on every ISA. On untyped RV64 and AArch64 pairs
it first runs a port of the Lean proposer's search (`src/search`): the same cut choices, ratios,
samples, affine invariants and Houdini pruning, with Rust symbolic execution and an SMT solver deciding
inductiveness, so Lean checks one certificate. Then it tries its sampling candidates. The Lean proposer
runs only with `--infer lean`. A rejection therefore never waits for a Lean search.

| Proposer | How it proposes |
| --- | --- |
| Rust, ported search | As the Lean proposer below, in Rust (`src/search`). The RV64 step follows Lean's lowering; the AArch64 step interprets the instruction's IR lifting. The report's `search` field gives its tries, checks and time. |
| Rust, sampling | Runs both functions on random inputs. Places cuts at loop latches, with visit ratios taken from the sampled visit counts (k:1 for unrolled loops). Solves each register as an affine term mod 2^64, and degree-2 terms of a counter and an argument register. Keeps candidate facts that hold in every sample. |
| Lean | Proposes cuts at loop heads and latches from a fixed list of ratios, filtered by how the segments end. Prunes non-inductive facts (Houdini). Keeps the first certificate the checker accepts. |

AArch64 cut discovery follows reachable direct edges from the entry, including
in-domain call targets and their return sites. A register-indirect jump can
target any word, so discovery conservatively retains the domain in that case.
This filtering only selects candidate cuts. The checker still uses the original
code and domain.

The AArch64 Rust symbolic step encodes supported FP arithmetic and comparisons
using the same `Tm.uf` keys as Lean's `Rel.Exec.fpK`. Operands stay ordered and
a fused multiply-add has its own key. The sampler uses concrete IR operations,
including per-lane NEON FMLA. Only the Lean checker can accept a certificate.

For AArch64 inference, failed Lean exploration reports the side and PC for an
out-of-domain transfer, exhausted fuel, a path-count limit or a stuck symbolic
step. The latter includes the instruction word when available. A process
timeout can interrupt the search before it produces a diagnostic.

On the Rust side:

- A sampled discrepancy is diagnostic evidence only.
- On AArch64 and Thumb-2, when it proposes nothing, the report gives an `inference_failure.code`:
  `unsupported_cfg`, `different_loop_structures`, `unsupported_sampling`, `sampling_fuel_exhausted`,
  `insufficient_usable_samples`, `no_loop_cut_alignment`. On RV64 a pair without a proposal is
  rejected with the reason in `why`.

Callees reached by direct calls and tail calls are run as part of the function. Their code is added to the
domain, so the theorem speaks of runs that include them.

## 6. Type-guided facts

When both sides are typed, the typed checker's per-point types supply facts the symbolic state cannot
derive:

- loop-invariant index ranges at cuts;
- values loaded from capabilities;
- `where` relations between inputs.

Candidates are generated from the type at a cut:

- address links between a pointer register and its capability;
- no-wrap of a capability;
- separation of an exclusive capability from the others.

Each is kept only if the type entails it, by one Presburger query:

- `uniCheck_sound` on RV64;
- `TyView.entails` on the shared view, for AArch64 and Thumb-2.

The facts then join the path, so a load through a store into a different capability resolves.

Soundness rests on the typed checker's per-point invariant: the type at a pc holds at every reachable state
there (`equiv_of_sigU` on AArch64 and Thumb-2).

Width matters: on Thumb-2 an address link holds modulo 2^32. A 64-bit fact cannot state that, so it is
dropped.

## 7. Straight-line code: the shared graph

Loop-free pairs without conditional branches (for example Fiat-Crypto field arithmetic) need no cuts.

- Both sides run into one graph of linear forms mod 2^64, with carries as atoms (`dag_sound`).
- The precondition (regions, separation, input ranges) comes from the left `#:` signature.
- An input range is a `where` fact `0 ≤ f ≤ M` on a field.

| Pair | Result |
| --- | --- |
| Typed | Total equivalence, `dag_equiv_of_typed` (`"safe": true`) |
| Otherwise | Partial |

## 8. Loop-free code with branches (`--strategy bitvector`)

- Each side's paths are enumerated symbolically. Paths may not store or loop.
- Every pair of paths whose conditions can hold together must agree on the outputs.
- That is one `bv_decide` theorem per pair (`bv_equiv`).
- `--sext` and `--range` become part of the precondition.
- RV64 only.

## 9. Hand-supplied lemmas and goals

One lemma file (`--lemmas FILE`) holds both kinds of hand-supplied facts:

| Kind | Used by | What it is |
| --- | --- | --- |
| `(lemma …)` rewrite lemmas | Shared graph | Equalities the normal forms cannot reach, typically products of shifted operands |
| `(goal …)` goals | Path checker | A condition the checker cannot decide (or decides too slowly), stated as literals no environment satisfies |

```
(lemma mul_pre13
  (vars x y) (when (< x 2^58) (< y 2^57))
  (lhs (mul (* 64 x) (* 128 y))) (rhs (* 8192 (mul x y)))
  (proof lean preshift13.lean mul_pre13))
```

```lean
abbrev HandGoal (e : List (Tm × Bool)) : Prop := ∀ ρ : Env, (∀ q ∈ e, q.1.B ρ = q.2) → False
```

### 9.1 How each is proved

Each is proved by, in order:

1. the Lean theorem the file names;
2. else `bv_decide` (native mode only);
3. else `omega`;
4. else not at all.

A named proof is checked against the statement (`theorem hg_NAME_ok : HandGoal hg_NAME := @PROOF`). So it
counts only if it proves exactly that goal. Named goals compile in a separate
module. For local iterations the checker imports it directly. With
`NOCOMPILER_AUDIT_HAND=1`, a fresh audit first checks the conjunction against
a separately compiled statement from the literal lists and checks the
dependencies and axioms. As with other Lean builds, run
untrusted code in isolation.

A proof template (`.lean.in`) can refer to the goal by theorem name.
For example, when the lemma file contains `(proof lean helper.lean.in taut)`,
the following line supplies just the body. The tool inserts the goal type.

```lean
hand_goal taut := by goal_unfold; simp_all
```

`NoCompiler.Tactic.Packed` supplies packed arithmetic tactics.
`NoCompiler.Rel.Symbolic.Arithmetic.BitCount` relates sums of individual
bits to population count and provides a one-hot test.
`NoCompiler.Machine.Bytes.LittleEndian` supplies `readLE_digits` for
subloads at any address width.
`NoCompiler.Rel.Gen.consumeSegment` takes a machine, sound symbolic semantics,
cutpoint configuration and seed facts and discharges progress and residual
execution for any endpoint invariant. RV64's seeded segment API uses it.

If one stays open:

- the verdict is `accept (checker)`: the checker accepts assuming it;
- there is no theorem;
- the run writes `sorry` slots to fill.

### 9.2 Collecting goals

`prove` collects goals as it goes:

- the condition left open on a rejection;
- conditions still undecided after `--goal-secs N` seconds.

With `--goal-rounds N` it assumes an open goal and checks again. So one run collects them all into
`goals.lem`.

A proved goal also acts as a fact. On a path that contains all but one of its literals, the negation of the
last joins the path. So a hand-proved bound feeds the checker's own arithmetic.

On AArch64 a `--lemmas` file holds goals only (no rewrite lemmas), for native path
proofs including typed pairs without calls or reorder blocks. Approximation
uses the same `decH_sound` through `checkWithA_sound`. Thumb accepts named
goals with a supplied path certificate, including annotated functions.

Hand proofs may be partial or written for any goal. They never replace the comparison of the two functions
with a specification of one.

### 9.3 The Rust checker

`nocompiler-rel check` is an untrusted Rust version of the checker, with SMT sweeping through z3 and
Bitwuzla. It gives millisecond verdicts while rewriting. It never yields a theorem.

## 10. Linked code ranges and slices

### 10.1 Exporting a range

```
nocompiler typed image-proof program.elf --start 0x1000 --end 0x1020 --namespace NS -o NS.lean
```

This exports a virtual address range of an RV64 or AArch64 ELF as:

- literal instruction words, with kernel-checked decoding;
- one step lemma per instruction.

RV64 ranges with compressed instructions use the byte-addressed mixed-width model.

### 10.2 Lifting a theorem to the containing image

- `binds` checks that the same words sit at the same addresses in a larger image.
- `slice` then lifts a theorem about the range to the containing image and domain, without restating it
  (`Slice.rv64Exec`, `Slice.a64Exec`).
- `Slice.ofSegments` decides from the layout, so large images with gaps are cheap.
- A changed word, a misplaced range or a domain outside the containing one makes the check false.

### 10.3 Facts about linked code

The image export also gives reusable facts:

- both edges of a conditional branch;
- the effective address of an `auipc`-relative load, with its read-only literal data;
- the target and return address of a direct call;
- argument-register writes.

A proof about one linked layout can thus be replayed against another layout of the same code, by supplying
the address correspondence. Callee entry permissions and return behaviour stay separate obligations.

### 10.4 Calls

Calls compose through one interface, `Core.CallTarget`, with a thin adapter per ISA: step relation, pc,
link register, stack and link alignment.

`Core.CallContract` records:

- target and return address;
- callee domain;
- argument registers;
- frame size;
- the loans delegated to the callee.

`checkedCallReturn` runs the callee proof under the loans alone, and resumes the caller at the checked return
address (`reach_of_call` per ISA).

## 11. Observing a check

Untrusted, for reporting only: nothing here feeds a proof (Stage 2 checks the certificate).

- **The run log.** Every report has `run`: the total wall time, each stage's (`stage 1`, `stage 1
  check`, `stage 2`, `rust inference`, …, with `at` naming the nested report of an in-place
  function), the exit reason (`proved`, `rejected at stage 1`, `timeout at stage 1`, `not proved at
  stage 2 (…)`) and the certificate's size. `--log FILE.jsonl` appends the report as one line.
- **The first failure as data.** `Gen.checkWithR` (`Checker/Gen/Reason.lean`) runs `checkWith`'s
  checks in the same order and returns the first failing obligation (segment, the two path ends,
  what failed, the terms compared, the path's conditions); `checkWithR_isNone`: it is `none`
  exactly when `checkWith` accepts. The report's `first_failure` is that object, `why` its text.
- **The check's numbers.** `Gen.Obs.checkStatsR` (`Checker/Gen/Observe.lean`) is `checkWithR`'s
  traversal timed per segment (left and right exploration, pair checks, path counts, decisions),
  with a decider wrapper counting and timing every decision, the refutation tier (table, search)
  apart, the undecided ones, and the slowest ten with their paths: `stage1_stats` in the report.

With a given certificate in native mode, Stage 1 runs this traversal once and prints both:
AArch64 (untyped, no reorder blocks, no same or self calls; self-call certificates time their
parts instead, `stage1_segments`) and Thumb-2 with `checkStatsR`, RV64 with `checkStatsZ`
(`checkWithZoneChecks`: the zone's right entry, the unary facts at cuts). A cut whose address is not
an instruction of its side (a mistyped address, a label read as a number, a function whose
`.size` is missing) is a `cert-error` before Stage 1, with the side's extent: the explorer would
otherwise never meet the cut and unroll the loop to its fuel.

With `REL_CERT_EXPLAIN=1` the Rust port's explain runs too, and its decider reports in the same
schema (`rust_explain.decider`: decisions, refutations, Presburger, memo hits, the slowest ten
queries); `divergence` names what differs when it and Lean's Stage 1 disagree (the verdict, or the
first failing segment). `explain` (the re-exploration that names every failing register) runs only
with `REL_EXPLAIN_FULL=1`. Example: `examples/equivalence/a64/obs_sum.rel` is rejected with its
reason (cut, register x2, `s + ld(…)` vs `s − ld(…)`) in about 3 s.

**Why Stage 1 was so much slower than Stage 2.** The library is precompiled (`precompileModules`):
Stage 1's `#eval` calls the checker natively, as Stage 2's `native_decide` does. On nav2's
`updateWithMax_hoist` (in place) Stage 1's check takes 0.27 s (120 decisions, 94 % of the decider's
time in the refutation tier) and Stage 2 1.8 s with its compilation. The slow Stage 1 runs came
from repeated work around the check: Stage 1 ran `check`, on a rejection the logged check again,
`pathCount` (a third exploration) and `explain`, which re-explores every segment and runs
`eqUnder` (every split) on each failing register. gdb samples on CMSIS-NN dw3x3 had all of the
>30 min in `explain`'s `eqUnder → simpP → decArith`, while the compiled check rejects in 70 s
(mat_mult: 3.6 s against >30 min). Observed Stage 1 runs one traversal and no `explain`.
