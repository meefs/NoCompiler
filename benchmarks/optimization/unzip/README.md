# Info-ZIP unzip 6.0: crc32 with the AArch64 CRC32 instructions

An independent reproduction, with NoCompiler, of the unzip result in Tacit Research's
[post](https://tacitresearch.com/blog/proved-faster-machine-code/) (2026-12-04): one function of
unzip (C), `crc32`, a byte-at-a-time table-driven CRC loop, rewritten with `crc32x` / `crc32b`.
Their build, inputs and loader are not public; this reproduces the idea, not their numbers.

## Files

| file | what |
| --- | --- |
| [fetch.sh](fetch.sh), [fetch.sha256](fetch.sha256) | Debian unzip 6.0-28 source and an arm64 glibc sysroot into `WORK` (default `~/.cache/nocompiler-unzip`; never committed) |
| [build.sh](build.sh) | AArch64 build with clang: `generic` (-O2) and `v2` (-O3 -mcpu=neoverse-v2); `CRC32_ASM=FILE.s` relinks a rewrite |
| [asm/crc32_x.s](asm/crc32_x.s) | the rewrite: same frame and `get_crc_table` call, `crc32x` per 8 bytes, `crc32b` per byte (typed-assembly annotations) |
| [asm/crc32_x_checked.s](asm/crc32_x_checked.s) | variant that checks the 256 table entries at run time (cannot be patched in place: it has a .bss flag) |
| [patch.py](patch.py) | writes the rewrite in place over `crc32` in the linked ELF (`udf` padding; every byte outside crc32 unchanged, checked) |
| [check.sh](check.sh), [mkinputs.py](mkinputs.py) | unzip `-t`/`-p` under QEMU against Python's zipfile on 5 archives |
| [crc_test.sh](crc_test.sh), [crc_test.c](crc_test.c) | the compiled crc32 against a rewrite: lengths 0..4100, 16 offsets, NULL buffer |
| [profile.py](profile.py), [summarize.py](summarize.py), [RESULTS.md](RESULTS.md) | modeled speed (below) |

## The pair

For the `generic` build the original and the rewrite share the first nine instructions byte for
byte (frame, argument moves, `bl get_crc_table`), and their loops correspond one to one: the C
source is already unrolled (`DO8` while `len >= 8`, then `DO1`), and so is the rewrite (`crc32x`
loop, then `crc32b` loop). They differ in how one byte (eight bytes) updates the CRC: the original
loads `tab[(c ^ b) & 0xff]` from the table `get_crc_table` returned, the rewrite uses the
instruction.

## The proof

The statement compares the original with the rewrite (never with a functional specification).
The CRC lemmas in `lean/NoCompiler/Crc/` (`crcByte_table`, `crc32x_eq`, `crc32b_eq`) are used inside
the proof, as facts about the instruction and the C table step.

The relational checker cannot run this pair yet: it has no term for the CRC32 instructions and no
facts about table contents. The proof is therefore hand-written, as a cut-point simulation
(`Core.RelSim`), over the words of the two linked ELFs (`lean_code.py` reads them).

**Statement** (`Unzip/Equiv.lean`, standard axioms only): `crc32_region_equiv` is
`Core.PartialEquiv` between the original's region (`0x21cb30`, just after `bl get_crc_table`,
to its `ret`, 62 words) and the rewrite's (the same entry to its `ret`, 18 words), every access
allowed. Started in the same state, any finished run of each ends at the same pc (the caller's),
with the same status, `w0`, callee-saved registers, sp and memory. `crc32_region_refines` adds
`Core.CondTotalRefine`: if the original's region terminates, so does the rewrite's, with a
matching result.

Five pairs of cut points: entry, 8-byte loop head, tail test, byte-loop head, done. The related
states are equal except the pc, x9 and x10, and the flags agree because both sides compare equal
x19. Each segment is walked one instruction at a time on the left run and built on the right
(`Unzip/Seg.lean`). The table steps of the original become `crcByte` (`byte_step`, from
`TableOk` and `crcByte_table`), and `crc32x`/`crc32b` become `crcBytes`/`crcByte`.

| hypothesis (`Pre`) | class |
| --- | --- |
| pc = `0x21cb30`, running | the region entry |
| `TableOk`: the 256 8-byte entries at x0 have the CRC-32 table in their low 32 bits | obligation on the original program (`get_crc_table` returns zlib's table; nothing writes it) |
| `RetOk`: the return address saved at `sp + 8` is outside both regions | calling convention (the caller's code); the prologue saved x30 there |

The rewrite does not read the table. `asm/crc32_x_checked.s` would remove `TableOk` by checking
the table at run time (not patchable in place).

Files in `lean/` (library `UnzipProof`, not a default target):

| file | what |
| --- | --- |
| `Unzip/Code.lean` | the crc32 words of both ELFs (`lean_code.py ORIG PATCHED OUT`) |
| `Unzip/Fetch.lean`, `Unzip/Stepper.lean` | generated (`gen/fetch.py`, `gen/stepper.py` from `gen/decoded.txt`, itself from `gen/Decode.lean`): the instruction at each pc (by `rfl`) and what one step does there |
| `Unzip/Steps.lean` | one-step lemmas for each instruction form (fault branches explicit) |
| `Unzip/Seg.lean`, `Unzip/Norm.lean` | walking a segment; a normal form for the states |
| `Unzip/Glue.lean` | `TableOk`, `byte_step`, a doubleword load as eight bytes |
| `Unzip/Equiv.lean` | the relation (for any zone `Z` where the memories may differ), the five segments, `RelSim`, determinism of the rewrite, the theorems |
| `Unzip/ElfRead.lean`, `Unzip/Elf.lean` | the two linked files read by the kernel: both parse (`Image.parse`), hold `codeL`/`codeR` at `0x21cb0c` (`Image.rvBind`, hence `Code.LoadedA`), and differ only in crc32's 292 bytes; `crc32_elf` |
| `Unzip/Zone.lean` | two memories equal outside a zone (`MemZ`): reads outside it and every permission check agree |
| `Unzip/Prog/*.lean`, `gen/ctx.py` | the whole of `.text` (below) |

**In the linked files** (`Unzip/Elf.lean`, `crc32_elf`): both ELF files parse and hold, at `0x21cb0c`, the two
crc32s the region theorem is about. They are byte-identical except crc32's bytes (file offset `0xcb0c`, 292
bytes). The patched region refines the original's in the form `Core.RegionRefines` takes in a replacement.
`def_binary` cannot do this binding for a 178 KB file within 8 GB: the kernel computes the length of the whole
flattened file at every byte access. `ElfRead.lean` restates `decode`/`valid`/`bindCheck` over a byte reader,
equal to upstream's by `rfl`, so the reads go through the tree.

**The whole of `.text`** (`Unzip/Prog/Main.lean`, `unzip_text`, standard axioms only): the two
programs are the instructions of `.text` from `main` to `.init` in each file (25 335 words), on the
lowered AArch64 step the context checker uses (`Ctx.step`). From `main` entered in both processes
(the same state, but crc32's bytes), every finished run of the original's `.text` is matched by
one of the patched program's, and conditional total refinement holds; the two ends are related by
`Rel`. A run finishes when it leaves `.text` (a call into libc through the PLT, `main`'s tail call
returning into libc) or the process stops. Outside `.text` the related states are the same but
x9, x10 and crc32's bytes (`rel_out`). Given an original execution proved total
up to this boundary, `unzip_text_total` gives `Core.TotalRefine` for the same
two executions. It uses the same reachable-state hypotheses `Hyps`.

`gen/ctx.py` builds the table from the two files: for each of the 25 214 shared pcs, which
registers may differ there (only x9 and x10: after crc32 returns, and where libc may enter `.text`, below), and for the 406 dynamic jumps
their targets (return sites from the call graph, the five address-taken functions for `blr` and
tail `br`, the function's own pcs for a switch `br`). `Ctx.relSim` (`Rel/Replacement/Context.lean`)
checks every row in the kernel, 99 segments of 256 pcs, one `decide` each. The pcs it does not check
are region entries with their own proofs (`Unzip/Prog/Region.lean`):

* crc32's first instruction, the `cbz x1` whose target differs, and the null path (`mov x0, xzr;
  ret`, at a different address in each file);
* crc32's loop, the region theorem above with the memories differing in crc32's bytes;
* 56 `ubfx`/`sbfx`/`lsl #imm`-style moves (UBFM/SBFM) whose destination may differ. The lowering
  reads the destination of every bitfield instruction (only BFM uses it), so the row check would
  reject them; `bf_agree` proves them from the instruction's semantics instead.

| hypothesis (`Prog.Hyps G`, on a set `G` of the original's states closed under its steps: those it reaches from `main`, or, for the whole process, those the process reaches) | class |
| --- | --- |
| H-miss: no shared load reads a byte of crc32 (3 643 of the 25 335 instructions load; the others read nothing, `missesRd_noLoad`; the kernel decides the 164 loads from a known `adrp` page, `KMiss.lean`) | obligation on the original (no code read as data) |
| H-exit: `unzip`'s returns (the 3 declared exits) leave `.text` | calling convention (`main` tail-calls `unzip`; libc's return address) |
| H-cfi: a `ret`, `blr` or `br` lands on one of its declared targets | control-flow integrity of the original |
| H-crc-loop: at the loop (after `get_crc_table`) `TableOk`, the saved return address is a call site, the frame and the buffer miss crc32's bytes | `TableOk`: obligation on the original (the table is built on the heap by `get_crc_table`, `DYNAMIC_CRC_TABLE`, so it is not in the image); the return address: control-flow integrity; the frame and the buffer: obligation on the original |

Discharged in the kernel (no longer hypotheses):

* **crc32's return address** (x30 at crc32's entry is one of its 5 call sites). The certificate
  `C` records it as a known value at `0x21cb0c` (`Ctx.Cert.kvIn`), and the rows prove it from the
  five `bl`s, the only instructions that reach crc32's entry. `SegTable` has no `kvIn`, so
  `Cert.lean` restates its segment check for `C`.
* **x9 and x10 are dead where they differ.** This is the row check: every row lists what may
  differ there, and the kernel checks that the instruction neither branches on, stores, nor
  computes an address from those registers. `gen/ctx.py` only proposes the rows.
* **The words (H-bind).** `cWL`/`cWR` decode the words `gen/ctx.py` reads from the two files
  (`Unzip/Prog/W*.lean`). With H-bind (`Loaded.lean`, `HBind`: every segment's words are the files'
  bytes at its base), a memory holding a file's image (`Image.Holds`, `Image.HoldsExec`, the
  loader's job) holds, at each pc of `.text`, the instruction the program has there, executable
  (`cWL_fetch`, `cWR_fetch`). `Final.lean`'s `unzip_text_elf` and `Proc.lean`'s `unzip_proc_elf`
  take H-bind as their first argument. By default it is a hypothesis (class: tool / extraction).
  `lean/check-gen.sh` (1 s; `elf.sh` runs it) checks it with tools: the two files and the 99 word
  files have the sha256 pinned in `lean/gen/pins.sha256`, a fresh run of `gen/ctx.py` gives the
  same files, and every word is what `llvm-objdump --disassemble-zeroes` (an independent
  extractor: it reads the section headers, `gen/ctx.py` fixed offsets) shows at that address.
  **The stronger option:** `lake build UnzipBind` (~5 min, opt-in, not imported by the default
  chain) has the kernel compare every byte (`UnzipBind/Bind*.lean`: one `Nat` comparison per
  segment, `UnzipBind/Win.lean`; `wordsOk`, `rvBind_of`: upstream's `Image.rvBind`) and proves `unzip_text_elf_bound`, `unzip_proc_elf_bound` without
  H-bind (`UnzipBind/Final.lean`).

**The whole process** (`Unzip/Prog/Proc.lean`, `unzip_proc`): the two processes on the hardware
machine (`A64.HwStep svc`: fetch from memory, upstream's evaluator, the kernel's `svc`), from two
states the same but crc32's bytes outside `.text` (e.g. ld.so's entry), each with its file's `.text`
in memory. Every finished run of the original process (it exits, faults or halts) is matched by one
of the patched process; the two ends are related by `PRel`: the same but x9, x10 and crc32's bytes
(`prel_out` outside `.text`). `unzip_proc_elf` states it for memories holding the two files' images. Standard axioms only.

* In `.text` the machine step is the lowered step: memory holds the program (`CodeIn`, from the
  binding), and no instruction writes it (`Frame.lean`: a store checks `canWrite`, which needs
  `¬x`, so every instruction of the profile keeps the executable bytes and the permissions).
* Outside `.text` both processes run the same bytes (ld.so, libc, the start-up code, the PLT, the
  kernel). The table lets x9 and x10 differ at the 738 points where libc may enter `.text` (after
  each call into the PLT, the return sites of functions that tail-call it, `main`, the qsort
  comparator), and the rows check them dead from there.

| hypothesis (`Prog.PHyps`, on the states the original process reaches) | class |
| --- | --- |
| `.text`'s obligations above, on those states | as above |
| H-bind: the words arrays (`W*.lean`) are the executable segment of the two ELF files (kernel-checked in the opt-in `UnzipBind`) | tool / extraction (`check-gen.sh`: pinned sha256, regeneration, `llvm-objdump`) |
| H-nofault: in `.text` the original's machine step does not fault (that every word there is an instruction of the profile is checked by the kernel: `ProfAll.lean`) | obligation on the original |
| H-libc: an excursion outside `.text` from two states the same but x9, x10 and crc32's bytes ends in two such states, both `.text`s still in memory | environment (libc, ld.so, the kernel: the same bytes in both processes; x9 and x10 are scratch registers in the calling convention) |
| H-reenter: the environment enters `.text` only at one of the 738 points | control-flow integrity of libc (returns to its caller, calls back registered functions) |

Discharging H-libc needs the same check over libc's 277k instructions (~1 100 segments), about 5 h of
kernel time.

**What the kernel checks in place of hypotheses, and why the rest remain.**

* Profile: every one of the 25 335 words of `.text` decodes to an instruction of the profile
  (`ProfAll.lean`, ~6 min), so in `.text` the machine's step is the lowered step unless it faults.
* Loads from a known page: the certificate carries the `adrp` pages the rows prove at the pcs after
  them (`Ctx.Cert.kv`, 1 111 pcs). At 164 loads `ldr …, [xB, #off]` the address is that page plus
  the offset, and the kernel checks it misses crc32 (`kmissOk`). `CtxK.lean` is `relSimOn` with
  `hmiss` given those known values (one more premise; a copy, the checker is unchanged).
* H-miss elsewhere: the rows' known values are pc-relative constants only (`kvList`), so a page
  moved by `add` (`adrp; add; ldr`) is not known; following it needs a checker change. 845 loads are relative to `sp` or `x29`. The stack's place comes from the
  kernel, and every prologue moves `sp`, so missing `.text` is the loader's layout plus no stack
  overflow. The other 2 634 load through pointers held in memory or passed in registers (`malloc`,
  libc, `argv`, structure fields). Missing crc32 there is memory safety of unzip and libc. The rows
  know exact values only, not ranges or provenance.
* H-cfi: 102 `ret`s (non-leaf functions reload x30 from the stack: return-address integrity), 302
  `blr`s (function pointers loaded from memory), 7 `br`s (tail calls through pointers; switch
  targets need the index bound, which the rows do not track). This is control-flow integrity of
  the original. A scan of the image only shows which code addresses appear as constants, not
  where computed or loaded pointers go.
* H-reenter, H-exit, H-libc: what libc does with its return address and the callbacks it is given.
  That needs libc's code, not unzip's.
* H-nofault: faults come from addresses (as H-miss) and the kernel's mappings.
* `TableOk`: `get_crc_table` (`DYNAMIC_CRC_TABLE`) `malloc`s 2 KB, fills it with a 128-iteration
  NEON loop and caches the pointer at `0x254ac8`; later calls return the cached pointer. Removing
  `TableOk` needs three things. (a) The loop computes `tab`: a hand proof over the NEON loop, not
  done. (b) `malloc` returns 2 KB of writable memory: environment. (c) Nothing writes the table or
  the cached pointer after the fill: memory safety of unzip and libc. (b) and (c) are not in the
  image, so (a) alone would not remove the hypothesis.

Build: `cd lean && lake build Unzip.Equiv` (a few seconds once `NoCompiler` is built; under 1 GB). `Unzip.Elf`
first needs the two files: `lean/elf.sh` copies them from the build (`build.sh`, `patch.py`) into `lean/elf/`
(not committed). It takes about 20 s and under 4 GB. The proofs fail on other files; the ones used have
sha256 `d93ee0b6…cfb490` (original) and `993f83a9…71b340` (patched). `elf.sh` also generates the
table (`Unzip/Prog/W*.lean`, `S*.lean`, `Table.lean`, `Check*.lean`, `All.lean`, `ProfAll.lean`,
`ProfSegs.lean`, `UnzipBind/Bind*.lean`, `UnzipBind/All.lean`; not committed) and runs `check-gen.sh`.
`lake build Unzip.Prog.Proc` checks it (and `Unzip.Prog.Final`, the `.text` theorem): the ten `Check`
modules take about 2 min and 3 GB each, `ProfAll` about 6 min. `lake build UnzipBind` (opt-in)
adds the ten `Bind` modules, about 30 s each. Build them one at a time (`lake build
Unzip.Prog.Check0`, ...): lake runs modules in parallel, and several at once exceed 8 GB.

Layers. The words (`W*`) import nothing. `ProfAll` (the profile) and `UnzipBind/Bind*` (words =
the files' bytes) import only the words and `Prof` or `Bind`: a change to the certificate (`Defs`,
`Known`, `Table`, `Cert`) or to the hypotheses leaves them built. The rows (`S*`, `Table`, `Cert`,
`Check*`) come next. The segments are tied to the words by `rfl` (`ProfSegs`, `UnzipBind/All`).

## Performance is modeled, not measured

No AArch64 hardware is used. Speed numbers come from LLVM `llvm-mca` (`-mcpu=neoverse-v2`, the
Graviton4 core; `-mcpu=neoverse-n1` for comparison) and QEMU traces: `profile.py` runs `unzip`
under `qemu-aarch64 -d in_asm,exec,nochain`, counts executed translation blocks per function, and
multiplies each block's steady-state `llvm-mca` cycles by its count. The model leaves out cache
misses, branch mispredictions, the kernel and I/O. Results: [RESULTS.md](RESULTS.md).
