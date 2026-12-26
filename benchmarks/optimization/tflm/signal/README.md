# TFLM Sqrt32 on AArch64

The extracted sources come from TFLM revision `dfa2fe57`, built with `-O3 -fPIC`. The original library had SHA-256 `c1827378b8f59151f1a83f6ad163bd86ba3bd2630693bbf391ae893f583d74ee`.

## Sqrt32

`tflite::tflm_signal::Sqrt32(unsigned)` (0x10bc38, 140 bytes) calls `MostSignificantBit32@plt`, then runs a
bit-by-bit square-root loop. The candidate ([candidates/Sqrt32_subs.s](candidates/Sqrt32_subs.s)) changes only
the loop: it compares with `subs` and selects the new remainder and root with `csel`, so each loop-carried
chain is add → subs → csel. The original's is add → cmp → csel → add/sub. Same instruction count (9 per
iteration), same bytes outside the loop.

| | insns/iter | a78ae | a76 | neoverse-n1 |
| --- | --- | --- | --- | --- |
| original | 9 | 5.00 | 5.00 | 5.00 |
| candidate | 9 | 3.00 | 3.00 | 3.00 |

llvm-mca 23 estimates of the loop body (`../../gstreamer/scripts/mca.py FILE .LSqrt32_4c .LSqrt32_70`), not
measured speed. The loop runs up to 16 times per call.

## Reproduce the function proof

Run [prove.sh](prove.sh) with Clang, LLD and NoCompiler on PATH. It links the two assembly
files into separate test shared objects at the original virtual address. The branch to the
common callee still targets 0x12dcc0. The test objects contain only the extracted function.
The current checker reports `proved` at L2 on the in-place route. `RelCheck.deployed_equiv`
binds the function theorem to these objects and `RelCheck.in_place` checks the surrounding
image. The complete upstream shared library was unavailable for replay.

- The call is stepped over by the same-callee rule (`same 0x12dcc0`, the PLT stub). Its hypotheses are in the
  theorem and the report:
  - `sameCallee`: the call is the same function of the registers (but x30) and memory on both sides;
  - `frame@0x10bc50`: the call returning to 0x10bc50 keeps x19–x29, sp and the caller's 32-byte frame (the
    AAPCS64 callee contract).
- Other hypotheses: the L2 relocation ones (`hL`, `hR`, `xL`, `xR`).
- Axioms: `propext`, `Classical.choice`, `Quot.sound` and `native_decide` auxiliaries.
- The certificate has one hand-written cut at the loop head: counter, root, bit and remainder equal, plus
  the frame slots holding the entry x29/x30/x19. Rust inference gives no cut here, because its sampler does not
  run the PLT call.

## Differential test

Run [harness/run.sh](harness/run.sh) with Zig and qemu-aarch64-static. The harness redirects
both calls to the same C implementation of `msb32`. The default run compared 67,109,027 inputs
and found no differences. Set `ALL=1` for an exhaustive run.
