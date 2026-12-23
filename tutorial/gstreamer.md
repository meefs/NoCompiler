# Tutorial 1: Optimizing GStreamer with NoCompiler

This tutorial walks through a real AArch64 optimization of GStreamer's video library. You will ask an AI coding agent to optimize compiler-generated machine code, review its proposed rewrite, and use NoCompiler to prove functional equivalence in Lean 4.

## 1. Set up NoCompiler

Install NoCompiler using the official installer. It installs the CLI and sets up the Lean 4 project. You also need Clang with AArch64 assembly support and `ld.lld` on your PATH.

```sh
curl -fsSL https://nocompiler.dev/install.sh | sh
```

Follow any PATH setup instructions printed by the installer. For alternative installation methods, see the [installation instructions](../README.md#1-install).

From the root of your NoCompiler repository checkout, set the benchmark path:

```sh
export GST_BENCH="$PWD/benchmarks/optimization/gstreamer"
```

The benchmark includes the original assembly, optimized assembly, and proof certificate. You can start with these files without building GStreamer.

## 2. Ask an AI agent to optimize GStreamer

The function `video_chroma_up_h2_u8` horizontally upsamples 8-bit chroma samples in AYUV video. It runs on the NV12/YUY2 → RGB conversion path. The benchmark's QEMU trace attributed about 7% of executed translation blocks to this function on that workload.

Open your preferred AI coding agent in the NoCompiler repository and try the following prompt.

> Optimize the AArch64 function `video_chroma_up_h2_u8` in `benchmarks/optimization/gstreamer/orig/video_chroma_up_h2_u8.s` using NoCompiler. Look for opportunities to reduce the instructions executed per loop iteration. Write your own candidate assembly in `chroma-candidate.s`, preserving memory behavior and fitting within the original 156-byte function. Use `nocompiler equiv prove` to verify functional equivalence, creating a relational certificate if necessary. Keep the original file intact and avoid adding input preconditions. Report the proof result, its assumptions, and the expected performance improvement using llvm-mca if available. See `docs/reference/cli.md` for the proof options.

The agent can inspect the original assembly, propose a rewrite, invoke NoCompiler, and refine its candidate based on the proof result. Try this with a model of your choice. Different agents may discover different optimizations.

## 3. Review an example candidate

Here is an example from the GStreamer benchmark. Open the [original assembly](../benchmarks/optimization/gstreamer/orig/video_chroma_up_h2_u8.s) to follow the reasoning.

For two neighboring samples `a` and `b`, it computes the two interpolated values:

```text
left  = (3*a + b + 2) >> 2
right = (a + 3*b + 2) >> 2
```

The compiler implements the multiplication by three using shifted additions. The following excerpt shows the arithmetic for one channel; the full loop interleaves operations for both channels.

```asm
add w15, w11, w11, lsl #1
add w0, w14, w14, lsl #1
add w15, w15, w14
add w15, w15, #2
add w11, w11, w0
add w11, w11, #2
lsr w15, w15, #2
lsr w11, w11, #2
```

The optimization proposed in this example shares `a + b + 2` between the two expressions:

```text
t     = a + b + 2
left  = (t + 2*a) >> 2
right = (t + 2*b) >> 2
```

AArch64 can add twice a register value with a single shifted `add` instruction.

```asm
add w15, w11, w14
add w15, w15, #2
add w3, w15, w11, lsl #1
add w15, w15, w14, lsl #1
lsr w3, w3, #2
lsr w15, w15, #2
```

This reduces the arithmetic from eight to six instructions per channel. The [complete candidate](../benchmarks/optimization/gstreamer/candidates/video_chroma_up_h2_u8_share.s) preserves the loop, memory accesses and address calculations. It also reconstructs the original `x0` value after the loop.

```sh
diff -u "$GST_BENCH/orig/video_chroma_up_h2_u8.s" \
        "$GST_BENCH/candidates/video_chroma_up_h2_u8_share.s"
```

## 4. Prove the transformation

For a loop, NoCompiler's path checker can use a relational certificate describing how the machine states correspond at the loop heads. Open [chroma_up_h2_u8.rel](../benchmarks/optimization/gstreamer/certs/chroma_up_h2_u8.rel).

The certificate pairs the two loop heads at offset `0x1c`. For example:

```text
cut L video_chroma_up_h2_u8+0x1c R video_chroma_up_h2_u8+0x1c
  vars j n m a b
  L x1 = x1
  R x1 = x1
  L x9 = j
  R x9 = j
```

`L` and `R` refer to the original and candidate. Both sides use the same symbolic index `j` in `x9`. The complete certificate relates the other loop-carried registers and marks temporary registers as `free` where their values need not agree at the cut. It sets `zone 0` and introduces no extra input preconditions.

Ask the agent to run the proof against its own candidate and certificate. You can also reproduce the proof of the benchmark example directly:

```sh
nocompiler equiv prove \
  "$GST_BENCH/orig/video_chroma_up_h2_u8.s" \
  "$GST_BENCH/candidates/video_chroma_up_h2_u8_share.s" \
  --target aarch64 --strategy path --infer rust \
  --cert "$GST_BENCH/certs/chroma_up_h2_u8.rel"
```

The certificate supplies candidate invariants. NoCompiler checks the entry paths, corresponding loop iterations and exit paths, and generates a Lean proof. Look for `proved` and exit code 0. The resulting theorem is partial equivalence under the reported observation contract: the two terminating runs agree on the observed results and memory. Read the theorem and hypotheses in the report for the precise guarantee. If the agent’s proof fails, give it the checker output and ask it to revise the candidate or certificate and rerun the proof.

## 5. Evaluate the optimization

The benchmark uses LLVM 23's `llvm-mca` to estimate the loop throughput. Its recorded results are:

| CPU | Metric | Original | Candidate |
| --- | --- | ---: | ---: |
| Cortex-A78AE | Cycles/iteration | 8.01 | 7.51 |
| Cortex-A78AE | Resource bound | 7.8 | 7.0 |
| Neoverse-N1 | Resource bound | 11.7 | 10.3 |

These are static estimates, in cycles per loop iteration. The Cortex-A78AE resource bound decreases by approximately 10%. See the benchmark's [measurement script](../benchmarks/optimization/gstreamer/scripts/mca.py) for the loop extraction and LLVM options. The script uses a machine-specific LLVM installation path.

## 6. From assembly to a shared library

The original benchmark also proved equivalence against the actual linked AArch64 shared libraries, obtaining `RelCheck.deployed_equiv` and `RelCheck.in_place` at level L2. These theorems bind the checked code to the ELF files and establish that the loaded image is unchanged outside the selected region, subject to the reported loading hypotheses. The benchmark records identical output hashes for the original and optimized libraries, and passing GStreamer video tests (67/67).

The [GStreamer benchmark report](../benchmarks/optimization/gstreamer/README.md) documents the pinned build, shared-library proof results, assumptions and differential tests. The assembly exercise above can be followed independently of that build.

## Further reading

- [Equivalence CLI reference](../docs/reference/cli.md#8-equivalence-equiv-prove-options)
- [Equivalence specification](../docs/specification/equivalence.md)
- [Trust model](../docs/trust.md)
- [GStreamer optimization benchmark](../benchmarks/optimization/gstreamer/README.md)
