# Tutorial 1: Optimizing GStreamer with NoCompiler

This tutorial walks through a real AArch64 optimization of GStreamer's video library. You will ask an AI coding agent to optimize compiler-generated machine code, review its proposed rewrite, and use NoCompiler to prove functional equivalence in Lean 4.

GStreamer is a library used to process audio and video. Its video conversion routines run many times for every frame, so even a small improvement to a frequently executed function can matter.

Normally a compiler translates source code into machine instructions that a CPU executes. Assembly is a human-readable representation of those instructions. NoCompiler lets an AI agent optimize those instructions directly and provides a way to formally verify the result. You can follow this exercise without knowing assembly or Lean beforehand.

You will need a terminal, Git, and an AI coding agent that can read local files and run commands. By the end you will have asked the agent to produce an optimized assembly file, prepared a certificate through the agent, and checked the proof result.

## 1. Set up NoCompiler

Install NoCompiler using the official installer. It installs the CLI and sets up the Lean 4 project. You also need Clang with AArch64 assembly support and `ld.lld` on your PATH.

```sh
curl -fsSL https://nocompiler.dev/install.sh | sh
```

Follow any PATH setup instructions printed by the installer. For alternative installation methods, see the [installation instructions](../README.md#1-install).

The benchmark files are included in the NoCompiler repository. Download them by cloning the repository and entering its directory:

```sh
git clone https://github.com/nocompiler-dev/NoCompiler.git
cd NoCompiler
export GST_BENCH="$PWD/benchmarks/optimization/gstreamer"
nocompiler --version
```

The benchmark includes the original assembly, optimized assembly, and proof certificate. You can start with these files without building GStreamer. If you already have a checkout, enter it and set `GST_BENCH` there. Keep this terminal open for the remaining commands.

Check that the original file is available:

```sh
ls "$GST_BENCH/orig/video_chroma_up_h2_u8.s"
```

The `.s` extension denotes an assembly file.

## 2. Ask an AI agent to optimize GStreamer

Video often stores color information at a lower resolution than brightness information. To convert such video to RGB, GStreamer needs to fill in the missing color values by interpolating between neighboring samples. We will optimize `video_chroma_up_h2_u8`, one of the functions that performs this interpolation on AArch64 (the 64-bit Arm instruction set).

The benchmark found that this function executes frequently when converting NV12 or YUY2 video to RGB, making it a reasonable place to look for improvements.

Start your preferred AI coding agent from the NoCompiler directory. For example, if Codex is already installed, run:

```sh
codex
```

Paste the following prompt into the agent. The agent will work with the assembly files and run NoCompiler for you.

> Optimize the AArch64 function `video_chroma_up_h2_u8` in `benchmarks/optimization/gstreamer/orig/video_chroma_up_h2_u8.s` using NoCompiler. Look for opportunities to reduce the instructions executed per loop iteration. Write your own candidate assembly in `chroma-candidate.s`, preserving memory behavior and fitting within the original 156-byte function. Use `nocompiler equiv prove` to verify functional equivalence. First try automatic certificate inference. Prepare and save a relational certificate as `chroma-candidate.rel` yourself if inference needs help, or save the inferred certificate if available. Check it with NoCompiler and revise it if necessary. Save the proof report and tell me whether the proof succeeded. Keep the original file intact and avoid adding input preconditions. Report the proof result, its assumptions, and the expected performance improvement using llvm-mca if available. See `docs/reference/cli.md` for the proof options.

Let the agent run. It can inspect the original assembly, propose a rewrite, prepare the certificate, invoke NoCompiler, and refine its work based on the proof result. A certificate is a small file of hints about why two programs behave alike, especially at the start of each loop iteration. NoCompiler can infer these hints automatically, and the AI can write or adjust them when inference is insufficient. The agent handles this work, so you can focus on the result without writing Lean proofs or certificates by hand.

Different agents may discover different optimizations. The next sections walk through the existing benchmark example so you have a reference to compare with the agent's output.

## 3. Review an example candidate

Here is an example from the GStreamer benchmark. Open the [original assembly](../benchmarks/optimization/gstreamer/orig/video_chroma_up_h2_u8.s) to follow the reasoning.

For two neighboring color samples `a` and `b`, it computes two weighted averages. The notation `>> 2` means shifting the integer two bits to the right, which divides these nonnegative values by four. The `+ 2` provides rounding:

```text
left  = (3*a + b + 2) >> 2
right = (a + 3*b + 2) >> 2
```

For example, with `a = 20` and `b = 40`, the original computes 25 and 35. The compiler implements the multiplication by three using shifted additions. In the assembly below, names such as `w11` and `w14` refer to registers (small storage locations inside the CPU). `add` adds numbers, `lsl` shifts bits left, and `lsr` shifts them right. The following excerpt shows the arithmetic for one channel; the full loop interleaves operations for both channels.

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

For the same inputs, `t = 62`, and both results are still 25 and 35. AArch64 can add twice a register value with a single shifted `add` instruction.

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

A few test inputs can help us understand the rewrite, but we want a guarantee that applies to every input covered by the theorem. NoCompiler generates a proof checked in Lean 4, a system for verifying mathematical proofs.

The AI prepares both the optimized assembly and the relational certificate (or uses the certificate inferred by NoCompiler). The certificate describes which parts of the two programs should agree as they run. NoCompiler checks these claims before producing a proof. The certificate itself can be wrong, and a failed check gives the agent feedback for its next attempt.

If you are curious about the contents, open [chroma_up_h2_u8.rel](../benchmarks/optimization/gstreamer/certs/chroma_up_h2_u8.rel). The following details are optional for running the tutorial.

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

Ask the agent to run the proof against its own candidate and certificate. To follow along independently or compare with the agent’s result, run this command in your original terminal using the benchmark’s prepared candidate and certificate:

```sh
nocompiler equiv prove \
  "$GST_BENCH/orig/video_chroma_up_h2_u8.s" \
  "$GST_BENCH/candidates/video_chroma_up_h2_u8_share.s" \
  --target aarch64 --strategy path --infer rust \
  --cert "$GST_BENCH/certs/chroma_up_h2_u8.rel"
```

The first two paths identify the original and optimized assembly files. `--target aarch64` selects the instruction set, `--strategy path` selects the checker used for loops, and `--cert` supplies the prepared certificate. NoCompiler checks the entry paths, corresponding loop iterations and exit paths, and generates a Lean proof. Look for the report status `proved` and exit code 0. You can check the exit code immediately after the command by running `echo $?`. A result of `unknown` or another failure status means the proof has not been established. The resulting theorem is partial equivalence under the reported observation contract: the two terminating runs agree on the observed results and memory. Read the theorem and hypotheses in the report for the precise guarantee. If the agent’s proof fails, give it the checker output and ask it to revise the candidate or certificate and rerun the proof.

## 5. Evaluate the optimization

A proof checks correctness. To see whether the rewrite is worth using, ask the agent to compare its performance with the original. The benchmark uses LLVM 23's `llvm-mca`, which estimates how many CPU clock cycles the instructions require. Its recorded results are:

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
