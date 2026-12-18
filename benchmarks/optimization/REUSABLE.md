# Patched libraries and proof coverage

The Thumb archives below are produced by `build_thumb_archives.sh WORK_DIR OUT_DIR`.
The script records the SHA-256, archive member, function, linked region start, object
file offset and scope in one JSON manifest per archive. `nocompiler archive-check`
checks the original and patched bytes against the L2-verified firmware regions,
compares each entire original function outside relocation fields, checks that no relocation writes within a replacement, and checks that all other
archive bytes agree. The table records this tool-checked correspondence and the
scope of the linked L2 proofs. Use `archive-check --replay-proof` with the
original proof options to rerun the linked firmware proofs in Lean and bind the
fresh report to the same image hashes and region list. The archive command
reports `redistribution_verified: false`. Redistribution requires a
whole-function argument for entry conditions, live outputs and supported ISA
state under the allowed relocations.

| Archive | Regions | Patched SHA-256 |
| --- | ---: | --- |
| `libcmsis-nn-patched.a` | 15 | `4085f9f798f10af1ad0409fae464b1fd4f578d5124c1ee2c09b374a89ec40b60` |
| `libcmsis-dsp-patched.a` | 17 | `a446303c43a3b89936a696d2ba2c98f99bc1fa315daac0782416c3fb5617bae2` |
| `libtflm-signal-patched.a` | 13 | `a41b668f50c5b5dd3fd72b1131527a2db15ab93a2f3909271c4dec489f9acaef` |

The AArch64 shared libraries have linked ET_DYN in-place L2 proofs.

| Shared library | Proved regions | Patched SHA-256 |
| --- | ---: | --- |
| `libcmsis-nn-patched.so` | 3 | `4782162f497cc25d3f4fbc353ba4b8fcba5f60b6ed522f1ac3a7ef94e3a9a7a3` |
| `libtflm-reference-patched.so` | 3 | `b73ac1d5b6f22c8b56cc3e5e25f51d5c3544d58a65261424e56c6b31f6f68ed8` |

## Function bundles for distribution

[The distribution catalog](distribution/README.md) packages the four typed
CMSIS functions documented below and the RV64 TFLM person-detection
requantization function. Each entry contains fixed object and original
contract identities, replay inputs and performance information. The build
generates a typed placement theorem and reuses that proof for an archive,
shared object and executable. An independent verifier can rebuild the
proof from the pinned inputs without importing the producer's compiled
modules. These are conditional placement proofs with the recorded
contracts and loading assumptions.

## Checking a patch in its function

For supported leaf functions, add `--scope function` to a direct
`equiv prove --in-place` object or archive comparison. Keep the original
`--object-offset` and `--object-size`. A successful replay reports
`function-proved` with the full symbol in `proof_domain` and the narrower
edit in `offset` and `size`. This compares finished runs under the modeled
entry and placement assumptions. It does not establish termination, prove
other patches in the archive or certify an arbitrary firmware link.
The historical counts below do not include this stronger check.

## Thumb patch regions

These tables inventory patches in the linked firmware. Offsets are relative to
the start of the named object member. Certificate links document earlier
experiments. The current direct ET_REL check established **zero** of these
45 individual replacements with the default certificate.

Run `NOCOMPILER=path/to/nocompiler python3 benchmarks/optimization/check_thumb_windows.py OUT_DIR`
after building the archives. It extracts each candidate window from the
patched member, tries it alone against the original, emits one JSON record
per patch and exits nonzero if any check fails.

| Outcome | Windows |
| --- | ---: |
| Unresolved relocation outside the window | 18 |
| Unresolved transfer outside the window | 14 |
| Unknown instruction outside the window | 9 |
| Direct branch into the interior (`arm_fir_q31`) | 1 |
| Reached Lean but failed with default observations | 3 |

The first 42 failures precede certificate checking. The other three are
whole-function selections. A failed default proof leaves equivalence open.
The linked proofs and emulator tests have separate scopes.

### Replaying framed certificates after linking

Typed whole-function proofs cover four of the 45 recorded patches.
Three patches span entire functions. The fourth edits part of
`arm_mult_q15` and rechecks the surrounding code. The remaining 41
patches have no such guarantee from this replay.

Run `NOCOMPILER=path/to/nocompiler bash benchmarks/optimization/test_thumb_relinked.sh OUT_DIR`
to extract the original and patched members for `arm_dot_prod_q15`,
`arm_power_q15`, `arm_mult_q15` and `arm_s8_to_s16_unordered_with_offset`. Each pair uses a
symbol-relative frame certificate. The script proves
`RelCheck.placed_refinement` once per pair on the two standalone objects
at reference entry zero. The test fixes the original annotations and
instruction hashes. A distributor must approve those pins independently
of the optimizer and protect the evaluator.

| Function | Borrowed data | Length contract | Private stack |
| --- | --- | --- | --- |
| [arm_dot_prod_q15](https://github.com/ARM-software/CMSIS-DSP/blob/9f64ba31591e527c505951943b4b95b0eb2f834b/Source/BasicMathFunctions/arm_dot_prod_q15.c) | Two readable arrays of 2n bytes, writable 8-byte result | unsigned 32-bit | 16 bytes |
| [arm_mult_q15](cmsis-dsp/test/mult_original.s) | Two readable arrays of 2n bytes, writable array of 2n bytes | unsigned 32-bit | 20 bytes |
| [arm_power_q15](https://github.com/ARM-software/CMSIS-DSP/blob/9f64ba31591e527c505951943b4b95b0eb2f834b/Source/StatisticsFunctions/arm_power_q15.c) | Readable array of 2n bytes, writable 8-byte result | unsigned 32-bit | 8 bytes |
| [arm_s8_to_s16_unordered_with_offset](https://github.com/ARM-software/CMSIS-NN/blob/v8.0.0/Source/NNSupportFunctions/arm_s8_to_s16_unordered_with_offset.c) | Readable array of n bytes, writable array of 2n bytes | nonnegative signed 32-bit | 16 bytes |

All four contracts require 4-byte aligned pointers for the word accesses
of these Cortex-M7 builds. The source APIs do not state this restriction
on the input arrays. In particular a naturally aligned Q15 pointer can
fall outside the proof. All regions must fit the address space and miss
the stack. Writable regions must be separate from the inputs. Read-only
inputs may overlap. The loop rank counts remaining groups and the proof
includes scalar remainders. For power, Lean derives the certificate's
unsigned output address bound from the fixed-size result capability.

The `arm_mult_q15` patch covers 22 bytes starting at offset `0x32`.
The [whole-function certificate](cmsis-dsp/certs/mult_typed.rel)
covers all 174 bytes, including the scalar tail and both returns.
Cuts isolate the saturating shifts from the loads and stores. The primary contract
requires a separate destination. Two additional contracts use a single
writable capability for the destination and one input, with the other
input separate. These cover exact aliases `z = x` and `z = y` with the
same relational certificate. Partial overlap remains outside the contracts.
The return observation compares caller-visible memory and preserved
registers. It makes no claim about the final sticky APSR.Q flag.

The type checker proves permitted accesses, saved register restoration,
return and termination. Reachable point types justify frame separation at
stores, including pre-indexed and offset writes. The relational checker
establishes the observations. The placement theorem transports these runs
to independent even offsets. No completed traces are required as inputs.

The script checks both audit digests before importing `Stage2.olean`.
`nocompiler_rel::api::reuse::thumb_refinement` checks a trusted module
digest and reuses the theorem on the object and the archive member.
Rust selects the member and symbol. Lean checks section bytes, relocation
conditions and linked executable bytes. The test links the candidate at
the original address and 64 KiB above it. It also checks shared objects
using the same proof. The ELF theorem quantifies over independent load
biases for both images. Each runtime function must start on a halfword
boundary and fit in the 32-bit address space. The loader must supply the
ELF executable bytes at the biased addresses. Dynamic relocation and
symbol resolution remain outside this guarantee.

After the axiom audit the API returns a serializable `LinkReport`. For
archive builds the script saves `link-object.json`, `link-archive.json`,
`link-in-place.json` and `link-shared.json` beside `Stage2.olean`. Each
records the module digest, the two input and image digests, the selected
functions and ranges, the link-time entries, and the audited axioms.
These files describe conditional function proofs. Verify the trusted
module digest and replay binding before relying on a new image.

Each image must load and protect its own text. Initial memories must agree
on all bytes readable under either signature permission. Each run preserves
its own nonwritable bytes. The exit comparison covers initially equal bytes
outside the private stack zone. This admits different code in other functions
that neither invocation can read. The joint ELF regression links all three
DSP functions together and checks each saved proof against the same pair
of images. It does not compose their calls into a whole-program proof. Entry and code protection requirements still apply at both
the reference and destination placements. These conditions limit reuse
to compatible layouts. They do not certify the caller, arbitrary symbol
resolution, or the rest of the archive.

CI runs `test_thumb_relinked.sh --fixtures` on these four functions.
It checks rejection of a nondecreasing loop, damaged saved registers,
incorrect return, a branch into UDF padding and an ELF with the wrong code.
Replacing a dual product with a single product passes the type checker
but leaves a relational obligation on r12 unresolved. Changing a fused
saturating shift from 15 to 14 similarly fails the r1 obligation at
offset `0x32` in `arm_mult_q15`. These targeted
proofs are separate from the historical default-certificate survey.

`DotWitness.lean` imports the checked module and applies its hardware
theorem with both functions at the same address, different text and
five Q15 elements per input. It checks the joint entry, protection and
memory conditions on concrete code images. ELF binding is checked
separately by the reuse API.

The full run links directly from the CMSIS-DSP and CMSIS-NN archives.
It preserves each module, inputs and audit report under
`OUT_DIR/FUNCTION-proof.XXXXXXXX/`. A completed run prints the
directory. Use only a trusted build and verify both digests in
`report.json` before importing the module. The report covers the object
proof. Recheck the ELF binding for each new link.

### cmsis-nn

| Function | Member | Object file offset | Bytes | Scope |
| --- | --- | ---: | ---: | --- |
| `arm_elementwise_add_s8` | `arm_elementwise_add_s8.o` | `0xf2` | 70 | packed add lanes |
| `arm_elementwise_mul_s8` | `arm_elementwise_mul_s8.o` | `0xaa` | 44 | packed multiply lanes |
| `arm_s8_to_s16_unordered_with_offset` | `arm_s8_to_s16_unordered_with_offset.o` | `0x38` | 120 | whole function |
| `arm_nn_mat_mult_kernel_s8_s16` | `arm_nn_mat_mult_kernel_s8_s16.o` | `0x270` | 94 | 2×2 accumulation loop |
| `arm_nn_vec_mat_mult_t_s8` | `arm_nn_vec_mat_mult_t_s8.o` | `0x1c0` | 56 | first paired accumulation loop |
| `arm_nn_vec_mat_mult_t_s8` | `arm_nn_vec_mat_mult_t_s8.o` | `0x4c0` | 56 | second paired accumulation loop |
| `arm_nn_vec_mat_mult_t_s4` | `arm_nn_vec_mat_mult_t_s4.o` | `0x1b0` | 112 | first S4 unpack and accumulation loop |
| `arm_nn_vec_mat_mult_t_s4` | `arm_nn_vec_mat_mult_t_s4.o` | `0x378` | 112 | second S4 unpack and accumulation loop |
| `arm_nn_mat_mult_kernel_row_offset_s8_s16` | `arm_nn_mat_mult_kernel_row_offset_s8_s16.o` | `0x258` | 88 | row-offset accumulation loop |
| `arm_avgpool_s8` | `arm_avgpool_s8.o` | `0x256` | 10 | pooling loop head |
| `arm_avgpool_s8` | `arm_avgpool_s8.o` | `0x294` | 6 | pooling loop tail |
| `arm_depthwise_conv_s8_opt` | `arm_depthwise_conv_s8_opt.o` | `0x4d0` | 128 | depthwise accumulation schedule |
| `arm_nn_softmax_common_s8` | `arm_nn_softmax_common_s8.o` | `0xc8` | 50 | row maximum scan |
| `arm_nn_mat_mult_kernel_s4_s16` | `arm_nn_mat_mult_kernel_s4_s16.o` | `0x36a` | 52 | S4 weight unpack and accumulation |
| `arm_max_pool_s8` | `arm_max_pool_s8.o` | `0xb06` | 10 | max-pool update |

The [2×2 loop certificate](cmsis-nn/cortex-m/certs/mat_mult_kernel_s8_s16_2x2_etrel.rel)
and the [row-offset loop certificate](cmsis-nn/cortex-m/certs/mat_mult_row_offset_etrel.rel)
relate live values at the loop headers and compare the live outputs at
the slice exits. The [depthwise certificate](cmsis-nn/cortex-m/certs/depthwise_opt_etrel.rel)
relates intermediate register states at the corresponding instruction offsets
in the two schedules.

The row maximum scan uses the [softmax slice certificate](cmsis-nn/cortex-m/certs/softmax_s8_scalar_etrel.rel).
The [max-pool certificate](cmsis-nn/cortex-m/certs/max_pool_s8_etrel.rel) keeps all paths
whose conditions remain unresolved without arithmetic search.

The packed add and multiply slices use object-region certificates for
[add](cmsis-nn/cortex-m/certs/elementwise_add_s8_etrel.rel) and
[multiply](cmsis-nn/cortex-m/certs/elementwise_mul_s8_etrel.rel) with the existing
lane arithmetic lemmas. The Thumb model omits APSR.GE updates. The current relocatable checker therefore rejects changed regions containing packed halfword arithmetic that updates APSR.GE. The earlier linked proofs remain limited to the modeled state.

### cmsis-dsp

| Function | Member | Object file offset | Bytes | Scope |
| --- | --- | ---: | ---: | --- |
| `arm_dot_prod_q15` | `arm_dot_prod_q15.o` | `0x38` | 108 | whole function |
| `arm_power_q15` | `arm_power_q15.o` | `0x38` | 104 | whole function |
| `arm_fir_q15` | `arm_fir_q15.o` | `0x2e0` | 48 | first FIR accumulation loop |
| `arm_fir_q15` | `arm_fir_q15.o` | `0x400` | 46 | second FIR accumulation loop |
| `arm_biquad_cascade_df1_q15` | `arm_biquad_cascade_df1_q15.o` | `0xa0` | 94 | DF1 accumulation loop |
| `arm_mat_mult_q15` | `arm_mat_mult_q15.o` | `0xd0` | 34 | matrix inner loop |
| `arm_conv_q15` | `arm_conv_q15.o` | `0x1b8` | 34 | convolution inner loop |
| `arm_correlate_q15` | `arm_correlate_q15.o` | `0x248` | 104 | correlation accumulation loop |
| `arm_fir_decimate_q15` | `arm_fir_decimate_q15.o` | `0x180` | 58 | decimation accumulation loop |
| `arm_biquad_cascade_df1_q31` | `arm_biquad_cascade_df1_q31.o` | `0xd0` | 196 | Q31 DF1 accumulation loop |
| `arm_rms_q15` | `arm_rms_q15.o` | `0x50` | 24 | sum-of-squares loop |
| `arm_mult_q15` | `arm_mult_q15.o` | `0x6a` | 22 | shift and saturation region |
| `arm_rfft_q15` | `arm_rfft_q15.o` | `0xd4` | 118 | real FFT split |
| `arm_fir_interpolate_q15` | `arm_fir_interpolate_q15.o` | `0x1a8` | 16 | interpolation reload |
| `arm_cfft_radix4by2_q15` | `arm_cfft_q15.o` | `0x348` | 168 | forward radix-4-by-2 scaling |
| `arm_cfft_radix4by2_inverse_q15` | `arm_cfft_q15.o` | `0x180` | 168 | inverse radix-4-by-2 scaling |
| `arm_fir_q31` | `arm_fir_q31.o` | `0x386` | 60 | Q31 FIR tail |

The [Q15 biquad certificate](cmsis-dsp/certs/biquad_df1_q15_etrel.rel)
disables arithmetic search.

The [matrix inner loop certificate](cmsis-dsp/certs/mat_mult_q15_etrel.rel)
observes the live registers at the slice exit. Both paths from the following
branch either repeat the slice without reading `r12` or overwrite `r12`
before its next read.

The [convolution loop certificate](cmsis-dsp/certs/conv_q15_etrel.rel)
relates the accumulators, pointers, and loop index at the header.
Each version overwrites `r0` and `r1` before reading them in the next iteration.

The [RMS loop certificate](cmsis-dsp/certs/rms_q15_etrel.rel) relates the
accumulator, loop count, and input pointer at the header. Each iteration
overwrites `r2` before reading it, and the continuation overwrites it at
the loop exit.

The interpolation reload proof uses
[its object-region certificate](cmsis-dsp/certs/fir_interpolate_q15_etrel.rel).
The precondition `sp <=u 0xffffff8c` keeps the four-byte stack access
at `sp + 112` within the 32-bit address space.

The [Q31 biquad certificate](cmsis-dsp/certs/biquad_df1_q31_etrel.rel) pairs
intermediate register states at the schedule boundaries.

### tflm-signal

| Function | Member | Object file offset | Bytes | Scope |
| --- | --- | ---: | ---: | --- |
| `tflm_signal::ApplyWindow` | `window.o` | `0x70` | 28 | first window sample |
| `kf_work` | `kiss_fft.o` | `0x854` | 40 | first radix-4 butterfly fragment |
| `kf_work` | `kiss_fft.o` | `0x8be` | 78 | second radix-4 butterfly fragment |
| `kf_work` | `kiss_fft.o` | `0x1332` | 94 | packed radix-2 butterfly fragment |
| `tflite::tflm_signal::SpectrumToEnergy` | `energy.o` | `0x152` | 32 | last-bin energy pair |
| `tflite::tflm_signal::Sqrt32` | `square_root_32.o` | `0x88` | 84 | integer square-root loop |
| `tflite::tflm_signal::FilterbankSqrt` | `filter_bank_square_root.o` | `0x50` | 6 | paired input loads |
| `tflite::tflm_signal::FftAutoScale` | `fft_auto_scale.o` | `0x84` | 16 | auto-scale schedule |
| `tflite::tflm_signal::FilterbankSpectralSubtraction` | `filter_bank_spectral_subtraction.o` | `0x80` | 50 | spectral subtraction schedule |
| `tflite::tflm_signal::MaxAbs16` | `max_abs.o` | `0xa8` | 14 | last absolute-value sample |
| `tflite::tflm_signal::ApplyPcanAutoGainControlFixed` | `pcan_argc_fixed.o` | `0x14a` | 36 | PCAN interpolation |
| `tflite::tflm_signal::FilterbankAccumulateChannels` | `filter_bank.o` | `0x134` | 90 | channel accumulation |
| `tflite::tflm_signal::Log32` | `log.o` | `0x70` | 58 | log interpolation after address materialization |

The [window sample certificate](tflm/cortex-m/certs/apply_window_first_etrel.rel)
checks the live registers and memory at the slice exit. With arithmetic search
disabled, the checker keeps paths whose conditions remain unresolved.

The second radix-4 fragment and the spectral subtraction, channel
accumulation, and log interpolation schedules use the
[shared object certificate](tflm/cortex-m/certs/schedule_etrel.rel).

The [square-root certificate](tflm/cortex-m/certs/sqrt32_loop_it_etrel.rel) pairs
the loop and conditional-update states. The [last-sample certificate](tflm/cortex-m/certs/max_abs16_last_sample_etrel.rel)
checks the result of the conditional absolute-value update.

The [last-bin certificate](tflm/cortex-m/certs/spectrum_to_energy_last_pair_etrel.rel)
bounds the input and output addresses and requires the packed input word to be
disjoint from the preceding output stores. The [hand-proved goal](tflm/cortex-m/certs/spectrum_to_energy_last_pair.lem)
establishes the signed square-sum identity used by the path checker.

## Relocatable object commands

The object commands accept little-endian RV64/RVC, AArch64, and Thumb-mode ARM32
ELF objects. Select a function with `file.o:function`, `lib.a:member.o:function`,
or `lib.a:function` when the archive contains one definition.

```sh
nocompiler equiv object inspect libfoo.a:foo
nocompiler equiv prove orig.o:foo opt.o:foo --in-place
nocompiler equiv prove libfoo.a:foo opt.s:foo --in-place --patched libfoo-patched.a
```

Use `--object-offset` and `--object-size` to select a byte range within the
function. Both ends must be instruction boundaries in the stream decoded
from the function symbol. Thumb IT blocks must stay intact. For a slice,
the CLI screens the rest of that function for direct edges into the
interior, unresolved transfers (including indirect returns), unrecognized
instructions and unresolved relocations. It conservatively rejects these
cases. Exported labels and function symbols inside the window also cause
rejection. This local check cannot establish how arbitrary linked callers
enter the code, the entry precondition, or liveness after the slice.

The output preserves all bytes outside the region. The proof binds the
replacement to the ELF section and quantifies over section placements and the
contents of relocation fields outside the region. For supported regions on ordinary
RV64, AArch64 and Thumb-2, the existing path checker checks a canonical region at
offset zero and Lean transports the result to each aligned placement. Supply a
`.rel` file with slice-relative addresses using `--cert`. Thumb proofs can also
pass a hand-goal file with `--lemmas`. Lean checks those goals before certifying
the generated archive. Without a certificate, use the default
certificate, which observes every general-purpose register in addition to the
ISA checker’s regular exit and memory observations.

The canonical route covers RV64 integer arithmetic, loads, stores and local
branches, AArch64 immediate arithmetic, logical-register and move-wide operations
and local branches, and Thumb-2 immediate moves, adds and shifts,
immediate-offset loads and stores, register moves and sign or zero extension,
dual long accumulation, NOPs and local
branches. The every-offset Thumb-2 placement check also supports IT blocks.
Thumb-2 regions can use a verified set of instruction starts when the
code contains wide instructions. Every in-region branch and fallthrough must
land at a checked start.
Supported leaf functions can end with the standard `ret` on ordinary RV64 and
AArch64 or `bx lr` on Thumb-2. The checker requires direct edges to stay within
the function, verifies that the body preserves the link register, and assumes the
caller return address is outside the placed and canonical regions. PC-dependent
values, other absolute transfers, and system calls remain outside this route.
A region may contain a same-section local branch relocation on RV64
(`R_RISCV_BRANCH`, `R_RISCV_JAL`, `R_RISCV_RVC_JUMP`), AArch64 (`R_AARCH64_CONDBR19`,
`R_AARCH64_JUMP26`), or Thumb-2 (`R_ARM_THM_JUMP24` with a same-section
even-valued local symbol and implicit REL addend). The proof reads the ELF
symbol and addend, and checks the resulting instruction at every allowed section
placement. The patch
preserves the raw relocation instruction and table. A source candidate should
emit the original field bytes as a literal instruction.

AArch64 can also prove a relocation-free prefix followed by a terminal
`R_AARCH64_CALL26`. Ordinary RV64 supports a straight-line prefix followed by
a terminal `R_RISCV_CALL` or `R_RISCV_CALL_PLT` AUIPC/JALR pair through `ra`.
Thumb-2 supports a terminal `R_ARM_THM_CALL` encoded as BL to a Thumb callee
after a prefix with checked instruction starts. The prefix's last halfword
must not be a wide instruction prefix when decoded by itself.
Use `--object-size` to end the region at the call when the function has a
continuation. The proof follows the call to an arbitrary encodable
linker-selected address outside the region and checks the ABI return address. Callee execution and resumption after return are outside the scope of
this proof. The CLI reports `terminal_call_relocation: true`. Unsupported
overlapping relocations and RISC-V relaxation are rejected.

AArch64 can also prove a straight-line prefix followed by an
`ADRP` / unshifted `ADD` pair using `R_AARCH64_ADR_PREL_PG_HI21` and
`R_AARCH64_ADD_ABS_LO12_NC`. The two fields must use the same symbol, RELA
addend and general-purpose destination register. Ordinary RV64 objects support
a terminal `AUIPC` / `ADDI` pair with `R_RISCV_PCREL_HI20` and
`R_RISCV_PCREL_LO12_I`. The low relocation must point to the high
instruction's local anchor. The high relocation identifies the destination
symbol and its addend. Both proofs cover address materialization for every
encodable placement. Thumb-2 also supports terminal `MOVW` / `MOVT` with
`R_ARM_THM_MOVW_ABS_NC` and `R_ARM_THM_MOVT_ABS`. Both fields must have
zero implicit addends and use the same symbol and destination register.
The Thumb proof checks that the prefix cannot enter directly at `MOVT`.
The CLI reports `terminal_data_relocation: true`.

RV64C straight-line integer blocks and blocks with direct jumps along a single
static path use the existing mixed-width symbolic lowering. The checker compares register and memory effects and permits different
instruction widths and counts within the same byte range. A mixed-width leaf can
end with an ordinary or compressed return when both versions preserve the link
register and the caller return address is outside both placed code regions.
This route generates its own block schedule. The synthetic paired-load
test covers the instruction sequence in isolation. The actual FilterbankSqrt
member is subject to the surrounding function checks above.

Changed object regions and explicit ranges in linked L2 proofs report
`region-proved` with `optimization_verified: false`. An object selection
spanning a symbol still needs a separate function contract. Terminal calls
report `proved-boundary`. For supported AArch64 prefixes Lean also proves
that both executions preserve every SIMD register and FPSR up to callee entry.
Identical objects report `unchanged`.

`equiv object patch` provides a structural checker and writer with the same
file-preservation rule. It reports `tool-checked`. `archive-check --emit-binding`
exports the byte-binding theorems for the Thumb manifests.

## Linking a new Cortex-M7 firmware image

Run this smoke test from the repository root after building the archives.
It links two images with the same linker script, once with the original
libraries and once with all three patched archives. The emulator executes
the linked ELF including its vector table and read-only data. The checks
exercise max pooling, a Q15 dot product and the signal library's integer
square root against independent expected results.

```sh
bash benchmarks/optimization/test_thumb_archive_link.sh "$ARCHIVES" "$CMSIS_NN/Include" "$OUT"
```

The default runner uses QEMU's MPS2 AN500 board. Set `QEMU_SYSTEM_ARM=unicorn`
to run with the Python Unicorn package and its Cortex-M7 model instead.
Both paths use the firmware's semihost exit code. The test covers these
calls in this specific link layout. It supplies neither a hardware timing
measurement nor a proof for other link configurations.
