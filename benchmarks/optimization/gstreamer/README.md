# GStreamer (gst-plugins-base video) on AArch64 — NoCompiler

The same method as `../apriltag`: find the C kernels that actually run, rewrite one,
prove the rewrite equivalent to the compiler's code *in the shipped .so* (`equiv prove ORIG.so PATCHED.so
--function F --in-place`), estimate with llvm-mca, test under qemu.

## Build (pinned, outside the repo)

`scripts/build.sh` (WORK=`~/work/gstreamer`, ~460 MB with sources): zig cc `-target aarch64-linux-gnu.2.28`,
meson cross file `scripts/cross-aarch64.ini.in`, `-Doptimization=2 -Ddebug=false` (meson's `debugoptimized`
level, which GStreamer's own meson.build defaults to, without debug info).

| Package | Tarball sha256 |
| --- | --- |
| glib 2.86.5 | `ce85a947bb8b3c0204dbeff79aec39bcb46371c6fafb64ba5b8726c71e038d5f` |
| orc 0.4.44 | `4aeb97aea2b58224029dc2b23d7d064cfa990cb4fb8c4da440bcbe9c95bc5d2d` |
| gstreamer 1.28.10 | `041320e1889a998af84084546dbc4028d977727c4b9e247e67b6716dc0e597f8` |
| gst-plugins-base 1.28.10 | `b8794b37bf24ab961444a32e4584d80718ef46f6172b5894a1cff472703520ab` |

gst-plugins-base: `-Dauto_features=disabled -Dorc=enabled -Dvideoconvertscale=enabled -Dvideotestsrc=enabled
-Dapp=enabled` (the libraries are always built; plugins needing external libraries are off). ORC is on, as in
every distribution build.

## Survey: what runs by default on AArch64

`harness/survey.c` runs `gst_video_converter_frame` on common pairs (640x480, and 1280x720→640x360 scaling) under
`qemu-aarch64-static`, with `GST_DEBUG=video-converter:6,video-chroma:6,video-scaler:6` and `ORC_DEBUG=4`.

- **ORC JIT works on AArch64**: every ORC program compiles for target `"neon"` (`orcprogram-neon64.c`,
  "finished compiling (success)"). The JIT code is not in the .so, so it can't be bound to the bytes of a
  file. The `_backup_*` C functions only run when the JIT fails, so their gain is 0.
- **Fast paths (ORC)**: I420/YV12 → RGB/BGR/BGRx/RGBA…, AYUV → RGB family, YUV ↔ YUV packings.
- **Generic path** (no fast path): NV12 → RGB/BGR/BGRx/RGBA, YUY2 → RGB. The steps are unpack (ORC), chroma
  up-sampling, the matrix `video_converter_matrix8_AYUV_ARGB` (ORC: "use fast AYUV -> RGB matrix") and pack.
- **RGB → YUV**: RGB/BGR/BGRx/RGBA → I420/NV12 has no fast path in this direction. The matrix step logs
  **"use 8bit table"**, which is the plain C `video_converter_matrix8_table`. The RGB→YUV matrix never clips
  (`is_no_clip_matrix`), so the table path is the default for every RGB→YUV conversion in the survey (6 of 6
  pairs). Chroma down-sampling (h2/v2) and packing are ORC.
- **Scaling**: the default resampler is cubic, 8 taps (`method 2`), and the h/v kernels it uses (`video_orc_resample_*`)
  are ORC. Only the nearest-neighbour h kernels (`video_scale_h_near_u8/3u8/u16/u64`) are C, and they don't run
  by default.
- **Gamma** (`gamma_convert_u8_u16`, `u16_u8`) runs only with `gamma-mode=remap`. The default is none, so its
  gain is 0.

So the C integer leaf that runs by default is `video_converter_matrix8_table` (RGB→YUV, one call per line).

## Proved functions (summary)

Each row is proved separately: `equiv prove ORIG.so PATCHED.so --function F --in-place`, where PATCHED.so
carries only that function's candidate (one library with all of them: "One library per GStreamer library" below). Each proof gives `RelCheck.deployed_equiv` + `RelCheck.in_place`
at level L2, in native mode. All cycle numbers are llvm-mca estimates (llvm 23) of the loop body per
iteration. "rb" is the resource bound (Block RThroughput), which doesn't depend on llvm-mca's post-index
store model.

| Function (library, address, bytes) | Default-path evidence | a78ae cyc/iter (rb) | neoverse-n1 rb | Precondition | Patched sha256 |
| --- | --- | --- | --- | --- | --- |
| `video_converter_matrix8_table` (video, 0x94f80, 112) | RGB→YUV matrix, "use 8bit table", 13–16% of TBs | 13.01 → 5.01 (5.8 → 5.0) | 8.3 → 7.3 | row ∩ `data`+232..256 = ∅ | `03a1a0c8…3f64a69` |
| `video_chroma_up_h2_u8` (video, 0x8d1dc, 156) | NV12/YUY2 → RGB chroma upsample, 7% | 8.01 → 7.51 (7.8 → 7.0) | 11.7 → 10.3 | none | `0424300f…e667e938` |
| `_backup_video_orc_resample_h_2tap_1u8_lq` (video, 0xe3260, 88) | planar h upscale; ORC: "no code generation rule for ldreslinb on target neon", so this C runs; 6% | 3.01 → 3.01 (3.0 → 2.8) | 5.0 → 4.7 | none | `b6d8e5c8…1b904059` |
| `video_chroma_up_h2_u16` (video, 0x8d288, 156) | 10/12-bit → RGB chroma upsample (I420_10LE, P010, I422_10LE), about 3% | 8.01 → 7.51 (7.8 → 7.0) | 11.7 → 10.3 | none | `447dc2e8…e9e7ec13` |
| `unpack_I420_10LE` (video, 0xa9d54, 308) | the I420_10LE unpack (C, no ORC), 13.7% of TBs on 10-bit input | 9.01 → 8.01 (8.6 → 7.8) | 14.3 → 13.0 | none | `c6cfce11…769a4b2a` |
| `gst_audio_channel_mixer_mix_int16_interleaved_interleaved` (audio, 0x3f050, 324) | S16 channel mix (audioconvert 2→1, 1→2, dense matrices), 37–50% | 1 in-ch: 7.52 → 5.02 (7.4 → 5.0); 2 in-ch: 9.52 → 9.02 (9.2 → 8.8), per output sample | 11.7 → 7.7; 14.0 → 13.3 | none | `f0a2d46c…b758633a46` |


**One library per GStreamer library.** `libgstvideo-1.0.so.0` with all five video candidates (`scripts/patch.py`
with the five triples at once; each function's bytes are those of its single-function file above), sha256
`c6e305b6dd5d0fb70dbf052a8e843036afd5408efe4771df22ce735dabfd5246`. `libgstaudio-1.0.so.0` has the one mixer
candidate: it is the patched file above (`f0a2d46c…`). Proved in one run per library:

```
nocompiler equiv prove ORIG/libgstvideo-1.0.so.0.2810.0 COMBINED/libgstvideo-1.0.so.0 --in-place --strategy path --infer rust \
  --function video_converter_matrix8_table,video_chroma_up_h2_u8,_backup_video_orc_resample_h_2tap_1u8_lq,video_chroma_up_h2_u16,unpack_I420_10LE \
  --cert video_converter_matrix8_table=certs/matrix8_table.rel,video_chroma_up_h2_u8=certs/chroma_up_h2_u8.rel,_backup_video_orc_resample_h_2tap_1u8_lq=certs/resample_h_2tap_1u8_lq.rel,video_chroma_up_h2_u16=certs/chroma_up_h2_u16.rel,unpack_I420_10LE=certs/unpack_I420_10LE.rel
nocompiler equiv prove ORIG/libgstaudio-1.0.so.0.2810.0 COMBINED/libgstaudio-1.0.so.0 --in-place --strategy path --infer rust \
  --function gst_audio_channel_mixer_mix_int16_interleaved_interleaved --cert certs/channel_mixer_mix_int16_ii.rel
```

Both `proved`. The video run (route `in-place-functions`) gives `RelCheck.deployed_equiv` per function, each in its
own module and binding that function's bytes of the two files, and one `RelCheck.in_place` over the zone
[0x8d1dc, 0x8d278) ∪ [0x8d288, 0x8d324) ∪ [0x94f80, 0x94ff0) ∪ [0xa9d54, 0xa9e88) ∪ [0xe3260, 0xe32b8): outside it the
two files' images have the same bytes, permissions, ELF header and program headers. Preconditions: matrix8_table's
`sep x0 + 232, 24, x1, lwu(M0, x0 + 192) * 4` (the row misses the table pointers); none for the other four. The
audio run gives `RelCheck.deployed_equiv` and `RelCheck.in_place` for the mixer. Axioms: `propext`,
`Classical.choice`, `Quot.sound` and `native_decide` auxiliaries (parse, binding, checker; `in_place` one), and for
the mixer one `bv_decide` auxiliary (its hand goal). Hypotheses: the L2 relocation ones (`hL`, `hR`, `xL`, `xR`).

Tests on the combined files (`scripts/run_tests.sh` with a LIBDIR holding both): `libs/video` 67/67, and the survey
(22 conversions), `harness/mixtest.c` (277 cases), `harness/asurvey.c` and `harness/unpacktest.c` outputs identical to
the original libraries'.

The original library for the video rows is `libgstvideo-1.0.so.0.2810.0`, sha256
`a9a7c4d975742efb2997af52eb558f5bb8557c0f79ef47b968138fd39cfc45ca`. Full patched sha256s:
- matrix8_table: `03a1a0c876ea70fb80340e2e5668043a62354ff7bb68b1e9d3e7367913f64a69`
- chroma_up_h2_u8: `0424300f0bc65e8a35751a8f81af32b1b3e73b732bbc590eb17c8275e667e938`
- resample_h_2tap_1u8_lq: `b6d8e5c8d0b733d8454ef142b864b57cdaf4dfe45e5cf2731f41e5fa1b904059`
- unpack_I420_10LE: `c6cfce116a3981e7c3156eab2d890ad3de02a087fc54eb51aafdf959769a4b2a`
- chroma_up_h2_u16: `447dc2e83ccf55b16b5b95d73dd9c8ba169e32ba2fcca8ff2fa95a27e9e7ec13` (candidate `candidates/video_chroma_up_h2_u16_share.s`, certificate `certs/chroma_up_h2_u16.rel`, the u8 one's with the name changed; I420_10LE/P010/I422_10LE/I420_12LE/Y210 conversions identical)

The channel mixer row's original library is `libgstaudio-1.0.so.0.2810.0`, sha256
`dcd224dc338752750b27ba5ae5ef2590f840691719d6179ada2643b3e7413bc0`. Its patched library has sha256
`f0a2d46cecc546672249be2276cf64d8afd37a01fc331727a42814b758633a46`.

### Hotness survey (which C functions execute)

`scripts/hot.py OUT -- survey IN OUT W H [OW OH]` runs the harness under `qemu-aarch64-static -d exec,nochain`.
It streams the trace through a FIFO, maps each executed translation block's guest PC to a symbol using the
guest's `/proc/self/maps` and `llvm-nm`, and counts TB executions per function. That is a ranking, not a
profile. ORC's JIT code counts as `(jit/other)`. The results are in `survey/` (FRAMES=10 video, FRAMES=20 audio).
- **Video downscale** (cubic, 8 taps): `video_scale_h_ntap_u8` takes 40–52% of TBs. It is C, but it calls ORC
  functions (through liborc's PLT and the JIT function pointer), so it can't be proved as a whole (G6).
- **NV12/YUY2 → RGB**: `video_chroma_up_h2_u8` 7%, `pack_RGB` 1.5%. `pack_RGB` and `unpack_RGB` are already
  vectorised by clang (`ld3`/`st4`).
- **RGB → YUV**: `video_converter_matrix8_table` 13–16%.
- **Planar upscale**: `_backup_video_orc_resample_h_2tap_1u8_lq` 6%.
- **Audio S16 channel mix** (2→1, 1→2): `gst_audio_channel_mixer_mix_int16_interleaved_interleaved` 37–50%.
- **Audio S16 resample**: `resample_gint16_full_1_c` 31–47% (its inner product is already NEON `smlal`, and it
  calls `get_taps_gint16_full`), `get_taps_gint16_full` 9–17%, `deinterleave_gint16` 4–7% (calls `memset@plt`).
- **Float audio**: the `_backup_audio_orc_*` double functions run (ORC has no rule for them), but they are
  floating point and out of scope.

### video_chroma_up_h2_u8

`MAKE_UPSAMPLE_H2(u8)` handles two AYUV pixels per iteration. The two filters `(3a + b + 2) >> 2` and
`(a + 3b + 2) >> 2` share `t = a + b + 2`, computed as `t + 2a` and `t + 2b` with `add …, lsl #1`. That is 6
ALU ops per channel instead of 8 (`candidates/video_chroma_up_h2_u8_share.s`). The loads, stores, addresses
(the original's 32-bit index, sign- or zero-extended exactly as compiled) and loop are unchanged. x0 at return
is set like the original's (the checked result register). Certificate `certs/chroma_up_h2_u8.rel`: one cut,
with every loop register equal on both sides.

A pointer-increment variant reaches 5.4 rb on a78ae (−31%) but needs `width < 2^28` and is not proved (G7).

### _backup_video_orc_resample_h_2tap_1u8_lq

ORC's `ldreslinb` is linear interpolation, `((256 − f)·a + f·b) >> 8`. The candidate computes it as
`a + ((f·(b − a)) asr 8)`, which is the same value: `256a + f(b − a) ≥ 0`, and `256a` is a multiple of 256. That
is one `mul` instead of `mul` + `madd`, with no `256 − f`, and a plain `strb` + `add` replaces the 3-uop
post-index `strb` (`candidates/resample_h_2tap_1u8_lq_lerp.s`). Certificate `certs/resample_h_2tap_1u8_lq.rel`:
one cut. The original's `w13 = 256` must be pinned at the cut, otherwise the solver finds `256 − f` with
`w13` unknown.

### gst_audio_channel_mixer_mix_int16_interleaved_interleaved

The dense S16 mixer: `out[n][o] = clamp((Σ_i in[n][i] · m[i][o] + 512) >> 10)`. The candidate
(`candidates/channel_mixer_mix_int16_ii_layout.s`) keeps the original's loops, loads, stores and registers,
and fills the same 81 instructions. Three changes:
- With one input channel the remainder loop runs once at index 0. The candidate inlines it as
  `ldr` / `ldrsh` / `ldr` / `mul`, 5 instructions instead of 12 plus a taken branch.
- The paired (even-channel) path falls through into the rounding and the clamp.
- The repeated `cmp w10, #1` is dropped (its flags are still set).

The estimates are for the per-output-sample paths in `orig/mix_paths/{o,c}{1,2}.s` (llvm-mca runs them as
straight-line code, so the taken branches the candidate removes are not counted).

The certificate `certs/channel_mixer_mix_int16_ii.rel` has five cuts:
- the frame, output-channel, paired and remainder loop heads;
- a pairing of the original's remainder-loop head on the one-channel path with the candidate's inlined
  copy (`L x5 = 0`, `L x6 = 1`).

`fact a10 <=u 0xffffffff` (`x10` is a zero-extended `ldp w10`) lets `w10 == 1` give `x10 == 1`.

Tests: `harness/mixtest.c` runs 196 default-position cases (1–8 channels each way, 1–1031 samples, with
saturating inputs) and 81 dense random matrices (1–9 channels). Outputs are identical. In this test the dense
mixer is 19% of TBs. The `harness/asurvey.c` audio cases are identical too.

### unpack_I420_10LE

The `GST_VIDEO_PACK_FLAG_TRUNCATE_RANGE` test doesn't change inside the loop. The candidate
(`candidates/unpack_I420_10LE_mask.s`) turns it into a mask in w1 before the loop: 0xfc00 without the flag,
0 with it. Each pixel then computes `Y | ((Y & m) >> 10)`, which replaces the per-pixel `tst` and three
`csel`. The chroma step `x & 1 ? 2 : 0` becomes `ubfiz x16, x5, #1, #1`, which frees the constant register.

Certificate `certs/unpack_I420_10LE.rel`: one cut, `R x1 = ite((x1 & 1) == 0, 0xfc00, 0)`, `L x15 = 2`.
Proved after the G11 fix (the original's prologue has `sbfiz x11, x16, #1, #32`). Tests: `harness/unpacktest.c` gives identical hashes over flags 0 and 1,
x 0–3, y 0–3 and widths 1–67 and 640.

The `ldrh` version (`candidates/unpack_I420_10LE_h.s`, 29 instructions: 6.6 rb) reads each 10-bit sample with
one `ldrh` instead of two `ldrb`, `lsl` and `orr`. It is not provable (G10).

## video_converter_matrix8_table

`video_converter_matrix8_table` (video-converter.c) is in `libgstvideo-1.0.so.0.2810.0` at 0x94f80, 112 bytes
(`orig/video_converter_matrix8_table.s`). Per pixel it does `x = t_r[p[1]] + t_g[p[2]] + t_b[p[3]] + c` and writes
`p[1..3] = x >> 40, 24, 8`. `p` may alias `data`, because there is no `restrict`, so clang reloads `data->t_r`,
`t_g` and `t_b` after every pixel's stores (one `ldp` and one `ldr` per pixel).

Candidate `candidates/video_converter_matrix8_table_hoist2.s` (28 instructions, the same 112 bytes):
- `t_r`, `t_g` and `t_b` are loaded once before the loop. This is valid only if the row misses those fields,
  which is the separation precondition below.
- The pixel pointer (x1) is advanced right after the pixel's loads, so the next pixel's loads don't wait on
  this pixel's stores (the original advances it with the last store's post-index writeback).
- The pixel loads and stores are the same, in the same order.

| Variant | insns/pixel | a78ae cyc/pixel | a78ae resource bound | neoverse-n1 cyc/pixel |
| --- | --- | --- | --- | --- |
| original (clang -O2) | 20 | 13.01 | 5.8 | 14.01 |
| early pointer advance only (`_early.s`, no precondition) | 21 | 6.01 | 5.8 | 9.01 |
| **hoist2** (proved) | 19 | **5.01** | 5.0 | 8.01 |

All numbers are llvm-mca estimates (llvm 23, `-mcpu`, 1000 iterations), not measured speed. Most of the
simulated 13 → 5 comes from llvm-mca making a post-index store's writeback wait for the store's data, which
puts the whole pixel on the loop-carried chain. Real cores split the writeback off, so the original is
probably near its resource bound (5.8 cyc/pixel on a78ae). The gain that doesn't depend on that model is
5.8 → 5.0, about 14%, from removing two loads per pixel.

## Proof

Certificate `certs/matrix8_table.rel`:
- **Cut:** one, at the loop heads.
- **Variables:** byte index k, and r10 = 4·width as computed by the code's 32-bit `lsl`.
- **Facts:** k and r10 are multiples of 4; `k <u 4W`; `k + 4 ≤u 4W`; `r10 ≤u 4W`; the hoisted pointers equal the
  cut memory's.
- **Precondition (`sep`):** `sep x0 + 232, 24, x1, lwu(M0, x0 + 192) * 4`, i.e. the pixel row `[p, p + 4·width)`
  doesn't overlap `data->t_r..t_b` (bytes `[data + 232, data + 256)`).

The Rust check (`REL_CERT_EXPLAIN=1 REL_SEARCH_ONLY=1 … equiv prove … --cert`) accepts.

**Proved and bound to both library files.** The command was:

```
nocompiler equiv prove ~/work/gstreamer/prefix/lib/libgstvideo-1.0.so.0.2810.0 \
  ~/work/gstreamer/patched/libgstvideo-1.0.so.0 --function video_converter_matrix8_table --in-place \
  --target aarch64 --cert certs/matrix8_table.rel --strategy path --mem 8G
```

It returned status `proved`, level L2, mode native, with Lean's search taking 4.1 s and the kernel check 5.8 s.
No residual goals.

| | |
| --- | --- |
| original `libgstvideo-1.0.so.0.2810.0` | sha256 `a9a7c4d975742efb2997af52eb558f5bb8557c0f79ef47b968138fd39cfc45ca` |
| patched `libgstvideo-1.0.so.0` (`scripts/patch.py … 0x94f80 112 candidates/…_hoist2.s`) | sha256 `03a1a0c876ea70fb80340e2e5668043a62354ff7bb68b1e9d3e7367913f64a69` |
| theorems | `RelCheck.deployed_equiv`, `RelCheck.in_place` |
| region | `[0x94f80, 0x94ff0)` (the function, 112 bytes) |

- **`RelCheck.deployed_equiv`:** both files parse as ELF images. The function's bytes at its link-time address
  in each image are the code that was checked (`boundL`/`boundR`). The two functions are partially equivalent
  (`PartialEquiv … (Pre cert)`): from equal states satisfying the precondition, terminating runs end with equal
  `x0` and equal memory.
- **`RelCheck.in_place`:** outside the region, the two images have the same bytes and permissions, ELF header
  and program headers.
- **Precondition (`Pre cert`):** the certificate's `sep`. The pixel row `[x1, x1 + 4·width)` (width read as
  `lwu` at `data + 192`) is disjoint from `[data + 232, data + 256)`, the fields `t_r`, `t_g`, `t_b`. That is,
  the line buffer the converter passes doesn't overlap its own `MatrixData`. GStreamer's line buffers are
  separate allocations, so this holds in use. It is a hypothesis, not something the proof checks.
- **Environment hypotheses:** `hL`/`hR`, each file's executable bytes are in memory at their link-time
  addresses, and `xL`/`xR`, they are executable. These are ET_DYN images, so the relocation assumption stays a
  hypothesis.
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound`, and the `native_decide` axiom of the default
  (native) mode.


## Tests

The chroma and 2-tap patched libraries also pass gst `libs/video` (67/67) and the survey harness. The channel
mixer and unpack candidates are tested by their own harnesses (above).

`scripts/run_tests.sh LIBDIR` runs these under `qemu-aarch64-static`. qemu timings are not performance.

- **GStreamer's unit test `tests/check/libs/video.c`:** 67 checks covering pack/unpack, color convert
  rgb↔yuv, size convert, convert_frame, and so on. Plugins load in-process (`GST_REGISTRY_FORK=no`).
  - Original library: `100%: Checks: 67, Failures: 0, Errors: 0`.
  - Patched library: `100%: Checks: 67, Failures: 0, Errors: 0`.
- **Diff harness `harness/survey.c`:** 22 conversions (17 format pairs and 5 scalings), with an FNV hash of each
  output frame. The output is identical between the original and patched libraries, including the 6 RGB→YUV
  pairs that run `matrix8_table`.


## What NoCompiler could not do (and what it can)

- **G1. ORC JIT kernels have no bytes in the .so (structural).** On AArch64, ORC compiles its programs at run
  time for target `neon`. Almost all of videoconvert and videoscale (unpack/pack, AYUV→RGB matrix, chroma, the
  cubic scaler) runs as JIT code, which no byte-bound theorem about a file can cover. The `_backup_*` and
  `_custom_*` C versions in the .so only run if the JIT fails, so their gain is 0 by default. Reproducer:
  `ORC_DEBUG=4 survey BGRx NV12 64 16` prints `compiling for target "neon"` and `finished compiling (success)` 5 times.
- **G2. `nosearch` with loads through disjoint stores.** With `nosearch` in `certs/matrix8_table.rel`, Lean
  rejects (run 1).
  - The hoisted `t_r`/`t_g`/`t_b` must be re-read through the pixel's three byte stores. The stores miss the
    fields only by the disjunctive `sep` fact ("row above or below the struct"), which the decider settles only
    with a refutation that `nosearch` turns off.
  - The residual goal (a load of three nested `st1` versus a load of the base memory) is not closed by
    `goal_unfold; bv_decide`, because `goal_unfold` leaves loads of stored memory as opaque atoms.
  - Without `nosearch`, Lean's own refutation search settles the disjointness in 4 s (the proved run).
  - Reproducer: add `nosearch` to `certs/matrix8_table.rel`.
  - Not fixed: the default mode works. A `goal_unfold` rewrite of a load through a store into an `if` on address
    disjointness would close such goals.
- **G3. The Rust mirror ignores `nosearch`.** `REL_SEARCH_LEANDEC=1 REL_SEARCH_FULLDEC=1` accepted the
  `nosearch` certificate that Lean rejected. The mirror refutes with SMT even when the certificate sets
  `search := false`, so it can't predict a `nosearch` rejection. Reproducer: the same certificate.
- **G4. The certificate was written by hand.** A `k <u 4·width` fact was missing at first. z3 found the
  counterexample (k = 2^64 − 4, where `k + 4` wraps to 0) from the dumped query (`REL_SEARCH_SMT_LAST`), which
  located the missing fact.
- **G5. llvm-mca and post-index stores.** llvm-mca makes a post-index store's base writeback wait for the
  store's data. The compiler's `strb w12, [x11], #4` then puts the whole pixel on the loop-carried chain
  (simulated at 13 cycles/pixel against a resource bound of 5.8). The README reports both numbers.
- **G6. Non-leaf C kernels that call ORC.** `video_scale_h_ntap_u8`, the hottest C function in every default
  downscale, gathers pixels in C, then calls `video_orc_resample_h_*`. Those wrappers call `orc_once_enter`
  through liborc's PLT and run the JIT code through a function pointer. The AArch64 checker runs a callee as
  part of the function, so the external and indirect calls are out of its domain. A proof would need a call
  contract: the same callee with the same arguments and memory on both sides, taken as one step.
- **G7. Load addresses that differ only in where the sign extension sits.** The pointer variant of
  `video_chroma_up_h2_u8` loads at `x1 + sxtw(j) − 1` where the original loads at `x1 + sxtw(j − 1)`. These are
  equal under `width < 2^28`, but the checker compares load addresses syntactically, and RwFacts' rewriting by
  path equalities is not used by the AArch64 checker. Reproducer: `candidates/video_chroma_up_h2_u8_ptr.s`,
  with `R x9 = x1 + addw(j, 0) - 3` and a `pre addw(x2, 0) <s 0x10000000`.
- **G8. The Rust check and Lean disagree on `outs`.** With an empty `outs` line, the Rust `REL_CERT_EXPLAIN`
  check accepted a candidate whose x0 at return differed. Lean compares x0 (`outs := [0]`) and rejected it
  ("differing result registers [0]"). The fix was in the candidate: it sets x0 like the original.
- **G9. Original code outside the Rel instruction set.** `_backup_video_orc_resample_h_2tap_4u8_lq`
  (the C backup of the 4-byte bilinear upscale or downscale, BGRx/RGBA, 12–19% of TBs in default bilinear
  scaling) was vectorised by clang into `ldp s`, `ushll`/`umull`/`umlal`, `uzp1` and `st1 {v.s}[0]`. The Rel
  symbolic executor has no SIMD load/store or `uzp1`/`zip` (`simdLdSt`, `simdPermute`), so it gets stuck on
  the original. `pack_RGB` and `unpack_RGB` (`ld3`/`st4`) hit the same limit.
- **G10. Loads of different widths are unrelated.** `lhu(M, a)` and `lbu(M, a) | lbu(M, a + 1) << 8` are
  different terms to the checker, even over the entry memory. As a cut fact the identity is "not decided
  true". So a candidate can't merge two byte loads into a halfword load (`unpack_I420_10LE_h.s`).
- **G11 (fixed).** Lean's Rel exec had no `sbfiz` (SBFM with `imms < immr`), and the Rust exec did.
  So the Lean check of `unpack_I420_10LE` got stuck on the original's `sbfiz x11, x16, #1, #32`. Fixed in
  `Rel/Exec.lean`: `sbfizTerm` = `slli(sext(src), 64 - r)` for 64-bit fields of 8, 16 or 32 bits, with its
  soundness in `Rel/SoundData.lean` (`sext_shl_bits`, `sbfizTerm_W`, `sbfiz_weq`).
- **Out of scope:** floating-point kernels (`matrix_float`, audioresample float), left for the error-bounded
  work.


## Additional AArch64 kernels

| Function | Cortex-A78AE cycles per iteration (resource bound) | Result |
| --- | --- | --- |
| `unpack_I422_10LE` | 9.01 → 8.01 (8.6 → 7.8) | L2 in place, entire function |
| `gst_byte_reader_masked_scan_uint32` | 1.68 → 1.41 (1.6 → 1.4) | L2 in place, fast-path region |
| `pack_RGB` | 6.02 → 4.01 (6.0 → 3.6) | candidate |
| `pack_BGR` | 6.02 → 5.02 (6.0 → 4.5) | experimental SIMD candidate |
| `unpack_BGR` | 16 pixels 6.02 → 5.51 (6.0 → 5.5), 8-pixel exit 5.07 → 4.27 (4.5 → 4.0) | experimental SIMD candidates |

These are llvm-mca 23 estimates for Cortex-A78AE. The scan trace is the three-byte
advance where the high byte fails the start-code test. The format traces are
the indicated SIMD loop or one pixel for I422_10LE.

`unpack_I422_10LE` uses the same range-mask rewrite as I420_10LE, with no input
precondition. The in-place proof returned `proved`, exit 0. Direct QEMU unpack
tests over flags, origins and widths both hashed to `e67e8a04`.

The scan rewrite applies to the C `00 00 01` start-code path. It loads from a
fixed window base rather than using indexed writeback. The region starts at
`0x7a488`, where the original preceding code sets `x10 = x11`. The certificate
requires that equality. It covers both exits, `0x7a518` and `0x7a524`, and
returned `proved`, exit 0. The QEMU test ran 10,000 generated scan windows
with sparse start codes, zero-heavy buffers and varied limits, returning
`6207f332` on both libraries.

```sh
python3 scripts/patch.py libgstbase-1.0.so.0.2810.0 libgstbase-1.0.so.0 \
  0x7a488 0x4c candidates/masked_scan_start_code.s
nocompiler equiv prove libgstbase-1.0.so.0.2810.0:0x7a488:0x7a4d4 libgstbase-1.0.so.0:0x7a488:0x7a4d4 \
  --in-place --strategy path --infer rust --cert certs/masked_scan_start_code.rel
```

Patched base SHA-256 `78499ab49fe319529dc78da1dbed57545bdb428bd3883dfce27ea588d84e751b`.

The 16-pixel C pack loops replace table shuffles with `ld4` and `st3`.
The BGR C unpack loops place the first loaded component in its final register
to save a vector move. The compiler already uses `ld3` and `st4` in the RGB
unpack path. These C functions run for the tested CPU conversions with ORC enabled.
The combined RGB/BGR candidate matched all 67 video checks, the conversion survey,
and four 1920×1080 AYUV/RGB and AYUV/BGR conversions under QEMU.
The Cortex-A78AE estimates are 6.02 → 4.01 cycles per 16 pixels for RGB
pack and 6.02 → 5.01 for BGR pack. BGR unpack estimates are 6.02 → 5.51
per 16 pixels and 5.07 → 4.27 for the 8-pixel exit trace.
Jetson hardware decoder and converter throughput was outside these CPU tests.

The default build applies the 17 linked L2 regions.
`bash scripts/build_hotpaths_video.sh ORIGINAL.so PATCHED.so` checks the path
certificates and the ELF layout outside those windows.

Reproduce the historical 22-region artifact with
`bash scripts/build_hotpaths_video.sh --experimental-simd ORIGINAL.so PATCHED.so`.
The ordinary output remains the 17-region image. Its manifest and L2 reports
live in `PATCHED.so.proofs/`. The extra file `experimental/video-22.so` has
its own manifest, digest and 22-window layout proof. The generic deployment
checker verifies agreement outside those windows. The 17 semantic reports
apply only to the 17-region file. Neither manifest claims library equivalence.

For each additional edit the script starts from the original ELF, applies
just that edit and invokes `equiv prove --scope function`. Its exit status,
report and log are kept under `experimental/edit-I.*`. The default time
budget for each isolated replay is 90 seconds, configurable with
`REL_TIMEOUT`. A timeout leaves the edit unverified. The checker must
establish the prefix and continuation, including any required masks and
observable vector state. The measurements below are historical and do not
count as checker successes.

### BGR SIMD loops

At `0xa4d00:0xa4d1c`, the eight-pixel `unpack_BGR` path puts the blue
channel in its final register and branches directly to the exit when the
counter reaches zero. Over 2,176 direct QEMU calls, the isolated change
reduced guest instructions from 205,696 to 204,672. With the scalar tail
included, the new library reduced them from 198,336 to 197,312 relative
to the previous delivery. The unpack hash was `41f17d09` in all runs.
The Cortex-A78AE estimate uses 200 repetitions of the exit trace.

At `0xa4d8c:0xa4da8`, the 16-pixel `unpack_BGR` main loop also
loads the blue channel into its final register. The back edge executes
one fewer vector move. Over the same 2,176 QEMU calls, this change
reduced the whole function from 197,312 to 194,144 guest instructions
(−1.61% from the previous delivery and −5.62% from the package binary).
The unpack hash remained `41f17d09`.

The 19-region `libgstvideo-1.0.so.0` has SHA-256
`e67d25b3ef3cd10e2af8105f2dfec7e4065f9f292d174ea40f98ffe4dc9f65a1`.
QEMU passed 67/67 video checks and matched all 22 conversion hashes.
The previous 18-region library has SHA-256
`9b371282e8ab2e532dda9514839aeb485989c3467a37106df2d2d7ddb048fb15`.
The 17-region library before either SIMD patch has SHA-256
`1f0974fbcb58e62084752ac394a31eb9b4d7d277327d589b4eea5d8f90ea3d32`.

### BGR 16-pixel packing loop

The [shifted LD4 patch](candidates/pack_BGR_ld4.s) covers the two
setup instructions and the main loop at `0xa4e98:0xa4ed8`. It preserves
the table registers and uses two vector moves to put the blue, green,
and red channels in consecutive registers for ST3. The entire
`pack_BGR` function executed 112,128 → 100,608 guest instructions
(−10.27%) in 1,024 direct QEMU calls relative to the 20-region delivery.
Both runs returned the output hash `ac85ab86`. The combined patched ELF
passed 67/67 video tests and matched all 22 conversion hashes. The
Cortex-A78AE llvm-mca 23 estimate is 6.019 → 5.015 cycles per 16 pixels
over 1,000 steady-state iterations, with a resource bound of 6.0 → 4.5.

The QEMU AYUV → BGR harness matched output hashes with
`ORC_CODE=backup`. The process counts include harness and library setup.

| Frame size | Frame hash | `pack_BGR` guest instructions | Process guest instructions |
| --- | --- | --- | --- |
| 1920×1080 | `4d7e99b6` | 1,941,840 → 914,760 | 199,026,446 → 197,997,647 |
| 3840×2160 | `377d9947` | 7,512,480 → 3,384,720 | 737,190,485 → 733,066,698 |

The delivered 21-region `libgstvideo-1.0.so.0` has SHA-256
`70ae2a2650019fcc1e9d30e18b00b163e8d1de850baba29002032cf60bced347`.

### BGR 8-pixel packing remainder

The [eight-pixel LD4 patch](candidates/pack_BGR_ld4_eight.s) covers
`0xa4f0c:0xa4f2c`, from LD4 through the branch to the scalar remainder.
It loads blue into the first ST3 register and uses two FMOVs to move
green and red.

Relative to the 21-region deployment, `pack_BGR` executed
100,608 → 100,096 guest instructions over 1,024 direct QEMU calls
(−0.51%). The output hash was `ac85ab86` in both runs. The
Cortex-A78AE steady-state llvm-mca 23 estimate was 5.014 → 5.013 cycles
per eight pixels, with a resource bound of 4.5 → 4.0.

The delivered 22-region `libgstvideo-1.0.so.0` has SHA-256
`6e373bceb66350fbd50c24986a37093325f61ce61c893bcfb42f96de8ecd7f75`.
QEMU passed 67/67 video checks and matched all 22 conversion hashes.

### RGB 16-pixel packing loop

The [shifted LD4 patch](candidates/pack_RGB_ld4.s) at
`0xa4bf4:0xa4c34` retains the original input address and table registers.
It loads the three color channels and the following alpha lane, then
stores the color channels with ST3. The patched ELF passed 67/67 video
checks and matched all 22 conversion hashes. Over 1,024 direct QEMU
calls, `pack_RGB` executed 109,568 → 94,976 guest instructions (−13.32%).
Both outputs hashed to `bb844d06`. The Cortex-A78AE steady-state loop
estimate from llvm-mca 23 is 6.019 → 4.014 cycles per 16 pixels over
1,000 iterations, with a resource bound of 6.0 → 3.6.

The QEMU AYUV → RGB conversion harness, with `ORC_CODE=backup`, matched
output hashes at both frame sizes. Counts compare the previous 19-region delivery
with the 20-region ELF. Totals include the harness and GStreamer setup.

| Frame size | Frame hash | `pack_RGB` guest instructions | Process guest instructions |
| --- | --- | --- | --- |
| 1920×1080 | `77c5a2f2` | 1,937,520 → 653,400 | 199,020,189 → 197,739,473 |
| 3840×2160 | `c774cfa3` | 7,503,840 → 2,343,600 | 737,183,008 → 732,022,009 |

The delivered 20-region `libgstvideo-1.0.so.0` has SHA-256
`0ac5812e8376aea515cec401293138a1b3c1cfd5f1bbd06c90b152a727b95d79`.

Apply the RGB packing slice to the previous 19-region ELF.

```sh
python3 scripts/patch.py libgstvideo-19.so libgstvideo-20.so \
  0xa4bf4 0x40 candidates/pack_RGB_ld4.s
```

The six proved video functions were also checked together. Add
`0xaaaac 288 candidates/unpack_I422_10LE_mask.s` to the original five patch
triples, and add `unpack_I422_10LE` with `certs/unpack_I422_10LE.rel` to the
combined proof command. The six-function proof returned `proved`, exit 0.
Combined video SHA-256 `e06a5a02dc0890bcdbaad1ebb8c73e6cca6ada9bf6a17affc56abe22bcb56238`.

For `unpack_GRAY16_LE`, both vector loops can load little-endian samples
directly into their 16-bit lanes. This eliminates the byte deinterleave
and widening instructions. The direct QEMU unpack test returned
`4fb1ceb9` on both libraries. The assembly candidates are at
`0xa7ae0:0xa7b00` and `0xa7b6c:0xa7bb0`. The structure stores still need
proof support. The 8-pixel estimate is 6.09 → 4.01 cycles and the 16-pixel estimate is 12.01 → 8.01.

The deployed scalar tail has its own in-place proof over
`0xa7b2c:0xa7b54`. It uses a post-indexed halfword load and preserves the
original order of loads and stores. The loop executes six instructions per
pixel instead of seven. Cortex-A78AE llvm-mca 23 estimates 2.53 cycles per
pixel for both versions (2.2 resource bound). The direct QEMU test matched
2,176 flag/origin/width cases, including widths that reach the scalar tail
after SIMD processing (hash `4fb1ceb9`). QEMU profiling attributed
233,760 → 226,400 guest instructions to the whole function (3.15% fewer).
The proof has no input precondition.

## BGR scalar tails

The scalar remainder and overlap-fallback loops use a post-indexed byte
load for the last channel. The loads and stores keep their original order,
including when buffers overlap. Both proofs target the original and patched
`libgstvideo-1.0.so.0` and have no input precondition. The SIMD loops keep
their original instructions.

| Function | Proved region | Loop instructions per pixel | QEMU guest instructions in the whole function |
| --- | --- | --- | --- |
| `pack_BGR` | `0xa4e28:0xa4e54` | 9 → 8 | 115,712 → 112,128 (−3.10%) over 1,024 width/alignment cases |
| `unpack_BGR` | `0xa4d48:0xa4d78` | 10 → 9 | 205,696 → 198,336 (−3.58%) over 2,176 flag/origin/width cases |

Cortex-A78AE llvm-mca 23 estimates are unchanged at 3.03 and 3.04 cycles
per pixel, respectively. QEMU matched the direct pack hash `937ad001` and
unpack hash `41f17d09`. A separate comparison matched 8,450 calls across
widths 1–65 and overlapping buffers displaced by −32 through +32 bytes.

## Packed 10-bit formats

The scalar luma tails in I420_10LE and P010_10LE write a halfword with one
store. The NV12_10LE40 and v210 replacements coalesce paired byte or
halfword stores in the indicated regions. The v210 unpack candidate keeps
the original low-halfword truncation before packing the next halfword.

| Function | Region | Cortex-A78AE cycles (resource bound) | Input precondition |
| --- | --- | --- | --- |
| `pack_I420_10LE` | `0xa9f40:0xa9f60` | 2.51 → 2.01 (2.2 → 1.6) per luma sample | none |
| `pack_P010_10LE` | `0xaf828:0xaf848` | 2.51 → 2.01 (2.2 → 1.6) per luma sample | none |
| `unpack_P010_10LE` | `0xaf3ac:0xaf3bc` | 2.00 → 1.34 (2.0 → 1.2) per odd-tail pixel | both low halfwords are zero-extended |
| `pack_NV12_10LE40` | `0xb7044:0xb704c`, `0xb70e4:0xb70ec` | 1.00 → 2.00 (1.0 → 0.6) per pair of stores | none |
| `unpack_NV12_10LE40` | `0xb6f10:0xb6f18` | 1.00 → 0.67 (1.0 → 0.6) for the alpha/luma store pair | alpha is zero-extended from 16 bits |
| `pack_v210` | `0xa6884:0xa6890` | 1.00 → 2.00 (1.0 → 0.8) per pair of stores | none |
| `unpack_v210` | `0xa6560:0xa6570` | 2.00 → 2.00 (2.0 → 1.2) per pixel | alpha is zero-extended from 16 bits |

All rows returned `proved`, exit 0, in individual or per-format in-place
runs. The estimates use llvm-mca 23. The source code that reaches these
regions establishes their input preconditions, including loading alpha
as 65535 in NV12_10LE40 and v210. These functions have C implementation
paths. The changed regions apply to the indicated paths and tails.

The direct pack test covered 2,096 width/alignment pairs per format. Hashes
were `eec84ac2` (I420_10LE), `89eb851d` (P010_10LE), `29d82503`
(NV12_10LE40) and `29a9fdb0` (v210). The direct unpack hashes were
`98764406` (P010_10LE), `7c4ac42d` (NV12_10LE40) and `d8f6f56d`
(v210). Separate 4K QEMU conversions matched `c774cfa3` (AYUV → RGB)
and `b1a479fe` (I422_10LE → AYUV64). These were output comparisons.

`bash scripts/build_hotpaths_video.sh ORIGINAL.so PATCHED.so` applies the
video patches and runs the regional audits and final ELF layout check.

## Codecparser Exp-Golomb bit extraction

The original AArch64 `libgstcodecparsers-1.0.so.0.2810.0` was built from
gst-plugins-bad 1.28.10 with the same cross compiler and optimization level as
gst-plugins-base. Tarball SHA-256
`d1f977b31a955f2e4056bf76e4140aedb6514dd4ac6cf827677053b6778b37ae`.
Original library SHA-256
`cd0350c941e60a03339f6f3e9c654ee359671751da61927f84fa992a77736ba5`.
Patched library SHA-256
`419aad83ba68ec8ef9a718b7133f354be7cd94959ce368b6b613af965148fab0`.

Both changed regions are in `nal_reader_get_ue`. The first extracts the
initial bit at `0x811c0:0x811f0`. The second extracts a bit after each loop
refill at `0x81200:0x8122c`. A successful one-bit refill from an initialized
reader establishes 1–8 pending bits. The initial block sets `w22 = 9` for
the loop, and the refill call preserves it. The shifted older cache
contributes zero to the tested bit under those conditions.
The [Lean proof](lean/NalExtract.lean) checks both branch polarities and
the two-region in-place proof returned `proved`, exit 0.

The Cortex-A78AE llvm-mca 23 estimates are 2.71 → 2.04 cycles for the
first extraction and 2.54 → 2.04 for the subsequent extraction on the
modeled fall-through traces. QEMU profiling attributed 2,751,091 → 2,395,363
guest instructions to the whole function (12.93% fewer) across 39,454 reads.
The full differential harness matched 926,647 reads, including truncated
and emulation-prevention inputs, comparing decoded values and reader state.
The H.264 and H.265 parser suites passed all 16 and 23 checks, respectively.

```sh
python3 scripts/patch.py ORIGINAL.so PATCHED.so \
  0x811c0 0x30 candidates/nal_get_ue_first.s 0x81200 0x2c candidates/nal_get_ue_next.s
nocompiler equiv prove ORIGINAL.so PATCHED.so --in-place --strategy path --infer rust --goal-rounds 0 \
  --function 0x811c0:0x811f0,0x81200:0x8122c \
  --cert 0x811c0:0x811f0=certs/nal_get_ue_first.rel,0x81200:0x8122c=certs/nal_get_ue_next.rel \
  --lemmas 0x811c0:0x811f0=lean/nal_get_ue_first.lem,0x81200:0x8122c=lean/nal_get_ue_next.lem
```

The separate `unpack_RGB_unroll.s` candidate halves steady-state loop
branches while keeping each original LD3/ST4 pair in order. The extracted
loop matched 2,560 rows under QEMU. The Cortex-A78AE estimate is 5.01
cycles per 16 pixels for the original and 10.01 per 32 pixels for the
unrolled loop. The linked ELF has no suitable unused
text or PT_NOTE header for this larger out-of-place rewrite, and the
SIMD structure operations remain a proof limitation.

With `FRAMES=1`, the 3840×2160 I422_10LE → AYUV64 survey under
`../tflm/scripts/qprof.py` executed 956,257,371 → 906,511,037 guest
instructions across the process, a 5.20% reduction. Both output hashes
were `b1a479fe`. The totals include setup, input generation and hashing.
At 1920×1080, the same conversion executed 250,477,786 → 238,049,861
guest instructions (−4.96%) with matching hash `67368e1c`.
