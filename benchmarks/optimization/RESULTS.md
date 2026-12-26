# Proved replacements in released AArch64 libraries

Each row is a function of a shared library built from a pinned release, replaced in place in a copy of the
library by a faster candidate and proved with `nocompiler equiv prove ORIG.so PATCHED.so --function F --in-place`.
Each proof gives `RelCheck.deployed_equiv` (both files parse, the function's bytes in each file are the code the
check ran on, and the two functions are partially equivalent under the certificate's precondition) and
`RelCheck.in_place` (outside the replaced region the two files have the same ELF header, program headers, and bytes and
permissions at every loaded address). Hypotheses: the L2 relocation ones (each file's code is in memory at its
link-time address). Axioms: `propext`, `Classical.choice`, `Quot.sound` and `native_decide` auxiliaries (parse,
binding, checker). Gains are llvm-mca estimates for Cortex-A78AE (resource bound in parentheses) on the loop or call
the README names; each README gives the command, the certificate and the tests.

| Library | Function | Gain (llvm-mca a78ae) | Precondition | Patched sha256 | Details |
| --- | --- | --- | --- | --- | --- |
| liboctomap 2.0.1 | `ColorOcTreeNode::getAverageChildColor` | 61 → 29 cyc/call (8 children); 57 → 25 (4) | none | `0580e46c…a18c47c6` | [octomap](octomap/README.md) |
| libapriltag 3.4.5 | `do_minmax_task` | 19.52 → 9.02 cyc/tile (31.5 → 14.0) | none | `246da36e…aa3fafc1` | [apriltag](apriltag/README.md) |
| libgstvideo 1.28.10 | `video_converter_matrix8_table` | 13.01 → 5.01 cyc/pixel (5.8 → 5.0) | row ∩ table pointers = ∅ (`sep`) | `03a1a0c8…13f64a69` | [gstreamer](gstreamer/README.md) |
| libgstvideo 1.28.10 | `video_chroma_up_h2_u8` | 8.01 → 7.51 cyc/iter (7.8 → 7.0) | none | `0424300f…e667e938` | [gstreamer](gstreamer/README.md) |
| libgstvideo 1.28.10 | `video_chroma_up_h2_u16` | 8.01 → 7.51 cyc/iter (7.8 → 7.0) | none | `447dc2e8…e9e7ec13` | [gstreamer](gstreamer/README.md) |
| libgstvideo 1.28.10 | `_backup_video_orc_resample_h_2tap_1u8_lq` | 3.01 → 3.01 cyc/iter (3.0 → 2.8) | none | `b6d8e5c8…1b904059` | [gstreamer](gstreamer/README.md) |
| libgstvideo 1.28.10 | `unpack_I420_10LE` | 9.01 → 8.01 cyc/iter (8.6 → 7.8) | none | `c6cfce11…769a4b2a` | [gstreamer](gstreamer/README.md) |
| libgstaudio 1.28.10 | `gst_audio_channel_mixer_mix_int16_interleaved_interleaved` | 7.52 → 5.02 cyc/sample (1 in-ch); 9.52 → 9.02 (2 in-ch) | none | `f0a2d46c…58633a46` | [gstreamer](gstreamer/README.md) |
| libnav2_costmap_2d_core (Jazzy) | `updateWithMax` (loop region) | 623,588 → 518,832 QEMU guest instructions over 512 calls | costmap pointer field disjoint from master output (`sep`) | `20f2a037…7f179d66` | [nav2](nav2/README.md) |
| libnav2_costmap_2d_core (Jazzy) | `updateWithMaxWithoutUnknownOverwrite` (loop region) | 255 cell 2.01 → 1.67; store 3.34 → 3.01 | rows disjoint (`sep`) | `d2672684…382ad0e7` | [nav2](nav2/README.md) |
| libnav2_costmap_2d_core (Jazzy) | `updateWithOverwrite` (loop region) | 255 cell 1.68 → 1.51; store 2.34 → 2.01 | rows disjoint (`sep`) | `cfeb10c0…71c1123c` | [nav2](nav2/README.md) |
| libnav2_costmap_2d_core (Jazzy) | `updateWithAddition` (loop region) | old 255 3.51 → 3.34; add 4.01 → 4.01 (3.8 → 3.6) | rows disjoint (`sep`) | `1710eff7…8632c8ba` | [nav2](nav2/README.md) |
| libnav2_costmap_2d_core (Jazzy) | `updateWithTrueOverwrite` (loop region) | copy 2.01 → 2.01 (1.8 → 1.6) | rows disjoint (`sep`) | `57e5459b…09179c5a` | [nav2](nav2/README.md) |
| libncself (NoCompiler's compiled Lean) | `ROp.ctorIdx` | 13 → 7 instructions, no table load or indirect branch | the jump table's bytes (read from the file) | `27a59fe0…515838ce` | [nocompiler-self](nocompiler-self/README.md) |

One library per upstream library with every proved function, proved in one run
(`--function F,G,… --in-place`: `deployed_equiv` per function, one `in_place` over the union of the regions):

| Library | Functions | Patched sha256 |
| --- | --- | --- |
| libgstvideo-1.0.so.0 | the five video rows | `c6e305b6dd5d0fb70dbf052a8e843036afd5408efe4771df22ce735dabfd5246` |
| libgstaudio-1.0.so.0 | the mixer | `f0a2d46cecc546672249be2276cf64d8afd37a01fc331727a42814b758633a46` |
| libnav2_costmap_2d_core.so | the five merges | `20f2a03769ca31d2dec7aa09acef649d91009148ac7cf945f20484c17f179d66` |

Not proved (candidates, blockers and reproducers in each README): OctoMap `isNodeCollapsible`,
`getMaxChildLogOdds`, `computeRayKeys`; AprilTag's faster `uminv`/`umaxv` `do_minmax_task`; Nav2 `updateWithMax`
NEON (Lean's stage 1 did not finish in an hour: the byte-lane decision enumerates byte pairs).

Rerun on this tree (2026-12-13): every row's command, the three combined libraries' commands and the ncself one, one
at a time, each `proved` at L2 on the files with the hashes above (16 runs, 10 s to 22 min; no `sorryAx`).

The [MTL5 mixed-precision GEMM kernels](mtl5/README.md) are built from pinned source
(not a released library) and proved with `equiv prove --patched` (`RelCheck.deployed_equiv`
and `RelCheck.outside_zone`); their table is in that README.

## GStreamer experimental-only SIMD artifacts

The following historical artifacts include specialized SIMD slice audits.
The 22-region reproduction is available through the
[GStreamer experimental build](gstreamer/README.md#bgr-simd-loops).

| Library | Changed regions | Patched SHA-256 |
| --- | --- | --- |
| libgstvideo-1.0.so.0 | 19 regions including both BGR SIMD loops | `e67d25b3ef3cd10e2af8105f2dfec7e4065f9f292d174ea40f98ffe4dc9f65a1` |
| libgstvideo-1.0.so.0 | 20 regions including the sixteen-pixel RGB packing loop | `0ac5812e8376aea515cec401293138a1b3c1cfd5f1bbd06c90b152a727b95d79` |
| libgstvideo-1.0.so.0 | 21 regions including the sixteen-pixel BGR packing loop | `70ae2a2650019fcc1e9d30e18b00b163e8d1de850baba29002032cf60bced347` |
| libgstvideo-1.0.so.0 | 22 regions including the eight-pixel BGR packing remainder | `6e373bceb66350fbd50c24986a37093325f61ce61c893bcfb42f96de8ecd7f75` |
