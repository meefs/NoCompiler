# Binary rewrite proofs and performance measurements

The table lists the Lean proof scope of each rewrite. A region proof covers the
listed slice under its entry preconditions. Function and program rows link to
the corresponding statements. [Archive and shared-library proof scopes](REUSABLE.md)
records the level of evidence for each artifact.

The performance column identifies the available metric. Instruction counts
include instruction-slot counts and QEMU guest counts. Cycle estimates use the
specified processor model. Measured execution time is reported only when a
timing result is available. The table also includes candidates with unchanged
or increased estimated cycles. Edit distance counts instruction edits.

| Library | Genre | Function | Arch | Performance evidence | Edit distance | Precondition | Hand-written Lean (lines) | Theorem |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| QuantLib | finance | `SobolRsg::nextInt32Sequence` row lookup, `TripleBandLinearOp::apply` stencil | Cortex-A55 | 11 → 8, 22 → 20 estimated cycles | 6 / 6 | common link and callee model, normal returns | [Lean](quantlib/Whole.lean) | [two whole symbols](quantlib/README.md#whole-function-equivalence) |
| QuantLib | finance | `TripleBandLinearOp::solve_splitting` back substitution | Cortex-A55 | 14001 → 13001 estimated cycles for 1000 bodies | 4 | common link and callee model, normal returns | [Lean](quantlib/Whole.lean) | [whole symbol](quantlib/README.md#whole-function-equivalence) |
| QuantLib | finance | `MersenneTwisterUniformRng::twist` first loop | Cortex-A78 | 9015 → 9013 estimated cycles for 1000 bodies | 4 | common link model, normal returns | [Lean](quantlib/Whole.lean) | [whole symbol](quantlib/README.md#whole-function-equivalence) |
| QuantLib | finance | `TridiagonalOperator::solveFor(rhs, result)` back substitution | Cortex-A53 | 20003 → 19003 estimated cycles for 1000 bodies | 2 | common link and callee model, normal returns | [Lean](quantlib/Whole.lean) | [whole symbol](quantlib/README.md#whole-function-equivalence) |
| QuantLib | finance | `InverseCumulativeNormal::standard_value` central path | Cortex-A53 | 120 → 120 estimated cycles, final block 58 → 55 | 2 | common link and callee model, normal returns | [Lean](quantlib/Whole.lean) | [whole wrapper](quantlib/README.md#whole-function-equivalence) |
| TFLM person detection | ML inference | `MultiplyByQuantizedMultiplier` | RV64GC | 2.3 % (whole program) ᵠ | 34 | x, m are int32 and s ∈ [−31, 31] | 226 (12 goals) + 598 (composition) | [whole program](person/README.md) |
| CMSIS-NN v8.0.0 | ML inference | `arm_q7_to_q15_with_offset` | Cortex-M7 (Thumb-2 DSP) | 11.1 % ᵐ | 12 | none | 182 (7 goals) | [function, in place](cmsis-nn/cortex-m/README.md) |
| CMSIS-NN v8.0.0 | ML inference | `arm_s8_to_s16_unordered_with_offset` | Cortex-M7 (Thumb-2 DSP) | 25.0 % ᵐ | 7 | private 16-byte stack frame | 0 | [function, in place](cmsis-nn/cortex-m/README.md#arm_s8_to_s16_unordered_with_offset-proved) |
| CMSIS-DSP | signal processing | `arm_dot_prod_q15` | Cortex-M7 (Thumb-2 DSP) | 14.3 % ᵐ | 10 | private 16-byte stack frame | 0 | [function, in place](cmsis-dsp/README.md#arm_dot_prod_q15-proved) |
| CMSIS-DSP | signal processing | `arm_power_q15` | Cortex-M7 (Thumb-2 DSP) | 16.7 % ᵐ | 7 | eight-byte output disjoint from private eight-byte frame | 0 | [function, in place](cmsis-dsp/README.md#arm_power_q15-proved) |
| CMSIS-NN v8.0.0 | ML inference | `arm_nn_mat_mult_kernel_s8_s16` 2×2 loop | Cortex-M7 (Thumb-2 DSP) | 11.8 % ᵐ | 14 | entry states agree | 0 | [region, in place](cmsis-nn/cortex-m/README.md#arm_nn_mat_mult_kernel_s8_s16-22-loop-proved) |
| TFLM / KissFFT fixed16 | ML inference | `kf_bfly4` fragments | Cortex-M7 (Thumb-2 DSP) | 33.2 %, 5.9 % ᵐ | 7, 14 | entry states agree | 0 | [two regions, in place](tflm/cortex-m/README.md#radix-4-regions-proved) |
| CMSIS-NN v8.0.0 | ML inference | `arm_nn_vec_mat_mult_t_s8` paired loops | Cortex-M7 (Thumb-2 DSP) | 28.6 %, 15.4 % ᵐ | 6, 10 | entry states agree | 0 | [two regions, in place](cmsis-nn/cortex-m/README.md#arm_nn_vec_mat_mult_t_s8-paired-loops-proved) |
| CMSIS-DSP | signal processing | `arm_fir_q15` loops | Cortex-M7 (Thumb-2 DSP) | 11.1 %, 18.0 % ᵐ | 5, 7 | entry states agree | 0 | [two regions, in place](cmsis-dsp/README.md#fir-and-biquad-loop-schedules) |
| CMSIS-DSP | signal processing | `arm_biquad_cascade_df1_q15` loop | Cortex-M7 (Thumb-2 DSP) | 7.1 % ᵐ | 10 | entry states agree | 0 | [region, in place](cmsis-dsp/README.md#fir-and-biquad-loop-schedules) |
| CMSIS-DSP | signal processing | `arm_mat_mult_q15` loop | Cortex-M7 (Thumb-2 DSP) | 16.7 % ᵐ | 7 | entry states agree | 0 | [region, in place](cmsis-dsp/README.md#q15-matrix-multiply-and-convolution) |
| CMSIS-DSP | signal processing | `arm_conv_q15` loop | Cortex-M7 (Thumb-2 DSP) | 14.3 % ᵐ | 10 | entry states agree | 0 | [region, in place](cmsis-dsp/README.md#q15-matrix-multiply-and-convolution) |
| CMSIS-NN v8.0.0 | ML inference | `arm_nn_vec_mat_mult_t_s4` paired loops | Cortex-M7 (Thumb-2 DSP) | 7.7 %, 7.7 % ᵐ | 19, 16 | entry states agree | 0 | [two regions, in place](cmsis-nn/cortex-m/README.md#s4-vector-inner-loops-proved) |
| CMSIS-DSP | signal processing | `arm_correlate_q15` loop | Cortex-M7 (Thumb-2 DSP) | 8.0 % ᵐ | 17 | entry states agree | 0 | [region, in place](cmsis-dsp/README.md#additional-fixed-point-filters) |
| CMSIS-DSP | signal processing | `arm_fir_decimate_q15` loop | Cortex-M7 (Thumb-2 DSP) | 15.4 % ᵐ | 13 | entry states agree | 0 | [region, in place](cmsis-dsp/README.md#additional-fixed-point-filters) |
| CMSIS-DSP | signal processing | `arm_biquad_cascade_df1_q31` loop | Cortex-M7 (Thumb-2 DSP) | 2.5 % ᵐ | 19 | entry states agree | 0 | [region, in place](cmsis-dsp/README.md#additional-fixed-point-filters) |
| CMSIS-DSP | signal processing | `arm_rms_q15` loop | Cortex-M7 (Thumb-2 DSP) | 16.7 % ᵐ | 7 | entry states agree | 0 | [region, in place](cmsis-dsp/README.md#q15-transforms-and-rms) |
| TFLM | ML inference | `ApplyWindow` first sample | Cortex-M7 (Thumb-2 DSP) | 11.1 % ᵐ | 6 | entry states agree | 0 | [region, in place](tflm/cortex-m/README.md#combined-cortex-m7-signal-firmware-proved) |
| TFLM / KissFFT fixed16 | ML inference | `kf_bfly2` fragment | Cortex-M7 (Thumb-2 DSP) | 5.3 % ᵐ | 23 | disjoint complex outputs and twiddle storage, bounded addresses | 0 | [region, in place](tflm/cortex-m/README.md#packed-radix-2-region-proved) |
| TFLM | ML inference | `SpectrumToEnergy` last-bin fragment | Cortex-M7 (Thumb-2 DSP) | 11.8 % ᵐ | 7 | bounded addresses and disjoint input word / preceding stores | 82 | [region, in place](tflm/cortex-m/README.md#spectrumtoenergy-last-bin-region-proved) |
| CMSIS-NN v8.0.0 | ML inference | `arm_nn_mat_mult_kernel_row_offset_s8_s16` loop | Cortex-M7 (Thumb-2 DSP) | 10.5 % ᵐ | 12 | entry states agree | 0 | [region, in place](cmsis-nn/cortex-m/README.md#row-offset-s8-matrix-loop-proved) |
| TFLM | ML inference | `Sqrt32` radix-4 loop | Cortex-M7 (Thumb-2) | 33 → 30 instruction slots | 9 | entry states agree | 0 | [region, in place](tflm/cortex-m/README.md#sqrt32-radix-4-loop-proved) |
| CMSIS-NN v8.0.0 | ML inference | `arm_avgpool_s8` buffer accumulation | Cortex-M7 (Thumb-2 DSP) | 9.5 % ᵐ | 2, 2 | entry states agree | 0 | [two regions, in place](cmsis-nn/cortex-m/README.md#softmax-average-pooling-and-optimized-depthwise-convolution) |
| CMSIS-NN v8.0.0 | ML inference | `arm_depthwise_conv_s8_opt` MAC loop | Cortex-M7 (Thumb-2 DSP) | 6.9 % ᵐ | 18 | entry states agree | 0 | [region, in place](cmsis-nn/cortex-m/README.md#softmax-average-pooling-and-optimized-depthwise-convolution) |
| CMSIS-DSP | signal processing | `arm_mult_q15` saturation block | Cortex-M7 (Thumb-2 DSP) | 60.0 % ᵐ | 6 | entry states agree | 0 | [region, in place](cmsis-dsp/README.md#q15-vector-multiplication-and-power-on-cortex-m7) |
| TFLM | ML inference | `DepthwiseConvPerChannel` index block | Cortex-A78 | 9.9 % | 4 | entry states agree | 0 | [region, in place](tflm/aarch64-reference/README.md#depthwiseconvperchannel-index-block-proved) |
| CMSIS-NN v8.0.0 | ML inference | `arm_elementwise_mul_s8` offset unpack | Cortex-M7 (Thumb-2 DSP) | 12.5 % ᵐ | 12 | matching entry states, non-wrapping stack access | [67 lines](cmsis-nn/cortex-m/certs/ElementwiseLanes.lean.in) | [region, in place](cmsis-nn/cortex-m/README.md#arm_elementwise_add_s8-and-arm_elementwise_mul_s8) |
| CMSIS-NN v8.0.0 | ML inference | `arm_elementwise_add_s8` offset unpack | Cortex-M7 (Thumb-2 DSP) | 7.7 % ᵐ | 12 | matching entry states, non-wrapping stack access | [kernel proofs](cmsis-nn/cortex-m/certs/ElementwiseLanes.lean.in) | [region, in place](cmsis-nn/cortex-m/README.md#arm_elementwise_add_s8-and-arm_elementwise_mul_s8) |
| TFLM | ML inference | `FilterbankSqrt` load pair | Cortex-M7 (Thumb-2) | ~3 → ~3 cycles ᵐ, one fewer load | 2 | entry states agree | 0 | [region, in place](tflm/cortex-m/README.md#filterbanksqrt-load-pair-proved) |
| CMSIS-DSP | signal processing | `arm_rfft_q15` forward split loop | Cortex-M7 (Thumb-2 DSP) | ~10 → ~10 cycles ᵐ, fewer loads | 10 | entry states agree | 0 | [region, in place](cmsis-dsp/README.md#forward-real-fft-split-loop-proved) |
| TFLM | ML inference | `FftAutoScale` first load block | Cortex-M7 (Thumb-2) | 20.0 % ᵐ | 2 | entry states agree | 0 | [region, in place](tflm/cortex-m/README.md#fftautoscale-first-load-schedule-proved) |
| TFLM | ML inference | `Log32` lookup and interpolation | Cortex-M7 (Thumb-2) | 5.0 % ᵐ | 8 | entry states agree | 0 | [region, in place](tflm/cortex-m/README.md#log32-interpolation-schedule-proved) |
| CMSIS-DSP | signal processing | `arm_fir_interpolate_q15` tap spill reload | Cortex-M7 (Thumb-2) | one fewer load | 1 | matching entry states, non-wrapping stack access, 32-bit source | 0 | [region, in place](cmsis-dsp/README.md#q15-interpolation-reload-proved) |
| TFLM | ML inference | `AddElementwise` requantization block | Cortex-A78 | 21.4 % | 7 | entry states agree | 0 | [region, in place](tflm/aarch64-reference/README.md#addelementwise-requantization-schedule-proved) |
| CMSIS-NN v8.0.0 | ML inference | `arm_nn_mat_mult_kernel_s4_s16` weight unpack | Cortex-M7 (Thumb-2 DSP) | 10.0 % ᵐ | 5 | entry states agree | 0 | [region, in place](cmsis-nn/cortex-m/README.md#s4-matrix-unpack-schedule-proved) |
| CMSIS-NN v8.0.0 | ML inference | `arm_nn_softmax_common_s8` scalar maximum | Cortex-M7 (Thumb-2 DSP) | 18.2 % ᵐ | 4 | entry states agree | 0 | [region, in place](cmsis-nn/cortex-m/README.md#softmax-scalar-maximum-schedule-proved) |
| CMSIS-DSP | signal processing | `arm_cfft_q15` forward and inverse scale blocks | Cortex-M7 (Thumb-2) | 7.1 % ᵐ | 30, 30 | entry states agree | 0 | [two regions, in place](cmsis-dsp/README.md#complex-fft-halfword-scaling-schedule-proved) |
| TFLM | ML inference | `FilterbankSpectralSubtraction` smoothing multiply | Cortex-M7 (Thumb-2) | ~11 % ᵐ | 10 | entry states agree | 0 | [region, in place](tflm/cortex-m/README.md#filterbank-spectral-multiply-schedule-proved) |
| TFLM | ML inference | `MaxAbs16` last sample load | Cortex-M7 (Thumb-2) | 25.0 % ᵐ | 2 | entry states agree | 0 | [region, in place](tflm/cortex-m/README.md#maxabs16-last-sample-load-schedule-proved) |
| TFLM | ML inference | `ApplyPcanAutoGainControlFixed` interpolation | Cortex-M7 (Thumb-2) | ~9 % ᵐ | 4 | entry states agree | 0 | [region, in place](tflm/cortex-m/README.md#pcan-interpolation-schedule-proved) |
| AprilTag 3.4.5 | computer vision | `do_minmax_task` | AArch64 NEON | 53.8 % | 86 | none | 0 | [function, in place](apriltag/README.md) |
| OctoMap 2.0.1 | robotics | `ColorOcTreeNode::getAverageChildColor` | AArch64 | 52.5 % | 59 | none | 48 (1 lemma) | [function, in place](octomap/README.md) |
| Nav2 costmap_2d (Jazzy) | robotics | `CostmapLayer::updateWithMax` ˡ | AArch64 | 16.80 % ᵠ | 13 | costmap pointer field disjoint from the master output | 0 | [loop region, in place](nav2/README.md#one-library-with-all-five-merges) |
| Nav2 costmap_2d (Jazzy) | robotics | `CostmapLayer::updateWithMaxWithoutUnknownOverwrite` ˡ | AArch64 | 16.9 % | 13 | the rows do not overlap | 0 | [function, in place](nav2/README.md) |
| Nav2 costmap_2d (Jazzy) | robotics | `CostmapLayer::updateWithOverwrite` ˡ | AArch64 | 10.1 % | 7 | the rows do not overlap | 0 | [function, in place](nav2/README.md) |
| Nav2 costmap_2d (Jazzy) | robotics | `CostmapLayer::updateWithAddition` ˡ | AArch64 | 4.8 % | 8 | the rows do not overlap | 0 | [function, in place](nav2/README.md) |
| Nav2 costmap_2d (Jazzy) | robotics | `CostmapLayer::updateWithTrueOverwrite` ˡ | AArch64 | 0 % (bound 1.8 → 1.6) | 8 | the rows do not overlap | 0 | [function, in place](nav2/README.md) |
| GStreamer video 1.28.10 | multimedia | `video_converter_matrix8_table` | AArch64 | 61.5 % | 9 | the row does not overlap the table pointers | 0 | [function, in place](gstreamer/README.md) |
| GStreamer audio 1.28.10 | multimedia | `gst_audio_channel_mixer_mix_int16_interleaved_interleaved` | AArch64 | 33.2 % | 32 | none | 1 goal, closed by `bv_decide` | [function, in place](gstreamer/README.md) |
| GStreamer video 1.28.10 | multimedia | `unpack_I420_10LE` | AArch64 | 11.1 % | 26 | none | 0 | [function, in place](gstreamer/README.md) |
| GStreamer video 1.28.10 | multimedia | `video_chroma_up_h2_u8` | AArch64 | 6.2 % | 21 | none | 0 | [function, in place](gstreamer/README.md) |
| GStreamer video 1.28.10 | multimedia | `video_chroma_up_h2_u16` | AArch64 | 6.2 % | 22 | none | 0 | [function, in place](gstreamer/README.md) |
| GStreamer video 1.28.10 | multimedia | `_backup_video_orc_resample_h_2tap_1u8_lq` | AArch64 | 0 % (bound 3.0 → 2.8) | 6 | none | 0 | [function, in place](gstreamer/README.md) |
| Info-ZIP unzip 6.0 | compression | `crc32` | AArch64 + CRC32 | 98.2 % ⁿ | 50 | the table is the CRC-32 table; the saved return address is outside both regions | 2,172 (the whole proof) | [function, in place](unzip/README.md) |
| NoCompiler's own checker | compiler / tooling | `instDecidableEqTm.decEq` ʳ | AArch64 | 19.2 % ᵠ | 96 | none | 0 | [function, in place](nocompiler-self/README.md) |
| NoCompiler's own checker | compiler / tooling | six `ctorIdx` (`ROp`, `RWOp`, `UOp`, boxed and unboxed) | AArch64 | slower (no jump table) ᵠ | 29–67 | none | 0 | [functions, in place, one library](nocompiler-self/README.md) |
| Nav2 costmap_2d (Jazzy) | robotics | `bresenham2D` ˡ | AArch64 | +1.50 cycles/iteration ᵃ | 5 / 6 | none | 0 | [two regions, in place](nav2/README.md#bresenham-steps) |
| Nav2 voxel_grid (Jazzy) | robotics | `bresenham3D` ˡ | AArch64 | +0.25 cycles/correction ᵃ | 5 | 32-bit column index | 0 | [region, in place](nav2/README.md#bresenham-steps) |
| Fast-CDR 2.2.8 | serialization | `serialize_array(const int16_t*)` ˡ | AArch64 | 25.0 % ᵃ | 8 | source, destination and cursor are disjoint | 0 | [region, in place](fastcdr/README.md) |
| Fast-CDR 2.2.8 | serialization | `serialize_array(const int32_t*)` ˡ | AArch64 | 42.8 % ᵃ | 15 | source, destination and cursor are disjoint | 0 | [region, in place](fastcdr/README.md) |
| Fast-CDR 2.2.8 | serialization | `deserialize_array(int16_t*)` ˡ | AArch64 | 0 % ᵃ | 3 | destination and cursor are disjoint | 0 | [region, in place](fastcdr/README.md) |
| Fast-CDR 2.2.8 | serialization | `deserialize_array(int32_t*)` ˡ | AArch64 | 42.8 % ᵃ | 18 | source, destination and cursor are disjoint | 0 | [region, in place](fastcdr/README.md) |
| GStreamer video 1.28.10 | multimedia | `unpack_I422_10LE` | AArch64 | 11.1 % ᵃ | 25 | none | 0 | [function, in place](gstreamer/README.md#additional-aarch64-kernels) |
| GStreamer video 1.28.10 | multimedia | `pack_BGR` ˡ | AArch64 | 3.10 % ᵠ | 6 | none | 0 | [scalar tail, in place](gstreamer/README.md#bgr-scalar-tails) |
| GStreamer video 1.28.10 | multimedia | `unpack_BGR` ˡ | AArch64 | 3.58 % ᵠ | 7 | none | 0 | [scalar tail, in place](gstreamer/README.md#bgr-scalar-tails) |
| GStreamer video 1.28.10 | multimedia | `unpack_GRAY16_LE` ˡ | AArch64 | 3.15 % ᵠ | 5 | none | 0 | [scalar tail, in place](gstreamer/README.md#additional-aarch64-kernels) |
| GStreamer codecparsers 1.28.10 | multimedia | `nal_reader_get_ue` ˡ | AArch64 | 12.93 % ᵠ | 5 per region | 1–8 pending bits; low word of `x22` is 9 on the loop path | 155 | [two regions, in place](gstreamer/README.md#codecparser-exp-golomb-bit-extraction) |
| GStreamer base 1.28.10 | multimedia | `gst_byte_reader_masked_scan_uint32` ˡ | AArch64 | 16.1 % ᵃ | 9 | window base equals the original load pointer | 0 | [region, in place](gstreamer/README.md#additional-aarch64-kernels) |
| Nav2 costmap_2d (Jazzy) | robotics | `InflationLayer::updateCosts` ˡ | AArch64 | 33.3 % ᵃ | 1 | none | 0 | [region, in place](nav2/README.md#costmap-downsampling-and-inflation) |
| Nav2 SMAC planner (Jazzy) | robotics | `CostmapDownsampler::setCostOfCell` ˡ | AArch64 | 50.0 % ᵃ | 3 per path | 8-bit accumulator | 0 | [two regions, in place](nav2/README.md#costmap-downsampling-and-inflation) |
| GStreamer video 1.28.10 | multimedia | `pack_I420_10LE` ˡ | AArch64 | 19.9 % ᵃ | 5 | none | 0 | [region, in place](gstreamer/README.md#packed-10-bit-formats) |
| GStreamer video 1.28.10 | multimedia | `pack_P010_10LE` ˡ | AArch64 | 19.9 % ᵃ | 5 | none | 0 | [region, in place](gstreamer/README.md#packed-10-bit-formats) |
| GStreamer video 1.28.10 | multimedia | `unpack_P010_10LE` ˡ | AArch64 | 33.0 % ᵃ | 4 | zero-extended low halfwords | 0 | [region, in place](gstreamer/README.md#packed-10-bit-formats) |
| GStreamer video 1.28.10 | multimedia | `pack_NV12_10LE40` ˡ | AArch64 | +1.00 cycles/store pair ᵃ | 2 per region | none | 0 | [region, in place](gstreamer/README.md#packed-10-bit-formats) |
| GStreamer video 1.28.10 | multimedia | `unpack_NV12_10LE40` ˡ | AArch64 | 33.0 % ᵃ | 2 | zero-extended alpha | 0 | [region, in place](gstreamer/README.md#packed-10-bit-formats) |
| GStreamer video 1.28.10 | multimedia | `pack_v210` ˡ | AArch64 | +1.00 cycles/store pair ᵃ | 2 | none | 0 | [region, in place](gstreamer/README.md#packed-10-bit-formats) |
| GStreamer video 1.28.10 | multimedia | `unpack_v210` ˡ | AArch64 | 0 % (bound 2.0 → 1.2) ᵃ | 4 | zero-extended alpha | 0 | [region, in place](gstreamer/README.md#packed-10-bit-formats) |
| Nav2 voxel_grid (Jazzy) | robotics | `getVoxelColumn` ˡ | AArch64 | 13.1–16.0 % vs the earlier deployed library ᵠ | 8 / 4 | 16-bit masks | 0 | [marked and unknown loops, in place](nav2/README.md#additional-voxel-candidates) |
| Nav2 costmap_2d (Jazzy) | robotics | `markVoxelInMap` ˡ | AArch64 | 0–13.5 % vs the earlier deployed library ᵠ | 10 | threshold at most 16; initial count 1 | 0 | [region, in place](nav2/README.md#additional-voxel-candidates) |
| Nav2 voxel_grid (Jazzy) | robotics | `ClearVoxelInMap::operator() / clearVoxelLineInMap` ˡ | AArch64 | 12.9–15.8 % vs the earlier deployed library ᵠ | 8 / 8 | 16-bit marked mask | 0 | [marked and unknown loops, in place](nav2/README.md#additional-voxel-candidates) |
| Nav2 voxel_grid (Jazzy) | robotics | `getVoxel (nonzero-cell classification)` ˡ | AArch64 | 71.4 % ᵃ | 6 | nonzero 32-bit masked cell | 135 | [region, in place](nav2/README.md#additional-voxel-candidates) |

How to read it:

- **Gain**: the reduction in llvm-mca's cycle estimate for Cortex-A78AE on the hot loop or call (each
  README says which, with the numbers), unless marked: ᵠ instructions executed under qemu, ⁿ llvm-mca for
  Neoverse V2, ᵐ llvm-mca for Cortex-M7 (per 4 bytes), ᵃ llvm-mca 23 for Cortex-A78AE. "bound" is llvm-mca's resource bound, when the estimate itself does not move.
- **Edit distance**: how many instructions were inserted, deleted or replaced (Levenshtein distance over the
  instruction sequences, original disassembled from the released binary, branch targets ignored).
  ˡ the proof covers a region within the function; ʳ only decEq's constructor test was replaced
  (the proof still covers the whole function).
- **Precondition**: what the theorem assumes about the inputs. "The rows do not overlap": the input and
  output arrays are separate in memory. "none": the two versions agree on every input.
- **Hand-written Lean**: lines of Lean proof written by hand. 0 means the tool checked everything by
  itself. OctoMap and the mixer needed a lemma (or a goal) the checker could not decide on its own,
  given to it with `--lemmas`. Person's 12 goals are such lemmas, and its other 598 lines put the whole-program theorem
  together. unzip's crc32 was proved entirely by hand, without the checker.
- **Theorem**, from weaker to stronger:
  - *function, in place*: the optimized function returns the same results as the original on every
    input that meets the precondition, and the two library files are identical outside the replaced
    bytes. So a program that loads the patched library computes what it computed before.
  - *whole program*: the same, stated for the program itself: every run of the original executable,
    from start to exit under Linux, is matched by a run of the patched one with the same results.
  Every theorem also assumes the files' code is loaded at its link-time addresses; q7_to_q15's also
  that a store through a base other than sp misses its 20-byte stack frame.

Not proved yet (candidates and the reason, in each README): OctoMap `isNodeCollapsible`,
`getMaxChildLogOdds`, `computeRayKeys`; AprilTag's `uminv`/`umaxv` variant;
Nav2 [`updateWithMax` NEON and SIMD marked-threshold candidates](nav2/README.md);
GStreamer [the `unpack_GRAY16_LE` SIMD loop](gstreamer/README.md);
CMSIS-NN `arm_depthwise_conv_3x3_s8` and `arm_nn_mat_mult_nt_t_s8` on AArch64; TFLM `kf_work` and `Sqrt32` as whole functions, `MaxAbs16`;
person detection `ConvPerChannel`; OpenCV `vlineSmooth3N121_u8`, `PyrDownVecV_u8`, `cornerScore16`.

See [AArch64 shared-library proof coverage](aarch64-shared-libraries.md) for the
installed ELF files and the scope of each proved region.

## Hot-path candidates

The [AArch64 Rust crate examples](rust-crates/README.md) measure and prove
error-bounded rewrites of floating-point functions from public Rust crates.

The library notes give the original and patched ELF recipes, QEMU comparisons and
loop estimates for the [CMSIS-NN Cortex-M7](cmsis-nn/cortex-m/README.md),
[CMSIS-DSP Q15](cmsis-dsp/README.md), [TFLM Cortex-M7 signal](tflm/cortex-m/README.md),
[Nav2 voxel](nav2/README.md#voxel-column-and-cell-candidates) and
[GStreamer packing](gstreamer/README.md#rgb-16-pixel-packing-loop) work.
Proof status is recorded with each candidate.

The 45 CMSIS-NN, CMSIS-DSP and TFLM hot paths each have a QEMU differential
fixture. For the proved subsets, see the aggregate firmware recipes for
[CMSIS-NN](cmsis-nn/cortex-m/README.md#combined-firmware-for-the-s8-and-s4-kernels),
[CMSIS-DSP](cmsis-dsp/README.md#combined-firmware-with-all-proved-dsp-schedules)
and [TFLM](tflm/cortex-m/README.md#combined-cortex-m7-signal-firmware-proved).

## Animations

[scripts/explain_gif.py](scripts/explain_gif.py) draws a rewrite as an animated GIF, the original and the
candidate side by side (needs Pillow and the DejaVu fonts):

```sh
# straight from two assembly files: removed and added instructions highlighted, the edit distance at the end
python3 scripts/explain_gif.py diff gstreamer/orig/video_converter_matrix8_table.s \
  gstreamer/candidates/video_converter_matrix8_table_hoist2.s matrix8.gif \
  --title "video_converter_matrix8_table: −61% cycles/pixel" --subtitle "libgstvideo 1.28.10, AArch64"

# a hand-written walkthrough (as nocompiler-self/deceq.gif)
python3 scripts/explain_gif.py spec nocompiler-self/deceq_gif.json deceq.gif
```

`diff --dump-spec FILE` writes the generated walkthrough as a spec, to add captions and register values
by hand.

## Experimental GStreamer SIMD candidates

The build tests these five edits individually through the standard checker.
The 22-window layout certificate covers bytes and permissions outside the
edits. The table records historical performance observations only. These
edits are excluded from verified optimization and checker coverage totals.

| Library | Genre | Function | Arch | Performance evidence | Edit distance | Historical assumption | Experiment |
| --- | --- | --- | --- | --- | --- | --- | --- |
| GStreamer video 1.28.10 | multimedia | `unpack_BGR` ˡ | AArch64 | 0.50 % ᵠ | 6 | none | [eight-pixel SIMD loop, in place](gstreamer/README.md#bgr-simd-loops) |
| GStreamer video 1.28.10 | multimedia | `unpack_BGR` ˡ | AArch64 | 1.61 % vs the previous delivery ᵠ | 5 | none | [sixteen-pixel SIMD loop, in place](gstreamer/README.md#bgr-simd-loops) |
| GStreamer video 1.28.10 | multimedia | `pack_RGB` ˡ | AArch64 | 13.32 % ᵠ | 13 | six TBL masks in v0–v5 | [sixteen-pixel SIMD loop, in place](gstreamer/README.md#rgb-16-pixel-packing-loop) |
| GStreamer video 1.28.10 | multimedia | `pack_BGR` ˡ | AArch64 | 10.27 % vs the previous delivery ᵠ | 13 | six TBL masks in v0–v5 | [sixteen-pixel SIMD loop, in place](gstreamer/README.md#bgr-16-pixel-packing-loop) |
| GStreamer video 1.28.10 | multimedia | `pack_BGR` ˡ | AArch64 | 0.51 % vs the previous delivery ᵠ | 5 | none | [eight-pixel SIMD remainder, in place](gstreamer/README.md#bgr-8-pixel-packing-remainder) |
