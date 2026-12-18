# TFLM signal kernels on Cortex-M7

`build.sh TFLM_DIR OUT_DIR` builds the two upstream kernels at
`dfa2fe57c3cb6bb3460dac5e3d001176349ae8f1` into a freestanding test ELF with clang
23.1.6 and `-O3`. Baseline SHA-256
`1e635a4fa7163c09dba13214826dfe5b890c428438496d652ccce08a2a5a4164`.

| Operator | Candidate | Cortex-M7 cycles per four samples |
| --- | --- | --- |
| `SpectrumToEnergy` | [Packed square sums](candidates/spectrum_to_energy_loop.s). Load three complex inputs as words and use `smuad`. Keep the fourth input split around the original pair-store. | 17.00 → 13.00 |
| `ApplyWindow` | [Halfword multiplies](candidates/apply_window_loop.s). Load unsigned halfwords and let `smulbb` sign-extend both operands. | 30.00 → 29.00 |

The estimates use llvm-mca over 1,000 iterations and exclude branches. The packed loads
require 4-byte alignment or normal memory with word unaligned access enabled.
`test_signal.c` passed 4,000 QEMU cases per operator, including negative spectrum
indices, clipping bounds, full-scale Q15 inputs and all shifts from 0 to 31.

```sh
python3 ../../cmsis-nn/cortex-m/scripts/patch_inplace.py OUT/signal.elf OUT/signal-candidate.elf \
  _ZN6tflite11tflm_signal16SpectrumToEnergyEPK7ComplexIsEiiiPj+0xb4:138=candidates/spectrum_to_energy_loop.s \
  _ZN11tflm_signal11ApplyWindowEPKsS1_iiPs+0x38:104=candidates/apply_window_loop.s
```

Run the differential test with `../../cmsis-nn/cortex-m/scripts/diff_inplace.py`,
passing both images and `test_signal.c`, followed by the mangled symbols above
with `=energy` and `=window` as the aliases.

The [window certificate](certs/apply_window.rel) binds the loop's live
registers and the saved return address. Full-loop proof attempts timed out on
saturation-related goals. The smaller window schedule below has an in-place
proof. The spectrum function still needs a proof that covers its clearing
calls and the packed-versus-halfword loads.

The fixed16 `kf_work` radix-2 loop was also checked for a packed complex multiply.
Replacing the separate products with `smusd` and `smuadx` cut the estimated
resource bound from 42.5 to 39.5 cycles per two butterflies. The estimated
cycle count stayed at 57.0, so the signal image uses the original butterfly.

### SpectrumToEnergy last-bin region (proved)

The [last-bin patch](candidates/spectrum_to_energy_last_pair.s) replaces two
signed halfword loads and separate squares with one word load and `smuad`.
LLVM-MCA estimates 17.00 → 15.00 cycles per four-bin iteration, counting the
candidate's branch to the common store and excluding the loop back-edge. The packed read requires word alignment
or normal memory with unaligned loads. The certificate also requires the input
word to be disjoint from the preceding two output stores and bounds the address
calculations. The next iteration or the loop exit overwrites the scratch
register `r1` before use.

```sh
energy=_ZN6tflite11tflm_signal16SpectrumToEnergyEPK7ComplexIsEiiiPj
python3 ../../cmsis-nn/cortex-m/scripts/patch_inplace.py OUT/signal.elf OUT/spectrum.elf \
  "$energy+0x11a:32=candidates/spectrum_to_energy_last_pair.s"
r=0x8000122:0x8000142
nocompiler equiv prove "OUT/signal.elf:$r" "OUT/spectrum.elf:$r" --in-place \
  --outs r0,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r14 \
  --cert certs/spectrum_to_energy_last_pair.rel --lemmas certs/spectrum_to_energy_last_pair.lem
```

The final L2 result was `proved`, exit 0, in 7.98 seconds.
The [Lean lemma](certs/SpectrumLastPair.lean) uses kernel proofs for
little-endian load splitting and signed square-sum arithmetic.
The 4,000 QEMU cases matched. The patched SHA-256 is
`028c062674f97c84fcb1d2c6f352f9ab0dcb3083a8e18825cdf9999d4df81a4d`.

## Sqrt32

`build.sh TFLM_DIR OUT_DIR sqrt` builds the upstream `Sqrt32` together with
`MostSignificantBit32`. The eight-byte [replacement](candidates/sqrt32_clz.s)
computes the same leading-zero count directly after the zero-input return.
It removes a call from each nonzero input and keeps the compiler's radix-4
iteration layout and rounding.

```sh
f=_ZN6tflite11tflm_signal6Sqrt32Ej
python3 ../../cmsis-nn/cortex-m/scripts/patch_inplace.py OUT/sqrt.elf OUT/sqrt-candidate.elf \
  "$f+6:8=candidates/sqrt32_clz.s"
python3 ../../cmsis-nn/cortex-m/scripts/diff_inplace.py OUT/sqrt.elf OUT/sqrt-candidate.elf \
  test_sqrt32.c "$f=sqrt"
```

All 393,212 QEMU cases matched, including both sides of the rounding boundary
for every positive 16-bit unsigned root and the maximum 32-bit input. The
[certificate](certs/sqrt32.rel) is for the original and patched ELF. Proof pending.

### Sqrt32 radix-4 loop (proved)

The [loop patch](candidates/sqrt32_loop_it.s) groups consecutive carry-clear
instructions under a single Thumb IT instruction. A taken iteration has
30 instruction slots instead of 33, including the back-edge. The
LLVM-MCA model rejects IT instructions, so the comparison uses instruction
counts. All 393,212 QEMU comparisons matched. Lean proved the loop region
`[0x8000058, 0x80000ac)` at L2 with exit 0 in 6.75 seconds, including the
back-edge and the fall-through. The certificate compares matching entry
states and contains no hand-written Lean lines. Its patched SHA-256 is
`7230b85d5b332050933a75d9c4e89f88dc606bc3888724d4b37289be24e9a996`.

```sh
f=_ZN6tflite11tflm_signal6Sqrt32Ej
r=0x8000058:0x80000ac
python3 ../../cmsis-nn/cortex-m/scripts/patch_inplace.py OUT/sqrt.elf OUT/sqrt-loop.elf \
  "$f+0x50:84=candidates/sqrt32_loop_it.s"
nocompiler equiv prove "OUT/sqrt.elf:$r" "OUT/sqrt-loop.elf:$r" \
  --in-place --cert certs/sqrt32_loop_it.rel
```

## Fixed-point FFT butterflies

`build_fft.sh KISS_FFT_DIR OUT` builds the KissFFT 131.2.0 sources from TFLM's
dependency download as fixed16. The fixture exposes the local `kf_work` symbol
so the patch and QEMU harness use the compiler's actual inlined butterflies.
The baseline SHA-256 is
`0d6689ef9f9a1ef1e1a18466f70b9d8571fe7d1765019327340b1ae113e5e81a`.

```sh
patch=../../cmsis-nn/cortex-m/scripts/patch_inplace.py
diff=../../cmsis-nn/cortex-m/scripts/diff_inplace.py
python3 "$patch" OUT/fft.elf OUT/fft-radix4.elf \
  kf_work+0x204:40=candidates/kf_bfly4_schedule_204.s \
  kf_work+0x26e:78=candidates/kf_bfly4_schedule_26e.s
python3 "$diff" OUT/fft.elf OUT/fft-radix4.elf test_fft.c kf_work=fft
```

The radix-4 patches reorder independent instructions in two straight-line
fragments. Cortex-M7 llvm-mca estimates 9.01 → 6.02 and 17.02 → 16.02 cycles
respectively for those fragments. The packed radix-2 trial can be replayed
with `kf_work+0xce2:94=candidates/kf_bfly2_fixed16.s`. Its single-butterfly
path executes 28 → 25 instructions and llvm-mca estimates 19.00 → 20.00 cycles.
QEMU matched the original on all 4,000 cases for each patched image across
FFT sizes 2 through 256, forward and inverse transforms, and input strides.
The two scheduled radix-4 regions were proved in the same image. The second radix-2 candidate below has its own in-place proof.

The [second radix-2 candidate](candidates/kf_bfly2_packed_disjoint.s)
reuses the loaded operands and removes an intermediate store. Its
single-butterfly estimate is 19.00 → 18.00 cycles. It assumes the two
complex outputs and twiddle-table entries occupy disjoint storage, as
in the FFT fixture. Replay it from `OUT/fft.elf` with
`kf_work+0xce2:94=candidates/kf_bfly2_packed_disjoint.s` and the same
`test_fft.c` command. All 4,000 cases matched. The patched SHA-256 is
`ec24476970802fd4aa72531d8ce254c935c634480e544177bce8d7cef2d8c135`.

#### Packed radix-2 region (proved)

```sh
r=0x8000cea:0x8000d48
nocompiler equiv prove "OUT/fft.elf:$r" "OUT/radix2.elf:$r" --in-place \
  --outs r1,r3,r4,r5,r6,r7,r8,r9,r10,r11,r14 \
  --cert certs/kf_bfly2_packed_disjoint.rel
```

With the disjointness and bounds in the certificate, the exact image above
was proved at L2 in 53.75 seconds with exit 0. The two unchanged continuations
overwrite the omitted scratch registers before reading them. The certificate
has no hand-written Lean lines. The instruction edit distance is 23.

#### Radix-4 regions (proved)

```sh
a=0x800020c:0x8000234
b=0x8000276:0x80002c4
nocompiler equiv prove OUT/fft.elf OUT/fft-radix4.elf --function "$a,$b" \
  --in-place --cert "$a=certs/kf_bfly4_204.rel,$b=certs/kf_bfly4_26e.rel"
```

The combined L2 result was `proved`, exit 0, in 11.23 seconds.
`RelCheck.deployed_equiv` binds the register and memory equivalence at
each region's fall-through to the image. `RelCheck.in_place` certifies
unchanged bytes and permissions outside the two regions and identical
entry and program headers. The continuation in each case overwrites
the condition flags before its next conditional instruction. The
certificates require zero hand-written Lean lines. The proved artifact
has SHA-256 `3c7b40db51424db69ebf855228ec5053c28adc3c298a4793defd0d67203664ae`.

## MaxAbs16 and FftAutoScale

`build.sh TFLM_DIR OUT maxabs` builds both functions with their original
dependency. In `MaxAbs16`, the packed path processes naturally aligned
halfword pairs using `ssub16`/`sel`. Unaligned buffers use the scalar path.
An `INT16_MIN` value switches to the original signed 16-bit comparison and
narrowing behavior from that pair onward. For aligned input without
`INT16_MIN`, llvm-mca estimates 21.00 cycles per four samples in the original
and 10.00 cycles per pair in the replacement. The estimates exclude
branches and model the original IT-controlled instructions as executing.
`FftAutoScale` replaces the call to `MostSignificantBit32` with inline `clz`
and retains the original scale for zero and full-scale input.

```sh
max=_ZN6tflite11tflm_signal8MaxAbs16EPKsi
scale=_ZN6tflite11tflm_signal12FftAutoScaleEPKsiPs
patch=../../cmsis-nn/cortex-m/scripts/patch_inplace.py
diff=../../cmsis-nn/cortex-m/scripts/diff_inplace.py
python3 "$patch" OUT/maxabs.elf OUT/maxabs-candidate.elf \
  "$max=candidates/max_abs16.s" "$scale+0x10:14=candidates/fft_auto_scale_clz.s"
python3 "$diff" OUT/maxabs.elf OUT/maxabs-candidate.elf test_scale.c "$max=maxabs" "$scale=scale"
```

All 4,000 QEMU comparisons matched per function. The patched SHA-256 is
`9f4c9f2dc04147035e9464ed9b9db91d37128f6116434935c0170bf9caaa9790`.
Proofs pending.

### FftAutoScale first load schedule (proved)

The schedule issues the halfword load before an independent address
calculation and keeps the original memory access order. The Cortex-M7
estimate for the six-instruction block is 5.00 → 4.00 cycles. The
region `[0x8000144, 0x8000154)` was proved at L2 in 4.84 seconds, exit 0.
The scale QEMU harness matched all 4,000 cases. The isolated SHA-256 is
`bf6af6c94c91d248d2c6f1a33836d9aae4c96cc5babd204ce9094c02618ee377`.

```sh
scale=_ZN6tflite11tflm_signal12FftAutoScaleEPKsiPs
python3 ../../cmsis-nn/cortex-m/scripts/patch_inplace.py OUT/maxabs.elf OUT/fft-scale-schedule.elf \
  "$scale+0x4c:16=candidates/fft_auto_scale_schedule.s"
r=0x8000144:0x8000154
nocompiler equiv prove "OUT/maxabs.elf:$r" "OUT/fft-scale-schedule.elf:$r" \
  --in-place --cert certs/fft_auto_scale_schedule.rel
```

### MaxAbs16 last sample load schedule (proved)

Issuing the fourth sample load before an independent compare reduces the
Cortex-M7 estimate from 4.00 to 3.00 cycles for the fragment. L2 proved
`[0x8000078, 0x8000086)` in 4.67 seconds, exit 0. All 4,000 QEMU
comparisons matched. The isolated SHA-256 is
`8f3a58f57aee53d067bbe5b1de2e9fade1e6834c28c97b7df7930bf3c53f426f`.

```sh
max=_ZN6tflite11tflm_signal8MaxAbs16EPKsi
python3 ../../cmsis-nn/cortex-m/scripts/patch_inplace.py OUT/maxabs.elf OUT/maxabs-last.elf \
  "$max+0x70:14=candidates/max_abs16_last_sample.s"
r=0x8000078:0x8000086
nocompiler equiv prove "OUT/maxabs.elf:$r" "OUT/maxabs-last.elf:$r" \
  --in-place --cert certs/max_abs16_last_sample.rel
```

### MaxAbs16 whole-function equivalence

The same 14-byte scheduling patch has a whole-function partial-equivalence
certificate, including the original entry, loop, scalar tail and return.
The certificate uses function-relative cutpoints, observes the integer
result and callee-saved registers, and has no added entry preconditions or
ignored stack zone. The relational checker handles the signed CMN
conditions with its ordinary arithmetic flag semantics.

After building the original and patched Thumb archives with
`../../build_thumb_archives.sh`, use their `max_abs.o` members:

```sh
llvm-ar p OUT_ARCHIVES/libtflm-signal.a max_abs.o > original.o
llvm-ar p OUT_ARCHIVES/libtflm-signal-patched.a max_abs.o > optimized.o
f=_ZN6tflite11tflm_signal8MaxAbs16EPKsi
ld.lld -Ttext=0x40000 -e "$f" original.o -o original.elf
ld.lld -Ttext=0x50000 -e "$f" optimized.o -o optimized.elf
nocompiler equiv cert relocate certs/max_abs16_whole.rel \
  --side L --by 0x40000 --out left.rel
nocompiler equiv cert relocate left.rel --side R --by 0x50000 --out linked.rel
nocompiler equiv prove "original.elf:$f" "optimized.elf:$f" \
  --cert linked.rel --keep proof
```

Verified locally on the original and patched object SHA-256 values
`345ec4e3705f95c9ff42fab136828e719b91f900f200f16d65d6cab3582ea8c3`
and `6196b4151d1688a9d5fbadbd993a9190d9ea5882ed112f921ebc5a566725ff2c`.
Both equal-address and independent-address linked comparisons proved
`RelCheck.partial_equiv` at function scope. These runs independently check the relocated certificate.

The same certificate now also establishes `RelCheck.placed_refinement` on
the two original object members, using the [original annotation](typed/max_abs_original.s)
and [candidate annotation](typed/max_abs_candidate.s). The signatures
admit nonnegative signed lengths, naturally aligned Q15 arrays and a
16-byte stack budget. The typed checker establishes termination and safety;
the placement theorem uses its permissions and permits independent
placements and compatible loaded memories. The distribution bundle was
independently regenerated and bound to archive, executable and shared
object pairs using the same proof. See the
[distribution instructions](../../distribution/README.md).

## Filterbank and PCAN

Build `filterbank.elf` with `build.sh TFLM_DIR OUT filterbank`.
The channel accumulator uses signed multiply-accumulate long for int16
weights and adds a high-word correction when bit 31 of an energy bin is set.
For lower energy input the Cortex-M7 estimate is 10.00 cycles per bin,
compared with 48.00 cycles per four bins in the original. The subtraction
patch specializes the loop for shifts below 32, then uses a separate loop
for shifts 32–63. For shifts below 32 the estimate is 26.00 cycles per
channel versus 51.00 per two channels. These llvm-mca estimates omit branches
and treat predicated instructions in each measured block as executing.
`FilterbankSqrt` uses one doubleword load and a padding NOP. `Log32`
inlines the leading-zero count for the documented nonzero input domain.
The accumulator expects disjoint configuration, input and output storage.

```sh
acc=_ZN6tflite11tflm_signal28FilterbankAccumulateChannelsEPKNS0_16FilterbankConfigEPKjPy
sub=_ZN6tflite11tflm_signal29FilterbankSpectralSubtractionEPKNS0_25SpectralSubtractionConfigEPKjPjS6_
sqrt=_ZN6tflite11tflm_signal14FilterbankSqrtEPKyiiPj
log=_ZN6tflite11tflm_signal5Log32Ejj
patch=../../cmsis-nn/cortex-m/scripts/patch_inplace.py
diff=../../cmsis-nn/cortex-m/scripts/diff_inplace.py
python3 "$patch" OUT/filterbank.elf OUT/filterbank-candidate.elf \
  "$acc=candidates/filterbank_accumulate.s" \
  "$sub=candidates/filterbank_spectral_subtraction.s" \
  "$sqrt+0x18:6=candidates/filterbank_sqrt_ldrd.s" \
  "$log+6:20=candidates/log32_clz.s"
python3 "$diff" OUT/filterbank.elf OUT/filterbank-candidate.elf test_filterbank.c \
  "$acc=acc" "$sub=spectral" "$sqrt=sqrt" "$log=log" --shared-rodata
```

All 4,000 QEMU comparisons matched per function, including signed weights,
full-range energy, both noise clamping modes and all spectral shifts 0–63.
The patched SHA-256 is
`aee7922f641342424a5bade1d7da2d2143a791b8bc5acf2c78c3b3568864a47f`.

### FilterbankSqrt load pair (proved)

The post-indexed `ldrd` trial combines the two scalar loads into one memory
instruction and retains a padding NOP. LLVM-MCA estimates approximately
three cycles for either block. The isolated load-pair replacement and its
certificate establish L2 equivalence in `[0x80004b8, 0x80004be)`, with
exit 0 after 4.25 seconds. The original input is a `uint64_t` buffer.
All 4,000 QEMU comparisons matched. The patched SHA-256 is
`2255719da32ccb0aeed79cad1377d7aad03e18a456143d3080d40d710b12405c`.

```sh
f=_ZN6tflite11tflm_signal14FilterbankSqrtEPKyiiPj
r=0x80004b8:0x80004be
python3 ../../cmsis-nn/cortex-m/scripts/patch_inplace.py OUT/filterbank.elf OUT/filterbank-ldrd.elf \
  "$f+0x18:6=candidates/filterbank_sqrt_ldrd.s"
nocompiler equiv prove "OUT/filterbank.elf:$r" "OUT/filterbank-ldrd.elf:$r" \
  --in-place --cert certs/filterbank_sqrt_ldrd.rel
```

For `ApplyPcanAutoGainControlFixed`, build with `build.sh TFLM_DIR OUT pcan`.
The inlined CLZ removes the call and the corresponding register saves in the
path for noise estimates greater than two.

```sh
pcan=_ZN6tflite11tflm_signal29ApplyPcanAutoGainControlFixedEPKsiPKjPji
python3 "$patch" OUT/pcan.elf OUT/pcan-candidate.elf "$pcan+0x6a:18=candidates/pcan_gain_clz.s"
python3 "$diff" OUT/pcan.elf OUT/pcan-candidate.elf test_pcan.c "$pcan=pcan"
```

All 4,000 QEMU comparisons matched across both lookup paths and every
shift from 0 to 63. The patched SHA-256 is
`ef44e7d09c0a08947c7b77637bfb05c4a689f97bfbeb9574d8d59698a42752f6`.
These proof results are pending.

### PCAN interpolation schedule (proved)

The PCAN interpolation schedule moves independent loads into arithmetic
gaps. Cortex-M7 llvm-mca estimates about 11 → 10 cycles. L2 proved
`[0x800010a, 0x800012e)` in 4.66 seconds, exit 0. All 4,000 QEMU
comparisons matched. The isolated patched SHA-256 is
`a4063dd9f79b4b9cadd5f12100ad9b053930236eaf3b0cf4b4bd2a64fdb11118`.

```sh
pcan=_ZN6tflite11tflm_signal29ApplyPcanAutoGainControlFixedEPKsiPKjPji
python3 ../../cmsis-nn/cortex-m/scripts/patch_inplace.py OUT/pcan.elf OUT/pcan-schedule.elf \
  "$pcan+0x92:36=candidates/pcan_interp_schedule.s"
r=0x800010a:0x800012e
nocompiler equiv prove "OUT/pcan.elf:$r" "OUT/pcan-schedule.elf:$r" \
  --in-place --cert certs/pcan_interp_schedule.rel
```

### Filterbank spectral multiply schedule (proved)

The schedule interleaves independent loads and the smoothing multiply.
The Cortex-M7 estimate for this block is about 9 → 8 cycles. The region
`[0x80002f8, 0x800032a)` was proved at L2 in 4.90 seconds, exit 0.
All 4,000 QEMU comparisons matched. The isolated patched SHA-256 is
`1824bd2d6f7ee2e118e8da09b3ac0ff849e475ec0e0405442807bd66b6a0e511`.

```sh
spectral=_ZN6tflite11tflm_signal29FilterbankSpectralSubtractionEPKNS0_25SpectralSubtractionConfigEPKjPjS6_
python3 ../../cmsis-nn/cortex-m/scripts/patch_inplace.py OUT/filterbank.elf OUT/spectral-schedule.elf \
  "$spectral+0x48:50=candidates/filterbank_spectral_schedule.s"
r=0x80002f8:0x800032a
nocompiler equiv prove "OUT/filterbank.elf:$r" "OUT/spectral-schedule.elf:$r" \
  --in-place --cert certs/filterbank_spectral_schedule.rel
```

### Log32 interpolation schedule (proved)

This schedule overlaps the two lookup-table loads with the independent
arithmetic that prepares the interpolation. The Cortex-M7 estimate for
the block is about 20 → 19 cycles. L2 proved `[0x8000506, 0x800054a)`
in 4.73 seconds, exit 0, with matching entry states and zero hand-written
Lean. The 4,000 QEMU comparisons matched, and the isolated SHA-256 is
`d3e3793aea77833132050a5740b0eee727e3b26431e279dd6216e1d364fb660e`.

```sh
log=_ZN6tflite11tflm_signal5Log32Ejj
python3 ../../cmsis-nn/cortex-m/scripts/patch_inplace.py OUT/filterbank.elf OUT/log32-schedule.elf \
  "$log+0x2e:68=candidates/log32_interp_schedule.s"
r=0x8000506:0x800054a
nocompiler equiv prove "OUT/filterbank.elf:$r" "OUT/log32-schedule.elf:$r" \
  --in-place --cert certs/log32_interp_schedule.rel
```

## Combined Cortex-M7 signal firmware (proved)

```sh
./build_proved.sh TFLM_DIR KISS_FFT_DIR OUT
./prove_all.sh OUT
```

This image combines the two radix-4 regions with the first window
sample's independent-load schedule. The window change lowers the
estimated block cost from 9.00 to 8.00 cycles per sample while keeping
the comparison supplying the unchanged loop branch. The combined L2
result was `proved`, exit 0, in 46.01 seconds. The regions were
`[0x80001a0, 0x80001bc)`, `[0x8000474, 0x800049c)`, and
`[0x80004de, 0x800052c)`. `RelCheck.deployed_equiv` establishes
register and memory equivalence at each region's fall-through.
`RelCheck.in_place` certifies unchanged bytes and permissions outside
their union and identical entry and program headers. These certificates
use zero hand-written Lean lines.

The FFT and signal QEMU harnesses also passed against this exact image.
Patched SHA-256
`4d99a17d03353a4b60eef5c5b26c122a8784a8283eb040d9a0f776b969d0193f`.

Run `./prove_all.sh OUT --radix2` to add the proved radix-2 replacement
to this same firmware. The four-region L2 result was `proved`, exit 0,
after 130.20 seconds. It adds the region `[0x8000f52, 0x8000fb0)`
with the previous radix-2 prerequisites and live outputs. The FFT and
signal QEMU comparisons matched for this exact image. The expanded
image's SHA-256 is
`fbb294950760752589562cac8ecb2ca4e3b0df194c06d21c23a45ec21ec6dee9`.

Run `./prove_all.sh OUT --radix2 --spectrum` to add the proved last-bin
spectrum patch. The five-region L2 result was `proved`, exit 0, in
81.75 seconds. Both QEMU harnesses matched for this image. Its SHA-256 is
`40093515c88ecb28607d309dae2ea32c7c3937ebfff34cd6c5767f6fbcd4a537`.

To include all six proved regions, build and replay the image with the
`Sqrt32` loop as well.

```sh
./build_proved.sh TFLM_DIR KISS_FFT_DIR OUT --sqrt
./prove_all.sh OUT --radix2 --spectrum --sqrt
```

The final L2 result was `proved`, exit 0, in 91.50 seconds. The
additional loop is `[0x8001370, 0x80013c4)` in this image. The FFT,
signal and square-root QEMU comparisons matched. The patched SHA-256 is
`6b8fac21d5bdaea17ff90a365e87a335eea5b146083873d09e40d496219d795f`.

The seven-region build also includes the proved FilterbankSqrt load
pair at `[0x8001468, 0x800146e)`. The L2 run reported `proved`, exit 0,
in 91.17 seconds. FFT, signal, square-root and filterbank QEMU comparisons
matched this exact image. The patched SHA-256 is
`c8eb9ca868f96e6bd9f325608cabf4a34002669a33574ebd9c3727c74d98e18f`.

```sh
./build_proved.sh TFLM_DIR KISS_FFT_DIR OUT --sqrt --filterbank-sqrt
./prove_all.sh OUT --radix2 --spectrum --sqrt --filterbank-sqrt
```

The eight-region build adds the `FftAutoScale` load schedule at
`[0x800186c, 0x800187c)`. L2 reported `proved`, exit 0, in 119.81
seconds. The five QEMU harnesses matched this exact image. The patched
SHA-256 is `ac36b979cad329cfecb222f3b176c9a5276c20a764949fe148df09e66065b961`.

```sh
./build_proved.sh TFLM_DIR KISS_FFT_DIR OUT --sqrt --filterbank-sqrt --scale
./prove_all.sh OUT --radix2 --spectrum --sqrt --filterbank-sqrt --scale
```

The nine-region build adds `Log32` table lookup and interpolation at
`[0x800193e, 0x8001982)`. L2 reported `proved`, exit 0, in 81.02
seconds. All six QEMU harnesses matched this exact image. The patched
SHA-256 is `6154524eaf200e3313cc1f14324ca32b3e263067236340148182e8438ead70d6`.

```sh
./build_proved.sh TFLM_DIR KISS_FFT_DIR OUT --sqrt --filterbank-sqrt --scale --log
./prove_all.sh OUT --radix2 --spectrum --sqrt --filterbank-sqrt --scale --log
```

The ten-region build adds the spectral multiply schedule. The L2 checker
reported `proved`, exit 0, in 87.92 seconds. All six QEMU harnesses matched.
The patched SHA-256 is
`612cc14ffa66bd88d2a023506f62b9428b3c0e8277bf38f4adc798bce1236620`.

```sh
./build_proved.sh TFLM_DIR KISS_FFT_DIR OUT --sqrt --filterbank-sqrt --scale --log --spectral
./prove_all.sh OUT --radix2 --spectrum --sqrt --filterbank-sqrt --scale --log --spectral
```

The twelve-region build adds the MaxAbs16 and PCAN schedules.
L2 reported `proved`, exit 0, in 99.31 seconds. All seven QEMU harnesses
matched this exact image. The patched SHA-256 is
`b06839c7b76ec84edac7c9bb103617405443906725a32925ce07e55fb9908090`.

```sh
./build_proved.sh TFLM_DIR KISS_FFT_DIR OUT --sqrt --filterbank-sqrt --scale --log --spectral --pcan
./prove_all.sh OUT --radix2 --spectrum --sqrt --filterbank-sqrt --scale --log --spectral --maxabs --pcan
```
