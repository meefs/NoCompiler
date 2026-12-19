# AArch64 floating-point rewrites of Rust crates

The baselines are Cargo release builds of public crates with full LTO. Each
`cdylib` exports fixed-size, non-inlined C ABI wrappers. The wrappers call the
pinned crate APIs directly. [patch.sh](patch.sh) assembles replacements and
[patch.py](patch.py) writes their machine code into the corresponding exported
function in the linked ELF. References, return types, addresses, and symbol
slots are preserved. The original and patched sizes are identical because
the patch fills unused bytes with unreachable NOPs. Instruction counts cover
the executed straight-line path through return, including the branch over
padding to the preserved matrix epilogue.

- [glam 0.30.10](glam) uses two-lane f64 FMLA for the matrix kernels. The
  four-lane variant narrows the inputs with FCVTN/FCVTN2, computes with f32
  FMLA, and widens the results with FCVTL/FCVTL2. Matrices use column-major
  layout. There are also fused quaternion products and the lerp rewrite
  `a + t*(b - a)`.
- [statrs 0.18.0](statrs) uses seven of the 16 coefficients (56.25% fewer)
  and six fused Horner steps. LLVM unrolls all 15 steps in the original.
  At `|x| ≤ 1/8` and `|aᵢ| ≤ 1`, the omitted real tail is bounded by
  `(1/8)^7 / (1 - 1/8)`. The proof additionally accounts for rounding in
  both functions.
- [nalgebra 0.35.0](nalgebra) uses two independent vector accumulators for
  the length-20 dot and reuses the glam matrix schedules. In the tested
  build LLVM emitted the same matrix function bodies for both crates.
- [num-complex 0.4.6](num-complex) contracts the two components of the
  complex product and shares one reciprocal of the squared norm between
  the two components of the complex quotient, replacing two FDIVs with one
  FDIV and two FMULs.
- [ndarray 0.17.2](ndarray) calls `ArrayView1::dot` and `ArrayView1::sum`
  on contiguous slices. Their crate implementations use the eight-way
  `unrolled_dot` and `unrolled_fold`. The length-8 dot uses fused vector
  accumulators and the length-16 sum groups terms into four vector lanes.

## Contracts and scope

Every numeric input is finite with magnitude at most 1. The additional input
restrictions are `x ∈ [-1/8, 1/8]` for statrs, `t ∈ [0, 1]` for lerp, and
the denominator's real and imaginary components in `[1/2, 1]` and
`[-1/4, 1/4]`, respectively, for complex division. These ranges let the
checker establish a strictly positive lower bound on the squared norm.

For the matrix products the compiled originals spill 16 bytes. The
preconditions exclude address wraparound and require each of the three buffers
to be disjoint from the spill, allowing buffers below or above the entry
stack pointer. The patches retain the corresponding stack writes and the original prologue and epilogue offsets used by the
unwind metadata. Rust callers also need valid references in the API's
stated layout and must uphold Rust's aliasing rules. The ndarray dot loads
two signed zeros from a constant pool in the original. The script checks
the linked bytes of both DSOs in a read-only segment before declaring the
corresponding zero-valued inputs in the proof. The theorem assumes the
loader populated those bytes.

Each successful `equiv prove --approx` run establishes a function-level
partial equivalence theorem for finished runs in the AArch64 model. Each
declared output component has its own absolute error guarantee. Memory
outside those output bytes agrees. Termination, memory safety, full ABI or
FPSR equality, and whole-program guarantees are outside the theorem scope. The
FP model uses its standard round-to-nearest, ties-to-even semantics. See
[the equivalence specification](../../../docs/specification/equivalence.md)
and [the trusted base](../../../docs/trust.md).

## Results

Each bound in the table is a tolerance accepted by Lean. The prover was
rerun at these decimal values after rounding up its inferred bounds.
Times are end-to-end proof runs in default native mode, which also trusts
Lean's native evaluation. A kernel-only run also passed for the glam f32
matrix-vector product. The glam matrix-matrix kernel-only runs reached the
8 GiB memory limit in the final proof stage.

The last column is QEMU user-mode wall time on x86-64. AArch64 hardware
timings are pending. The f32 matrix-vector variant and the reciprocal
rewrite illustrate cases where this QEMU run showed higher call time.

| Crate | Function | Instructions | DSO bytes, each | Proved max abs. error | Proof (s) | QEMU max abs. error | QEMU ns/call, original → patched |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| glam | `mat4` (f64) | 75 → 48 | 344,352 | 2.34e-15 | 11.8 | 8.88e-16 | 824.3 → 659.9 |
| glam | `mat4` (f32) | 75 → 56 | 344,352 | 1.08e-6 | 11.5 | 2.78e-07 | 814.1 → 717.6 |
| glam | `matvec` (f64) | 23 → 15 | 344,352 | 2.34e-15 | 5.4 | 4.44e-16 | 222.5 → 188.0 |
| glam | `matvec` (f32) | 23 → 23 | 344,352 | 1.08e-6 | 5.4 | 2.32e-07 | 222.3 → 297.7 |
| statrs | `poly16` | 39 → 11 | 343,544 | 5.45e-7 | 4.7 | 5.45e-07 | 160.4 → 81.1 |
| glam | `quat` | 30 → 25 | 344,352 | 2.34e-15 | 3.0 | 4.44e-16 | 278.1 → 234.2 |
| glam | `lerp` | 12 → 8 | 344,352 | 1.12e-15 | 3.2 | 1.11e-16 | 117.5 → 96.9 |
| nalgebra | `dot20` | 59 → 23 | 344,080 | 2.91e-14 | 12.7 | 1.78e-15 | 297.8 → 242.4 |
| nalgebra | `mat4` (f64) | 75 → 48 | 344,080 | 2.34e-15 | 11.8 | 8.88e-16 | 810.3 → 657.6 |
| nalgebra | `mat4` (f32) | 75 → 56 | 344,080 | 1.08e-6 | 11.4 | 2.78e-07 | 811.3 → 716.4 |
| num-complex | `complex_mul` | 10 → 9 | 343,632 | 5.56e-16 | 2.8 | 2.22e-16 | 85.6 → 57.2 |
| num-complex | `complex_div` | 15 → 15 | 343,632 | 3.85e-15 | 2.5 | 6.66e-16 | 73.5 → 74.4 |
| ndarray | `dot8` | 30 → 11 | 343,776 | 7.11e-15 | 4.7 | 8.88e-16 | 216.8 → 119.8 |
| ndarray | `sum16` | 29 → 14 | 343,776 | 1.60e-14 | 4.2 | 1.78e-15 | 146.7 → 126.0 |

## Animations

Five of the proved rewrites, the original and the patched function side by
side ([gifs.sh](gifs.sh), after `build.sh` and `patch.sh`; the patch's
unreachable NOP padding is left out):

| statrs `poly16` | ndarray `dot8` |
| --- | --- |
| ![statrs poly16](gif/statrs-poly16.gif) | ![ndarray dot8](gif/ndarray-dot8.gif) |
| nalgebra `dot20` | glam `mat4` (f64) |
| ![nalgebra dot20](gif/nalgebra-dot20.gif) | ![glam mat4 f64](gif/glam-mat4-f64.gif) |
| num-complex `complex_mul` | |
| ![num-complex complex_mul](gif/num-complex-mul.gif) | |

## Reproduce

From the repository root, build NoCompiler and the Lean modules. The
measurement below used rustc 1.100.0, Lean 4.35.0, Clang/LLD 15 and QEMU 11
on x86-64 AMD EPYC 9R14. Install the Rust `aarch64-unknown-linux-gnu`
target and put `clang`, `llvm-nm`, `llvm-objdump`, `llvm-objcopy`,
`llvm-readelf`, Python 3 and `qemu-aarch64-static` on PATH.

```sh
export WORK="$HOME/work/nc-rust-fp"
export CARGO_TARGET_DIR="$WORK/nc-target"
cargo build --release --locked -p nocompiler-cli --bin nocompiler
export NOCOMPILER="$CARGO_TARGET_DIR/release/nocompiler"
(cd lean && lake build NoCompiler Tests.ISA.AArch64.FpConvert)
cd benchmarks/optimization/rust-crates
source ./cross-env.sh
./build.sh
./patch.sh
./prove-all.sh
./check-negative.sh
ROUNDS=16 ./measure.sh
```

`cross-env.sh` fetches the checksum-pinned Debian AArch64 sysroot. To build
and measure natively on AArch64 Linux, omit that script, use a native C
compiler (`CC=cc`) and leave `RUNNER` unset. The harness runs 4,096
boundary-pattern and 12,288 seeded random cases against both DSOs before
timing. Its reported nanoseconds per call include dispatch and summing a
checksum. Set `ROUNDS=0` for difference tests only. Each measurement
variant can also be run individually with
`$WORK/measure ORIGINAL PATCHED SYMBOL EPS ROUNDS`.

The proof scripts keep the Lean source, tool reports and exit codes under
`WORK`. `prove.sh CRATE VARIANT SYMBOL` accepts `EPS` and forwards trailing
options such as `--kernel-only` to the prover. `--approx-bound` reports an
inferred bound. The generated theorem is checked at the tolerance passed by
the script.
