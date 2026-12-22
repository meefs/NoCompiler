# TFLite Micro RV64 requantization

Two scalar INT8-inference kernels from TFLite Micro, compiled for
`RV64IM_Zba_Zbb` with Clang 15.0.7 at `-O3`, and rewritten in assembly
by gpt-6.2-sol. The [requantization](requant.c) and [rounding](rdpot.c)
extractions use TFLite Micro commit
[`57bd10c`](https://github.com/tensorflow/tflite-micro/tree/57bd10c0305c00b8d2a7df3d6c84bb6bf5fd5703).

## Modeled cycles per call

| Kernel and variant | Static instructions | SiFive U74 | SiFive P670 | SpacemiT X60 | XiangShan Nanhu |
| --- | ---: | ---: | ---: | ---: | ---: |
| MultiplyByQuantizedMultiplier, [Clang `-O3`](requant_O3.s) | 34 | 20.04–22.04 | 12.31–12.93 | 23.02–24.51 | 13.04 |
| [Scheduled](requant_sched.s) | 33 | 20.03 | 12.08–12.15 | 24.02–25.01 | 13.04 |
| [Branchless](requant_branchless.s) | 19 | **11.03** | **8.04** | 16.51 | **9.04** |
| [Branchless, X60 schedule](requant_branchless_x60.s) | 19 | 13.03 | **8.04** | **15.51** | **9.04** |
| RoundingDivideByPOT, [Clang `-O3`](rdpot_O3.s) | 12 | 7.04 | 5.05 | 7.01 | 5.05 |
| [Widened numerator](rdpot_widened.s) | 8 | **5.03** | **4.04** | 6.01 | **4.04** |
| [Rotate](rdpot_rotate.s) | 7 | 5.04 | 5.03 | **5.01** | 5.03 |

The multiply rows show nonsaturating paths. On the saturating path, Clang's
early return costs 6.33–6.57 cycles on P670 and 5.07–5.40 on Nanhu, below
the respective branchless costs of 8.04 and 9.04. LLVM 23.1.6 `llvm-mca`
replays each instruction path 100 times and reports total cycles divided by
100. These estimates cover one function call and exclude branch prediction.

From the repository root, run the [measurement driver](../../optimization/tflm/measure.py)
with LLVM 23.1.6 on your path or pass its location explicitly:

```sh
python3 benchmarks/optimization/tflm/measure.py --llvm-mca /path/to/llvm-mca
```

## Replay the equivalence proofs

With NoCompiler, Lean, Clang and LLD available, run from this directory:

```bash
set -e
rq=MultiplyByQuantizedMultiplier
for file in requant_sched.s requant_branchless.s requant_branchless_x60.s; do
  nocompiler equiv prove "requant_O3.s:$rq" "$file:$rq" \
    --bv --prove --outs a0 --sext a0,a1,a2 --range a2:-31:31
done

rd=rounding_divide_by_pot
for file in rdpot_widened.s rdpot_rotate.s; do
  nocompiler equiv prove "rdpot_O3.s:$rd" "$file:$rd" \
    --bv --prove --outs a0 --sext a0,a1 --range a1:0:31
done
```

The default native bit-vector route proves partial equivalence of the linked
machine-code functions under the supplied entry facts. The observations include the
return value in `a0`, return control flow and memory. The
[multiply contract](requant.contract.md) and [division contract](rdpot.contract.md)
give the source-domain and ABI details. Pass `--keep DIR` to retain the
generated Lean theorem and the linked images for a run.

## RoundingHalfSum

[`RoundingHalfSum<int32_t>`](rhs.c) from the same `fixedpoint.h` averages two
values with ties rounded away from zero. TFLite Micro uses it in the
Newton-Raphson division helpers behind the fixed-point `tanh` and `logistic`.
It was compiled with Clang 21.1.8 at `-O3` for `RV64IM_Zba_Zbb`
and rewritten in assembly by an AI agent in Cursor.

| Variant | Static instructions | SiFive U74 | SiFive P670 | SpacemiT X60 | XiangShan Nanhu |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Clang `-O3`](rhs_O3.s) | 8 | 7.04 | 7.03 | 7.01 | 7.03 |
| [Parallel odd-bit correction](rhs_ai.s) | 7 | **4.04** | **4.03** | **4.01** | **4.03** |

These cycles come from LLVM 21 `llvm-mca` with 100 iterations, not from the
LLVM 23.1.6 driver above. Clang's code adds the sign and then corrects the
shift rounding, so all seven instructions form one dependence chain. The
rewrite shifts the sum right by one and adds one only when the sum is
nonnegative and odd. After the add, `andi` and `srai 63` are independent,
and `andn` combines them, so the critical path drops from seven to four.
The [contract](rhs.contract.md) gives the source domain and ABI details.

From this directory:

```bash
rhs=RoundingHalfSum
nocompiler equiv prove "rhs_O3.s:$rhs" "rhs_ai.s:$rhs" --bv --prove --outs a0 --sext a0,a1
```

The checker accepts the rewrite. [`rhs_bad.s`](rhs_bad.s) drops the `andn`, so
odd negative sums round toward zero, and the checker rejects it.
