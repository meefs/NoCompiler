# Scalar int32 contract

`int32_t RoundingHalfSum(int32_t a, int32_t b)` accepts every `a` and `b`
in [−2³¹, 2³¹ − 1]. The sum is formed in `int64_t`, so it cannot overflow.

The result is `(a + b) / 2` rounded to nearest, with exact ties rounded away
from zero. Adding the sign (+1 or −1) before the truncating division gives
this rounding. The result lies between `a` and `b`, so it fits in `int32_t`,
and the kernel performs no saturation.

For RV64 LP64 calls, both arguments arrive sign-extended to XLEN in `a0`
and `a1`. The result is sign-extended to XLEN in `a0`. The source contract
and the equivalence checker’s actual assumptions are recorded separately (see
[README.md](README.md)).
