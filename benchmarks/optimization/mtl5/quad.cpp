// Fixed-depth C ABI entry points into MTL5's INT8 quad GEMM micro-kernel.
//
// mult_quad<int32_t>(A, B, C) on int8 operands runs gemm_blocked<int32_t, int8_t,
// int8_t, gemm_kernel::quad> (MTL5_NATIVE_FAST_GEMM): it packs A and B quad-interleaved
// (gemm_quad_pack.hpp) in blocks of kc values of k and, for every MR x NR tile of C,
// calls gemm_quad_microkernel<int32_t, int8_t, int8_t, MR, NR>(kp, Ap, Bp, C, ldc,
// alpha). With Highway's NEON target on an Armv8.2-A core with the dot product
// (-mcpu=cortex-a78ae) each quad multiply-accumulate is one SDOT.
//
// mtl5_quad_i8i32 is that micro-kernel with alpha = 1 (what mult_quad passes) and its
// own arguments: C(0..MR-1, 0..NR-1) += Ap x Bp over a panel depth kp (a multiple of
// four, at most kc), C row-major with leading dimension ldc (in elements). The packing
// and the loops over blocks and tiles stay in the caller (harness/prefill.cpp),
// unchanged between the original and optimized libraries. MR x NR = 8 x 8 and kc = 512
// on AArch64 (simd::default_blocking<int32_t>).
#include <cstddef>
#include <cstdint>

#include <mtl/detail/gemm_quad_microkernel.hpp>
#include <mtl/simd/blocking.hpp>

namespace {

constexpr auto bp = mtl::simd::default_blocking<std::int32_t>;
static_assert(bp.mr == 8 && bp.nr == 8, "the candidate is written for an 8 x 8 tile");

} // namespace

#define MTL5_EXPORT extern "C" __attribute__((visibility("default"), noinline))

// C(8 x 8) += A(8 x kp) B(kp x 8), int8 -> int32 (exact, mod 2^32), quad-packed panels.
MTL5_EXPORT void mtl5_quad_i8i32(std::size_t kp, const std::int8_t* a, const std::int8_t* b, std::int32_t* c,
                                 std::size_t ldc) {
    mtl::detail::gemm_quad_microkernel<std::int32_t, std::int8_t, std::int8_t, bp.mr, bp.nr>(kp, a, b, c, ldc, 1);
}
