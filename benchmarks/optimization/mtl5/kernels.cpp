// Fixed-shape C ABI entry points into MTL5's mixed-precision mult<Accumulator>.
//
// mult<Acc>(A, B, C) on dense host matrices with an explicit accumulator runs
// mult_generic_par -> mult_acc_panel_rows (#587): B is packed 8 columns at a
// time into a k-major panel of the operands' common type, and each row of C is
// computed by mult_acc_panel_row<8, 8, Acc, AT>. The row functions below are
// that kernel at a fixed K: one row of A against one packed panel, eight
// results. The packing and the loops over rows and panels stay in the caller
// (harness/measure.c), unchanged between the original and optimized libraries.
// The GEMV is mult_generic_rows<Acc>, the mat*vec body of mult<Acc>(A, x, y).
#include <cstddef>
#include <cstdint>

#include <mtl/mat/dense2D.hpp>
#include <mtl/operation/mult.hpp>
#include <mtl/vec/dense_vector.hpp>

namespace {

template <typename Acc, typename V, std::size_t K>
inline void panel_row(const V* a, const V* panel, Acc* c) {
    using AT = mtl::math::accumulator_traits<Acc, V>;
    mtl::mat::dense2D<V> A(1, K, const_cast<V*>(a));
    mtl::mat::dense2D<Acc> C(1, 8, c);
    mtl::detail::mult_acc_panel_row<8, 8, Acc, AT>(A, C, 0, 0, K, panel);
}

template <typename Acc, typename V, std::size_t M, std::size_t N>
inline void gemv(const V* a, const V* x, Acc* y) {
    mtl::mat::dense2D<V> A(M, N, const_cast<V*>(a));
    mtl::vec::dense_vector<V> X(N, const_cast<V*>(x));
    mtl::vec::dense_vector<Acc> Y(M, y);
    mtl::detail::mult_generic<Acc>(A, X, Y);
}

} // namespace

#define MTL5_EXPORT extern "C" __attribute__((visibility("default"), noinline))

// int8 x int8 -> int32 (exact, mod 2^32): C(0, 0..7) = A(0, 0..K-1) x panel.
MTL5_EXPORT void mtl5_row_i8i32_k64(const std::int8_t* a, const std::int8_t* p, std::int32_t* c) {
    panel_row<std::int32_t, std::int8_t, 64>(a, p, c);
}
MTL5_EXPORT void mtl5_row_i8i32_k256(const std::int8_t* a, const std::int8_t* p, std::int32_t* c) {
    panel_row<std::int32_t, std::int8_t, 256>(a, p, c);
}
// float x float -> double (mult<double> on float operands).
MTL5_EXPORT void mtl5_row_f32f64_k64(const float* a, const float* p, double* c) {
    panel_row<double, float, 64>(a, p, c);
}
// GEMV: y(8) = A(8 x 64) x(64), int8 -> int32.
MTL5_EXPORT void mtl5_gemv_i8i32_8x64(const std::int8_t* a, const std::int8_t* x, std::int32_t* y) {
    gemv<std::int32_t, std::int8_t, 8, 64>(a, x, y);
}
