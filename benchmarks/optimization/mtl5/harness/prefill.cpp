// INT8 GEMMs of transformer shapes: MTL5's paths and the quad micro-kernel libraries.
//
//   prefill DIR ROUNDS MxKxN...
//
// C (M x N, int32) = A (M x K, int8) B (K x N, int8), all row-major: A holds M tokens
// of width K, B a weight matrix. DIR holds quad.so (the original quad micro-kernel,
// quad.cpp) and mtl5_quad_i8i32.so (the micro-kernel replaced, prove.sh). DIR "-" runs
// MTL5's own paths only.
//
//   mtl5-generic   mult_acc_panel_rows<int32_t>: what mult<int32_t> runs without the
//                  native fast GEMM (8-column panels, one k per multiply-add)
//   mtl5-blocked   mult<int32_t> with MTL5_NATIVE_FAST_GEMM and Highway: gemm_blocked,
//                  int8 widened on load
//   mtl5-quad      mult_quad<int32_t>: gemm_blocked with the SDOT quad micro-kernel,
//                  kc = 512
//   mtl5-gemv      M = 1 only: mult<int32_t>(W, x, y) with W = B transposed (N x K),
//                  the matrix x vector product a decode step runs
//   quad-original  MTL5's serial quad nest (gemm_blocked's jc -> pc -> ic -> jr -> ir
//                  loops with its kc and mc, pack_A_quad / pack_B_quad, edge tiles through
//                  a zeroed 8 x 8 tile) around quad.so's mtl5_quad_i8i32: what mtl5-quad
//                  runs, with the micro-kernel called through the library
//   quad-optimized the same nest around the patched library
//
// Every path must give the same C bit for bit (int32 sums wrap modulo 2^32 in every
// path), which is checked. Single thread.
//
// With MTL5_BENCH_ONLY=PATH and MTL5_BENCH_SHAPE=MxKxN, only that path of that shape
// runs, once, between two calls of mtl5_bench_mark (the region mca.py traces).
#include <dlfcn.h>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

#include <mtl/detail/gemm_quad_pack.hpp>
#include <mtl/mat/dense2D.hpp>
#include <mtl/operation/mult.hpp>
#include <mtl/vec/dense_vector.hpp>

extern "C" __attribute__((noinline, used)) void mtl5_bench_mark(int phase) {
    asm volatile("" : : "r"(phase) : "memory");
}

namespace {

using kernel = void (*)(std::size_t, const std::int8_t*, const std::int8_t*, std::int32_t*, std::size_t);

constexpr auto bp = mtl::simd::default_blocking<std::int32_t>;
constexpr std::size_t MR = bp.mr, NR = bp.nr, KC = bp.kc, MC = bp.mc;

template <typename F>
double best_of(int rounds, F&& f) {
    double best = 1e30;
    for (int i = 0; i < rounds; ++i) {
        auto t = std::chrono::steady_clock::now();
        f();
        best = std::min(best, std::chrono::duration<double>(std::chrono::steady_clock::now() - t).count());
    }
    return best;
}

// gemm_blocked's serial quad nest (alpha = 1, beta = 0, NC >= N, MC_eff = MC) with the
// micro-kernel f.
void quad_nest(kernel f, std::size_t M, std::size_t K, std::size_t N, const std::int8_t* A, const std::int8_t* B,
               std::int32_t* C, std::vector<std::int8_t>& Ac, std::vector<std::int8_t>& Bc) {
    std::fill(C, C + M * N, 0);
    const std::size_t npanels = (N + NR - 1) / NR;
    for (std::size_t pc = 0; pc < K; pc += KC) {
        const std::size_t kci = std::min(KC, K - pc);
        const std::size_t KP = mtl::detail::quad_depth(kci);
        mtl::detail::pack_B_quad<std::int8_t, NR>(B + pc * N, static_cast<std::ptrdiff_t>(N), 1, kci, N, Bc.data());
        for (std::size_t ic = 0; ic < M; ic += MC) {
            const std::size_t mci = std::min(MC, M - ic);
            mtl::detail::pack_A_quad<std::int8_t, MR>(A + ic * K + pc, static_cast<std::ptrdiff_t>(K), 1, mci, kci,
                                                      Ac.data());
            for (std::size_t jr = 0; jr < npanels; ++jr) {
                const std::size_t nr_eff = std::min(NR, N - jr * NR);
                for (std::size_t ir = 0; ir * MR < mci; ++ir) {
                    const std::size_t mr_eff = std::min(MR, mci - ir * MR);
                    const std::int8_t* Ap = Ac.data() + ir * MR * KP;
                    const std::int8_t* Bp = Bc.data() + jr * NR * KP;
                    std::int32_t* Cb = C + (ic + ir * MR) * N + jr * NR;
                    if (mr_eff == MR && nr_eff == NR) {
                        f(KP, Ap, Bp, Cb, N);
                    } else {
                        std::int32_t tile[MR * NR] = {};
                        for (std::size_t i = 0; i < mr_eff; ++i)
                            for (std::size_t j = 0; j < nr_eff; ++j) tile[i * NR + j] = Cb[i * N + j];
                        f(KP, Ap, Bp, tile, NR);
                        for (std::size_t i = 0; i < mr_eff; ++i)
                            for (std::size_t j = 0; j < nr_eff; ++j) Cb[i * N + j] = tile[i * NR + j];
                    }
                }
            }
        }
    }
}

bool parse(const char* s, std::size_t& M, std::size_t& K, std::size_t& N) {
    unsigned long m, k, n;
    if (std::sscanf(s, "%lux%lux%lu", &m, &k, &n) != 3 || m == 0 || k == 0 || n == 0) return false;
    M = m, K = k, N = n;
    return true;
}

void run(const std::string& dir, const char* shape, int rounds) {
    std::size_t M, K, N;
    if (!parse(shape, M, K, N)) {
        std::fprintf(stderr, "%s: not MxKxN\n", shape);
        std::exit(2);
    }
    const char* only = std::getenv("MTL5_BENCH_ONLY");
    const char* only_shape = std::getenv("MTL5_BENCH_SHAPE");
    if (only && (!only_shape || std::strcmp(only_shape, shape) != 0)) return;
    const std::string symbol = "mtl5_quad_i8i32";
    kernel f[2] = {nullptr, nullptr};
    const std::string path[2] = {dir + "/quad.so", dir + "/" + symbol + ".so"};
    for (int i = 0; i < 2 && dir != "-"; ++i)
        if (void* lib = dlopen(path[i].c_str(), RTLD_NOW | RTLD_LOCAL))
            f[i] = reinterpret_cast<kernel>(dlsym(lib, symbol.c_str()));
        else
            std::fprintf(stderr, "%s\n", dlerror());

    // splitmix64, eight bytes per step: the fill runs under QEMU's log before every trace.
    std::uint64_t state = 42, bits = 0;
    int left = 0;
    auto byte = [&] {
        if (left == 0) {
            std::uint64_t z = (state += 0x9e3779b97f4a7c15u);
            z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
            z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
            bits = z ^ (z >> 31), left = 8;
        }
        auto v = static_cast<std::int8_t>(bits);
        bits >>= 8, --left;
        return v;
    };
    // Wt (B transposed, for the GEMV path) only when M = 1.
    mtl::mat::dense2D<std::int8_t> A(M, K), B(K, N), Wt(M == 1 ? N : 1, M == 1 ? K : 1);
    for (std::size_t i = 0; i < M; ++i)
        for (std::size_t k = 0; k < K; ++k) A(i, k) = byte();
    for (std::size_t k = 0; k < K; ++k)
        for (std::size_t j = 0; j < N; ++j) B(k, j) = byte();
    if (M == 1)
        for (std::size_t k = 0; k < K; ++k)
            for (std::size_t j = 0; j < N; ++j) Wt(j, k) = B(k, j);
    mtl::vec::dense_vector<std::int8_t> x(K);
    for (std::size_t k = 0; k < K; ++k) x(k) = A(0, k);
    mtl::vec::dense_vector<std::int32_t> y(N);
    std::vector<mtl::mat::dense2D<std::int32_t>> C(6, mtl::mat::dense2D<std::int32_t>(M, N));
    std::vector<std::int8_t> Ac(mtl::detail::packed_A_quad_size(MC, std::min(KC, K), MR)),
        Bc(mtl::detail::packed_B_quad_size(std::min(KC, K), N, NR));

    const char* names[6] = {"mtl5-generic", "mtl5-blocked", "mtl5-quad", "mtl5-gemv", "quad-original", "quad-optimized"};
    auto wanted = [&](int i) {
        if (i == 3 && M != 1) return false;
        if (i >= 4 && !f[i - 4]) return false;
        return !only || std::strcmp(only, names[i]) == 0;
    };
    if (only) {
        rounds = 1;
        std::printf("%p\n", reinterpret_cast<void*>(&mtl5_bench_mark));
        std::fflush(stdout);
        mtl5_bench_mark(0);
    }
    double t[6] = {0, 0, 0, 0, 0, 0};
    for (int rep = 0; rep < (only ? 1 : 2); ++rep) {
        auto keep = [&](int i, double v) { t[i] = rep == 0 ? v : std::min(t[i], v); };
        if (wanted(0)) keep(0, best_of(rounds, [&] { mtl::detail::mult_acc_panel_rows<std::int32_t>(A, B, C[0], 0, M); }));
        if (wanted(1)) keep(1, best_of(rounds, [&] { mtl::mult<std::int32_t>(A, B, C[1]); }));
        if (wanted(2)) keep(2, best_of(rounds, [&] { mtl::mult_quad<std::int32_t>(A, B, C[2]); }));
        if (wanted(3)) keep(3, best_of(rounds, [&] { mtl::mult<std::int32_t>(Wt, x, y); }));
        for (int i = 0; i < 2; ++i)
            if (wanted(4 + i))
                keep(4 + i, best_of(rounds, [&] { quad_nest(f[i], M, K, N, A.data(), B.data(), C[4 + i].data(), Ac, Bc); }));
    }
    if (only) {
        mtl5_bench_mark(1);
        return;
    }
    if (wanted(3))
        for (std::size_t j = 0; j < N; ++j) C[3](0, j) = y(j);
    // The reference: the first path that ran.
    int ref = -1;
    for (int i = 0; i < 6 && ref < 0; ++i)
        if (t[i] > 0) ref = i;
    const double ops = 2.0 * M * N * K;
    for (int i = 0; i < 6; ++i) {
        if (t[i] == 0) continue;
        bool same = std::memcmp(C[i].data(), C[ref].data(), sizeof(std::int32_t) * M * N) == 0;
        std::printf("prefill %s %-14s %12.1f us %8.3f GOP/s %s\n", shape, names[i], 1e6 * t[i],
                    ops / t[i] * 1e-9, same ? (std::string("bit-identical to ") + names[ref]).c_str() : "DIFFERS");
        if (!same) std::exit(1);
    }
}

} // namespace

int main(int argc, char** argv) {
    if (argc < 4) {
        std::fprintf(stderr, "usage: %s DIR ROUNDS MxKxN...\n", argv[0]);
        return 2;
    }
    for (int i = 3; i < argc; ++i) run(argv[1], argv[i], std::atoi(argv[2]));
    return 0;
}
