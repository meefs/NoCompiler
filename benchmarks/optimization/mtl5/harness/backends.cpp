// MTL5's own GEMM paths and the kernel libraries on the same matrices.
//
//   backends DIR ROUNDS N...
//
// DIR holds original.so and, per kernel, SYMBOL.so: the library with that kernel
// replaced (prove.sh). DIR "-" runs MTL5's paths only (a host without the AArch64
// libraries).
//
// For C (N x N) = A (N x K) B (K x N), row-major, it times
//   mtl5-generic   mult_acc_panel_rows<Acc>: what mult<Acc> runs without the native
//                  fast GEMM (the code the row kernels are taken from)
//   mtl5-blocked   mult<Acc> with MTL5_NATIVE_FAST_GEMM and Highway: gemm_blocked,
//                  narrow operands widened on load (#176, #468)
//   mtl5-quad      mult_quad<int32_t> (int8 only): the SDOT/VNNI quad kernel (#451)
//   original       the panel loop of mult_acc_panel_rows around original.so's row kernel
//   optimized      the same loop around SYMBOL.so's row kernel
// and checks that every path gives the same C (bit for bit; float -> double
// blocked results, whose summation order differs, are reported as a maximum
// difference). Single thread (MTL5_NUM_THREADS unset).
//
// With MTL5_BENCH_ONLY=NAME (one of the names above) and MTL5_BENCH_KERNEL=SYMBOL
// only that path runs, once, for that kernel's shape, between two calls of
// mtl5_bench_mark: the run whose executed instructions mca.py --gemm traces.
#include <dlfcn.h>

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <vector>

#include <mtl/mat/dense2D.hpp>
#include <mtl/operation/mult.hpp>

extern "C" __attribute__((noinline, used)) void mtl5_bench_mark(int phase) {
    asm volatile("" : : "r"(phase) : "memory");
}

namespace {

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

template <typename Acc, typename V>
void run(const std::string& dir, const char* symbol, std::size_t K, int rounds, std::size_t n) {
    using kernel = void (*)(const V*, const V*, Acc*);
    kernel f[2] = {nullptr, nullptr};
    const std::string path[2] = {dir + "/original.so", dir + "/" + symbol + ".so"};
    for (int i = 0; i < 2 && dir != "-"; ++i)
        if (void* lib = dlopen(path[i].c_str(), RTLD_NOW | RTLD_LOCAL))
            f[i] = reinterpret_cast<kernel>(dlsym(lib, symbol));
        else
            std::fprintf(stderr, "%s\n", dlerror());
    std::mt19937 rng(42);
    mtl::mat::dense2D<V> A(n, K), B(K, n);
    for (std::size_t i = 0; i < n; ++i)
        for (std::size_t k = 0; k < K; ++k) {
            if constexpr (std::is_integral_v<V>)
                A(i, k) = static_cast<V>(rng()), B(k, i) = static_cast<V>(rng());
            else
                A(i, k) = std::ldexp(static_cast<V>(rng() % 2000001) - 1000000, -20),
                B(k, i) = std::ldexp(static_cast<V>(rng() % 2000001) - 1000000, -20);
        }
    std::vector<mtl::mat::dense2D<Acc>> C(5, mtl::mat::dense2D<Acc>(n, n));
    std::vector<V> panel(8 * K);
    auto lib_gemm = [&](kernel k, mtl::mat::dense2D<Acc>& c) {
        for (std::size_t j0 = 0; j0 < n; j0 += 8) {
            for (std::size_t kk = 0; kk < K; ++kk)
                for (std::size_t jj = 0; jj < 8; ++jj) panel[kk * 8 + jj] = B(kk, j0 + jj);
            for (std::size_t r = 0; r < n; ++r) k(&A(r, 0), panel.data(), &c(r, j0));
        }
    };
    const char* names[5] = {"mtl5-generic", "mtl5-blocked", "mtl5-quad", "original", "optimized"};
    const char* only = std::getenv("MTL5_BENCH_ONLY");
    const char* only_kernel = std::getenv("MTL5_BENCH_KERNEL");
    if (only && (!only_kernel || std::strcmp(only_kernel, symbol) != 0)) return;
    auto wanted = [&](int i) { return !only || std::strcmp(only, names[i]) == 0; };
    if (only) {
        rounds = 1;
        std::printf("%p\n", reinterpret_cast<void*>(&mtl5_bench_mark));
        std::fflush(stdout);
        mtl5_bench_mark(0);
    }
    double t[5] = {0, 0, 0, 0, 0};
    for (int rep = 0; rep < (only ? 1 : 2); ++rep) {
        auto keep = [&](int i, double x) { t[i] = rep == 0 ? x : std::min(t[i], x); };
        if (wanted(0)) keep(0, best_of(rounds, [&] { mtl::detail::mult_acc_panel_rows<Acc>(A, B, C[0], 0, n); }));
        if (wanted(1)) keep(1, best_of(rounds, [&] { mtl::mult<Acc>(A, B, C[1]); }));
        if constexpr (std::is_integral_v<V>)
            if (wanted(2)) keep(2, best_of(rounds, [&] { mtl::mult_quad<Acc>(A, B, C[2]); }));
        for (int i = 0; i < 2; ++i)
            if (f[i] && wanted(3 + i)) keep(3 + i, best_of(rounds, [&] { lib_gemm(f[i], C[3 + i]); }));
    }
    if (only) {
        mtl5_bench_mark(1);
        return;
    }
    const double ops = 2.0 * n * n * K;
    for (int i = 0; i < 5; ++i) {
        if (t[i] == 0) continue;
        double diff = 0;
        for (std::size_t r = 0; r < n; ++r)
            for (std::size_t c = 0; c < n; ++c)
                diff = std::max(diff, std::fabs(static_cast<double>(C[i](r, c)) - static_cast<double>(C[0](r, c))));
        bool same = std::memcmp(C[i].data(), C[0].data(), sizeof(Acc) * n * n) == 0;
        std::printf("%s n=%zu k=%zu %-13s %10.1f us %8.3f GOP/s %s\n", symbol, n, K, names[i], 1e6 * t[i],
                    ops / t[i] * 1e-9, same ? "bit-identical to mtl5-generic" : ("max |diff| " + std::to_string(diff)).c_str());
    }
}

} // namespace

int main(int argc, char** argv) {
    if (argc < 4) {
        std::fprintf(stderr, "usage: %s DIR ROUNDS N...\n", argv[0]);
        return 2;
    }
    const std::string dir = argv[1];
    const int rounds = std::atoi(argv[2]);
    for (int i = 3; i < argc; ++i) {
        const std::size_t n = std::strtoul(argv[i], nullptr, 10);
        run<std::int32_t, std::int8_t>(dir, "mtl5_row_i8i32_k64", 64, rounds, n);
        run<std::int32_t, std::int8_t>(dir, "mtl5_row_i8i32_k256", 256, rounds, n);
        run<double, float>(dir, "mtl5_row_f32f64_k64", 64, rounds, n);
    }
    return 0;
}
