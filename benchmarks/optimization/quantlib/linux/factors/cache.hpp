#pragma once

#include <cstring>
#include <vector>
#if defined(__x86_64__)
#include <xmmintrin.h>
#endif

namespace QuantLib::nc {
    // Only the default FP controls are supported. On a hit, all sticky
    // exceptions from the recorded forward sweep must already be raised.
    inline int flags() {
#if defined(__aarch64__)
        unsigned long control, status;
        asm volatile("mrs %0, fpcr" : "=r"(control) :: "memory");
        asm volatile("mrs %0, fpsr" : "=r"(status) :: "memory");
        return control == 0 ? int(status & 0x9f) : -1;
#elif defined(__x86_64__)
        unsigned status = _mm_getcsr();
        return (status & ~63U) == 0x1f80 ? int(status & 63) : -1;
#else
        return -1;
#endif
    }

    // One entry per thread per traversal type. No QuantLib object pointers
    // survive a call. Cache misses include signed-zero and index changes.
    struct Factors {
        int status = -1;
        Real a{}, b{};
        std::vector<Real> low, diag, high, beta, temp;
        std::vector<Size> order;

        bool matches(Size n, int current, Real x, Real y, const Real* l,
                     const Real* d, const Real* u, const Size* index) const {
            return status == current && beta.size() == n &&
                !std::memcmp(&a, &x, sizeof(Real)) && !std::memcmp(&b, &y, sizeof(Real)) &&
                !std::memcmp(diag.data(), d, n*sizeof(Real)) &&
                !std::memcmp(low.data(), l, n*sizeof(Real)) &&
                !std::memcmp(high.data(), u, n*sizeof(Real)) &&
                (!index || !std::memcmp(order.data(), index, n*sizeof(Size)));
        }

        bool prepare(Size n, bool indexed) {
            status = -1; // A zero pivot or allocation failure must not publish partial factors.
            try {
                beta.resize(n);
                diag.resize(n);
                low.resize(n);
                high.resize(n);
                temp.resize(n-1);
                if (indexed)
                    order.resize(n);
                return true;
            } catch (const std::bad_alloc&) {
                return false;
            }
        }

        void commit(Size n, Real x, Real y, const Real* l, const Real* d, const Real* u,
                    const Size* index, const Real* workspace) {
            a = x;
            b = y;
            std::memcpy(diag.data(), d, n*sizeof(Real));
            std::memcpy(low.data(), l, n*sizeof(Real));
            std::memcpy(high.data(), u, n*sizeof(Real));
            if (index)
                std::memcpy(order.data(), index, n*sizeof(Size));
            std::memcpy(temp.data(), workspace, (n-1)*sizeof(Real));
            status = flags();
        }
    };
}
