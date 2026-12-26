// Differential test and timing of an original and an optimized kernel library.
//
//   measure ORIGINAL.so OPTIMIZED.so SYMBOL ROUNDS [SIZES]
//
// Both libraries are dlopen'ed. The kernel's arguments are filled with boundary
// patterns and seeded random data and the two outputs are compared bit for bit,
// with guard bytes around the output to catch out-of-bounds stores, and with
// d8-d15 (callee-saved under the AAPCS64, but not observed by the exact
// equivalence theorem) set to a pattern before and compared after each call. With
// ROUNDS > 0 the kernel is then timed inside the GEMM (or GEMV) driver below
// for each size in SIZES (default "64 128 256"): the driver is the loop nest of
// MTL5's mult_acc_panel_rows (#587). It packs B into k-major panels of eight
// columns and calls the row kernel (mult_acc_panel_row) for every row of C, which
// writes its eight results into C's row. The original and the optimized
// libraries run the same driver and differ only in the kernel.
//
// The quad kernel (quad.cpp, mtl5_quad_i8i32) is MTL5's micro-kernel with its own
// arguments (kp, Ap, Bp, C, ldc) and accumulates into C: C's initial contents are an
// input, set to the same random words for both libraries, and the cases cycle through
// several panel depths kp and leading dimensions ldc, the words between the rows
// included in the comparison. Its GEMM driver and timings are in harness/prefill.cpp;
// here ROUNDS is ignored.
#define _GNU_SOURCE
#include <dlfcn.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef void (*kernel_fn)(const void*, const void*, void*);

enum kind { ROW_I8, ROW_F32, GEMV_I8, QUAD_I8 };

struct shape {
    enum kind kind;
    int k;          // inner dimension
    size_t a, b, c; // argument sizes in bytes
};

static int parse(const char* symbol, struct shape* s) {
    if (sscanf(symbol, "mtl5_row_i8i32_k%d", &s->k) == 1) {
        s->kind = ROW_I8;
        s->a = (size_t)s->k, s->b = 8 * (size_t)s->k, s->c = 8 * 4;
    } else if (sscanf(symbol, "mtl5_row_f32f64_k%d", &s->k) == 1) {
        s->kind = ROW_F32;
        s->a = 4 * (size_t)s->k, s->b = 32 * (size_t)s->k, s->c = 8 * 8;
    } else if (strcmp(symbol, "mtl5_quad_i8i32") == 0) {
        s->kind = QUAD_I8, s->k = 512; // the largest panel depth (kc)
        s->a = 8 * 512, s->b = 8 * 512, s->c = 0; // c: per case (ldc)
    } else if (strcmp(symbol, "mtl5_gemv_i8i32_8x64") == 0) {
        s->kind = GEMV_I8, s->k = 64;
        s->a = 8 * 64, s->b = 64, s->c = 8 * 4;
    } else {
        return 0;
    }
    return 1;
}

static uint64_t rng = 0x9e3779b97f4a7c15u;
static uint64_t next(void) {
    rng ^= rng << 13, rng ^= rng >> 7, rng ^= rng << 17;
    return rng;
}

static float special(uint64_t r) {
    static const uint32_t bits[] = {0x00000000u, 0x80000000u, 0x7f800000u, 0xff800000u,
                                    0x7fc00000u, 0x7fa00001u, 0x00000001u, 0x807fffffu,
                                    0x7f7fffffu, 0xff7fffffu, 0x3f800000u, 0xbf800000u};
    float f;
    memcpy(&f, &bits[r % (sizeof bits / sizeof bits[0])], 4);
    return f;
}

// Fill one argument. Pattern 0: random; 1: all minimum; 2: all maximum; 3: alternating
// extremes; 4: random with IEEE special values (floats only).
static void fill(enum kind kind, void* p, size_t bytes, int pattern) {
    if (kind == ROW_F32) {
        float* f = p;
        for (size_t i = 0; i < bytes / 4; i++) {
            uint64_t r = next();
            switch (pattern) {
            case 1: f[i] = -1.0f; break;
            case 2: f[i] = 1.0f; break;
            case 3: f[i] = (i & 1) ? 3.4e38f : -3.4e38f; break;
            case 4: f[i] = (r & 3) == 0 ? special(r >> 2) : (float)((int64_t)(r >> 11) % 2000001 - 1000000) * 1e-6f; break;
            default: f[i] = ldexpf((float)((int64_t)(r >> 40) - (1 << 23)) / (1 << 23), (int)((r >> 8) % 16) - 8);
            }
        }
    } else {
        int8_t* b = p;
        for (size_t i = 0; i < bytes; i++) {
            uint64_t r = next();
            switch (pattern) {
            case 1: b[i] = -128; break;
            case 2: b[i] = 127; break;
            case 3: b[i] = (i & 1) ? 127 : -128; break;
            default: b[i] = (int8_t)r;
            }
        }
    }
}

enum { GUARD = 64 };

// Call f with d8-d15 holding a pattern; nonzero if the call changed any of them. The
// caller-saved registers are clobbered, so the operands live in callee-saved ones.
// Up to five argument registers: (a, b, c) for the row and GEMV kernels, (kp, a, b, c, ldc)
// for the quad kernel.
static int call_checked(kernel_fn f, const void* a0, const void* a1, const void* a2, const void* a3,
                        const void* a4) {
#if defined(__aarch64__)
    static const double pattern[8] = {1.5, -2.25, 3.125, -4.0625, 5.5, -6.75, 7.875, -8.5};
    double after[8];
    __asm__ volatile(
        "stp d8, d9, [sp, #-64]!\n\tstp d10, d11, [sp, #16]\n\t"
        "stp d12, d13, [sp, #32]\n\tstp d14, d15, [sp, #48]\n\t"
        "ldp d8, d9, [%[p]]\n\tldp d10, d11, [%[p], #16]\n\t"
        "ldp d12, d13, [%[p], #32]\n\tldp d14, d15, [%[p], #48]\n\t"
        "mov x0, %[a0]\n\tmov x1, %[a1]\n\tmov x2, %[a2]\n\tmov x3, %[a3]\n\tmov x4, %[a4]\n\tblr %[f]\n\t"
        "stp d8, d9, [%[q]]\n\tstp d10, d11, [%[q], #16]\n\t"
        "stp d12, d13, [%[q], #32]\n\tstp d14, d15, [%[q], #48]\n\t"
        "ldp d10, d11, [sp, #16]\n\tldp d12, d13, [sp, #32]\n\t"
        "ldp d14, d15, [sp, #48]\n\tldp d8, d9, [sp], #64"
        :
        : [p] "r"(pattern), [q] "r"(after), [a0] "r"(a0), [a1] "r"(a1), [a2] "r"(a2), [a3] "r"(a3),
          [a4] "r"(a4), [f] "r"(f)
        : "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13",
          "x14", "x15", "x16", "x17", "x18", "x30", "v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7",
          "v16", "v17", "v18", "v19", "v20", "v21", "v22", "v23", "v24", "v25", "v26", "v27",
          "v28", "v29", "v30", "v31", "memory", "cc");
    return memcmp(pattern, after, sizeof after) != 0;
#else
    ((void (*)(const void*, const void*, const void*, const void*, const void*))f)(a0, a1, a2, a3, a4);
    return 0;
#endif
}

// The quad kernel's panel depths (MTL5 passes multiples of four up to kc = 512; the
// others take the same paths) and C's leading dimensions (elements).
static const size_t quad_kp[] = {0, 1, 3, 4, 6, 64, 100, 512};
static const size_t quad_ldc[] = {8, 9, 13, 16, 64};
enum { QUAD_LDC_MAX = 64 };

static int differ(kernel_fn f0, kernel_fn f1, const struct shape* s, int cases) {
    size_t cmax = s->kind == QUAD_I8 ? (7 * QUAD_LDC_MAX + 8) * 4 : s->c;
    unsigned char* a = malloc(s->a);
    unsigned char* b = malloc(s->b);
    unsigned char* c0 = malloc(cmax + 2 * GUARD);
    unsigned char* c1 = malloc(cmax + 2 * GUARD);
    int bad = 0;
    for (int n = 0; n < cases; n++) {
        int pa = n < 25 ? n / 5 : 0, pb = n < 25 ? n % 5 : 0;
        if (s->kind != ROW_F32) {
            pa %= 4, pb %= 4;
        }
        fill(s->kind, a, s->a, pa);
        fill(s->kind, b, s->b, pb);
        size_t kp = quad_kp[n % (sizeof quad_kp / sizeof quad_kp[0])];
        size_t ldc = quad_ldc[n % (sizeof quad_ldc / sizeof quad_ldc[0])];
        size_t cb = s->kind == QUAD_I8 ? (7 * ldc + 8) * 4 : s->c;
        memset(c0, 0xa5, cmax + 2 * GUARD);
        if (s->kind == QUAD_I8) fill(s->kind, c0 + GUARD, cb, n % 4); // C += A B: C is an input
        memcpy(c1, c0, cmax + 2 * GUARD);
        int changed;
        if (s->kind == QUAD_I8)
            changed = call_checked(f0, (void*)kp, a, b, c0 + GUARD, (void*)ldc) |
                      call_checked(f1, (void*)kp, a, b, c1 + GUARD, (void*)ldc);
        else
            changed = call_checked(f0, a, b, c0 + GUARD, NULL, NULL) | call_checked(f1, a, b, c1 + GUARD, NULL, NULL);
        if (changed) {
            if (bad++ < 3) fprintf(stderr, "case %d: d8-d15 changed\n", n);
        }
        if (memcmp(c0, c1, cmax + 2 * GUARD) != 0) {
            if (bad++ < 3) fprintf(stderr, "case %d differs\n", n);
        }
        for (int i = 0; i < GUARD; i++)
            if (c1[i] != 0xa5 || c1[GUARD + cb + i] != 0xa5) {
                fprintf(stderr, "case %d: store outside the output\n", n);
                bad++;
                break;
            }
    }
    free(a), free(b), free(c0), free(c1);
    return bad;
}

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + 1e-9 * t.tv_nsec;
}

// C (n x n) = A (n x k) B (k x n), all row-major: mult_acc_panel_rows' loops around the row kernel.
static void gemm(kernel_fn f, const struct shape* s, int n, const unsigned char* A,
                 const unsigned char* B, unsigned char* panel, unsigned char* C) {
    size_t ea = s->kind == ROW_F32 ? 4 : 1, ec = s->kind == ROW_F32 ? 8 : 4;
    for (int j0 = 0; j0 < n; j0 += 8) {
        for (int k = 0; k < s->k; k++)
            memcpy(panel + (size_t)k * 8 * ea, B + ((size_t)k * n + j0) * ea, 8 * ea);
        for (int r = 0; r < n; r++)
            f(A + (size_t)r * s->k * ea, panel, C + ((size_t)r * n + j0) * ec);
    }
}

// y (n) = A (n x 64) x: eight rows per call.
static void gemv(kernel_fn f, int n, const unsigned char* A, const unsigned char* x, unsigned char* y) {
    for (int r = 0; r < n; r += 8) f(A + (size_t)r * 64, x, y + (size_t)r * 4);
}

static double run(kernel_fn f, const struct shape* s, int n, int rounds, unsigned char* buf[4]) {
    double best = 1e30;
    for (int i = 0; i < rounds; i++) {
        double t = now();
        if (s->kind == GEMV_I8)
            gemv(f, n, buf[0], buf[1], buf[3]);
        else
            gemm(f, s, n, buf[0], buf[1], buf[2], buf[3]);
        t = now() - t;
        if (t < best) best = t;
    }
    return best;
}

int main(int argc, char** argv) {
    if (argc < 5) {
        fprintf(stderr, "usage: %s ORIGINAL OPTIMIZED SYMBOL ROUNDS [SIZES]\n", argv[0]);
        return 2;
    }
    struct shape s;
    if (!parse(argv[3], &s)) {
        fprintf(stderr, "unknown kernel %s\n", argv[3]);
        return 2;
    }
    kernel_fn f[2];
    for (int i = 0; i < 2; i++) {
        void* h = dlopen(argv[1 + i], RTLD_NOW | RTLD_LOCAL);
        if (!h || !(f[i] = (kernel_fn)dlsym(h, argv[3]))) {
            fprintf(stderr, "%s\n", dlerror());
            return 2;
        }
    }
    int rounds = atoi(argv[4]);
    const int cases = 4000;
    int bad = differ(f[0], f[1], &s, cases);
    printf("%s: %d cases, %d differ\n", argv[3], cases, bad);
    if (bad) return 1;
    if (rounds <= 0 || s.kind == QUAD_I8) return 0;
    const char* sizes = argc > 5 ? argv[5] : "64 128 256";
    for (const char* p = sizes; *p;) {
        char* end;
        long n = strtol(p, &end, 10);
        if (end == p) break;
        p = end;
        size_t ea = s.kind == ROW_F32 ? 4 : 1, ec = s.kind == ROW_F32 ? 8 : 4;
        unsigned char* buf[4] = {malloc(n * s.k * ea), malloc(n * s.k * ea), malloc(8 * s.k * ea),
                                 malloc(n * n * ec)};
        fill(s.kind, buf[0], n * s.k * ea, 0);
        fill(s.kind, buf[1], n * s.k * ea, 0);
        double t[2];
        // Alternate the two libraries; keep each one's best round.
        t[0] = t[1] = 1e30;
        for (int rep = 0; rep < 4; rep++)
            for (int i = 0; i < 2; i++) {
                double x = run(f[i], &s, (int)n, (rounds + 3) / 4, buf);
                if (x < t[i]) t[i] = x;
            }
        double ops = s.kind == GEMV_I8 ? 2.0 * n * 64 : 2.0 * n * n * s.k;
        printf("%s n=%ld k=%d: original %.1f us (%.3f GOP/s), optimized %.1f us (%.3f GOP/s), speedup %.2fx\n",
               s.kind == GEMV_I8 ? "gemv" : "gemm", n, s.k, 1e6 * t[0], ops / t[0] * 1e-9, 1e6 * t[1],
               ops / t[1] * 1e-9, t[0] / t[1]);
        for (int i = 0; i < 4; i++) free(buf[i]);
    }
    return 0;
}
