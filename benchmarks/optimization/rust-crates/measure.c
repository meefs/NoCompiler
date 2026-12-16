#define _POSIX_C_SOURCE 200809L
#include <dlfcn.h>
#include <errno.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum kind { MAT4, MATVEC, QUAT, LERP, POLY, DOT20, DOT8, SUM, CMUL, CDIV };

static const char *const names[] = {
    "mat4", "matvec", "quat", "lerp", "poly16", "dot20", "dot8", "sum16",
    "complex_mul", "complex_div"
};
static const int a_sizes[] = {16, 16, 4, 4, 16, 20, 8, 16, 2, 2};
static const int b_sizes[] = {16, 4, 4, 4, 0, 20, 8, 0, 2, 2};
static const int out_sizes[] = {16, 4, 4, 4, 1, 1, 1, 1, 2, 2};
static const double edges[] = {1.0, -1.0, 0.0, -0.0, 0x1p-1074, -0x1p-1074,
                               0x1p-1022, 0x1p-149, 0x1p-24, 0x1.fffffffffffffp-1};
enum { SAMPLE_COUNT = 16384, EDGE_COUNT = 4096 };
struct input { double a[20], b[20], x; };

static double random_unit(void) {
    static uint64_t state = UINT64_C(0x7b548a252e943dd7);
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return (double)(state >> 11) * 0x1p-52 - 1.0;
}

static double value(unsigned i, unsigned slot) {
    if (i < EDGE_COUNT) {
        if (i == 0) return 1.0;
        if (i == 1) return -1.0;
        unsigned count = sizeof(edges) / sizeof(edges[0]);
        return edges[(i / count + slot * (i % count)) % count];
    }
    return random_unit();
}

static void invoke(void *fn, enum kind kind, const struct input *in, double *out) {
    switch (kind) {
    case POLY:
        out[0] = ((double (*)(double, const double *))fn)(in->x, in->a);
        break;
    case DOT20:
    case DOT8:
        out[0] = ((double (*)(const double *, const double *))fn)(in->a, in->b);
        break;
    case SUM:
        out[0] = ((double (*)(const double *))fn)(in->a);
        break;
    case LERP:
        ((void (*)(const double *, const double *, double *, double))fn)
            (in->a, in->b, out, in->x);
        break;
    default:
        ((void (*)(const double *, const double *, double *))fn)(in->a, in->b, out);
        break;
    }
}

static void *load(const char *path, const char *name) {
    void *handle = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    void *symbol = handle ? dlsym(handle, name) : NULL;
    if (!symbol) {
        fprintf(stderr, "%s: %s\n", path, dlerror());
        exit(2);
    }
    return symbol;
}

static double now(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts)) {
        perror("clock_gettime");
        exit(2);
    }
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static double measure(void *fn, enum kind kind, const struct input *inputs, unsigned rounds) {
    double checksum = 0.0;
    double start = now();
    for (unsigned j = 0; j < rounds; ++j) {
        for (unsigned i = 0; i < SAMPLE_COUNT; ++i) {
            double out[16];
            invoke(fn, kind, &inputs[i], out);
            checksum += out[0];
        }
    }
    double elapsed = now() - start;
    printf(" checksum=%.14g", checksum);
    return elapsed * 1e9 / ((double)rounds * SAMPLE_COUNT);
}

int main(int argc, char **argv) {
    if (argc != 6) {
        fprintf(stderr, "usage: %s ORIGINAL PATCHED SYMBOL EPS ROUNDS\n", argv[0]);
        return 2;
    }
    unsigned kind = 0;
    while (kind < sizeof(names) / sizeof(names[0]) && strcmp(argv[3], names[kind])) ++kind;
    if (kind == sizeof(names) / sizeof(names[0])) return 2;
    char *end;
    double eps = strtod(argv[4], &end);
    if (*end || !(eps >= 0.0) || !isfinite(eps)) return 2;
    errno = 0;
    unsigned long rounds = strtoul(argv[5], &end, 10);
    if (*end || errno || rounds > UINT32_MAX) return 2;

    void *original = load(argv[1], names[kind]);
    void *patched = load(argv[2], names[kind]);
    static struct input inputs[SAMPLE_COUNT];
    double maximum = 0.0;
    for (unsigned i = 0; i < SAMPLE_COUNT; ++i) {
        struct input *in = &inputs[i];
        for (int j = 0; j < a_sizes[kind]; ++j) in->a[j] = value(i, j);
        for (int j = 0; j < b_sizes[kind]; ++j) in->b[j] = value(i, j + 16);
        if (kind == POLY) in->x = value(i, 32) * 0.125;
        if (kind == LERP) in->x = (1.0 + value(i, 32)) * 0.5;
        if (kind == CDIV) {
            in->b[0] = 0.5 + 0.25 * (1.0 + value(i, 33));
            in->b[1] *= 0.25;
        }
        double a[16], b[16];
        struct input sample = *in;
        invoke(original, kind, &sample, a);
        invoke(patched, kind, &sample, b);
        for (int j = 0; j < out_sizes[kind]; ++j) {
            double error = fabs(a[j] - b[j]);
            if (!(error <= eps)) {
                fprintf(stderr, "%s sample %u lane %d: %a vs %a (error %.17g)\n",
                        names[kind], i, j, a[j], b[j], error);
                return 1;
            }
            if (error > maximum) maximum = error;
        }
    }
    printf("%s boundary=%u random=%u max_error=%.17g\n", names[kind], EDGE_COUNT,
           SAMPLE_COUNT - EDGE_COUNT, maximum);
    if (rounds) {
        printf("original");
        double base = measure(original, kind, inputs, rounds);
        printf(" ns/call=%.3f\npatched", base);
        double candidate = measure(patched, kind, inputs, rounds);
        printf(" ns/call=%.3f\n", candidate);
    }
    return 0;
}
