// Sqrt32: original (orig/Sqrt32.s) vs candidate (candidates/Sqrt32_subs.s), both with the PLT call
// redirected to msb32 below (harness/run.sh). All 2^32 inputs when ALL=1, else edge cases + 2^26 random.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
uint32_t msb32(uint32_t x) { return x ? 32 - __builtin_clz(x) : 32; }
uint16_t sqrt32_orig(uint32_t);
uint16_t sqrt32_cand(uint32_t);
static int check(uint32_t x) {
    uint32_t a = sqrt32_orig(x), b = sqrt32_cand(x);
    if (a != b) { printf("DIFF x=%u orig=%u cand=%u\n", x, a, b); return 1; }
    return 0;
}
int main(void) {
    unsigned long n = 0, bad = 0;
    if (getenv("ALL")) {
        for (uint64_t x = 0; x <= 0xffffffffu; x++, n++) bad += check((uint32_t)x);
    } else {
        for (uint32_t k = 0; k < 32; k++)
            for (int d = -2; d <= 2; d++) { bad += check((1u << k) + d); n++; }
        uint64_t s = 0x9e3779b97f4a7c15u;
        for (unsigned long i = 0; i < (1ul << 26); i++, n++) {
            s ^= s << 13; s ^= s >> 7; s ^= s << 17;
            bad += check((uint32_t)s);
        }
        bad += check(0xffffffffu) + check(0xfffe0001u) + check(0xfffe0000u); n += 3;
    }
    printf("%lu inputs, %lu differ\n", n, bad);
    return bad != 0;
}
