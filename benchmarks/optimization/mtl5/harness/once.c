// Call one kernel once on zeroed buffers: the program traced by mca.py.
//
//   once LIBRARY SYMBOL        f(a, b, c, 8): the three-argument kernels, and the fixed-depth
//                              quad kernels with C's leading dimension 8 (the tile's own)
//   once LIBRARY SYMBOL KP     f(KP, a, b, c, 8): mtl5_quad_i8i32, MTL5's quad micro-kernel
//                              with its own arguments, at panel depth KP
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char** argv) {
    static double a[1 << 13], b[1 << 13], c[1 << 10];
    void* h = argc == 3 || argc == 4 ? dlopen(argv[1], RTLD_NOW) : NULL;
    void* f = h ? dlsym(h, argv[2]) : NULL;
    if (!f) {
        fprintf(stderr, "usage: once LIBRARY SYMBOL [KP]\n");
        return 2;
    }
    printf("%p\n", f);
    fflush(stdout);
    if (argc == 4)
        ((void (*)(unsigned long, void*, void*, void*, unsigned long))f)(strtoul(argv[3], NULL, 10), a, b, c, 8);
    else
        ((void (*)(void*, void*, void*, unsigned long))f)(a, b, c, 8);
    return 0;
}
