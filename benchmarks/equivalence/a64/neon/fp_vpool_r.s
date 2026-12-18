# fp_vdot_l.s:dotf as clang -O2 -fno-fast-math vectorizes it (CMSIS-DSP's arm_dot_prod_f32): the
# .2s accumulator initialised from a constant pool (+0, -0) in .rodata, its lanes added (faddp)
# before the scalar remainder. No entry-memory hypothesis is inferred
# from the pool contents. dotpoolbad: the pool holds (+0, 1.0).
	.section .rodata.cst8,"aM",@progbits,8
	.p2align 3
.LP0:
	.word 0x00000000
	.word 0x80000000
.LP1:
	.word 0x00000000
	.word 0x3f800000
	.text
	.globl dotpool
	.p2align 2
	.type dotpool,@function
dotpool:
    cbz   w2, 5f
    subs  w8, w2, #1
    b.eq  6f
    add   x10, x8, #1
    adrp  x12, .LP0
    and   x11, x10, #0x1fffffffe
    lsl   x9, x11, #2
    sub   w2, w2, w11
    add   x8, x0, x9
    add   x9, x1, x9
    ldr   d0, [x12, :lo12:.LP0]
    mov   x12, x11
3:  ldr   d1, [x0], #8
    ldr   d2, [x1], #8
    subs  x12, x12, #2
    fmul  v1.2s, v1.2s, v2.2s
    fadd  v0.2s, v0.2s, v1.2s
    b.ne  3b
    faddp s0, v0.2s
    cmp   x10, x11
    b.ne  7f
    b     8f
5:  movi  d0, #0000000000000000
    str   s0, [x3]
    ret
6:  movi  d0, #0000000000000000
    mov   x8, x0
    mov   x9, x1
7:  ldr   s1, [x8], #4
    ldr   s2, [x9], #4
    subs  w2, w2, #1
    fmul  s1, s1, s2
    fadd  s0, s0, s1
    b.ne  7b
8:  str   s0, [x3]
    ret
	.size dotpool, .-dotpool

	.globl dotpoolbad
	.p2align 2
	.type dotpoolbad,@function
dotpoolbad:
    cbz   w2, 5f
    subs  w8, w2, #1
    b.eq  6f
    add   x10, x8, #1
    adrp  x12, .LP1
    and   x11, x10, #0x1fffffffe
    lsl   x9, x11, #2
    sub   w2, w2, w11
    add   x8, x0, x9
    add   x9, x1, x9
    ldr   d0, [x12, :lo12:.LP1]
    mov   x12, x11
3:  ldr   d1, [x0], #8
    ldr   d2, [x1], #8
    subs  x12, x12, #2
    fmul  v1.2s, v1.2s, v2.2s
    fadd  v0.2s, v0.2s, v1.2s
    b.ne  3b
    faddp s0, v0.2s
    cmp   x10, x11
    b.ne  7f
    b     8f
5:  movi  d0, #0000000000000000
    str   s0, [x3]
    ret
6:  movi  d0, #0000000000000000
    mov   x8, x0
    mov   x9, x1
7:  ldr   s1, [x8], #4
    ldr   s2, [x9], #4
    subs  w2, w2, #1
    fmul  s1, s1, s2
    fadd  s0, s0, s1
    b.ne  7b
8:  str   s0, [x3]
    ret
	.size dotpoolbad, .-dotpoolbad
