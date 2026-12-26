#! target thumb
#! expect cmp_shifted: accept
#: fn cmp_shifted [dst, a, b]
#:   in r0: int(dst), r1: int(a), r2: int(b)
#:   borrow dst ↦ bytes[4] rw
#:   where 4 ∣ dst
#:   stack 0
.syntax unified
.thumb
.text
.globl cmp_shifted
.thumb_func
.type cmp_shifted,%function
cmp_shifted:
    cmp.w r1, r2, lsr #6
    bls .Lsmall
    movs r1, #0
.Lsmall:
    str r1, [r0]
    bx lr
.size cmp_shifted, .-cmp_shifted
