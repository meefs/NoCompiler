#! target thumb
#! expect neg_cmp_shifted_bound: reject mem-write
#: fn neg_cmp_shifted_bound [dst, i, n, v]
#:   in r0: int(dst), r1: int(i), r2: int(n), r3: int(v)
#:   borrow dst ↦ bytes[8] rw
#:   where 4 ∣ dst
#:   stack 0
.syntax unified
.thumb
.text
.globl neg_cmp_shifted_bound
.thumb_func
.type neg_cmp_shifted_bound,%function
neg_cmp_shifted_bound:
    @ i < (n >> 1) says nothing about i < 8: n is unconstrained
    cmp.w r1, r2, lsr #1
    bhs .Lout
    strb r3, [r0, r1]
.Lout:
    bx lr
.size neg_cmp_shifted_bound, .-neg_cmp_shifted_bound
