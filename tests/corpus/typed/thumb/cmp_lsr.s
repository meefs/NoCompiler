#! target thumb
#! expect limb_of_bit: accept
# `cmp rn, rm, lsr #k` compares with a fresh q, 2^k q <= rm < 2^k q + 2^k: after `bls` is not
# taken, q < n. `lsrs` binds its own quotient with the same bounds, which is then q, so the
# word at p + 4*(c >> 5) is in the borrow.
#: fn limb_of_bit [p, n, c]
#:   in r0: int(p), r1: int(n), r2: int(c)
#:   borrow p ↦ bytes[4*n] ro
#:   where 4 | p, p + 4*n < 4294967296, 0 ≤ n, n < 1073741824, 0 ≤ c, c < 4294967296
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl limb_of_bit
.thumb_func
.type limb_of_bit,%function
limb_of_bit:
    cmp.w r1, r2, lsr #5
    bls .Lout
    lsrs r3, r2, #5
    ldr.w r0, [r0, r3, lsl #2]
    bx lr
.Lout:
    movs r0, #0
    bx lr
.size limb_of_bit, .-limb_of_bit
