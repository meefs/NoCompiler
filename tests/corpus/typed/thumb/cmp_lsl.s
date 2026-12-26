#! target thumb
#! expect index_by_word: accept
# `cmp rn, rm, lsl #k` compares with `rm * 2^k`: after `bls` is not taken, 4*x < n, so the
# byte at p + 4*x is in the borrow.
#: fn index_by_word [p, n, x]
#:   in r0: int(p), r1: int(n), r2: int(x)
#:   borrow p ↦ bytes[n] ro
#:   where p + n < 4294967296, 0 ≤ n, n < 4294967296, 0 ≤ x, x < 1073741824
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl index_by_word
.thumb_func
.type index_by_word,%function
index_by_word:
    cmp.w r1, r2, lsl #2
    bls .Lout
    ldrb.w r0, [r0, r2, lsl #2]
    bx lr
.Lout:
    movs r0, #0
    bx lr
.size index_by_word, .-index_by_word
