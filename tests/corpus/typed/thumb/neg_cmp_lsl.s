#! target thumb
#! expect index_by_word_rev: reject mem-bounds
# With the branch reversed (`bhi`), 4*x may be n or more: the load is out of bounds.

#: fn index_by_word_rev [p, n, x]
#:   in r0: int(p), r1: int(n), r2: int(x)
#:   borrow p ↦ bytes[n] ro
#:   where p + n < 4294967296, 0 ≤ n, n < 4294967296, 0 ≤ x, x < 1073741824
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl index_by_word_rev
.thumb_func
.type index_by_word_rev,%function
index_by_word_rev:
    cmp.w r1, r2, lsl #2
    bhi .Lout
    ldrb.w r0, [r0, r2, lsl #2]
    bx lr
.Lout:
    movs r0, #0
    bx lr
.size index_by_word_rev, .-index_by_word_rev
