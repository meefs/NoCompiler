#! target thumb
#! expect limb_of_bit_rev: reject mem-bounds
# With the branch reversed (`bhi`), c >> 5 may be n or more: the load is out of bounds.
#: fn limb_of_bit_rev [p, n, c]
#:   in r0: int(p), r1: int(n), r2: int(c)
#:   borrow p ↦ bytes[4*n] ro
#:   where 4 | p, p + 4*n < 4294967296, 0 ≤ n, n < 1073741824, 0 ≤ c, c < 4294967296
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl limb_of_bit_rev
.thumb_func
.type limb_of_bit_rev,%function
limb_of_bit_rev:
    cmp.w r1, r2, lsr #5
    bhi .Lout
    lsrs r3, r2, #5
    ldr.w r0, [r0, r3, lsl #2]
    bx lr
.Lout:
    movs r0, #0
    bx lr
.size limb_of_bit_rev, .-limb_of_bit_rev
