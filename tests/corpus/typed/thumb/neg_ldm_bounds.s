#! target thumb
#! expect load3: reject mem-bounds
# The third word of the `ldm` is past the 8-byte borrow.
#: fn load3 [p]
#:   in r0: int(p)
#:   borrow p ↦ bytes[8] ro
#:   where p + 8 < 4294967296, 4 | p
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl load3
.thumb_func
.type load3,%function
load3:
    ldm r0, {r1, r2, r3}
    mov r0, r3
    bx lr
.size load3, .-load3
