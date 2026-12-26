#! target thumb
#! expect get_dev: reject mem-bounds
# As nested_borrow.s, but the load lies past the 16 bytes lent at the stored pointer.
#: fn get_dev [p, q]
#:   in r0: int(p)
#:   borrow p ↦ bytes[24] ro {20: i32(q)}, q ↦ bytes[16] ro
#:   where 4 | p, 4 | q
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl get_dev
.thumb_func
.type get_dev,%function
get_dev:
    ldr r1, [r0, #20]
    ldr r0, [r1, #16]
    bx lr
.size get_dev, .-get_dev
