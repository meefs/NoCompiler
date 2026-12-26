#! target thumb
#! expect index_addw_out: reject mem-bounds
# p + 2100 is past a 2048-byte borrow.
#: fn index_addw_out [p]
#:   in r0: int(p)
#:   borrow p ↦ bytes[2048] ro
#:   where p + 2048 < 4294967296
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl index_addw_out
.thumb_func
.type index_addw_out,%function
index_addw_out:
    addw r0, r0, #2100
    ldrb r0, [r0]
    bx lr
.size index_addw_out, .-index_addw_out
