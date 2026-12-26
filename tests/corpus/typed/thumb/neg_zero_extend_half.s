#! target thumb
#! expect low_index: reject mem-bounds
# `uxth` leaves a value below 2^16, which may exceed a 256-byte table.
#: fn low_index [t, i]
#:   in r0: int(t), r1: int(i)
#:   borrow t ↦ bytes[256] ro
#:   where t + 256 < 4294967296, 0 <= i, i < 4294967296
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl low_index
.thumb_func
.type low_index,%function
low_index:
    uxth r1, r1
    ldrb r0, [r0, r1]
    bx lr
