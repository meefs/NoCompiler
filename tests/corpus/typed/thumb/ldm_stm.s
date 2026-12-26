#! target thumb
#! expect copy_pair: accept
#! expect sum3_wb: accept
# `ldm`/`stm` (increment after): words at base + 4i, in ascending register order, then the
# writeback with `!`.
#: fn copy_pair [d, s]
#:   in r0: int(d), r1: int(s)
#:   borrow d ↦ bytes[8] rw, s ↦ bytes[8] ro
#:   where d + 8 < 4294967296, s + 8 < 4294967296, 4 | d, 4 | s
#:   out r0: int
#:   stack 0
#: fn sum3_wb [p]
#:   in r0: int(p)
#:   borrow p ↦ bytes[12] ro
#:   where p + 12 < 4294967296, 4 | p
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl copy_pair
.thumb_func
.type copy_pair,%function
copy_pair:
    ldm r1, {r2, r3}
    stm r0!, {r2, r3}
    bx lr
.size copy_pair, .-copy_pair
.globl sum3_wb
.thumb_func
.type sum3_wb,%function
sum3_wb:
    ldm r0!, {r1, r2, r3}
    adds r1, r1, r2
    adds r0, r1, r3
    bx lr
.size sum3_wb, .-sum3_wb
