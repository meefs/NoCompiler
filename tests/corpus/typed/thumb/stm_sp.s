#! target thumb
#! expect spill_pair: accept
# `stm sp, {…}` (no writeback) stores into the frame, as `str` at sp + 4i.
#: fn spill_pair [a, b]
#:   in r0: int(a), r1: int(b)
#:   out r0: int
#:   stack 16
.syntax unified
.thumb
.text
.globl spill_pair
.thumb_func
.type spill_pair,%function
spill_pair:
    sub sp, #16
    stm.w sp, {r0, r1, r2}
    ldr r3, [sp, #4]
    ldr r2, [sp]
    adds r0, r2, r3
    add sp, #16
    bx lr
.size spill_pair, .-spill_pair
