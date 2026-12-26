#! target thumb
#! expect last_byte_llc: reject cfg
# llc's block order: the loop leaves with `b .LBB0_1`, a branch to a lower address into the
# shared exit, which is not the loop's head. The checkers read that as a loop [.LBB0_1, b]
# entered in the middle (the frontend's thumb_layout puts the exit below: layout_exit_after_loop.s).
#: fn last_byte_llc [p, n]
#:   in r0: int(p), r1: int(n)
#:   borrow p ↦ bytes[n] ro
#:   where p + n < 4294967296, 0 ≤ n, n < 4294967296
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl last_byte_llc
.thumb_func
.type last_byte_llc,%function
last_byte_llc:
    movs r2, #0
    cbnz r1, .LBB0_2
.LBB0_1:
    mov r0, r2
    bx lr
.LBB0_2:
    #: inv [q, m, s] r0: int(q), r1: int(m), r2: int(s) where 0 ≤ s, s < 4294967296, p ≤ q, q + m = p + n, 1 ≤ m, m < 4294967296 decreases m
    ldrb r3, [r0], #1
    mov r2, r3
    subs r1, #1
    bne .LBB0_2
    b .LBB0_1
.size last_byte_llc, .-last_byte_llc
