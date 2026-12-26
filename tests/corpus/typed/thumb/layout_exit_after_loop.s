#! target thumb
#! expect last_byte: accept
# neg_layout_exit_above_loop.s as the frontend's thumb_layout lays it out: the loop is
# contiguous with its head first and the exit follows it, so the only branch to a lower address
# is the loop's back edge; the entry's fallthrough into the exit became `b .LBB0_1`.
#: fn last_byte [p, n]
#:   in r0: int(p), r1: int(n)
#:   borrow p ↦ bytes[n] ro
#:   where p + n < 4294967296, 0 ≤ n, n < 4294967296
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl last_byte
.thumb_func
.type last_byte,%function
last_byte:
    movs r2, #0
    cbnz r1, .LBB0_2
    b .LBB0_1
.LBB0_2:
    #: inv [q, m, s] r0: int(q), r1: int(m), r2: int(s) where 0 ≤ s, s < 4294967296, p ≤ q, q + m = p + n, 1 ≤ m, m < 4294967296 decreases m
    ldrb r3, [r0], #1
    mov r2, r3
    subs r1, #1
    bne .LBB0_2
    b .LBB0_1
.LBB0_1:
    mov r0, r2
    bx lr
.size last_byte, .-last_byte
