#! target thumb
#! expect last_of_min: accept
# r3 joins n and k (k < n on that edge): the join keeps r3 <= r1, as r1 = n on both edges, so
# the byte at p + min(n, k) - 1 is in the borrow.
#: fn last_of_min [p, n, k]
#:   in r0: int(p), r1: int(n), r2: int(k)
#:   borrow p ↦ bytes[n] ro
#:   where p + n < 4294967296, 0 ≤ n, n < 4294967296, 0 ≤ k, k < 4294967296
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl last_of_min
.thumb_func
.type last_of_min,%function
last_of_min:
    cmp r2, r1
    mov r3, r1
    bhs .Ljoin
    mov r3, r2
.Ljoin:
    cbz r3, .Lzero
    subs r3, #1
    ldrb r0, [r0, r3]
    bx lr
.Lzero:
    movs r0, #0
    bx lr
.size last_of_min, .-last_of_min
