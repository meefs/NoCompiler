#! target thumb
#! expect last_of_max: reject mem-bounds
# With the branch reversed, r3 joins n and k with k >= n: max(n, k) - 1 may be past the borrow.
#: fn last_of_max [p, n, k]
#:   in r0: int(p), r1: int(n), r2: int(k)
#:   borrow p ↦ bytes[n] ro
#:   where p + n < 4294967296, 0 ≤ n, n < 4294967296, 0 ≤ k, k < 4294967296
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl last_of_max
.thumb_func
.type last_of_max,%function
last_of_max:
    cmp r2, r1
    mov r3, r1
    blo .Ljoin
    mov r3, r2
.Ljoin:
    cbz r3, .Lzero
    subs r3, #1
    ldrb r0, [r0, r3]
    bx lr
.Lzero:
    movs r0, #0
    bx lr
.size last_of_max, .-last_of_max
