#! target thumb
#! expect store_ro: reject mem-write
# `strex` may store, so its address must be writable.
#: fn store_ro [p]
#:   in r0: int(p)
#:   borrow p ↦ bytes[4] ro
#:   where p + 4 < 4294967296, 4 | p
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl store_ro
.thumb_func
.type store_ro,%function
store_ro:
    ldrex r1, [r0]
    strex r2, r1, [r0]
    mov r0, r2
    bx lr
.size store_ro, .-store_ro
