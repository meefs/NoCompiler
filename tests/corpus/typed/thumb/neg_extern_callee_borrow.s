#! target thumb
#! expect read_too_much: reject call-cap
# The extern contract needs `n` writable bytes at `d`; the caller lends only 32 of the 64.
#: extern fn flash_read [fa, d, n]
#:   in r0: int(fa), r1: int(d), r2: int(n)
#:   borrow d ↦ bytes[n] rw
#:   where d + n < 4294967296, 0 ≤ n
#:   out r0: int
#:   stack 0
#: fn read_too_much [fa, buf]
#:   in r0: int(fa), r1: int(buf)
#:   borrow buf ↦ bytes[32] rw
#:   where buf + 64 < 4294967296
#:   out r0: int
#:   stack 8
.syntax unified
.thumb
.text
.globl read_too_much
.thumb_func
.type read_too_much,%function
read_too_much:
    push {r4, lr}
    movs r2, #64
    bl flash_read
    pop {r4, pc}
.size read_too_much, .-read_too_much
