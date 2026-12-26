#! target thumb
#! expect read_header: accept
# A checked function calls an assumed contract (`extern fn`, body not checked): the call is
# typed by the callee's contract, and the caller is accepted under it.
#: extern fn flash_read [fa, d, n]
#:   in r0: int(fa), r1: int(d), r2: int(n)
#:   borrow d ↦ bytes[n] rw
#:   where d + n < 4294967296, 0 ≤ n
#:   out r0: int
#:   stack 0
#: fn read_header [fa, buf]
#:   in r0: int(fa), r1: int(buf)
#:   borrow buf ↦ bytes[32] rw
#:   where buf + 32 < 4294967296, 4 ∣ buf
#:   out r0: int
#:   stack 8
.syntax unified
.thumb
.text
.globl read_header
.thumb_func
.type read_header,%function
read_header:
    push {r4, lr}
    mov r4, r1
    movs r2, #32
    bl flash_read
    ldr r0, [r4, #28]
    pop {r4, pc}
.size read_header, .-read_header
