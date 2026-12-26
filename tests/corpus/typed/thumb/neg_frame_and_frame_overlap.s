#! target thumb
#! expect caller: reject call-cap
# As frame_and_borrow_apart.s, but both writable ranges are locals of the caller's frame, and
# they overlap (sp + 0 for 8 bytes, sp + 4 for 4 bytes).
#: extern fn get [p, q] in r0: int(p), r1: int(q) borrow p ↦ bytes[8] rw, q ↦ bytes[4] rw where 4 | p, 4 | q out r0: int stack 0
#: fn caller []
#:   out r0: int
#:   stack 16
.syntax unified
.thumb
.text
.globl caller
.thumb_func
.type caller,%function
caller:
    push {r7, lr}
    sub sp, #8
    mov r0, sp
    add r1, sp, #4
    bl get
    add sp, #8
    pop {r7, pc}
.size caller, .-caller
.globl get
.thumb_func
.type get,%function
get:
    bx lr
.size get, .-get
