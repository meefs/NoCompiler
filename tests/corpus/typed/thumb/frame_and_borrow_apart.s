#! target thumb
#! expect caller: accept
# A callee borrows two writable ranges: a local in the caller's frame and the caller's parameter
# borrow. They are apart without an entry condition: the caller's borrows lie outside its stack
# region (Lean `sepOk`, the frame case).
#: extern fn get [p, q] in r0: int(p), r1: int(q) borrow p ↦ bytes[8] rw, q ↦ bytes[4] rw where 4 | p, 4 | q out r0: int stack 0
#: fn caller [p]
#:   in r0: int(p)
#:   borrow p ↦ bytes[8] rw
#:   where 4 | p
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
