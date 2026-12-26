#! target thumb
#! expect frame_lend: accept
#! expect fill_result: accept
# A caller lends 8 bytes of its own frame (an sret result slot) to a callee; its saved
# registers and the slot at sp + 8, apart from the loan, keep their values across the call.
#: fn frame_lend [x]
#:   in r0: int(x)
#:   out r0: int(x)
#:   stack 24
#: fn fill_result [p]
#:   in r0: int(p)
#:   borrow p ↦ bytes[8] rw
#:   where 4 ∣ p
#:   stack 0
.syntax unified
.thumb
.text
.globl frame_lend
.thumb_func
.type frame_lend,%function
frame_lend:
    push {r4, lr}
    sub sp, #16
    str r0, [sp, #8]
    mov r0, sp
    bl fill_result
    ldr r0, [sp, #8]
    add sp, #16
    pop {r4, pc}
.size frame_lend, .-frame_lend

.globl fill_result
.thumb_func
.type fill_result,%function
fill_result:
    movs r1, #0
    str r1, [r0]
    str r1, [r0, #4]
    bx lr
.size fill_result, .-fill_result
