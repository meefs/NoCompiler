#! target thumb
#! expect neg_frame_lend_slot: reject ret-out
# The slot at sp + 4 lies in the 8 bytes lent to the callee: its value is forgotten.
#: fn neg_frame_lend_slot [x]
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
.globl neg_frame_lend_slot
.thumb_func
.type neg_frame_lend_slot,%function
neg_frame_lend_slot:
    push {r4, lr}
    sub sp, #16
    str r0, [sp, #4]
    mov r0, sp
    bl fill_result
    ldr r0, [sp, #4]
    add sp, #16
    pop {r4, pc}
.size neg_frame_lend_slot, .-neg_frame_lend_slot

.globl fill_result
.thumb_func
.type fill_result,%function
fill_result:
    movs r1, #0
    str r1, [r0]
    str r1, [r0, #4]
    bx lr
.size fill_result, .-fill_result
