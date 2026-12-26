#! target thumb
#! expect neg_frame_lend_bounds: reject call-cap
# A 24-byte loan at sp runs past the caller's frame (16 bytes) into its caller's.
#: fn neg_frame_lend_bounds []
#:   stack 16
#: fn fill_wide [p]
#:   in r0: int(p)
#:   borrow p ↦ bytes[24] rw
#:   where 4 ∣ p
#:   stack 0
.syntax unified
.thumb
.text
.globl neg_frame_lend_bounds
.thumb_func
.type neg_frame_lend_bounds,%function
neg_frame_lend_bounds:
    push {r4, lr}
    sub sp, #8
    mov r0, sp
    bl fill_wide
    add sp, #8
    pop {r4, pc}
.size neg_frame_lend_bounds, .-neg_frame_lend_bounds

.globl fill_wide
.thumb_func
.type fill_wide,%function
fill_wide:
    movs r1, #0
    str r1, [r0]
    str r1, [r0, #4]
    bx lr
.size fill_wide, .-fill_wide
