#! target thumb
#! expect neg_sret_overrun: reject mem-write
# A callee writing past its 8-byte sret result.
#: fn neg_sret_overrun [p]
#:   in r0: int(p)
#:   borrow p ↦ bytes[8] rw
#:   where 4 ∣ p
#:   stack 0
.syntax unified
.thumb
.text
.globl neg_sret_overrun
.thumb_func
.type neg_sret_overrun,%function
neg_sret_overrun:
    movs r1, #0
    str r1, [r0]
    str r1, [r0, #4]
    str r1, [r0, #8]
    bx lr
.size neg_sret_overrun, .-neg_sret_overrun
