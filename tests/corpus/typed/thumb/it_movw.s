#! target thumb
#! expect it_movw: accept
#: fn it_movw [dst, s]
#:   in r0: int(dst), r1: int(s)
#:   borrow dst ↦ bytes[8] rw
#:   where 4 ∣ dst
#:   stack 0
.syntax unified
.thumb
.text
.globl it_movw
.thumb_func
.type it_movw,%function
it_movw:
    movw r3, #0
    cmp r1, #7
    it gt
    movwgt r3, #4
    str r3, [r0]
    bx lr
.size it_movw, .-it_movw
