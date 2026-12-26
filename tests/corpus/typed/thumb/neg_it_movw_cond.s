#! target thumb
#! expect neg_it_movw_cond: reject profile
#: fn neg_it_movw_cond [dst, s]
#:   in r0: int(dst), r1: int(s)
#:   borrow dst ↦ bytes[4] rw
#:   where 4 ∣ dst
#:   stack 0
.syntax unified
.thumb
.text
.globl neg_it_movw_cond
.thumb_func
.type neg_it_movw_cond,%function
neg_it_movw_cond:
    @ the predicated movw's condition is not the IT block's
    movw r3, #0
    cmp r1, #7
    it gt
    movwle r3, #4
    str r3, [r0]
    bx lr
.size neg_it_movw_cond, .-neg_it_movw_cond
