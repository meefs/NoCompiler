#! target thumb
#! expect barrier_store: accept
#: fn barrier_store [dst, v]
#:   in r0: int(dst), r1: int(v)
#:   borrow dst ↦ bytes[4] rw
#:   where 4 ∣ dst
#:   stack 0
.syntax unified
.thumb
.text
.globl barrier_store
.thumb_func
.type barrier_store,%function
barrier_store:
    dsb sy
    str r1, [r0]
    dmb sy
    isb sy
    bx lr
.size barrier_store, .-barrier_store
