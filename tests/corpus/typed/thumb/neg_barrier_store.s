#! target thumb
#! expect neg_barrier_store: reject mem-write
#: fn neg_barrier_store [dst, v]
#:   in r0: int(dst), r1: int(v)
#:   borrow dst ↦ bytes[4] rw
#:   where 4 ∣ dst
#:   stack 0
.syntax unified
.thumb
.text
.globl neg_barrier_store
.thumb_func
.type neg_barrier_store,%function
neg_barrier_store:
    dsb sy
    str r1, [r0, #4]
    dmb sy
    bx lr
.size neg_barrier_store, .-neg_barrier_store
