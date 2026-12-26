#! target thumb
#! expect store_masked: accept
#! expect masked_state: accept
# PRIMASK: `mrs rd, primask` gives 0 or 1; `msr primask, rn`, `cpsid i` and `cpsie i` have no
# typed effect (the model has no exceptions to mask).
#: fn store_masked [p, v]
#:   in r0: int(p), r1: int(v)
#:   borrow p ↦ bytes[4] rw
#:   where p + 4 < 4294967296, 4 | p
#:   out r0: int
#:   stack 0
#: fn masked_state []
#:   out r0: int(m) where m < 2
#:   stack 0
.syntax unified
.thumb
.text
.globl store_masked
.thumb_func
.type store_masked,%function
store_masked:
    mrs r2, primask
    cpsid i
    str r1, [r0]
    msr primask, r2
    bx lr
.size store_masked, .-store_masked
.globl masked_state
.thumb_func
.type masked_state,%function
masked_state:
    cpsie i
    mrs r0, primask
    bx lr
.size masked_state, .-masked_state
