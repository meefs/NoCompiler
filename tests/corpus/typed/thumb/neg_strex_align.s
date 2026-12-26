#! target thumb
#! expect store_odd: reject mem-write
# A `strexh` address must be 2-aligned even when nothing is stored (else no step).
#: fn store_odd [p]
#:   in r0: int(p)
#:   borrow p ↦ bytes[4] rw
#:   where p + 4 < 4294967296
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl store_odd
.thumb_func
.type store_odd,%function
store_odd:
    movs r1, #0
    strexh r2, r1, [r0]
    mov r0, r2
    bx lr
.size store_odd, .-store_odd
