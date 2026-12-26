#! target thumb
#! expect die_after_store: reject mem-write
#: partial fn die_after_store [p]
#:   in r0: int(p)
#:   borrow p ↦ bytes[4] rw
#:   where 4 ∣ p
#:   ensures false
#:   stack 0
.syntax unified
.thumb
.text
.globl die_after_store
.thumb_func
.type die_after_store,%function
@ Never returns, but writes past its borrow first.
die_after_store:
    movs r1, #1
    str r1, [r0, #4]
.Lspin:
    #: inv []
    b .Lspin
.size die_after_store, .-die_after_store
