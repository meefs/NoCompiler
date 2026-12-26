#! target thumb
#! expect claims_noreturn: reject ret-out
#: partial fn claims_noreturn [x]
#:   in r0: int(x)
#:   ensures false
#:   stack 0
.syntax unified
.thumb
.text
.globl claims_noreturn
.thumb_func
.type claims_noreturn,%function
@ Claimed never to return (`ensures false`), but returns when x is zero.
claims_noreturn:
    cbz r0, .Lout
.Lspin:
    #: inv []
    b .Lspin
.Lout:
    bx lr
.size claims_noreturn, .-claims_noreturn
