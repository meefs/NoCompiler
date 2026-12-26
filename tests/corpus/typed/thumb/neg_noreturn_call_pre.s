#! target thumb
#! expect lend_short: reject call-cap
#: partial fn lend_short [p]
#:   in r0: int(p)
#:   borrow p ↦ bytes[4] rw
#:   where 4 ∣ p
#:   stack 8
#: partial fn clear_and_die [q]
#:   in r0: int(q)
#:   borrow q ↦ bytes[8] rw
#:   where 4 ∣ q
#:   ensures false
#:   stack 0
.syntax unified
.thumb
.text
@ The callee never returns, but its precondition still has to hold at the call:
@ it borrows 8 bytes where the caller has only 4.
.globl lend_short
.thumb_func
.type lend_short,%function
lend_short:
    push {r7, lr}
    bl clear_and_die
    udf #254
.size lend_short, .-lend_short
.globl clear_and_die
.thumb_func
.type clear_and_die,%function
clear_and_die:
    movs r1, #0
    str r1, [r0]
    str r1, [r0, #4]
.Lspin:
    #: inv []
    b .Lspin
.size clear_and_die, .-clear_and_die
