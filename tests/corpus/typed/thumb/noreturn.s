#! target thumb
#! expect spin: accept
#! expect check_or_die: accept
#! expect reset: accept
#: partial fn spin []
#:   ensures false
#:   stack 0
#: partial fn check_or_die [x, y]
#:   in r0: int(x), r1: int(y)
#:   out r0: int(x)
#:   stack 8
#: partial fn reset [scs]
#:   in r0: int(scs)
#:   borrow scs ↦ bytes[4096] rw
#:   where 4 ∣ scs
#:   ensures false
#:   stack 0
.syntax unified
.thumb
.text
.globl spin
.thumb_func
.type spin,%function
spin:
    #: inv []
    b spin
.size spin, .-spin

@ `if (x != y) spin(); return x;`: the code after the call is unreachable (a trap).
.globl check_or_die
.thumb_func
.type check_or_die,%function
check_or_die:
    push {r7, lr}
    cmp r0, r1
    bne .Ldie
    pop {r7, pc}
.Ldie:
    bl spin
    udf #254
.size check_or_die, .-check_or_die

@ NVIC_SystemReset: the AIRCR store, barriers, then wait for the reset forever.
.globl reset
.thumb_func
.type reset,%function
reset:
    dsb sy
    movw r1, #0x0004
    movt r1, #0x05fa
    str r1, [r0, #0xd0c]
    dsb sy
.Lwait:
    #: inv []
    nop
    b .Lwait
.size reset, .-reset
