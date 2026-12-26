#! target thumb
#! expect enter: reject cfg
# A plain global label belongs to the function around it: a branch to it from another function
# leaves that function.
#: fn pick [a]
#:   in r0: int(a)
#:   out r0: int
#:   stack 0
#: fn enter [a]
#:   in r0: int(a)
#:   out r0: int
#:   stack 0
.syntax unified
.thumb
.text
.globl pick
.p2align 1
.type pick,%function
.thumb_func
pick:
    cmp r0, #0
    beq .Lpick_zero
    .globl FIH_LABEL_MID
FIH_LABEL_MID:
    movs r0, #1
    bx lr
.Lpick_zero:
    movs r0, #0
    bx lr
.globl enter
.p2align 1
.type enter,%function
.thumb_func
enter:
    b FIH_LABEL_MID
