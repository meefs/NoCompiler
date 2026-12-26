#! target thumb
#! expect pick: reject call-pre
# The constants joined are 20 and 300: the join is 20 <= x <= 300, not a byte.
#: fn digest [x]
#:   in r0: int(x)
#:   where 0 <= x < 256
#:   stack 0
#: fn pick [a]
#:   in r0: int(a)
#:   stack 8
.syntax unified
.thumb
.text
.globl digest
.thumb_func
.type digest,%function
digest:
    bx lr
.globl pick
.thumb_func
.type pick,%function
pick:
    push {r7, lr}
    cmp r0, #0
    beq .Lpick_20
    mov r0, #300
    b .Lpick_call
.Lpick_20:
    movs r0, #20
.Lpick_call:
    bl digest
    pop {r7, pc}
