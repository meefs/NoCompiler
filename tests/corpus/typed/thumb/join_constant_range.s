#! target thumb
#! expect pick: accept
#! expect pick_masked: accept
# A register with different constants on the edges into a join is a fresh value in their range
# (20 <= x <= 32), and one that every edge has below 2^8 is a byte: enough for a callee whose
# parameter is a byte. Each edge is checked against the join (in Lean too).
#: fn digest [x]
#:   in r0: int(x)
#:   where 0 <= x < 256
#:   stack 0
#: fn pick [a]
#:   in r0: int(a)
#:   stack 8
#: fn pick_masked [a, b]
#:   in r0: int(a), r1: int(b)
#:   where 0 <= a < 4294967296, 0 <= b < 4294967296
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
    movs r0, #28
    b .Lpick_call
.Lpick_20:
    movs r0, #20
    cmp r1, #1
    it eq
    moveq r0, #32
.Lpick_call:
    bl digest
    pop {r7, pc}
.globl pick_masked
.thumb_func
.type pick_masked,%function
pick_masked:
    push {r7, lr}
    cmp r0, #0
    beq .Lmasked_b
    and r0, r0, #255
    b .Lmasked_call
.Lmasked_b:
    uxtb r0, r1
.Lmasked_call:
    bl digest
    pop {r7, pc}
