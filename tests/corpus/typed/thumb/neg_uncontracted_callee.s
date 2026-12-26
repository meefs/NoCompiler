#! target thumb
#! expect calls_unknown: reject call-sig
# A callee with neither a body in the group nor a contract: the caller is rejected on its own.
#: fn calls_unknown [x]
#:   in r0: int(x)
#:   out r0: int
#:   stack 8
.syntax unified
.thumb
.text
.globl calls_unknown
.thumb_func
.type calls_unknown,%function
calls_unknown:
    push {r4, lr}
    bl unknown
    pop {r4, pc}
.size calls_unknown, .-calls_unknown
