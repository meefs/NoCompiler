#! target thumb
#! expect total_dies: reject call-partial
#: fn total_dies []
#:   stack 8
#: partial fn spin []
#:   ensures false
#:   stack 0
.syntax unified
.thumb
.text
@ A total function cannot call one that never returns: it would not terminate.
.globl total_dies
.thumb_func
.type total_dies,%function
total_dies:
    push {r7, lr}
    bl spin
    udf #254
.size total_dies, .-total_dies
.globl spin
.thumb_func
.type spin,%function
spin:
    #: inv []
    b spin
.size spin, .-spin
