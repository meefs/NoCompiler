#! target thumb
#! expect last_call: reject cfg
#: partial fn last_call []
#:   stack 8
#: partial fn spin []
#:   ensures false
#:   stack 0
.syntax unified
.thumb
.text
@ The call to a function that never returns ends the function: its return address is
@ the next function's first instruction, so it is not accepted (a trap must follow).
.globl last_call
.thumb_func
.type last_call,%function
last_call:
    push {r7, lr}
    bl spin
.size last_call, .-last_call
.globl spin
.thumb_func
.type spin,%function
spin:
    #: inv []
    b spin
.size spin, .-spin
