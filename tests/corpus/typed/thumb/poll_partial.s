#! target thumb
#! expect wait_ready: accept
#: partial fn wait_ready [reg]
#:   in r0: int(reg)
#:   borrow reg ↦ bytes[4] ro
#:   where 4 ∣ reg
#:   out r0: int(0)
#:   stack 0
.syntax unified
.thumb
.text
@ `while (!(*reg & 1));`: a polling loop with no measure, accepted as `partial`.
.globl wait_ready
.thumb_func
.type wait_ready,%function
wait_ready:
.Lpoll:
    #: inv [] r0: int(reg)
    ldr r1, [r0]
    lsls r1, r1, #31
    beq .Lpoll
    movs r0, #0
    bx lr
.size wait_ready, .-wait_ready
