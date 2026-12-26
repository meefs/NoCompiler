#! target thumb
#! expect pass_flag: accept
# A callee's fifth argument is passed on the stack (`sp_args ↦ {0: i32(x4)}`): its parameter is
# bound to the caller's stack slot at that address, and the field holds by that slot.
#: extern fn take5 [x0, x4, sp_args] in r0: int(x0), r1: int, r2: int, r3: int, sp: int(sp_args) borrow sp_args ↦ bytes[4] ro {0: i32(x4)} where 0 <= x4 < 2, 8 | sp_args stack 8
#: fn pass_flag [x]
#:   in r0: int(x)
#:   stack 24
.syntax unified
.thumb
.text
.globl pass_flag
.thumb_func
.type pass_flag,%function
pass_flag:
    push {r7, lr}
    sub sp, #8
    movs r1, #1
    str r1, [sp]
    movs r2, #0
    movs r3, #0
    bl take5
    add sp, #8
    pop {r7, pc}
.size pass_flag, .-pass_flag
.globl take5
.thumb_func
.type take5,%function
take5:
    bx lr
.size take5, .-take5
