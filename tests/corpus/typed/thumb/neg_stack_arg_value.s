#! target thumb
#! expect stack_arg_value: reject mem-write
# The fifth argument at [sp] is the borrowed pointer; [sp] + 8 is past its 8 bytes.
#: fn stack_arg_value [a, b, c, d, p, args]
#:   in r0: int(a), r1: int(b), r2: int(c), r3: int(d), sp: int(args)
#:   borrow p ↦ bytes[8] rw, args ↦ bytes[4] ro {0: i32(p)}
#:   where 4 ∣ p, 8 ∣ args
#:   stack 0
.syntax unified
.thumb
.text
.globl stack_arg_value
.thumb_func
.type stack_arg_value,%function
stack_arg_value:
    ldr r12, [sp]
    str r0, [r12, #8]
    bx lr
.size stack_arg_value, .-stack_arg_value
