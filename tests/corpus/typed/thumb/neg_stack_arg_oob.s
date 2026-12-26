#! target thumb
#! expect stack_arg_oob: reject mem-bounds
# Only one stacked argument is lent: [sp, #4] is the caller's frame.
#: fn stack_arg_oob [a, b, c, d, p, args]
#:   in r0: int(a), r1: int(b), r2: int(c), r3: int(d), sp: int(args)
#:   borrow p ↦ bytes[8] rw, args ↦ bytes[4] ro {0: i32(p)}
#:   where 4 ∣ p, 8 ∣ args
#:   stack 0
.syntax unified
.thumb
.text
.globl stack_arg_oob
.thumb_func
.type stack_arg_oob,%function
stack_arg_oob:
    ldr r12, [sp, #4]
    str r0, [r12]
    bx lr
.size stack_arg_oob, .-stack_arg_oob
