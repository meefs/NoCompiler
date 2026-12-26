#! target thumb
#! expect stack_arg_write: reject mem-write
# The caller's argument area is read only.
#: fn stack_arg_write [a, b, c, d, p, args]
#:   in r0: int(a), r1: int(b), r2: int(c), r3: int(d), sp: int(args)
#:   borrow p ↦ bytes[8] rw, args ↦ bytes[4] ro {0: i32(p)}
#:   where 4 ∣ p, 8 ∣ args
#:   stack 0
.syntax unified
.thumb
.text
.globl stack_arg_write
.thumb_func
.type stack_arg_write,%function
stack_arg_write:
    str r0, [sp]
    bx lr
.size stack_arg_write, .-stack_arg_write
