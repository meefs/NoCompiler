#! target thumb
#! expect stack_arg: accept
# AAPCS32: a fifth argument is the word at the entry sp, named by an i32 field of the caller's
# argument area; here a pointer the function stores through.
#: fn stack_arg [a, b, c, d, p, args]
#:   in r0: int(a), r1: int(b), r2: int(c), r3: int(d), sp: int(args)
#:   borrow p ↦ bytes[8] rw, args ↦ bytes[4] ro {0: i32(p)}
#:   where 4 ∣ p, 8 ∣ args
#:   stack 0
.syntax unified
.thumb
.text
.globl stack_arg
.thumb_func
.type stack_arg,%function
stack_arg:
    ldr r12, [sp]
    str r0, [r12, #4]
    bx lr
.size stack_arg, .-stack_arg
