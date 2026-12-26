#! target thumb
#! expect call_stack_arg: reject call-inst
# A call of a function with stacked arguments is not supported: its parameters named only by
# i32 fields of the argument area are not inferred (nor would the fields be established).
#: fn call_stack_arg [q]
#:   in r0: int(q)
#:   borrow q ↦ bytes[8] rw
#:   where 4 ∣ q
#:   stack 16
#: fn take5 [a, b, c, d, p, args]
#:   in r0: int(a), r1: int(b), r2: int(c), r3: int(d), sp: int(args)
#:   borrow p ↦ bytes[8] rw, args ↦ bytes[4] ro {0: i32(p)}
#:   where 4 ∣ p, 8 ∣ args
#:   stack 0
.syntax unified
.thumb
.text
.globl call_stack_arg
.thumb_func
.type call_stack_arg,%function
call_stack_arg:
    push {r4, lr}
    sub sp, #8
    str r0, [sp]
    movs r0, #1
    movs r1, #2
    movs r2, #3
    movs r3, #4
    bl take5
    add sp, #8
    pop {r4, pc}
.size call_stack_arg, .-call_stack_arg

.syntax unified
.thumb
.text
.globl take5
.thumb_func
.type take5,%function
take5:
    ldr r12, [sp]
    str r0, [r12]
    bx lr
.size take5, .-take5
