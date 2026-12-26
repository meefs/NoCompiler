#! target thumb
#! expect twice: accept
# A callee's borrow may state an `i32` field (a word it relies on, such as a function pointer
# in a driver table): each call discharges it from the caller's own field fact, and the fact
# survives a call that cannot write the word, so a second call needs it again and has it.
#: extern fn use_table [t]
#:   in r0: int(t)
#:   borrow t ↦ bytes[8] ro {4: i32(134218017)}
#:   where 4 ∣ t, t + 8 < 4294967296, 0 ≤ t
#:   out r0: int
#:   stack 0
#: fn twice [t]
#:   in r0: int(t)
#:   borrow t ↦ bytes[8] ro {4: i32(134218017)}
#:   where 4 ∣ t, t + 8 < 4294967296, 0 ≤ t
#:   out r0: int
#:   stack 8
.syntax unified
.thumb
.text
.globl twice
.thumb_func
.type twice,%function
twice:
    push {r4, lr}
    mov r4, r0
    bl use_table
    mov r0, r4
    bl use_table
    pop {r4, pc}
.size twice, .-twice
