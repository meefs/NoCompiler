#! target thumb
#! expect no_fact: reject call-cap
# A callee's `i32` field must be a field fact of the caller: holding the bytes is not enough.
#: extern fn use_table [t]
#:   in r0: int(t)
#:   borrow t ↦ bytes[8] ro {4: i32(134218017)}
#:   where 4 ∣ t, t + 8 < 4294967296, 0 ≤ t
#:   out r0: int
#:   stack 0
#: fn no_fact [t]
#:   in r0: int(t)
#:   borrow t ↦ bytes[8] ro
#:   where 4 ∣ t, t + 8 < 4294967296, 0 ≤ t
#:   out r0: int
#:   stack 8
.syntax unified
.thumb
.text
.globl no_fact
.thumb_func
.type no_fact,%function
no_fact:
    push {r4, lr}
    bl use_table
    pop {r4, pc}
.size no_fact, .-no_fact
