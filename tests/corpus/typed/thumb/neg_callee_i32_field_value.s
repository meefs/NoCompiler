#! target thumb
#! expect other_value: reject call-cap
# The caller's field fact must give the callee's `i32` field its value (modulo 2^32).
#: extern fn use_table [t]
#:   in r0: int(t)
#:   borrow t ↦ bytes[8] ro {4: i32(134218017)}
#:   where 4 ∣ t, t + 8 < 4294967296, 0 ≤ t
#:   out r0: int
#:   stack 0
#: fn other_value [t]
#:   in r0: int(t)
#:   borrow t ↦ bytes[8] ro {4: i32(134218019)}
#:   where 4 ∣ t, t + 8 < 4294967296, 0 ≤ t
#:   out r0: int
#:   stack 8
.syntax unified
.thumb
.text
.globl other_value
.thumb_func
.type other_value,%function
other_value:
    push {r4, lr}
    bl use_table
    pop {r4, pc}
.size other_value, .-other_value
