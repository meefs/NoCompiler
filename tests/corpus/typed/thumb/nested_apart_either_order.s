#! target thumb
#! expect f: accept
# The apart conditions of a nested borrow, stated in the entry in one order, follow when a call
# needs them in the other order, even among many disjunctive apart facts (the static borrows':
# an exhaustive case split would exceed the search budget). HAL_PKA_ECCMul calling
# PKA_ECCMul_Set.
#: extern fn set_operands [p0, p1, p0_f0, p1_f20, p1_f36] in r0: int(p0), r1: int(p1) borrow p0
#:   |-> bytes[24] ro {0: i32(p0_f0)}, p1 |-> bytes[40] ro {20: i32(p1_f20), 36: i32(p1_f36)}
#:   where 4 | p0, 4 | p1 borrow p0_f0 |-> bytes[6360] rw requires p0_f0 < 2147483648, 4 |
#:   p0_f0, (p0 + (24) <= p0_f0 || p0_f0 + 6360 <= p0), (p1 + (40) <= p0_f0 || p0_f0 + 6360 <=
#:   p1) stack 40
#: fn f [p0, p1, x2, p0_f0, p1_f20, p1_f36] in r0: int(p0), r1: int(p1), r2: int(x2) borrow p0
#:   |-> bytes[24] rw {0: i32(p0_f0)}, p1 |-> bytes[40] ro {20: i32(p1_f20), 36: i32(p1_f36)}
#:   where 4 | p0, 4 | p1, 0 <= x2 < 4294967296 borrow 0x3002004c |-> bytes[4] rw, 0x30020398
#:   |-> bytes[4] rw, 0x3002039c |-> bytes[4] rw, 0x300203a0 |-> bytes[4] rw, 0xe000e000 |->
#:   bytes[4096] rw requires (p0 + (24) <= 0x3002004c || 0x3002004c + 4 <= p0), (p0 + (24) <=
#:   0x30020398 || 0x30020398 + 4 <= p0), (p0 + (24) <= 0x3002039c || 0x3002039c + 4 <= p0), (p0
#:   + (24) <= 0x300203a0 || 0x300203a0 + 4 <= p0), (p0 + (24) <= 0xe000e000 || 0xe000e000 +
#:   4096 <= p0), (p1 + (40) <= 0x3002004c || 0x3002004c + 4 <= p1), (p1 + (40) <= 0x30020398 ||
#:   0x30020398 + 4 <= p1), (p1 + (40) <= 0x3002039c || 0x3002039c + 4 <= p1), (p1 + (40) <=
#:   0x300203a0 || 0x300203a0 + 4 <= p1), (p1 + (40) <= 0xe000e000 || 0xe000e000 + 4096 <= p1)
#:   borrow p0_f0 |-> bytes[6360] rw requires p0_f0 < 2147483648, 4 | p0_f0, (p0 + (24) <= p0_f0
#:   || p0_f0 + 6360 <= p0), (p1 + (40) <= p0_f0 || p0_f0 + 6360 <= p1), (p0_f0 + 6360 <=
#:   0x3002004c || 0x3002004c + 4 <= p0_f0), (p0_f0 + 6360 <= 0x30020398 || 0x30020398 + 4 <=
#:   p0_f0), (p0_f0 + 6360 <= 0x3002039c || 0x3002039c + 4 <= p0_f0), (p0_f0 + 6360 <=
#:   0x300203a0 || 0x300203a0 + 4 <= p0_f0), (p0_f0 + 6360 <= 0xe000e000 || 0xe000e000 + 4096 <=
#:   p0_f0) borrow p1_f20 |-> bytes[1] ro requires p1_f20 < 2147483648, (p0 + (24) <= p1_f20 ||
#:   p1_f20 + 1 <= p0), (p0_f0 + 6360 <= p1_f20 || p1_f20 + 1 <= p0_f0), (p1_f20 + 1 <=
#:   0x3002004c || 0x3002004c + 4 <= p1_f20), (p1_f20 + 1 <= 0x30020398 || 0x30020398 + 4 <=
#:   p1_f20), (p1_f20 + 1 <= 0x3002039c || 0x3002039c + 4 <= p1_f20), (p1_f20 + 1 <= 0x300203a0
#:   || 0x300203a0 + 4 <= p1_f20), (p1_f20 + 1 <= 0xe000e000 || 0xe000e000 + 4096 <= p1_f20)
#:   borrow p1_f36 |-> bytes[1] ro requires p1_f36 < 2147483648, (p0 + (24) <= p1_f36 || p1_f36
#:   + 1 <= p0), (p0_f0 + 6360 <= p1_f36 || p1_f36 + 1 <= p0_f0), (p1_f36 + 1 <= 0x3002004c ||
#:   0x3002004c + 4 <= p1_f36), (p1_f36 + 1 <= 0x30020398 || 0x30020398 + 4 <= p1_f36), (p1_f36
#:   + 1 <= 0x3002039c || 0x3002039c + 4 <= p1_f36), (p1_f36 + 1 <= 0x300203a0 || 0x300203a0 + 4
#:   <= p1_f36), (p1_f36 + 1 <= 0xe000e000 || 0xe000e000 + 4096 <= p1_f36) partial stack 64
.syntax unified
.thumb
.text
.globl f
.type f,%function
.thumb_func
f:
    push {r4, r5, r6, lr}
    mov r4, r2
    mov r5, r1
    mov r6, r0
    bl set_operands
    pop {r4, r5, r6, pc}
.globl set_operands
.type set_operands,%function
.thumb_func
set_operands:
    bx lr
