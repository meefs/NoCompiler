#! target thumb
#! expect pka_like: accept
# Two parameter borrows each stated apart from five writable statics that a callee borrows
# with the first one, and the callee states the same of its own: ten disjunctions at entry (1024
# cases together). Each conjunct of a goal is entailed from fewer of them (Lean `entFew`).
#: extern fn process [a] in r0: int(a) borrow a ↦ bytes[24] rw where 4 | a borrow 0x30000000 ↦ bytes[4] rw, 0x30000010 ↦ bytes[4] rw, 0x30000020 ↦ bytes[4] rw, 0x30000030 ↦ bytes[4] rw, 0x30000040 ↦ bytes[4] rw requires (a + (24) <= 0x30000000 || 0x30000000 + 4 <= a), (a + (24) <= 0x30000010 || 0x30000010 + 4 <= a), (a + (24) <= 0x30000020 || 0x30000020 + 4 <= a), (a + (24) <= 0x30000030 || 0x30000030 + 4 <= a), (a + (24) <= 0x30000040 || 0x30000040 + 4 <= a) stack 8
#: fn pka_like [p, q]
#:   in r0: int(p), r1: int(q)
#:   borrow p ↦ bytes[24] rw, q ↦ bytes[20] ro
#:   where 4 | p, 4 | q
#:   borrow 0x30000000 ↦ bytes[4] rw, 0x30000010 ↦ bytes[4] rw, 0x30000020 ↦ bytes[4] rw, 0x30000030 ↦ bytes[4] rw, 0x30000040 ↦ bytes[4] rw
#:   requires (p + (24) <= 0x30000000 || 0x30000000 + 4 <= p), (p + (24) <= 0x30000010 || 0x30000010 + 4 <= p), (p + (24) <= 0x30000020 || 0x30000020 + 4 <= p), (p + (24) <= 0x30000030 || 0x30000030 + 4 <= p), (p + (24) <= 0x30000040 || 0x30000040 + 4 <= p), (q + (20) <= 0x30000000 || 0x30000000 + 4 <= q), (q + (20) <= 0x30000010 || 0x30000010 + 4 <= q), (q + (20) <= 0x30000020 || 0x30000020 + 4 <= q), (q + (20) <= 0x30000030 || 0x30000030 + 4 <= q), (q + (20) <= 0x30000040 || 0x30000040 + 4 <= q)
#:   stack 16
.syntax unified
.thumb
.text
.globl pka_like
.thumb_func
.type pka_like,%function
pka_like:
    push {r4, lr}
    ldr r4, [r1, #16]
    str r4, [r0, #8]
    bl process
    pop {r4, pc}
.size pka_like, .-pka_like
.globl process
.thumb_func
.type process,%function
process:
    bx lr
.size process, .-process
