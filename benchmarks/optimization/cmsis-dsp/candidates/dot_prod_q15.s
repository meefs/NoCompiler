#! target thumb
#: fn dot_prod_q15_candidate [x,y,n,p]
#:   in r0: int(x), r1: int(y), r2: int(n), r3: int(p)
#:   borrow x ↦ bytes[2*n] ro, y ↦ bytes[2*n] ro, p ↦ bytes[8] rw
#:   where 4 ∣ x, 4 ∣ y, 4 ∣ p, 0 ≤ n, n < 4294967296
#:   stack 16
.syntax unified
.thumb
.text
.global dot_prod_q15_candidate
.thumb_func
dot_prod_q15_candidate:
    push {r4, r5, r6, lr}
    mov.w r12, #0
    mov.w lr, #0
    lsrs r4, r2, #2
    beq .Ltail
.Lgroups:
    #: inv [a,b,k] r0: int(a), r1: int(b), r2: int(n), r3: int(p), r4: int(k), sp: int(entry_sp - 16), [sp, 4]: int(entry_r4), [sp + 4, 4]: int(entry_r5), [sp + 8, 4]: int(entry_r6), [sp + 12, 4]: int(entry_lr)
    #:   where 4 ∣ p, 0 ≤ n, n < 4294967296, 4 ∣ a, 4 ∣ b, x ≤ a, y ≤ b, 8 ∣ a - x, 8 ∣ b - y, a - x = b - y, 1 ≤ k, a + 8*k ≤ x + 2*n, x + 2*n < a + 8*k + 8 decreases k
    ldr r5, [r0]
    ldr r6, [r1]
    smlald r12, lr, r5, r6
    ldr r5, [r0, #4]
    ldr r6, [r1, #4]
    adds r0, #8
    adds r1, #8
    subs r4, #1
    smlald r12, lr, r5, r6
    bne .Lgroups
.Ltail:
    #: join [a,b] r0: int(a), r1: int(b), r2: int(n), r3: int(p), sp: int(entry_sp - 16), [sp, 4]: int(entry_r4), [sp + 4, 4]: int(entry_r5), [sp + 8, 4]: int(entry_r6), [sp + 12, 4]: int(entry_lr)
    #:   where 4 ∣ p, 0 ≤ n, n < 4294967296, 4 ∣ a, 4 ∣ b, x ≤ a, y ≤ b, 8 ∣ a - x, 8 ∣ b - y, a - x = b - y, a ≤ x + 2*n, x + 2*n < a + 8
    ands r2, r2, #3
    beq .Lstore
    ldrsh.w r4, [r0]
    ldrsh.w r5, [r1]
    cmp r2, #1
    smlalbb r12, lr, r5, r4
    beq .Lstore
    ldrsh.w r4, [r0, #2]
    ldrsh.w r5, [r1, #2]
    cmp r2, #2
    smlalbb r12, lr, r5, r4
    beq .Lstore
    ldrsh.w r0, [r0, #4]
    ldrsh.w r1, [r1, #4]
    smlalbb r12, lr, r1, r0
.Lstore:
    #: join r3: int(p), sp: int(entry_sp - 16), [sp, 4]: int(entry_r4), [sp + 4, 4]: int(entry_r5), [sp + 8, 4]: int(entry_r6), [sp + 12, 4]: int(entry_lr) where 4 ∣ p
    strd r12, lr, [r3]
    pop {r4, r5, r6, pc}
.size dot_prod_q15_candidate, .-dot_prod_q15_candidate
