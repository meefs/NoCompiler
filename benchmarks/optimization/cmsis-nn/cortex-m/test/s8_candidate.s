#! target thumb
#: fn arm_s8_to_s16_unordered_with_offset [x,y,n,o]
#:   in r0: int(x), r1: int(y), r2: int(n), r3: int(o)
#:   borrow x ↦ bytes[n] ro, y ↦ bytes[2*n] rw
#:   where 4 ∣ x, 4 ∣ y, 0 ≤ n, n < 2147483648
#:   stack 16
@ CMSIS-NN Cortex-M7 arm_s8_to_s16_unordered_with_offset
@ SPDX-License-Identifier: Apache-2.0
.syntax unified
.thumb
.text
.global arm_s8_to_s16_unordered_with_offset
.thumb_func
arm_s8_to_s16_unordered_with_offset:
    push {r4, r5, r7, lr}
    asr.w lr, r2, #2
    pkhbt r12, r3, r3, lsl #16
    cmp.w lr, #1
    blt .L30
    subs r1, #8
    subs r0, #4
.L14:
    #: inv [a,b,k] r0: int(a), r1: int(b), r2: int(n), r3: int(o), lr: int(k), sp: int(entry_sp - 16), [sp, 4]: int(entry_r4), [sp + 4, 4]: int(entry_r5), [sp + 8, 4]: int(entry_r7), [sp + 12, 4]: int(entry_lr)
    #:   where 0 ≤ n, n < 2147483648, 4 ∣ a, 4 ∣ b, x ≤ a + 4, y ≤ b + 8, 4 ∣ a + 4 - x, b + 8 - y = 2*(a + 4 - x), 1 ≤ k, a + 4 + 4*k ≤ x + n, x + n < a + 4 + 4*k + 4 decreases k
    ldr r4, [r0, #4]!
    sxtab16 r5, r12, r4
    str r5, [r1, #8]!
    sxtab16 r4, r12, r4, ror #8
    str r4, [r1, #4]
    subs.w lr, lr, #1
    bne .L14
    adds r1, #8
    adds r0, #4
.L30:
    #: join [a,b] r0: int(a), r1: int(b), r2: int(n), r3: int(o), sp: int(entry_sp - 16), [sp, 4]: int(entry_r4), [sp + 4, 4]: int(entry_r5), [sp + 8, 4]: int(entry_r7), [sp + 12, 4]: int(entry_lr)
    #:   where 0 ≤ n, n < 2147483648, 4 ∣ a, 4 ∣ b, x ≤ a, y ≤ b, 4 ∣ a - x, b - y = 2*(a - x), a ≤ x + n, x + n < a + 4
    asrs r5, r2, #31
    add.w r5, r2, r5, lsr #30
    bic r5, r5, #3
    subs r2, r2, r5
    cmp r2, #1
    blt .L6a
    ands r2, r2, #3
    beq .L6a
    ldrsb.w r5, [r0]
    cmp r2, #1
    add r5, r3
    strh r5, [r1]
    beq .L6a
    ldrsb.w r5, [r0, #1]
    cmp r2, #2
    add.w r2, r3, r5
    strh r2, [r1, #2]
    it eq
    popeq {r4, r5, r7, pc}
    ldrsb.w r0, [r0, #2]
    add r0, r3
    strh r0, [r1, #4]
.L6a:
    #: join sp: int(entry_sp - 16), [sp, 4]: int(entry_r4), [sp + 4, 4]: int(entry_r5), [sp + 8, 4]: int(entry_r7), [sp + 12, 4]: int(entry_lr)
    pop {r4, r5, r7, pc}
    udf #0
    udf #0
    udf #0
    udf #0
    udf #0
    udf #0
.size arm_s8_to_s16_unordered_with_offset, .-arm_s8_to_s16_unordered_with_offset
