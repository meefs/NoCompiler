#! target thumb
#: fn arm_mult_q15 [x,y,z,n]
#:   in r0: int(x), r1: int(y), r2: int(z), r3: int(n)
#:   borrow x ↦ bytes[2*n] ro, y ↦ bytes[2*n] ro, z ↦ bytes[2*n] rw
#:   where 4 ∣ x, 4 ∣ y, 4 ∣ z, 0 ≤ n, n < 4294967296
#:   stack 20
@ CMSIS-DSP arm_mult_q15.c, 9f64ba31591e527c505951943b4b95b0eb2f834b
@ Copyright (C) 2010-2021 ARM Limited or its affiliates. All rights reserved.
@ SPDX-License-Identifier: Apache-2.0
.syntax unified
.thumb
.text
.global arm_mult_q15
.thumb_func
arm_mult_q15:
    push {r4, r5, r6, r7, lr}
    lsrs.w r12, r3, #2
    beq .L66
    subs r2, #8
    nop
    nop
    nop
.L10:
    #: inv [a,b,c,k] r0: int(a), r1: int(b), r2: int(c), r3: int(n), r12: int(k), sp: int(entry_sp - 20), [sp, 4]: int(entry_r4), [sp + 4, 4]: int(entry_r5), [sp + 8, 4]: int(entry_r6), [sp + 12, 4]: int(entry_r7), [sp + 16, 4]: int(entry_lr)
    #:   where 0 ≤ n, n < 4294967296, 4 ∣ a, 4 ∣ b, 4 ∣ c, x ≤ a, y ≤ b, z ≤ c + 8, 8 ∣ a - x, a - x = b - y, a - x = c + 8 - z, 1 ≤ k, a + 8*k ≤ x + 2*n, x + 2*n < a + 8*k + 8 decreases k
    add.w lr, r0, #8
    ldr r5, [r0]
    ldr r0, [r0, #4]
    ldr r6, [r1]
    add.w r4, r1, #8
    ldr r1, [r1, #4]
    smultt r7, r6, r5
    smulbb r5, r6, r5
    smultt r6, r1, r0
    asrs r7, r7, #15
    smulbb r0, r1, r0
    ssat r1, #16, r5, asr #15
    ssat r5, #16, r7
    ssat r6, #16, r6, asr #15
    ssat r0, #16, r0, asr #15
    b .L48
    movs r0, r0
    movs r0, r0
.L48:
    pkhbt r1, r1, r5, lsl #16
    str r1, [r2, #8]!
    subs.w r12, r12, #1
    mov r1, r4
    pkhbt r0, r0, r6, lsl #16
    str r0, [r2, #4]
    mov r0, lr
    bne .L10
    adds r2, #8
    mov r1, r4
    mov r0, lr
.L66:
    #: join [a,b,c] r0: int(a), r1: int(b), r2: int(c), r3: int(n), sp: int(entry_sp - 20), [sp, 4]: int(entry_r4), [sp + 4, 4]: int(entry_r5), [sp + 8, 4]: int(entry_r6), [sp + 12, 4]: int(entry_r7), [sp + 16, 4]: int(entry_lr)
    #:   where 0 ≤ n, n < 4294967296, 4 ∣ a, 4 ∣ b, 4 ∣ c, x ≤ a, y ≤ b, z ≤ c, 8 ∣ a - x, a - x = b - y, a - x = c - z, a ≤ x + 2*n, x + 2*n < a + 8
    ands r3, r3, #3
    beq .Lac
    ldrsh.w r7, [r0]
    ldrsh.w r6, [r1]
    muls r7, r6, r7
    asrs r7, r7, #15
    ssat r7, #16, r7
    cmp r3, #1
    strh r7, [r2]
    beq .Lac
    ldrsh.w r7, [r0, #2]
    ldrsh.w r6, [r1, #2]
    muls r7, r6, r7
    asrs r7, r7, #15
    ssat r7, #16, r7
    cmp r3, #2
    strh r7, [r2, #2]
    it eq
    popeq {r4, r5, r6, r7, pc}
    ldrsh.w r0, [r0, #4]
    ldrsh.w r1, [r1, #4]
    muls r0, r1, r0
    asrs r0, r0, #15
    ssat r0, #16, r0
    strh r0, [r2, #4]
.Lac:
    #: join sp: int(entry_sp - 20), [sp, 4]: int(entry_r4), [sp + 4, 4]: int(entry_r5), [sp + 8, 4]: int(entry_r6), [sp + 12, 4]: int(entry_r7), [sp + 16, 4]: int(entry_lr)
    pop {r4, r5, r6, r7, pc}
.size arm_mult_q15, .-arm_mult_q15
