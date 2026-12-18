#! target thumb
#: fn arm_power_q15 [x,n,p]
#:   in r0: int(x), r1: int(n), r2: int(p)
#:   borrow x ↦ bytes[2*n] ro, p ↦ bytes[8] rw
#:   where 4 ∣ x, 4 ∣ p, 0 ≤ n, n < 4294967296
#:   stack 8
@ CMSIS-DSP arm_power_q15.c, 9f64ba31591e527c505951943b4b95b0eb2f834b
@ Copyright (C) 2010-2021 ARM Limited or its affiliates. All rights reserved.
@ SPDX-License-Identifier: Apache-2.0
@ Disassembled Cortex-M7 baseline from build.sh, with local branch labels.
.syntax unified
.thumb
.text
.global arm_power_q15
.thumb_func
arm_power_q15:
    push {r4, lr}
    mov.w r12, #0
    movs r3, #0
    lsrs.w lr, r1, #2
    beq .L2a
    nop
.L10:
    #: inv [a,k] r0: int(a), r1: int(n), r2: int(p), lr: int(k), sp: int(entry_sp - 8), [sp, 4]: int(entry_r4), [sp + 4, 4]: int(entry_lr)
    #:   where 4 ∣ p, 0 ≤ n, n < 4294967296, 4 ∣ a, x ≤ a, 8 ∣ a - x, 1 ≤ k, a + 8*k ≤ x + 2*n, x + 2*n < a + 8*k + 8 decreases k
    ldr r4, [r0]
    smlald r12, r3, r4, r4
    add.w r4, r0, #8
    ldr r0, [r0, #4]
    subs.w lr, lr, #1
    smlald r12, r3, r0, r0
    mov r0, r4
    bne .L10
    mov r0, r4
.L2a:
    #: join [a,u,v] r12: int(u), r3: int(v), r0: int(a), r1: int(n), r2: int(p), sp: int(entry_sp - 8), [sp, 4]: int(entry_r4), [sp + 4, 4]: int(entry_lr)
    #:   where 4 ∣ p, 0 ≤ n, n < 4294967296, 4 ∣ a, x ≤ a, 8 ∣ a - x, a ≤ x + 2*n, x + 2*n < a + 8
    ands r1, r1, #3
    beq .L62
    ldrsh.w r4, [r0]
    muls r4, r4, r4
    adds.w r12, r12, r4
    adc r3, r3, #0
    cmp r1, #1
    beq .L62
    ldrsh.w r4, [r0, #2]
    muls r4, r4, r4
    adds.w r12, r12, r4
    adc r3, r3, #0
    cmp r1, #2
    beq .L62
    ldrsh.w r0, [r0, #4]
    muls r0, r0, r0
    adds.w r12, r12, r0
    adc r3, r3, #0
.L62:
    #: join r2: int(p), sp: int(entry_sp - 8), [sp, 4]: int(entry_r4), [sp + 4, 4]: int(entry_lr) where 4 ∣ p
    strd r12, r3, [r2]
    pop {r4, pc}
.size arm_power_q15, .-arm_power_q15
