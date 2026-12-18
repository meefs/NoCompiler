#! target thumb
#: fn _ZN6tflite11tflm_signal8MaxAbs16EPKsi [x,n]
#:   in r0: int(x), r1: int(n)
#:   borrow x ↦ bytes[2*n] ro
#:   where 2 ∣ x, 0 ≤ n, n < 2147483648
#:   out r0: int
#:   stack 16
@ TensorFlow Lite Micro, dfa2fe57c3cb6bb3460dac5e3d001176349ae8f1
@ SPDX-License-Identifier: Apache-2.0
@ Cortex-M7 disassembly from the benchmark archive, with typed annotations.
.syntax unified
.thumb
.text
.globl _ZN6tflite11tflm_signal8MaxAbs16EPKsi
.thumb_func
.type _ZN6tflite11tflm_signal8MaxAbs16EPKsi,%function
_ZN6tflite11tflm_signal8MaxAbs16EPKsi:
.L0:
    cmp r1, #1
.L2:
    blt .L18
.L4:
    push {r4, r5, r6, lr}
.L6:
    cmp r1, #4
.L8:
    and r12, r1, #3
.Lc:
    bhs .L20
.Le:
    movs r3, #0
.L10:
    movs r1, #0
.L12:
    b .L94
.L14:
    nop
.L16:
    nop
.L18:
    movs r3, #0
.L1a:
    sxth r0, r3
.L1c:
    bx lr
.L1e:
    nop
.L20:
    movw r2, #65532
.L24:
    movs r3, #0
.L26:
    movt r2, #32767
.L2a:
    and.w lr, r1, r2
.L2e:
    sub.w r2, r0, #8
.L32:
    movs r1, #0
.L34:
    nop
.L36:
    nop
.L38:
    #: inv [k,b,r] r0: int(x), r1: int(k), r2: int(x + 2*k - 8), lr: int(b), r12: int(r), sp: int(entry_sp - 16), [sp, 4]: int(entry_r4), [sp + 4, 4]: int(entry_r5), [sp + 8, 4]: int(entry_r6), [sp + 12, 4]: int(entry_lr)
    #:   where 2 ∣ x, 0 ≤ n, n < 2147483648, 0 ≤ k, 4 ∣ k, 4 ∣ b, k + 4 ≤ b, b ≤ n, n < b + 4, r = n - b decreases b - k
    ldrsh r4, [r2, #8]!
.L3c:
    adds r1, #4
.L3e:
    sxth r3, r3
.L40:
    mov r5, r3
.L42:
    cmn r4, r3
.L44:
    it lt
.L46:
    rsblt r5, r4, #0
.L48:
    cmp r4, r3
.L4a:
    it gt
.L4c:
    movgt r5, r4
.L4e:
    ldrsh.w r3, [r2, #2]
.L52:
    sxth r4, r5
.L54:
    mov r5, r4
.L56:
    cmn r3, r4
.L58:
    it lt
.L5a:
    rsblt r5, r3, #0
.L5c:
    cmp r3, r4
.L5e:
    ldrsh.w r4, [r2, #4]
.L62:
    it gt
.L64:
    movgt r5, r3
.L66:
    sxth r3, r5
.L68:
    mov r5, r3
.L6a:
    cmn r4, r3
.L6c:
    it lt
.L6e:
    rsblt r5, r4, #0
.L70:
    ldrsh.w r6, [r2, #6]
.L74:
    cmp r4, r3
.L76:
    it gt
.L78:
    movgt r5, r4
.L7a:
    sxth r4, r5
.L7c:
    mov r3, r4
.L7e:
    cmn r6, r4
.L80:
    it lt
.L82:
    rsblt r3, r6, #0
.L84:
    cmp r6, r4
.L86:
    it gt
.L88:
    movgt r3, r6
.L8a:
    cmp lr, r1
.L8c:
    bne .L38
.L8e:
    cmp.w r12, #0
.L92:
    beq .Le6
.L94:
    #: join [k,r] r0: int(x), r1: int(k), r12: int(r), sp: int(entry_sp - 16), [sp, 4]: int(entry_r4), [sp + 4, 4]: int(entry_r5), [sp + 8, 4]: int(entry_r6), [sp + 12, 4]: int(entry_lr)
    #:   where 2 ∣ x, 0 ≤ n, n < 2147483648, 0 ≤ k, k ≤ n, r = n - k, 1 ≤ r, r < 4
    ldrsh.w r2, [r0, r1, lsl #1]
.L98:
    sxth.w lr, r3
.L9c:
    mov r3, lr
.L9e:
    cmn.w r2, lr
.La2:
    it lt
.La4:
    rsblt r3, r2, #0
.La6:
    cmp r2, lr
.La8:
    it gt
.Laa:
    movgt r3, r2
.Lac:
    cmp.w r12, #1
.Lb0:
    sxth r3, r3
.Lb2:
    beq .Le6
.Lb4:
    add.w r0, r0, r1, lsl #1
.Lb8:
    mov r2, r3
.Lba:
    ldrsh.w r1, [r0, #2]
.Lbe:
    cmn r1, r3
.Lc0:
    it lt
.Lc2:
    rsblt r2, r1, #0
.Lc4:
    cmp r1, r3
.Lc6:
    it gt
.Lc8:
    movgt r2, r1
.Lca:
    cmp.w r12, #2
.Lce:
    sxth r3, r2
.Ld0:
    beq .Le6
.Ld2:
    ldrsh.w r0, [r0, #4]
.Ld6:
    mov r1, r3
.Ld8:
    cmn r0, r3
.Lda:
    it lt
.Ldc:
    rsblt r1, r0, #0
.Lde:
    cmp r0, r3
.Le0:
    it gt
.Le2:
    movgt r1, r0
.Le4:
    mov r3, r1
.Le6:
    #: join sp: int(entry_sp - 16), [sp, 4]: int(entry_r4), [sp + 4, 4]: int(entry_r5), [sp + 8, 4]: int(entry_r6), [sp + 12, 4]: int(entry_lr)
    pop.w {r4, r5, r6, lr}
.Lea:
    sxth r0, r3
.Lec:
    bx lr
.size _ZN6tflite11tflm_signal8MaxAbs16EPKsi, .-_ZN6tflite11tflm_signal8MaxAbs16EPKsi
