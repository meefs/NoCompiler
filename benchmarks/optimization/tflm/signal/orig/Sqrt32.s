    .text
    .globl Sqrt32
    .p2align 2
    .type Sqrt32,%function
Sqrt32:
.LSqrt32_0:
    cbz w0, .LSqrt32_88
    stp x29, x30, [sp, #-32]!
    str x19, [sp, #16]
    mov x29, sp
    mov w19, w0
    bl .LSqrt32_0 + 0x22088  // _ZN6tflite11tflm_signal20MostSignificantBit32Ej@plt
    mov w8, #32
    sub w8, w8, w0
    orr w9, w8, #0x1
    mov w8, #31
    sub w8, w8, w9
    asr w8, w8, #1
    adds w8, w8, #1
    b.lo .LSqrt32_40
    mov w9, wzr
    b .LSqrt32_70
.LSqrt32_40:
    mov w10, #-2147483648
    lsr w10, w10, w9
    mov w9, wzr
.LSqrt32_4c:
    add w11, w10, w9
    sub w8, w8, #1
    cmp w19, w11
    csel w12, wzr, w10, lo
    csel w11, wzr, w11, lo
    lsr w10, w10, #2
    add w9, w12, w9, lsr #1
    sub w19, w19, w11
    cbnz w8, .LSqrt32_4c
.LSqrt32_70:
    cmp w19, w9
    mov w8, #65535
    ldr x19, [sp, #16]
    ccmp w9, w8, #4, hi
    cinc w0, w9, ne
    ldp x29, x30, [sp], #32
.LSqrt32_88:
    ret 
    .size Sqrt32, .-Sqrt32
