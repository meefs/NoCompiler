    ldur q31, [x1, #-8]
    add x1, x1, #16
    ldur q30, [x1, #-16]
    and v31.16b, v31.16b, v26.16b
    ldr q29, [x1, #3152]
    and v30.16b, v30.16b, v27.16b
    orr v31.16b, v31.16b, v30.16b
    and v30.16b, v31.16b, v28.16b
    ushr v31.2d, v31.2d, #1
    mov x4, v30.d[1]
    fmov x5, d30
    eor v29.16b, v29.16b, v31.16b
    ldr d30, [x2, x5, lsl #3]
    ldr d31, [x2, x4, lsl #3]
    uzp1 v31.2d, v30.2d, v31.2d
    eor v31.16b, v31.16b, v29.16b
    stur q31, [x1, #-24]
    cmp x3, x1
