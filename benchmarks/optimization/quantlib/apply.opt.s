    lsl x9, x8, #3
    ldr x10, [x20]
    ldr d1, [x28, x8, lsl #3]
    ldr x11, [x23, x8, lsl #3]
    ldr d0, [x10, x8, lsl #3]
    ldr d3, [x27, x9]
    ldr x12, [x25, x9]
    ldr d2, [x10, x11, lsl #3]
    fmul d0, d0, d1
    add w26, w8, #1
    ldr d1, [x10, x12, lsl #3]
    fmadd d0, d2, d3, d0
    ldr d2, [x24, x9]
    fmadd d0, d1, d2, d0
    str d0, [x22, x9]
