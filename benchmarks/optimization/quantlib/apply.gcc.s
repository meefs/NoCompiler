    lsl x1, x1, #3
    add w19, w19, #1
    ldr x2, [x22]
    ldr x0, [x26, x1]
    ldr d2, [x24, x1]
    ldr d1, [x2, x1]
    ldr d31, [x2, x0, lsl #3]
    ldr x3, [x27, x1]
    fmul d1, d2, d1
    ldr d0, [x23, x1]
    ldr d30, [x25, x1]
    ldr d29, [x2, x3, lsl #3]
    fmadd d31, d0, d31, d1
    ldr x0, [x21]
    fmadd d29, d30, d29, d31
    str d29, [x0, x1]
