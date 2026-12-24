    mov w3, #24
    sub x1, x5, #1
    ldr x4, [x2, #72]
    umull x0, w0, w3
    ldr x3, [x2, #48]
    ldr x0, [x4, x0]
    cmp x1, #3
