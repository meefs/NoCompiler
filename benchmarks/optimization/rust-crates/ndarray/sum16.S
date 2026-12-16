.text
    ldp q0, q1, [x0]
    .irp offset,32,64,96
        ldp q2, q3, [x0, #\offset]
        fadd v0.2d, v0.2d, v2.2d
        fadd v1.2d, v1.2d, v3.2d
    .endr
    fadd v0.2d, v0.2d, v1.2d
    mov d1, v0.d[1]
    fadd d0, d0, d1
    ret
