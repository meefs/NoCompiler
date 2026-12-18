.text
    ldp q1, q2, [x0]
    ldp q3, q4, [x1]
    fsub v3.2d, v3.2d, v1.2d
    fsub v4.2d, v4.2d, v2.2d
    fmla v1.2d, v3.2d, v0.d[0]
    fmla v2.2d, v4.2d, v0.d[0]
    stp q1, q2, [x2]
    ret
