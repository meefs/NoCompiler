.text
    ldp d0, d1, [x1]
    ldp d2, d3, [x0]
    fmul d4, d0, d0
    fmul d5, d1, d1
    fadd d4, d4, d5
    fmov d5, #1.0
    fdiv d4, d5, d4
    fmul d5, d2, d0
    fmul d6, d3, d0
    fmadd d5, d3, d1, d5
    fmsub d6, d2, d1, d6
    fmul d5, d5, d4
    fmul d6, d6, d4
    stp d5, d6, [x2]
    ret
