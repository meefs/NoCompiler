.text
    ldp d0, d1, [x0]
    ldp d2, d3, [x1]
    fmul d4, d0, d2
    fmul d5, d1, d2
    fneg d6, d3
    fmadd d4, d1, d6, d4
    fmadd d5, d0, d3, d5
    stp d4, d5, [x2]
    ret
