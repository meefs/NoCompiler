    fmadd d1, d1, d2, d4
    fmov d4, #1.00000000
    fmadd d3, d3, d2, d5
    fmul d0, d0, d1
    fmadd d1, d3, d2, d4
    fdiv d0, d0, d1
