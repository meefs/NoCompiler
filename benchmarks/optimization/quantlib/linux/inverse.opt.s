    fmadd d1, d1, d3, d4
    fmadd d2, d2, d3, d5
    fmov d4, #1.00000000
    fmul d0, d0, d1
    fmadd d1, d2, d3, d4
    fdiv d0, d0, d1
