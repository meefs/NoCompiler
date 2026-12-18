.text
    ldp d2, d1, [x0, #40]
    ldp d4, d3, [x0, #24]
    fmadd d1, d0, d1, d2
    ldp d6, d5, [x0, #8]
    fmadd d1, d0, d1, d3
    fmadd d1, d0, d1, d4
    ldr d7, [x0]
    fmadd d1, d0, d1, d5
    fmadd d1, d0, d1, d6
    fmadd d0, d0, d1, d7
    ret
