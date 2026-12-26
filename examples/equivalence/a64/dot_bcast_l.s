// Two int8 quads of x0 broadcast by LD1R (32-bit lanes), each dotted with the 16 bytes of x1
// (SDOT, vector form), summed into four int32 lanes stored at x2. Pairs with dot_elem_r.s.
	.text
	.globl	f
	.type	f,%function
f:
	ld1r	{ v1.4s }, [x0]
	add	x8, x0, #4
	ld1r	{ v3.4s }, [x8]
	ldr	q2, [x1]
	movi	v0.2d, #0000000000000000
	sdot	v0.4s, v1.16b, v2.16b
	sdot	v0.4s, v3.16b, v2.16b
	str	q0, [x2]
	ret
	.size	f, .-f
