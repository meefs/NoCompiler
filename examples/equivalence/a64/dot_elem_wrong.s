// dot_elem_r.s with the wrong element: the first quad dotted twice (`v1.4b[0]` both times).
	.text
	.globl	f
	.type	f,%function
f:
	ldr	d1, [x0]
	ldr	q2, [x1]
	movi	v0.2d, #0000000000000000
	sdot	v0.4s, v2.16b, v1.4b[0]
	sdot	v0.4s, v2.16b, v1.4b[0]
	str	q0, [x2]
	ret
	.size	f, .-f
