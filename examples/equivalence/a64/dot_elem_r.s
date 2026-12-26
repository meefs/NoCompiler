// dot_bcast_l.s with the two quads loaded by one LDR d (bytes) and SDOT by element
// (`v1.4b[0]`, `v1.4b[1]`): the same sums. The bytes of a LD1R lane meet the bytes loaded
// whole (cutT, lean/NoCompiler/ISA/AArch64/Rel/VecExec.lean).
	.text
	.globl	f
	.type	f,%function
f:
	ldr	d1, [x0]
	ldr	q2, [x1]
	movi	v0.2d, #0000000000000000
	sdot	v0.4s, v2.16b, v1.4b[0]
	sdot	v0.4s, v2.16b, v1.4b[1]
	str	q0, [x2]
	ret
	.size	f, .-f
