// sum with an index counting up and the loop test on it
	.text
	.globl	sum
	.type sum,@function
	.p2align	2
#: fn sum [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  8 ∣ ρ
#:   out    x0: int
#:   stack  0
sum:
	cbz	x1, .Lz
	mov	x8, #0
	mov	x9, #0
.Lloop:
	#: inv [k] x0: int(ρ), x1: int(n), x8: int(n − k), x9: int where 1 ≤ k ≤ n decreases k
	ldr	x10, [x0, x8, lsl #3]
	add	x8, x8, #1
	add	x9, x9, x10
	cmp	x1, x8
	b.ne	.Lloop
	mov	x0, x9
	ret
.Lz:
	mov	x0, #0
	ret
	.size sum, .-sum
