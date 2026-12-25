	.text
	.p2align 4

// ============================================================================
// Stateless, unconditionally bit-exact AArch64 kernels for QuantLib 1.45.0
//
// Design invariants:
//   - Zero persistent internal state (no caches, no globals, no TLS, no heap).
//   - Every speculative assumption (disjointness, index bounds, IEEE-754
//     finiteness, != -0.0, boundary zeros, 2D transpose layout) is checked at
//     runtime; any failure falls back cleanly to the original scalar loop.
//   - Uses only instructions modeled in NoCompiler's trusted Arm64 ISA model
//     (no vector fdiv.2d; Thomas solver uses 4-way scalar interleaved fdiv).
// ============================================================================

// Branch to \fail if [a, a + alen) overlaps [b, b + blen) or either wraps 2^64.
.macro CHECK_DISJOINT a, alen, b, blen, t1, t2, fail
	adds	\t1, \a, \alen
	b.cs	\fail
	adds	\t2, \b, \blen
	b.cs	\fail
	cmp	\t1, \b
	b.ls	1001f
	cmp	\t2, \a
	b.hi	\fail
1001:
.endm

// Branch to \fail if IEEE-754 double in \dreg is Inf or NaN (exp == 0x7ff).
.macro CHECK_FINITE dreg, tmp, fail
	fmov	\tmp, \dreg
	ubfx	\tmp, \tmp, #52, #11
	cmp	\tmp, #0x7ff
	b.eq	\fail
.endm

// Branch to \fail if IEEE-754 double in \dreg is -0.0 (0x8000000000000000).
.macro CHECK_NOT_NEGZERO dreg, tmp, fail
	fmov	\tmp, \dreg
	eor	\tmp, \tmp, #0x8000000000000000
	cbz	\tmp, \fail
.endm

// ============================================================================
// 1. PathIndependentCache<double>::get (entry 0x16c56a8)
// Shrink-wrapped fast path: 0 stack frame, 0 callee-saved spills.
// Replays the exact original prologue on cold throw exits 0x16c575c / 0x16c58a8.
// ============================================================================
	.globl	nc_cache_get
	.p2align 4
nc_cache_get:
	ldrb	w8, [x0, #88]
	cbz	w8, .Lcache_cold_8a8_0
	ldrb	w8, [x0, #89]
	cbnz	w8, .Lcache_cold_8a8_1
	ldp	x9, x10, [x0, #40]
	ldr	x8, [x0, #8]
	sub	x10, x10, x9
	asr	x10, x10, #3
	cmp	x8, x10
	b.hs	.Lcache_after_loop
.Lcache_loop:
	ldr	d2, [x9, x8, lsl #3]
	fcmp	d2, d0
	b.eq	.Lcache_after_loop
	add	x8, x8, #1
	cmp	x10, x8
	str	x8, [x0, #8]
	b.ne	.Lcache_loop
	mov	x8, x10
.Lcache_after_loop:
	ldr	x10, [x0]
	cmp	x8, x10
	b.ne	.Lcache_check
	mov	x8, xzr
	str	xzr, [x0, #8]
.Lcache_check:
	ldr	d2, [x9, x8, lsl #3]
	fcmp	d2, d0
	b.ne	.Lcache_cold_75c
	ldr	x9, [x0, #64]
	ldr	d2, [x9, x8, lsl #3]
	fcmp	d2, d1
	b.ne	.Lcache_cold_75c
	ldr	x9, [x0, #16]
	add	x0, x9, x8, lsl #3
	ret

.Lcache_cold_75c:
	stp	x29, x30, [sp, #-64]!
	str	x28, [sp, #16]
	stp	x22, x21, [sp, #32]
	stp	x20, x19, [sp, #48]
	mov	x29, sp
	sub	sp, sp, #496
	mov	x19, x0
	b	orig_0x16c575c

.Lcache_cold_8a8_1:
	stp	x29, x30, [sp, #-64]!
	str	x28, [sp, #16]
	stp	x22, x21, [sp, #32]
	stp	x20, x19, [sp, #48]
	mov	x29, sp
	sub	sp, sp, #496
	mov	x19, x0
	b	orig_0x16c58a8

.Lcache_cold_8a8_0:
	stp	x29, x30, [sp, #-64]!
	str	x28, [sp, #16]
	stp	x22, x21, [sp, #32]
	stp	x20, x19, [sp, #48]
	mov	x29, sp
	sub	sp, sp, #496
	b	orig_0x16c58a8

// ============================================================================
// 2. TripleBandLinearOp::mult (entry 0x19e32f4, exit 0x19e3330)
// 2-way NEON .2d exact loop + 15-pair runtime disjointness fallback.
// ============================================================================
	.globl	nc_tb_mult
	.p2align 4
nc_tb_mult:
	ldr	x16, [x19, #56]
	cmp	x8, #2
	b.lo	.Lmult_fb
	lsr	x17, x8, #32
	cbnz	x17, .Lmult_fb
	lsl	x17, x8, #3
	CHECK_DISJOINT x13, x17, x10, x17, x0, x1, .Lmult_fb
	CHECK_DISJOINT x13, x17, x11, x17, x0, x1, .Lmult_fb
	CHECK_DISJOINT x13, x17, x12, x17, x0, x1, .Lmult_fb
	CHECK_DISJOINT x13, x17, x15, x17, x0, x1, .Lmult_fb
	CHECK_DISJOINT x13, x17, x14, x17, x0, x1, .Lmult_fb
	CHECK_DISJOINT x13, x17, x16, x17, x0, x1, .Lmult_fb
	CHECK_DISJOINT x14, x17, x10, x17, x0, x1, .Lmult_fb
	CHECK_DISJOINT x14, x17, x11, x17, x0, x1, .Lmult_fb
	CHECK_DISJOINT x14, x17, x12, x17, x0, x1, .Lmult_fb
	CHECK_DISJOINT x14, x17, x15, x17, x0, x1, .Lmult_fb
	CHECK_DISJOINT x14, x17, x16, x17, x0, x1, .Lmult_fb
	CHECK_DISJOINT x16, x17, x10, x17, x0, x1, .Lmult_fb
	CHECK_DISJOINT x16, x17, x11, x17, x0, x1, .Lmult_fb
	CHECK_DISJOINT x16, x17, x12, x17, x0, x1, .Lmult_fb
	CHECK_DISJOINT x16, x17, x15, x17, x0, x1, .Lmult_fb
	and	x1, x8, #~1
	lsl	x1, x1, #3
	mov	x0, xzr
.Lmult_vec:
	ldr	q0, [x10, x0]
	ldr	q1, [x11, x0]
	fmul	v1.2d, v0.2d, v1.2d
	str	q1, [x13, x0]
	ldr	q1, [x12, x0]
	fmul	v1.2d, v0.2d, v1.2d
	str	q1, [x14, x0]
	ldr	q1, [x15, x0]
	fmul	v0.2d, v0.2d, v1.2d
	str	q0, [x16, x0]
	add	x0, x0, #16
	cmp	x0, x1
	b.lo	.Lmult_vec
	lsr	x9, x0, #3
	cmp	x9, x8
	b.hs	.Lmult_done
.Lmult_fb:
	b	orig_0x19e32f8
.Lmult_done:
	b	orig_0x19e3330

// ============================================================================
// 3. TripleBandLinearOp::apply (entry 0x19ef468, exit 0x19ef534)
// Hoist mesher_->layout()->size() & r.data_ + 2-way NEON .2d exact stencil
// + runtime disjointness + runtime index-bounds (< n) guard!
// ============================================================================
	.globl	nc_tb_apply
	.p2align 4
nc_tb_apply:
	ldr	x19, [x21, #80]
	cbz	x19, .Ltb_fb_after_x19
	ldr	x8, [x19, #8]
	cbz	x8, .Ltb_fb_after_x8
	ldr	x9, [x8]
	cbz	x9, .Ltb_done
	cmp	x9, #2
	b.lo	.Ltb_fb
	lsr	x10, x9, #32
	cbnz	x10, .Ltb_fb
	ldr	x10, [x20]
	lsl	x17, x9, #3
	mov	x14, #8
	add	x15, x21, #80
	CHECK_DISJOINT x22, x17, x15, x14, x0, x1, .Ltb_fb
	add	x15, x19, #8
	CHECK_DISJOINT x22, x17, x15, x14, x0, x1, .Ltb_fb
	CHECK_DISJOINT x22, x17, x8,  x14, x0, x1, .Ltb_fb
	CHECK_DISJOINT x22, x17, x20, x14, x0, x1, .Ltb_fb
	CHECK_DISJOINT x22, x17, x10, x17, x0, x1, .Ltb_fb
	CHECK_DISJOINT x22, x17, x23, x17, x0, x1, .Ltb_fb
	CHECK_DISJOINT x22, x17, x25, x17, x0, x1, .Ltb_fb
	CHECK_DISJOINT x22, x17, x27, x17, x0, x1, .Ltb_fb
	CHECK_DISJOINT x22, x17, x28, x17, x0, x1, .Ltb_fb
	CHECK_DISJOINT x22, x17, x24, x17, x0, x1, .Ltb_fb
	and	x17, x9, #~1
	lsl	x17, x17, #3
	mov	x16, xzr
.Ltb_vec:
	add	x11, x23, x16
	ldp	x11, x14, [x11]
	add	x12, x25, x16
	ldp	x12, x15, [x12]
	// Unconditional bounds check: ensures r[i0], r[i2] stay within [x10, x10+8*n)
	cmp	x11, x9
	ccmp	x14, x9, #2, lo
	ccmp	x12, x9, #2, lo
	ccmp	x15, x9, #2, lo
	b.hs	.Ltb_fb_resume
	ldr	q0, [x10, x16]
	ldr	q1, [x28, x16]
	ldr	d2, [x10, x11, lsl #3]
	ldr	d4, [x10, x14, lsl #3]
	zip1	v2.2d, v2.2d, v4.2d
	ldr	q3, [x27, x16]
	fmul	v0.2d, v0.2d, v1.2d
	ldr	d1, [x10, x12, lsl #3]
	ldr	d5, [x10, x15, lsl #3]
	zip1	v1.2d, v1.2d, v5.2d
	fmla	v0.2d, v2.2d, v3.2d
	ldr	q2, [x24, x16]
	fmla	v0.2d, v1.2d, v2.2d
	str	q0, [x22, x16]
	add	x16, x16, #16
	cmp	x16, x17
	b.lo	.Ltb_vec
	lsr	x0, x16, #3
	cmp	x0, x9
	b.hs	.Ltb_done
.Ltb_fb_resume:
	lsr	x26, x16, #3
.Ltb_fb:
	// x19 and x8 are already loaded and non-null; w26 holds current index
	b	orig_0x19ef478
.Ltb_done:
	b	orig_0x19ef534
.Ltb_fb_after_x19:
	b	orig_0x19ef4cc
.Ltb_fb_after_x8:
	b	orig_0x19ef4fc

// ============================================================================
// 4. NinePointLinearOp::apply (entry 0x19eb1c8, exit 0x19eb26c)
// 2-way NEON .2d exact stencil in Clang's exact 9-term FMA order
// + 18-pair runtime disjointness + runtime index-bounds (< size) guard!
// Hooks 0x19eb1c8 (pre-loop `ldr x19, [x20]`) so original loop head 0x19eb1cc
// stays untouched and multi-iteration fallback never re-enters nc_np_apply.
// ============================================================================
	.globl	nc_np_apply
	.p2align 4
nc_np_apply:
	ldr	x19, [x20]
	cmp	x22, #2
	b.lo	.Lnp_fb
	lsr	x20, x22, #32
	cbnz	x20, .Lnp_fb
	lsl	x20, x22, #3
	CHECK_DISJOINT x0, x20, x19, x20, x21, x23, .Lnp_fb
	CHECK_DISJOINT x0, x20, x1,  x20, x21, x23, .Lnp_fb
	CHECK_DISJOINT x0, x20, x2,  x20, x21, x23, .Lnp_fb
	CHECK_DISJOINT x0, x20, x3,  x20, x21, x23, .Lnp_fb
	CHECK_DISJOINT x0, x20, x4,  x20, x21, x23, .Lnp_fb
	CHECK_DISJOINT x0, x20, x5,  x20, x21, x23, .Lnp_fb
	CHECK_DISJOINT x0, x20, x6,  x20, x21, x23, .Lnp_fb
	CHECK_DISJOINT x0, x20, x7,  x20, x21, x23, .Lnp_fb
	CHECK_DISJOINT x0, x20, x9,  x20, x21, x23, .Lnp_fb
	CHECK_DISJOINT x0, x20, x10, x20, x21, x23, .Lnp_fb
	CHECK_DISJOINT x0, x20, x11, x20, x21, x23, .Lnp_fb
	CHECK_DISJOINT x0, x20, x12, x20, x21, x23, .Lnp_fb
	CHECK_DISJOINT x0, x20, x13, x20, x21, x23, .Lnp_fb
	CHECK_DISJOINT x0, x20, x14, x20, x21, x23, .Lnp_fb
	CHECK_DISJOINT x0, x20, x15, x20, x21, x23, .Lnp_fb
	CHECK_DISJOINT x0, x20, x16, x20, x21, x23, .Lnp_fb
	CHECK_DISJOINT x0, x20, x17, x20, x21, x23, .Lnp_fb
	CHECK_DISJOINT x0, x20, x18, x20, x21, x23, .Lnp_fb

	and	x28, x22, #~1
	lsl	x28, x28, #3
	mov	x20, xzr
.Lnp_vec:
	// Term 0: [x13] * u[[x2]]
	add	x21, x2, x20
	ldp	x21, x23, [x21]
	cmp	x21, x22
	ccmp	x23, x22, #2, lo
	b.hs	.Lnp_fb_resume
	ldr	q0, [x13, x20]
	ldr	d1, [x19, x21, lsl #3]
	ldr	d5, [x19, x23, lsl #3]
	zip1	v1.2d, v1.2d, v5.2d
	fmul	v0.2d, v0.2d, v1.2d

	// Term 1: [x9] * u[[x18]]
	add	x21, x18, x20
	ldp	x21, x23, [x21]
	cmp	x21, x22
	ccmp	x23, x22, #2, lo
	b.hs	.Lnp_fb_resume
	ldr	q2, [x9, x20]
	ldr	d3, [x19, x21, lsl #3]
	ldr	d5, [x19, x23, lsl #3]
	zip1	v3.2d, v3.2d, v5.2d
	fmla	v0.2d, v2.2d, v3.2d

	// Term 2: [x11] * u[[x4]]
	add	x21, x4, x20
	ldp	x21, x23, [x21]
	cmp	x21, x22
	ccmp	x23, x22, #2, lo
	b.hs	.Lnp_fb_resume
	ldr	q1, [x11, x20]
	ldr	d4, [x19, x21, lsl #3]
	ldr	d5, [x19, x23, lsl #3]
	zip1	v4.2d, v4.2d, v5.2d
	fmla	v0.2d, v1.2d, v4.2d

	// Term 3: [x10] * u[[x1]]
	add	x21, x1, x20
	ldp	x21, x23, [x21]
	cmp	x21, x22
	ccmp	x23, x22, #2, lo
	b.hs	.Lnp_fb_resume
	ldr	q2, [x10, x20]
	ldr	d1, [x19, x21, lsl #3]
	ldr	d5, [x19, x23, lsl #3]
	zip1	v1.2d, v1.2d, v5.2d
	fmla	v0.2d, v2.2d, v1.2d

	// Term 4: [x15] * u[i]
	ldr	q3, [x15, x20]
	ldr	q1, [x19, x20]
	fmla	v0.2d, v3.2d, v1.2d

	// Term 5: [x12] * u[[x6]]
	add	x21, x6, x20
	ldp	x21, x23, [x21]
	cmp	x21, x22
	ccmp	x23, x22, #2, lo
	b.hs	.Lnp_fb_resume
	ldr	q1, [x12, x20]
	ldr	d2, [x19, x21, lsl #3]
	ldr	d5, [x19, x23, lsl #3]
	zip1	v2.2d, v2.2d, v5.2d
	fmla	v0.2d, v1.2d, v2.2d

	// Term 6: [x14] * u[[x3]]
	add	x21, x3, x20
	ldp	x21, x23, [x21]
	cmp	x21, x22
	ccmp	x23, x22, #2, lo
	b.hs	.Lnp_fb_resume
	ldr	q1, [x14, x20]
	ldr	d3, [x19, x21, lsl #3]
	ldr	d5, [x19, x23, lsl #3]
	zip1	v3.2d, v3.2d, v5.2d
	fmla	v0.2d, v1.2d, v3.2d

	// Term 7: [x16] * u[[x5]]
	add	x21, x5, x20
	ldp	x21, x23, [x21]
	cmp	x21, x22
	ccmp	x23, x22, #2, lo
	b.hs	.Lnp_fb_resume
	ldr	q2, [x16, x20]
	ldr	d4, [x19, x21, lsl #3]
	ldr	d5, [x19, x23, lsl #3]
	zip1	v4.2d, v4.2d, v5.2d
	fmla	v0.2d, v2.2d, v4.2d

	// Term 8: [x17] * u[[x7]]
	add	x21, x7, x20
	ldp	x21, x23, [x21]
	cmp	x21, x22
	ccmp	x23, x22, #2, lo
	b.hs	.Lnp_fb_resume
	ldr	q1, [x17, x20]
	ldr	d2, [x19, x21, lsl #3]
	ldr	d5, [x19, x23, lsl #3]
	zip1	v2.2d, v2.2d, v5.2d
	fmla	v0.2d, v1.2d, v2.2d

	str	q0, [x0, x20]
	add	x20, x20, #16
	cmp	x20, x28
	b.lo	.Lnp_vec

.Lnp_fb_resume:
	lsr	x8, x20, #3
	cmp	x8, x22
	b.hs	.Lnp_done
.Lnp_fb:
	b	orig_0x19eb1cc
.Lnp_done:
	b	orig_0x19eb26c

// ============================================================================
// 5. TripleBandLinearOp::solve_splitting DIRECT (entry 0x19e6e5c, exit 0x19e6f4c)
// 4-way scalar exact block-split Thomas solver!
// Entry: x19=result, x24=size(>0), x22=this, x23=&r, x25=l, x26=d, x27=u, d9=a, d8=b
// ============================================================================
	.globl	nc_solve_direct
	.p2align 4
nc_solve_direct:
	cmp	x24, #8
	b.lo	.Ldir_fb
	tst	x24, #3
	b.ne	.Ldir_fb
	lsr	x0, x24, #32
	cbnz	x0, .Ldir_fb
	CHECK_FINITE d9, x0, .Ldir_fb
	ldr	x9, [x23]
	ldr	x8, [x22, #64]
	lsl	x0, x24, #3
	// Disjointness: result (x19) and temp (x8) disjoint from each other and r,l,d,u!
	CHECK_DISJOINT x19, x0, x8,  x0, x1, x2, .Ldir_fb
	CHECK_DISJOINT x19, x0, x9,  x0, x1, x2, .Ldir_fb
	CHECK_DISJOINT x19, x0, x25, x0, x1, x2, .Ldir_fb
	CHECK_DISJOINT x19, x0, x26, x0, x1, x2, .Ldir_fb
	CHECK_DISJOINT x19, x0, x27, x0, x1, x2, .Ldir_fb
	CHECK_DISJOINT x8,  x0, x9,  x0, x1, x2, .Ldir_fb
	CHECK_DISJOINT x8,  x0, x25, x0, x1, x2, .Ldir_fb
	CHECK_DISJOINT x8,  x0, x26, x0, x1, x2, .Ldir_fb
	CHECK_DISJOINT x8,  x0, x27, x0, x1, x2, .Ldir_fb

	lsr	x10, x24, #2
	lsl	x11, x10, #3           // qb = 8*q
	lsl	x12, x10, #4           // 2*qb
	add	x13, x12, x11          // 3*qb

	// Check exact IEEE-754 decoupling preconditions at q, 2q, 3q:
	// u[m-1] == ±0.0, l[m] == ±0.0, d[m] finite & != -0.0, r[m] finite & != -0.0
	sub	x1, x11, #8
	ldr	d0, [x27, x1]
	fcmp	d0, #0.0
	b.ne	.Ldir_fb
	ldr	d0, [x25, x11]
	fcmp	d0, #0.0
	b.ne	.Ldir_fb
	ldr	d0, [x26, x11]
	CHECK_FINITE d0, x2, .Ldir_fb
	CHECK_NOT_NEGZERO d0, x2, .Ldir_fb
	ldr	d0, [x9, x11]
	CHECK_FINITE d0, x2, .Ldir_fb
	CHECK_NOT_NEGZERO d0, x2, .Ldir_fb

	sub	x1, x12, #8
	ldr	d0, [x27, x1]
	fcmp	d0, #0.0
	b.ne	.Ldir_fb
	ldr	d0, [x25, x12]
	fcmp	d0, #0.0
	b.ne	.Ldir_fb
	ldr	d0, [x26, x12]
	CHECK_FINITE d0, x2, .Ldir_fb
	CHECK_NOT_NEGZERO d0, x2, .Ldir_fb
	ldr	d0, [x9, x12]
	CHECK_FINITE d0, x2, .Ldir_fb
	CHECK_NOT_NEGZERO d0, x2, .Ldir_fb

	sub	x1, x13, #8
	ldr	d0, [x27, x1]
	fcmp	d0, #0.0
	b.ne	.Ldir_fb
	ldr	d0, [x25, x13]
	fcmp	d0, #0.0
	b.ne	.Ldir_fb
	ldr	d0, [x26, x13]
	CHECK_FINITE d0, x2, .Ldir_fb
	CHECK_NOT_NEGZERO d0, x2, .Ldir_fb
	ldr	d0, [x9, x13]
	CHECK_FINITE d0, x2, .Ldir_fb
	CHECK_NOT_NEGZERO d0, x2, .Ldir_fb

	// === 4-way forward init (j = 0 for all 4 quarters) ===
	fmov	d0, #1.0
	fneg	d2, d9                 // d2 = -a

	ldr	d16, [x26]
	ldr	d17, [x26, x11]
	ldr	d18, [x26, x12]
	ldr	d19, [x26, x13]
	fmadd	d16, d9, d16, d8
	fmadd	d17, d9, d17, d8
	fmadd	d18, d9, d18, d8
	fmadd	d19, d9, d19, d8
	fcmp	d16, #0.0
	b.eq	.Ldir_fb
	fcmp	d17, #0.0
	b.eq	.Ldir_fb
	fcmp	d18, #0.0
	b.eq	.Ldir_fb
	fcmp	d19, #0.0
	b.eq	.Ldir_fb
	fdiv	d16, d0, d16           // b0
	fdiv	d17, d0, d17           // b1
	fdiv	d18, d0, d18           // b2
	fdiv	d19, d0, d19           // b3

	ldr	d20, [x9]
	ldr	d21, [x9, x11]
	ldr	d22, [x9, x12]
	ldr	d23, [x9, x13]
	fmul	d20, d16, d20          // p0 = r[0] * b0
	fmul	d21, d17, d21          // p1 = r[q] * b1
	fmul	d22, d18, d22          // p2 = r[2q] * b2
	fmul	d23, d19, d23          // p3 = r[3q] * b3
	str	d20, [x19]
	str	d21, [x19, x11]
	str	d22, [x19, x12]
	str	d23, [x19, x13]

	mov	x0, xzr
	mov	x1, x11
	mov	x2, x12
	mov	x3, x13
	sub	x14, x11, #8           // end prev offset = qb - 8
.Ldir_fwd:
	ldr	d4, [x27, x0]          // u[j-1]
	ldr	d5, [x27, x1]          // u[q+j-1]
	ldr	d6, [x27, x2]          // u[2q+j-1]
	ldr	d7, [x27, x3]          // u[3q+j-1]
	add	x0, x0, #8
	add	x1, x1, #8
	add	x2, x2, #8
	add	x3, x3, #8
	fmul	d4, d4, d9
	fmul	d5, d5, d9
	fmul	d6, d6, d9
	fmul	d7, d7, d9
	fmul	d16, d16, d4           // t0
	fmul	d17, d17, d5           // t1
	fmul	d18, d18, d6           // t2
	fmul	d19, d19, d7           // t3
	str	d16, [x8, x0]
	str	d17, [x8, x1]
	str	d18, [x8, x2]
	str	d19, [x8, x3]

	ldr	d24, [x26, x0]         // d
	ldr	d25, [x26, x1]
	ldr	d26, [x26, x2]
	ldr	d27, [x26, x3]
	ldr	d28, [x25, x0]         // l
	ldr	d29, [x25, x1]
	ldr	d30, [x25, x2]
	ldr	d31, [x25, x3]
	fmsub	d16, d16, d28, d24
	fmsub	d17, d17, d29, d25
	fmsub	d18, d18, d30, d26
	fmsub	d19, d19, d31, d27
	fmadd	d16, d9, d16, d8
	fmadd	d17, d9, d17, d8
	fmadd	d18, d9, d18, d8
	fmadd	d19, d9, d19, d8
	fcmp	d16, #0.0
	b.eq	.Ldir_fb
	fcmp	d17, #0.0
	b.eq	.Ldir_fb
	fcmp	d18, #0.0
	b.eq	.Ldir_fb
	fcmp	d19, #0.0
	b.eq	.Ldir_fb
	fdiv	d16, d0, d16
	fdiv	d17, d0, d17
	fdiv	d18, d0, d18
	fdiv	d19, d0, d19

	ldr	d24, [x9, x0]          // r
	ldr	d25, [x9, x1]
	ldr	d26, [x9, x2]
	ldr	d27, [x9, x3]
	fmul	d28, d28, d2           // -a * l
	fmul	d29, d29, d2
	fmul	d30, d30, d2
	fmul	d31, d31, d2
	fmadd	d28, d28, d20, d24
	fmadd	d29, d29, d21, d25
	fmadd	d30, d30, d22, d26
	fmadd	d31, d31, d23, d27
	fmul	d20, d16, d28
	fmul	d21, d17, d29
	fmul	d22, d18, d30
	fmul	d23, d19, d31
	str	d20, [x19, x0]
	str	d21, [x19, x1]
	str	d22, [x19, x2]
	str	d23, [x19, x3]
	cmp	x0, x14
	b.lo	.Ldir_fwd

	// Verify boundary b0,b1,b2 finite and p0,p1,p2 finite & != -0.0
	CHECK_FINITE d16, x4, .Ldir_fb
	CHECK_FINITE d17, x4, .Ldir_fb
	CHECK_FINITE d18, x4, .Ldir_fb
	CHECK_FINITE d20, x4, .Ldir_fb
	CHECK_FINITE d21, x4, .Ldir_fb
	CHECK_FINITE d22, x4, .Ldir_fb
	CHECK_NOT_NEGZERO d20, x4, .Ldir_fb
	CHECK_NOT_NEGZERO d21, x4, .Ldir_fb
	CHECK_NOT_NEGZERO d22, x4, .Ldir_fb

	// Write exact temp[q], temp[2q], temp[3q] using actual preceding lane betas
	ldr	d4, [x27, x0]          // u[q-1]
	ldr	d5, [x27, x1]          // u[2q-1]
	ldr	d6, [x27, x2]          // u[3q-1]
	fmul	d4, d4, d9
	fmul	d5, d5, d9
	fmul	d6, d6, d9
	fmul	d4, d16, d4
	fmul	d5, d17, d5
	fmul	d6, d18, d6
	str	d4, [x8, x11]
	str	d5, [x8, x12]
	str	d6, [x8, x13]

	// === 4-way backward sweep: x0 = qb-8 down to 8 ===
.Ldir_bwd:
	ldr	d4, [x8, x0]           // temp[j]
	ldr	d5, [x8, x1]           // temp[q+j]
	ldr	d6, [x8, x2]           // temp[2q+j]
	ldr	d7, [x8, x3]           // temp[3q+j]
	sub	x0, x0, #8
	sub	x1, x1, #8
	sub	x2, x2, #8
	sub	x3, x3, #8
	ldr	d24, [x19, x0]         // res[j-1]
	ldr	d25, [x19, x1]
	ldr	d26, [x19, x2]
	ldr	d27, [x19, x3]
	fmsub	d20, d4, d20, d24
	fmsub	d21, d5, d21, d25
	fmsub	d22, d6, d22, d26
	fmsub	d23, d7, d23, d27
	str	d20, [x19, x0]
	str	d21, [x19, x1]
	str	d22, [x19, x2]
	str	d23, [x19, x3]
	cbnz	x0, .Ldir_bwd

	// Verify final res[q], res[2q], res[3q] (in d21, d22, d23) are finite
	CHECK_FINITE d21, x4, .Ldir_fb
	CHECK_FINITE d22, x4, .Ldir_fb
	CHECK_FINITE d23, x4, .Ldir_fb

	mov	x20, x19
	b	orig_0x19e6f4c

.Ldir_fb:
	ldr	d0, [x26]
	b	orig_0x19e6e60

// ============================================================================
// 6. TripleBandLinearOp::solve_splitting INDIRECT (entry 0x19e6b40, exit 0x19e6f4c)
// 4-way adjacent-column scalar exact block-split Thomas solver!
// Verifies regular 2D transpose layout rev[k*L + j] == j*lines + k and exact
// IEEE-754 boundary decoupling before every batch.
// Entry: x20=result, x24=size(>0), x22=this, x23=&r, x25=l, x26=d, x27=u, d9=a, d8=b
// ============================================================================
	.globl	nc_solve_indirect
	.p2align 4
nc_solve_indirect:
	ldr	x9, [x22, #32]         // rev = reverseIndex_
	cmp	x24, #8
	b.lo	.Lind_fb
	lsr	x0, x24, #32
	cbnz	x0, .Lind_fb
	CHECK_FINITE d9, x0, .Lind_fb
	ldr	x11, [x23]             // rptr
	ldr	x8, [x22, #64]         // temp
	lsl	x0, x24, #3
	// Disjointness: result (x20) and temp (x8) disjoint from each other and r,l,d,u,rev!
	CHECK_DISJOINT x20, x0, x8,  x0, x1, x2, .Lind_fb
	CHECK_DISJOINT x20, x0, x11, x0, x1, x2, .Lind_fb
	CHECK_DISJOINT x20, x0, x25, x0, x1, x2, .Lind_fb
	CHECK_DISJOINT x20, x0, x26, x0, x1, x2, .Lind_fb
	CHECK_DISJOINT x20, x0, x27, x0, x1, x2, .Lind_fb
	CHECK_DISJOINT x20, x0, x9,  x0, x1, x2, .Lind_fb
	CHECK_DISJOINT x8,  x0, x11, x0, x1, x2, .Lind_fb
	CHECK_DISJOINT x8,  x0, x25, x0, x1, x2, .Lind_fb
	CHECK_DISJOINT x8,  x0, x26, x0, x1, x2, .Lind_fb
	CHECK_DISJOINT x8,  x0, x27, x0, x1, x2, .Lind_fb
	CHECK_DISJOINT x8,  x0, x9,  x0, x1, x2, .Lind_fb

	// Detect 2D transpose layout: rev[0] == 0, stride = rev[1] >= 4,
	// L = size / stride >= 2, L * stride == size, (stride & 3) == 0.
	ldr	x0, [x9]
	cbnz	x0, .Lind_fb
	ldr	x12, [x9, #8]          // x12 = lines (NX = stride)
	cmp	x12, #4
	b.lo	.Lind_fb
	udiv	x13, x24, x12          // x13 = L (NY)
	cmp	x13, #2
	b.lo	.Lind_fb
	mul	x0, x13, x12
	cmp	x0, x24
	b.ne	.Lind_fb
	tst	x12, #3
	b.ne	.Lind_fb

	// Verify rev[k*L + j] == j*lines + k for all 0 <= k < lines, 0 <= j < L
	mov	x0, xzr
	mov	x1, x9
.Lind_chk_k:
	mov	x2, x0
	mov	x3, x13
.Lind_chk_j:
	ldr	x4, [x1], #8
	cmp	x4, x2
	b.ne	.Lind_fb
	add	x2, x2, x12
	subs	x3, x3, #1
	b.ne	.Lind_chk_j
	add	x0, x0, #1
	cmp	x0, x12
	b.lo	.Lind_chk_k

	// Verify exact IEEE-754 decoupling at every boundary k = 1..lines-1:
	// u[(L-1)*lines + (k-1)] == ±0.0, l[k] == ±0.0,
	// d[k] finite & != -0.0, r[k] finite & != -0.0.
	sub	x14, x13, #1
	mul	x14, x14, x12          // x14 = (L-1)*lines
	mov	x0, #1
.Lind_chk_dec:
	sub	x1, x0, #1
	add	x1, x1, x14
	ldr	d0, [x27, x1, lsl #3]  // u[prev]
	fcmp	d0, #0.0
	b.ne	.Lind_fb
	ldr	d0, [x25, x0, lsl #3]  // l[k]
	fcmp	d0, #0.0
	b.ne	.Lind_fb
	ldr	d0, [x26, x0, lsl #3]  // d[k]
	CHECK_FINITE d0, x2, .Lind_fb
	CHECK_NOT_NEGZERO d0, x2, .Lind_fb
	ldr	d0, [x11, x0, lsl #3]  // r[k]
	CHECK_FINITE d0, x2, .Lind_fb
	CHECK_NOT_NEGZERO d0, x2, .Lind_fb
	add	x0, x0, #1
	cmp	x0, x12
	b.lo	.Lind_chk_dec

	// === 4-column batched exact Thomas over k = 0, 4, 8, ..., lines-4 ===
	fmov	d0, #1.0
	fneg	d2, d9                 // -a
	lsl	x15, x12, #3           // row_bytes = 8 * lines
	lsl	x16, x13, #3           // L_bytes = 8 * L
	mov	x10, xzr               // k = 0
	mov	x17, x8                // temp_base for column k
	fmov	d1, xzr
.Lind_batch:
	cbz	x10, .Lind_no_prev_t
	sub	x1, x10, #1
	add	x1, x1, x14
	ldr	d4, [x27, x1, lsl #3]
	fmul	d4, d4, d9
	fmul	d4, d1, d4
	str	d4, [x17]
.Lind_no_prev_t:
	lsl	x0, x10, #3
	add	x1, x26, x0
	ldp	d16, d17, [x1]
	ldp	d18, d19, [x1, #16]
	fmadd	d16, d9, d16, d8
	fmadd	d17, d9, d17, d8
	fmadd	d18, d9, d18, d8
	fmadd	d19, d9, d19, d8
	fcmp	d16, #0.0
	b.eq	.Lind_fb
	fcmp	d17, #0.0
	b.eq	.Lind_fb
	fcmp	d18, #0.0
	b.eq	.Lind_fb
	fcmp	d19, #0.0
	b.eq	.Lind_fb
	fdiv	d16, d0, d16
	fdiv	d17, d0, d17
	fdiv	d18, d0, d18
	fdiv	d19, d0, d19

	add	x1, x11, x0
	ldp	d20, d21, [x1]
	ldp	d22, d23, [x1, #16]
	fmul	d20, d16, d20
	fmul	d21, d17, d21
	fmul	d22, d18, d22
	fmul	d23, d19, d23
	add	x1, x20, x0
	stp	d20, d21, [x1]
	stp	d22, d23, [x1, #16]

	add	x4, x17, #8
	add	x5, x4, x16
	add	x6, x5, x16
	add	x7, x6, x16
	sub	x3, x13, #1
.Lind_fwd:
	add	x1, x27, x0
	ldp	d4, d5, [x1]
	ldp	d6, d7, [x1, #16]
	add	x0, x0, x15
	fmul	d4, d4, d9
	fmul	d5, d5, d9
	fmul	d6, d6, d9
	fmul	d7, d7, d9
	fmul	d16, d16, d4
	fmul	d17, d17, d5
	fmul	d18, d18, d6
	fmul	d19, d19, d7
	str	d16, [x4], #8
	str	d17, [x5], #8
	str	d18, [x6], #8
	str	d19, [x7], #8

	add	x1, x26, x0
	ldp	d24, d25, [x1]
	ldp	d26, d27, [x1, #16]
	add	x1, x25, x0
	ldp	d28, d29, [x1]
	ldp	d30, d31, [x1, #16]
	fmsub	d16, d16, d28, d24
	fmsub	d17, d17, d29, d25
	fmsub	d18, d18, d30, d26
	fmsub	d19, d19, d31, d27
	fmadd	d16, d9, d16, d8
	fmadd	d17, d9, d17, d8
	fmadd	d18, d9, d18, d8
	fmadd	d19, d9, d19, d8
	fcmp	d16, #0.0
	b.eq	.Lind_fb
	fcmp	d17, #0.0
	b.eq	.Lind_fb
	fcmp	d18, #0.0
	b.eq	.Lind_fb
	fcmp	d19, #0.0
	b.eq	.Lind_fb
	fdiv	d16, d0, d16
	fdiv	d17, d0, d17
	fdiv	d18, d0, d18
	fdiv	d19, d0, d19

	add	x1, x11, x0
	ldp	d24, d25, [x1]
	ldp	d26, d27, [x1, #16]
	fmul	d28, d28, d2
	fmul	d29, d29, d2
	fmul	d30, d30, d2
	fmul	d31, d31, d2
	fmadd	d28, d28, d20, d24
	fmadd	d29, d29, d21, d25
	fmadd	d30, d30, d22, d26
	fmadd	d31, d31, d23, d27
	fmul	d20, d16, d28
	fmul	d21, d17, d29
	fmul	d22, d18, d30
	fmul	d23, d19, d31
	add	x1, x20, x0
	stp	d20, d21, [x1]
	stp	d22, d23, [x1, #16]
	subs	x3, x3, #1
	b.ne	.Lind_fwd

	// Check boundary betas finite and res finite & != -0.0
	CHECK_FINITE d16, x1, .Lind_fb
	CHECK_FINITE d17, x1, .Lind_fb
	CHECK_FINITE d18, x1, .Lind_fb
	CHECK_FINITE d19, x1, .Lind_fb
	CHECK_FINITE d20, x1, .Lind_fb
	CHECK_FINITE d21, x1, .Lind_fb
	CHECK_FINITE d22, x1, .Lind_fb
	CHECK_FINITE d23, x1, .Lind_fb
	CHECK_NOT_NEGZERO d20, x1, .Lind_fb
	CHECK_NOT_NEGZERO d21, x1, .Lind_fb
	CHECK_NOT_NEGZERO d22, x1, .Lind_fb
	CHECK_NOT_NEGZERO d23, x1, .Lind_fb

	// Write exact temp[(k+1)*L], temp[(k+2)*L], temp[(k+3)*L]
	add	x1, x27, x0
	ldp	d4, d5, [x1]
	ldr	d6, [x1, #16]
	fmul	d4, d4, d9
	fmul	d5, d5, d9
	fmul	d6, d6, d9
	fmul	d4, d16, d4
	fmul	d5, d17, d5
	fmul	d6, d18, d6
	str	d4, [x4]
	str	d5, [x5]
	str	d6, [x6]
	fmov	d1, d19

	// === 4-column backward sweep ===
	sub	x3, x13, #1
.Lind_bwd:
	ldr	d4, [x4, #-8]!
	ldr	d5, [x5, #-8]!
	ldr	d6, [x6, #-8]!
	ldr	d7, [x7, #-8]!
	sub	x0, x0, x15
	add	x1, x20, x0
	ldp	d24, d25, [x1]
	ldp	d26, d27, [x1, #16]
	fmsub	d20, d4, d20, d24
	fmsub	d21, d5, d21, d25
	fmsub	d22, d6, d22, d26
	fmsub	d23, d7, d23, d27
	stp	d20, d21, [x1]
	stp	d22, d23, [x1, #16]
	subs	x3, x3, #1
	b.ne	.Lind_bwd

	// Verify final res[col*L] (d20..d23) are finite
	CHECK_FINITE d20, x1, .Lind_fb
	CHECK_FINITE d21, x1, .Lind_fb
	CHECK_FINITE d22, x1, .Lind_fb
	CHECK_FINITE d23, x1, .Lind_fb

	add	x17, x17, x16, lsl #2
	add	x10, x10, #4
	cmp	x10, x12
	b.lo	.Lind_batch

	b	orig_0x19e6f4c

.Lind_fb:
	ldr	x10, [x9]
	b	orig_0x19e6b48
