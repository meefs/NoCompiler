use num_complex::Complex64;

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn complex_mul(a: &Complex64, b: &Complex64, out: &mut Complex64) {
    *out = *a * *b;
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn complex_div(a: &Complex64, b: &Complex64, out: &mut Complex64) {
    *out = *a / *b;
}
