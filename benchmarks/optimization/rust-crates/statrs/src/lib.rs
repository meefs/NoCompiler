#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn poly16(x: f64, coeff: &[f64; 16]) -> f64 {
    statrs::function::evaluate::polynomial(x, coeff)
}
