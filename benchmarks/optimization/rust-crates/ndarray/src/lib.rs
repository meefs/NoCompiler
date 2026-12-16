use ndarray::ArrayView1;

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn dot8(a: &[f64; 8], b: &[f64; 8]) -> f64 {
    ArrayView1::from(a.as_slice()).dot(&ArrayView1::from(b.as_slice()))
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn sum16(a: &[f64; 16]) -> f64 {
    ArrayView1::from(a.as_slice()).sum()
}
