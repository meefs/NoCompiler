use nalgebra::{Matrix4, SVector};

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn dot20(a: &[f64; 20], b: &[f64; 20]) -> f64 {
    SVector::<f64, 20>::from(*a).dot(&SVector::from(*b))
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn mat4(a: &[f64; 16], b: &[f64; 16], out: &mut [f64; 16]) {
    let product = Matrix4::from_column_slice(a) * Matrix4::from_column_slice(b);
    out.copy_from_slice(product.as_slice());
}
