use glam::{DMat4, DQuat, DVec4};

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn mat4(a: &DMat4, b: &DMat4, out: &mut DMat4) {
    *out = a.mul_mat4(b);
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn matvec(a: &DMat4, b: &DVec4, out: &mut DVec4) {
    *out = a.mul_vec4(*b);
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn quat(a: &DQuat, b: &DQuat, out: &mut DQuat) {
    *out = a.mul_quat(*b);
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn lerp(a: &DVec4, b: &DVec4, out: &mut DVec4, t: f64) {
    *out = a.lerp(*b, t);
}
