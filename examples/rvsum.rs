#![no_std]

/// The caller supplies n readable, aligned u32 elements.
#[no_mangle]
pub unsafe extern "C" fn sum(a: *const u32, n: u32) -> u32 {
    let mut total = 0u32;
    for i in 0..n {
        total = total.wrapping_add(a.wrapping_add(i as usize).read());
    }
    total
}
