#![no_std]
//@ arm2lean bigger: result == max(w0, w1)
#[no_mangle]
pub extern "C" fn bigger(a: u32, b: u32) -> u32 { a.max(b) }
