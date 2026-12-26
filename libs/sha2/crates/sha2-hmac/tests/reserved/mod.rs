#![expect(
    unsafe_code,
    reason = "a mask past MGF1's limit needs over 100 GiB of address space, which only mmap reserves without memory behind it"
)]

use std::ffi::{c_int, c_void};
use std::ptr;

const PROT_READ_WRITE: c_int = 0x3;
const MAP_PRIVATE: c_int = 0x2;
#[cfg(any(target_os = "linux", target_os = "android"))]
const MAP_ANONYMOUS_NORESERVE: c_int = 0x20 | 0x4000;
#[cfg(target_vendor = "apple")]
const MAP_ANONYMOUS_NORESERVE: c_int = 0x1000 | 0x40;

unsafe extern "C" {
    fn mmap(
        addr: *mut c_void,
        len: usize,
        prot: c_int,
        flags: c_int,
        fd: c_int,
        offset: i64,
    ) -> *mut c_void;
    fn munmap(addr: *mut c_void, len: usize) -> c_int;
}

pub fn with_reserved<T>(len: usize, run: impl FnOnce(&mut [u8]) -> T) -> T {
    // SAFETY: a new private mapping at an address the kernel picks touches no
    // existing memory.
    let base = unsafe {
        mmap(
            ptr::null_mut(),
            len,
            PROT_READ_WRITE,
            MAP_PRIVATE | MAP_ANONYMOUS_NORESERVE,
            -1,
            0,
        )
    };
    assert!(
        base.addr() != usize::MAX,
        "mmap reserves {len} bytes: {}",
        std::io::Error::last_os_error()
    );
    // SAFETY: the mapping is `len` readable and writable zero bytes that only
    // this slice reaches until the unmapping below.
    let result = run(unsafe { std::slice::from_raw_parts_mut(base.cast::<u8>(), len) });
    // SAFETY: `base` and `len` are the mapping made above, and its slice has
    // ended.
    let unmapped = unsafe { munmap(base, len) };
    assert_eq!(unmapped, 0, "munmap releases the mapping");
    result
}
