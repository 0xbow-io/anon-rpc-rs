#![expect(
    clippy::disallowed_methods,
    reason = "a program runs on one thread, and each thread's host is its own"
)]
#![expect(
    unsafe_code,
    reason = "the functions have the imports' C signatures, and the module links to them"
)]

use std::cell::{Cell, RefCell};

thread_local! {
    static ARRAYS: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
    static REFUSE: Cell<bool> = const { Cell::new(false) };
    static ENTROPY: Cell<u32> = const { Cell::new(0) };
}

pub fn refuse(refuse: bool) {
    REFUSE.set(refuse);
}

pub fn entropy(status: u32) {
    ENTROPY.set(status);
}

pub fn stream(length: usize) -> Vec<u8> {
    (0..length)
        .map(|at| at.to_le_bytes()[0].wrapping_mul(37) ^ 0x5c)
        .collect()
}

pub fn newest() -> u32 {
    ARRAYS.with_borrow(|arrays| u32::try_from(arrays.len()).unwrap_or(0))
}

pub fn close() {
    drop(ARRAYS.take());
}

fn window(held: u32, offset: u32, length: usize, body: impl FnOnce(&mut [u8])) -> u32 {
    ARRAYS.with_borrow_mut(|arrays| {
        let at = usize::try_from(held).ok().and_then(|at| at.checked_sub(1));
        let array = at.and_then(|at| arrays.get_mut(at));
        let start = usize::try_from(offset).unwrap_or(usize::MAX);
        let end = start.saturating_add(length);
        let Some(window) = array.and_then(|array| array.get_mut(start..end)) else {
            return 1;
        };
        body(window);
        0
    })
}

#[unsafe(no_mangle)]
extern "C" fn bytes_len(held: u32) -> u32 {
    ARRAYS.with_borrow(|arrays| {
        let at = usize::try_from(held).ok().and_then(|at| at.checked_sub(1));
        let length = at.and_then(|at| arrays.get(at)).map_or(0, Vec::len);
        u32::try_from(length).unwrap_or(u32::MAX)
    })
}

#[unsafe(no_mangle)]
extern "C" fn bytes_new(len: u32) -> u32 {
    if REFUSE.get() {
        return 0;
    }
    ARRAYS.with_borrow_mut(|arrays| {
        arrays.push(vec![0; usize::try_from(len).unwrap_or(0)]);
        u32::try_from(arrays.len()).unwrap_or(0)
    })
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bytes_read(held: u32, offset: u32, ptr: *mut u8, len: usize) -> u32 {
    window(held, offset, len, |window| {
        // SAFETY: the module names `len` writable bytes, which the sanitizer checks in a fuzz run.
        unsafe { core::ptr::copy_nonoverlapping(window.as_ptr(), ptr, len) };
    })
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bytes_write(held: u32, offset: u32, ptr: *const u8, len: usize) -> u32 {
    window(held, offset, len, |window| {
        // SAFETY: the module names `len` readable bytes.
        unsafe { core::ptr::copy_nonoverlapping(ptr, window.as_mut_ptr(), len) };
    })
}

#[unsafe(no_mangle)]
unsafe extern "C" fn random_fill(ptr: *mut u8, len: usize) -> u32 {
    let status = ENTROPY.get();
    if status == 0 {
        // SAFETY: as `bytes_read`.
        unsafe { core::ptr::copy_nonoverlapping(stream(len).as_ptr(), ptr, len) };
    }
    status
}
