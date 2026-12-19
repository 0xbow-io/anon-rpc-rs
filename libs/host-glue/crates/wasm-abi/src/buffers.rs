#![expect(
    clippy::disallowed_methods,
    reason = "the buffers and the result are the calling thread's own: only the glue on that \
              thread fills and reads them"
)]

use std::cell::RefCell;

use ct_wipe::{Secret, Wipe};

use crate::{STATUS_OK, STATUS_THROWN, Thrown};

pub const MAX_OUTSTANDING: usize = 64;

pub(crate) struct Outstanding(Vec<(usize, usize)>);

impl Outstanding {
    pub(crate) const fn new() -> Self {
        Self(Vec::new())
    }

    pub(crate) fn hand_out(&mut self, len: usize) -> *mut u8 {
        if self.0.len() >= MAX_OUTSTANDING || len > isize::MAX.unsigned_abs() {
            return std::ptr::null_mut();
        }
        let ptr = Box::into_raw(vec![0u8; len].into_boxed_slice()).cast::<u8>();
        self.0.push((ptr.expose_provenance(), len));
        ptr
    }

    pub(crate) fn take(&mut self, ptr: usize, len: usize) -> Option<Vec<u8>> {
        let at = self.0.iter().position(|entry| *entry == (ptr, len))?;
        self.0.swap_remove(at);
        let bytes = std::ptr::with_exposed_provenance_mut::<u8>(ptr);
        let slice = std::ptr::slice_from_raw_parts_mut(bytes, len);
        // SAFETY: `hand_out` made this pointer and length with `Box::into_raw` of a boxed slice
        // of `len` initialized bytes, and the entry just removed shows that no `take` has rebuilt
        // it since.
        let boxed = unsafe { Box::from_raw(slice) };
        Some(boxed.into_vec())
    }
}

thread_local! {
    #[cfg_attr(target_os = "android", expect(
        clippy::missing_const_for_thread_local,
        reason = "the initializer is `const`; the lint misreads the expansion where TLS lives in the OS's keys"
    ))]
    static OUTSTANDING: RefCell<Outstanding> = const { RefCell::new(Outstanding::new()) };
    #[cfg_attr(target_os = "android", expect(
        clippy::missing_const_for_thread_local,
        reason = "the initializer is `const`; the lint misreads the expansion where TLS lives in the OS's keys"
    ))]
    static RESULT: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

#[cfg_attr(target_arch = "wasm32", unsafe(no_mangle))]
pub extern "C" fn wasm_abi_alloc(len: usize) -> *mut u8 {
    OUTSTANDING.with_borrow_mut(|outstanding| outstanding.hand_out(len))
}

#[cfg_attr(target_arch = "wasm32", unsafe(no_mangle))]
pub extern "C" fn wasm_abi_free(ptr: usize, len: usize) {
    if let Ok(mut bytes) = take_bytes(ptr, len) {
        bytes.wipe();
    }
}

pub fn take_bytes(ptr: usize, len: usize) -> Result<Vec<u8>, Thrown> {
    let taken = OUTSTANDING.with_borrow_mut(|outstanding| outstanding.take(ptr, len));
    taken.ok_or_else(|| {
        Thrown::plain(format!(
            "wasm-abi: no buffer of {len} bytes was allocated at {ptr}"
        ))
    })
}

pub fn take_string(ptr: usize, len: usize) -> Result<String, Thrown> {
    String::from_utf8(take_bytes(ptr, len)?).map_err(|error| {
        let mut bytes = error.into_bytes();
        bytes.wipe();
        Thrown::plain("wasm-abi: a string argument isn't UTF-8")
    })
}

#[cfg_attr(target_arch = "wasm32", unsafe(no_mangle))]
pub extern "C" fn wasm_abi_result_ptr() -> *const u8 {
    RESULT.with_borrow(Vec::as_ptr)
}

#[cfg_attr(target_arch = "wasm32", unsafe(no_mangle))]
pub extern "C" fn wasm_abi_result_len() -> usize {
    RESULT.with_borrow(Vec::len)
}

#[cfg_attr(target_arch = "wasm32", unsafe(no_mangle))]
pub extern "C" fn wasm_abi_result_release() {
    RESULT.with_borrow_mut(|result| {
        result.wipe();
        *result = Vec::new();
    });
}

pub fn finish<T: IntoResult>(body: impl FnOnce() -> Result<T, Thrown>) -> u32 {
    let (status, bytes) = match body() {
        Ok(value) => (STATUS_OK, value.into_result()),
        Err(thrown) => (STATUS_THROWN, thrown.encode()),
    };
    RESULT.with_borrow_mut(|result| {
        result.wipe();
        *result = bytes;
    });
    status
}

pub trait IntoResult {
    fn into_result(self) -> Vec<u8>;
}

impl IntoResult for () {
    fn into_result(self) -> Vec<u8> {
        Vec::new()
    }
}

impl IntoResult for Vec<u8> {
    fn into_result(self) -> Vec<u8> {
        self
    }
}

impl IntoResult for String {
    fn into_result(self) -> Vec<u8> {
        self.into_bytes()
    }
}

impl IntoResult for bool {
    fn into_result(self) -> Vec<u8> {
        vec![u8::from(self)]
    }
}

impl IntoResult for u32 {
    fn into_result(self) -> Vec<u8> {
        self.to_le_bytes().to_vec()
    }
}

impl IntoResult for Secret<Vec<u8>> {
    fn into_result(mut self) -> Vec<u8> {
        std::mem::take(&mut *self)
    }
}
