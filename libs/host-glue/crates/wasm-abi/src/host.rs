use std::marker::PhantomData;

use crate::{IntoResult, Thrown};

#[cfg(kani)]
use crate::proofs::glue::{bytes_len, bytes_new, bytes_read, bytes_write, random_fill};

#[cfg(not(kani))]
#[cfg_attr(target_arch = "wasm32", link(wasm_import_module = "wasm_abi"))]
unsafe extern "C" {
    fn bytes_len(held: u32) -> u32;
    fn bytes_read(held: u32, offset: u32, ptr: *mut u8, len: usize) -> u32;
    fn bytes_write(held: u32, offset: u32, ptr: *const u8, len: usize) -> u32;
    fn bytes_new(len: u32) -> u32;
    fn random_fill(ptr: *mut u8, len: usize) -> u32;
}

#[derive(Clone)]
pub struct HostBytes {
    held: u32,
    _thread: PhantomData<*const ()>,
}

impl HostBytes {
    pub fn from_argument(held: u32) -> Self {
        Self {
            held,
            _thread: PhantomData,
        }
    }

    pub fn new(len: u32) -> Result<Self, Thrown> {
        // SAFETY: the import takes and returns plain words.
        let held = unsafe { bytes_new(len) };
        if held == 0 {
            return Err(Thrown::plain(format!(
                "wasm-abi: the host made no array of {len} bytes"
            )));
        }
        Ok(Self::from_argument(held))
    }

    pub fn len(&self) -> u32 {
        // SAFETY: the import takes and returns plain words.
        unsafe { bytes_len(self.held) }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn read(&self, offset: u32, out: &mut [u8]) -> bool {
        // SAFETY: the glue writes at most `out.len()` bytes at `out`, which this call borrows
        // mutably.
        unsafe { bytes_read(self.held, offset, out.as_mut_ptr(), out.len()) == 0 }
    }

    pub fn write(&self, offset: u32, bytes: &[u8]) -> bool {
        // SAFETY: the glue reads `bytes.len()` bytes at `bytes`, which this call borrows.
        unsafe { bytes_write(self.held, offset, bytes.as_ptr(), bytes.len()) == 0 }
    }
}

impl IntoResult for HostBytes {
    fn into_result(self) -> Vec<u8> {
        self.held.into_result()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RandomError {
    Unsupported,
    Failed,
}

pub fn fill_random(bytes: &mut [u8]) -> Result<(), RandomError> {
    // SAFETY: the glue writes `bytes.len()` bytes at `bytes`, which this call borrows mutably.
    match unsafe { random_fill(bytes.as_mut_ptr(), bytes.len()) } {
        0 => Ok(()),
        1 => Err(RandomError::Unsupported),
        _ => Err(RandomError::Failed),
    }
}
