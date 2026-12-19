#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::multiple_unsafe_ops_per_block,
        clippy::panic,
        clippy::todo,
        clippy::undocumented_unsafe_blocks,
        clippy::unimplemented,
        clippy::unreachable,
        clippy::unwrap_used
    )
)]

#[cfg(feature = "fuzz")]
#[doc(hidden)]
pub mod policy;
#[cfg(not(feature = "fuzz"))]
mod policy;
#[cfg(kani)]
#[expect(
    clippy::indexing_slicing,
    reason = "Kani proves every index of its harnesses in bounds"
)]
mod proofs;
#[cfg_attr(
    any(
        target_vendor = "apple",
        target_os = "linux",
        target_os = "android",
        windows
    ),
    expect(
        unsafe_code,
        reason = "the crate's one crossing into the operating system, each `unsafe` block under \
                  its SAFETY note"
    )
)]
mod sys;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EntropyError {
    Failed(i32),
    Exhausted,
    Unsupported,
}

impl core::fmt::Display for EntropyError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Failed(code) => write!(f, "the system's entropy call failed with error {code}"),
            Self::Exhausted => write!(
                f,
                "the system's entropy call answered short or was interrupted {MAX_ENTROPY_CALLS} times"
            ),
            Self::Unsupported => write!(f, "no entropy source on this target"),
        }
    }
}

impl std::error::Error for EntropyError {}

pub const MAX_ENTROPY_CALLS: usize = 64;

pub fn fill_entropy(bytes: &mut [u8]) -> Result<(), EntropyError> {
    sys::fill(bytes)
}

#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
pub fn install_host_entropy(fill: fn(&mut [u8]) -> bool) {
    sys::install(fill);
}
