#![no_std]
#![deny(unsafe_code)]
#![deny(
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
)]

#[cfg(feature = "alloc")]
extern crate alloc;

#[doc(hidden)]
pub mod ct;
mod error;
#[cfg(feature = "alloc")]
#[doc(hidden)]
pub mod vector;

pub use error::Error;

pub const TAG_BYTES: usize = 16;
