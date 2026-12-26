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

pub mod chacha20;
pub mod chacha20poly1305;
pub mod poly1305;
#[cfg(kani)]
mod proofs;

#[cfg(feature = "kat")]
#[doc(hidden)]
pub mod kat;

use aead_ciphers::ct;
#[cfg(feature = "alloc")]
use aead_ciphers::vector;
pub use aead_ciphers::{Error, TAG_BYTES};
