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
#[cfg(all(
    feature = "std",
    any(
        all(target_arch = "aarch64", not(target_feature = "aes")),
        all(
            target_arch = "x86_64",
            any(not(target_feature = "aes"), not(target_feature = "pclmulqdq"))
        )
    )
))]
extern crate std;

mod aes;
pub mod block;
pub mod ctr;
pub mod gcm;
mod ghash;
pub mod polyval;
#[cfg(kani)]
mod proofs;
#[cfg(target_arch = "x86_64")]
mod sse;

#[cfg(feature = "kat")]
#[doc(hidden)]
pub mod kat;

use aead_ciphers::ct;
#[cfg(feature = "alloc")]
use aead_ciphers::vector;
pub use aead_ciphers::{Error, TAG_BYTES};
