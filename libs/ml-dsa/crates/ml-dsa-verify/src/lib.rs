#![no_std]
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
#![forbid(unsafe_code)]

#[cfg(feature = "alloc")]
extern crate alloc;

mod arith;
mod encode;
mod error;
#[cfg(feature = "kat")]
pub mod kat;
mod ntt;
mod params;
mod prehash;
mod rounding;
mod sample;
mod verify;

pub use error::{KeyError, Refusal};
pub use params::{CONTEXT_MAX_BYTES, ParameterSet};
pub use prehash::PreHash;
pub use verify::VerifyingKey;
