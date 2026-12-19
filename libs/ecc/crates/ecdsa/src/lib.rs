#![no_std]
#![forbid(unsafe_code)]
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

pub mod der;
mod rfc6979;
mod wipe;

pub use rfc6979::{MAX_CANDIDATES, Nonces, OCTETS};
