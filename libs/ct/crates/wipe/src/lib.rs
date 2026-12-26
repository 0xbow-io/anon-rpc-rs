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
#![deny(unsafe_code)]

#[cfg(feature = "alloc")]
extern crate alloc;

mod barrier;
mod fill;
#[cfg(kani)]
mod proofs;
mod secret;
mod stack;
#[cfg(feature = "alloc")]
mod vec;
mod wipe;

pub use barrier::barrier;
pub use secret::Secret;
pub use stack::wipe_stack;
#[cfg(feature = "alloc")]
pub use vec::wipe_vec;
pub use wipe::{Plain, SHORT_ARRAY_OCTETS, Wipe, WipeOnDrop};
