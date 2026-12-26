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

mod barrier;
mod choice;
#[cfg(kani)]
mod proofs;
mod traits;

pub use barrier::hide;
pub use choice::Choice;
pub use traits::{CtEq, CtOrd, CtSelect};
