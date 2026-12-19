#![no_std]
#![forbid(unsafe_code)]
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

mod base_table;
mod edwards;
mod field;
pub mod scalar;
mod wipe;

pub use ecc_field::Choice;
pub use edwards::EdwardsPoint;
pub use field::{FIELD_BYTES, FieldElement};
pub use scalar::{Order, Scalar};
