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

mod blake2b;
mod compress;
mod wipe;

pub use blake2b::{
    BLOCK_LEN, Blake2b, KEY_BYTES_MAX, OUTPUT_BYTES_MAX, ParamError, blake2b, blake2b_512,
    blake2b_mac_256,
};
