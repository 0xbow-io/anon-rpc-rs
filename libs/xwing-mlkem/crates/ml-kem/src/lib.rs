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

pub mod keccak;
mod mlkem;
pub mod mlkem1024;
pub mod mlkem768;

pub use mlkem::{
    Error, SEED_LEN, SHARED_SECRET_LEN, SharedSecret, ciphertext_len, decapsulation_key_len,
    encapsulation_key_len,
};
