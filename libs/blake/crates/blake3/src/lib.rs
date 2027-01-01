#![no_std]
#![deny(unsafe_code)]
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

#[cfg(all(feature = "std", target_arch = "x86_64"))]
extern crate std;

mod chunk;
mod hasher;
mod kernel;
mod mac;
mod oneshot;
mod portable;
#[cfg(kani)]
mod proofs;
#[cfg(any(
    all(
        target_arch = "aarch64",
        target_feature = "neon",
        target_endian = "little"
    ),
    target_arch = "x86_64"
))]
mod simd;
mod wipe;

pub use hasher::{
    CV_STACK_MAX, Hasher, OUTPUT_BYTES_MAX, OutputExhausted, OutputReader, SUBTREE_CHUNKS_MAX,
};
pub use mac::{
    HKDF_INFO_PARTS_MAX, HKDF_OUTPUT_BYTES_MAX, HkdfError, Hmac, MacError, Prk, hkdf, hkdf_extract,
    hmac, hmac_verify,
};
pub use oneshot::{derive_key, hash, hash_xof, keyed_hash};
pub use portable::{BLOCK_LEN, CHUNK_LEN, KEY_LEN, OUT_LEN};
