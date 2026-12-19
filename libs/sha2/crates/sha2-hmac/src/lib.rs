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

#[cfg(all(
    feature = "std",
    any(
        all(
            target_arch = "aarch64",
            target_feature = "neon",
            not(all(target_feature = "sha2", target_feature = "sha3"))
        ),
        all(
            target_arch = "x86_64",
            not(all(
                target_feature = "sha",
                target_feature = "sse2",
                target_feature = "ssse3",
                target_feature = "sse4.1"
            ))
        )
    )
))]
extern crate std;

mod hash;
mod hmac;
#[cfg(any(
    all(target_arch = "aarch64", target_feature = "neon"),
    target_arch = "x86_64",
    all(target_arch = "wasm32", target_feature = "simd128")
))]
mod hw;
mod mgf1;
#[cfg(all(
    kani,
    target_arch = "aarch64",
    target_feature = "sha2",
    target_feature = "sha3"
))]
mod proofs;
mod sha256;
mod sha512;
mod wipe;

pub use hash::HashFunction;
pub use hmac::{Hmac, MacError, hmac};
pub use mgf1::{MGF1_MAX_BLOCKS, MaskTooLong, mgf1, mgf1_xor};
pub use sha256::sha256_compress_pair;
pub use sha256::{
    SHA224_IV, SHA224_LEN, SHA256_BLOCK_LEN, SHA256_IV, SHA256_LEN, Sha224, Sha256, sha224, sha256,
    sha256_compress, sha256_compress_portable,
};
#[doc(hidden)]
pub use sha256::{sha256_compress_pair_unwiped, sha256_compress_unwiped};
#[doc(hidden)]
pub use sha512::sha512_compress_unwiped;
pub use sha512::{
    SHA384_IV, SHA384_LEN, SHA512_224_IV, SHA512_224_LEN, SHA512_256_IV, SHA512_256_LEN,
    SHA512_BLOCK_LEN, SHA512_IV, SHA512_LEN, Sha384, Sha512, Sha512_224, Sha512_256, sha384,
    sha512, sha512_224, sha512_256, sha512_compress, sha512_compress_portable,
};
#[doc(hidden)]
pub use wipe::wipe_frames_below;

#[doc(hidden)]
pub fn sha256_accelerated() -> bool {
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    if hw::aarch64::sha256_available() {
        return true;
    }
    #[cfg(target_arch = "x86_64")]
    if hw::x86::sha256_available() {
        return true;
    }
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    if hw::wasm32::sha256_available() {
        return true;
    }
    false
}

#[doc(hidden)]
pub fn sha512_accelerated() -> bool {
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    if hw::aarch64::sha512_available() {
        return true;
    }
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    if hw::wasm32::sha512_available() {
        return true;
    }
    false
}
