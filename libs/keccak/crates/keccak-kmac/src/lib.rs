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

#[cfg(all(
    feature = "std",
    any(
        all(target_arch = "aarch64", not(target_feature = "sha3")),
        all(target_arch = "x86_64", not(target_feature = "avx2"))
    )
))]
extern crate std;

#[macro_use]
mod rounds;

mod fips202;
mod node;
mod permutation;
#[cfg(kani)]
mod proofs;
mod scalar;
#[cfg(any(
    all(target_arch = "aarch64", target_feature = "neon"),
    all(target_arch = "wasm32", target_feature = "simd128"),
    target_arch = "x86_64"
))]
mod simd;
mod sp800_185;
mod sponge;
mod wipe;
pub mod x2;
pub mod x4;

pub use fips202::{
    Keccak256, SHA3_224_RATE, SHA3_256_RATE, SHA3_384_RATE, SHA3_512_RATE, SHAKE128_RATE,
    SHAKE256_RATE, Sha3_224, Sha3_256, Sha3_384, Sha3_512, Shake128, Shake128Reader, Shake256,
    Shake256Reader, keccak256, sha3_224, sha3_256, sha3_384, sha3_512, shake128, shake256,
};
#[doc(hidden)]
pub use permutation::keccak_f1600_unwiped;
pub use permutation::{
    KECCAK_F1600_ROUNDS, LANES, State, keccak_f1600, keccak_f1600_portable, keccak_p1600,
};
pub use sp800_185::{
    CShake128, CShake128Reader, CShake256, CShake256Reader, Kmac128, Kmac128Reader, Kmac256,
    Kmac256Reader, cshake128, cshake256, kmac128, kmac256, kmacxof128, kmacxof256,
};
pub use sponge::{Absorbing, Domain, STATE_BYTES, Squeezing};
