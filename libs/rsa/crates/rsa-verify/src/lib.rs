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

pub mod asn1;
mod hash_id;
mod integer;
mod oids;
mod pkcs1;
mod primitive;
mod pss;
mod public_key;
pub mod tls;
mod verify;
pub mod x509;

pub use hash_id::{DIGEST_PARTS, HashId, Hashes, MAX_DIGEST_LEN, MAX_PREFIX_LEN, Sha2};
pub use integer::{MAX_MODULUS_BITS, MAX_MODULUS_OCTETS};
pub use pss::{Inconsistent, PssParams};
pub use public_key::{KeyError, PublicKey};
pub use verify::{Output, Refusal, verify_pkcs1v15, verify_pkcs1v15_unprefixed, verify_pss};

const _: () = assert!(MAX_MODULUS_BITS == 8 * MAX_MODULUS_OCTETS);
