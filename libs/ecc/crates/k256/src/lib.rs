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

mod base_field;
mod base_table;
pub mod ecdsa;
mod field;
mod keys;
mod mul;
mod point;
mod sec1;
mod wipe;

pub use base_field::FieldElement;
pub use ecc_field::Choice;
pub use field::{FIELD_BYTES, Scalar, ScalarField};
pub use keys::{PublicKey, SecretKey, reduce_scalar};
pub use point::ProjectivePoint;
pub use sec1::{AffinePoint, COMPRESSED_BYTES, Point, UNCOMPRESSED_BYTES};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    InvalidEncoding,
    CoordinateOutOfRange,
    NotOnCurve,
    Identity,
    InvalidScalar,
    InvalidSignature,
    VerificationFailed,
    RecoveryFailed,
    NonceExhausted,
    FaultDetected,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::InvalidEncoding => "not a SEC 1 point encoding of the expected form",
            Self::CoordinateOutOfRange => "a coordinate is not below p",
            Self::NotOnCurve => "the point is not on secp256k1",
            Self::Identity => "the point at infinity",
            Self::InvalidScalar => "the private key is not in [1, n - 1]",
            Self::InvalidSignature => "r or s is out of range",
            Self::VerificationFailed => "the signature does not verify",
            Self::RecoveryFailed => "no public key has the signature",
            Self::NonceExhausted => "no RFC 6979 candidate gave a signature",
            Self::FaultDetected => "a computation failed its check, as a fault would leave it",
        })
    }
}

impl core::error::Error for Error {}
