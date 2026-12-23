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

mod base_table;
mod ecdh;
pub mod ecdsa;
mod field;
pub mod hybrid;
mod mul;
mod point;
mod sec1;
pub mod vartime;
mod wipe;

pub use ecc_field::Choice;
pub use ecdh::{PublicKey, SecretKey, SharedSecret};
pub use field::{BaseField, FIELD_BYTES, FieldElement, Scalar, ScalarField};
pub use sec1::{AffinePoint, COMPRESSED_BYTES, Point, UNCOMPRESSED_BYTES};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    InvalidEncoding,
    CoordinateOutOfRange,
    NotOnCurve,
    Identity,
    WrongOrder,
    InvalidScalar,
    RejectionSamplingFailed,
    InvalidSignature,
    VerificationFailed,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::InvalidEncoding => "not a SEC 1 point encoding of the expected form",
            Self::CoordinateOutOfRange => "a coordinate is not below p",
            Self::NotOnCurve => "the point is not on P-384",
            Self::Identity => "the point at infinity",
            Self::WrongOrder => "the public key's order is not n",
            Self::InvalidScalar => "the private key is not in [1, n - 1]",
            Self::RejectionSamplingFailed => "no window of the seed is a valid scalar",
            Self::InvalidSignature => "r or s is out of range, or the DER encoding is not one",
            Self::VerificationFailed => "the signature does not verify",
        })
    }
}

impl core::error::Error for Error {}
