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

#[cfg(feature = "sim")]
extern crate std;

mod be_bytes;
pub mod dit;
mod element;
pub mod fault;
mod le_bytes;
mod limbs;
mod modulus;
mod mont;
mod mont4;
mod mont6;
mod public;
mod safegcd;
mod wide;
mod wipe;

pub use be_bytes::{limbs_from_be_bytes, limbs_to_be_bytes};
pub use ct_choice::Choice;
pub use element::{Fe, FieldParams};
pub use le_bytes::{limbs_from_le_bytes, limbs_to_le_bytes};
pub use modulus::{MAX_LIMBS, Modulus};
pub use public::MAX_PUBLIC_LIMBS;
pub use wide::{ROW_DIGITS, pow_vartime};
