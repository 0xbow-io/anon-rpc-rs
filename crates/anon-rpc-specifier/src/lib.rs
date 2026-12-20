#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::panic,
        clippy::todo,
        clippy::unimplemented,
        clippy::unreachable,
        clippy::unwrap_used,
    )
)]
#![forbid(unsafe_code)]

pub mod abi;
pub mod address;
pub mod form;
pub mod hex;
pub mod rlp;
pub mod rpc;
pub mod tx;
pub mod u256;

pub use address::Address;
pub use u256::U256;

pub fn keccak256(bytes: &[u8]) -> [u8; 32] {
    keccak_kmac::keccak256(bytes)
}
