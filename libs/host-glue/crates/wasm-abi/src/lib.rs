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
#![expect(
    unsafe_code,
    reason = "the crate is the crossing between a module's exports and its glue, each `unsafe` \
              block under its SAFETY note"
)]

mod buffers;
mod handles;
#[cfg(any(target_arch = "wasm32", kani, feature = "fuzz"))]
mod host;
#[cfg(kani)]
mod proofs;
mod thrown;
#[cfg(test)]
mod vectors;

pub use buffers::{
    IntoResult, MAX_OUTSTANDING, finish, take_bytes, take_string, wasm_abi_alloc, wasm_abi_free,
    wasm_abi_result_len, wasm_abi_result_ptr, wasm_abi_result_release,
};
pub use handles::{Handles, MAX_HANDLES, Table};
#[cfg(any(target_arch = "wasm32", kani, feature = "fuzz"))]
pub use host::{HostBytes, RandomError, fill_random};
pub use thrown::Thrown;

pub const STATUS_OK: u32 = 0;
pub const STATUS_THROWN: u32 = 1;
