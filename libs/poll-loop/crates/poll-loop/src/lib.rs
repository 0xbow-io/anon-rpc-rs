#![doc = include_str!("../../../README.md")]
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
        clippy::unwrap_used
    )
)]

mod bounds;
#[cfg(any(unix, windows, feature = "sim"))]
mod key;
#[cfg(kani)]
#[expect(
    clippy::indexing_slicing,
    reason = "Kani proves every index of its harnesses in bounds"
)]
mod proofs;
#[cfg(any(unix, windows))]
mod runtime;
mod seam;
#[cfg(feature = "sim")]
pub mod sim;
#[cfg(any(unix, windows, kani))]
#[expect(
    unsafe_code,
    reason = "the crate's one crossing into the operating system: poll() and WSAPoll, each `unsafe` block under its SAFETY note"
)]
mod sys;

pub use bounds::{
    ADDRESSES_MAX, CONNECT_TIMEOUT_MS, HELPER_WAITERS_MAX, HELPERS_MAX, KEY_BYTES_MAX, SOCKETS_MAX,
    STORED_BYTES_MAX, TASKS_MAX, TIMERS_MAX,
};
#[cfg(any(unix, windows))]
pub use runtime::{Runtime, RuntimeConfig};
pub use seam::{Bound, BoxFuture, ByteStream, Net, NetError};
