#![cfg_attr(not(feature = "std"), no_std)]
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

extern crate alloc;

#[cfg(feature = "sim")]
macro_rules! canary {
    ($name:ident) => {
        crate::sim::Canary::$name
    };
}

#[cfg(not(feature = "sim"))]
macro_rules! canary {
    ($name:ident) => {
        crate::Unarmed
    };
}

pub(crate) use canary;

#[cfg(not(feature = "sim"))]
#[derive(Clone, Copy)]
pub(crate) struct Unarmed;

mod connection;
mod encode;
mod error;
#[cfg(feature = "std")]
mod handshake;
pub mod header;
mod mask;
#[cfg(feature = "sim")]
pub mod sim;

pub use connection::{
    CLOSE_REASON_BYTES_MAX, CONTROL_BYTES_MAX, Close, Connection, Event, FRAME_BYTES_MAX,
    MESSAGE_BYTES_FIRST, MESSAGE_BYTES_KEPT, MESSAGE_BYTES_MAX, Received, State,
    close_code_is_valid,
};
pub use encode::frame_len;
pub use error::{ReceiveError, SendError};
#[cfg(feature = "std")]
pub use handshake::{
    ACCEPT_BYTES, HOST_BYTES_MAX, HandshakeError, KEY_BYTES, NONCE_BYTES, Opening, PATH_BYTES_MAX,
    REQUEST_BYTES_MAX, RequestError, Scheme, Target, Upgrade, accept_for, key_for, open,
};
pub use header::HEADER_BYTES_MAX;
#[cfg(feature = "std")]
pub use http1::HeadError;
