#![no_std]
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

extern crate alloc;

pub mod cell;
pub mod cert;
pub mod channel;
pub mod congestion;
pub mod crypt;
pub mod handshake;
pub mod link;
pub mod relay;
pub mod rng;
pub mod wire;
