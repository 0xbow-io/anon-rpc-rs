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

#[cfg(feature = "sim")]
macro_rules! sim_canary {
    ($name:literal) => {
        $crate::sim::armed($name)
    };
    ($name:literal, $defect:block) => {
        if $crate::sim::armed($name) $defect
    };
}

#[cfg(not(feature = "sim"))]
macro_rules! sim_canary {
    ($name:literal) => {
        false
    };
    ($name:literal, $defect:block) => {};
}

pub mod cell;
pub mod cert;
pub mod cgo;
pub mod channel;
pub mod circuit;
pub mod client;
pub mod congestion;
pub mod conn;
pub mod crypt;
pub mod dir;
pub mod dirclient;
pub mod handshake;
pub mod kind;
pub mod link;
pub mod mux;
pub mod onion;
pub mod order;
pub mod path;
pub mod relay;
pub mod rng;
#[cfg(feature = "sim")]
pub mod sim;
pub mod stream;
pub mod target;
pub mod upgrade;
pub mod wire;
