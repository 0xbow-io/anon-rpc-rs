#![cfg_attr(not(any(target_arch = "wasm32", feature = "sim")), no_std)]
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
        $crate::sim::canary::armed($name)
    };
}

#[cfg(not(feature = "sim"))]
macro_rules! sim_canary {
    ($name:literal) => {
        false
    };
}

pub mod bootstrap;
mod client;
#[cfg(target_arch = "wasm32")]
mod codec;
mod coding;
pub mod dirstore;
mod dirwrite;
pub mod driver;
#[cfg(target_arch = "wasm32")]
mod exports;
pub mod gateway;
pub mod head;
pub mod http;
mod keys;
mod known;
pub mod metadata;
mod mux;
mod prepared;
pub mod provider;
mod pulse;
pub mod roots;
mod route;
#[cfg(feature = "sim")]
pub mod sim;
mod wake;
pub mod zip;
