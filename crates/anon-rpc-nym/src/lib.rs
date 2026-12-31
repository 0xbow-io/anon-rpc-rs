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
}

#[cfg(not(feature = "sim"))]
macro_rules! sim_canary {
    ($name:literal) => {
        false
    };
}

pub mod address;
mod crypt;
pub mod dir;
pub mod dns;
pub mod exit;
pub mod fragment;
pub mod gateway;
pub mod kind;
pub mod lateness;
pub mod link;
pub mod lioness;
pub mod message;
pub mod mix;
pub mod packet;
pub mod reply;
pub mod rng;
pub mod route;
#[cfg(feature = "sim")]
pub mod sim;
pub mod sphinx;
pub mod tunnel;
pub mod wire;
