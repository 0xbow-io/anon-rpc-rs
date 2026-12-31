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

pub mod abi;
pub mod bincode;
pub mod claim;
pub mod client;
pub mod directory;
pub mod exit_rules;
pub mod json;
pub mod kind;
pub mod lioness;
pub mod payload;
pub mod pinned;
pub mod primitives;
pub mod rng;
pub mod route;
#[cfg(feature = "sim")]
pub mod sim;
pub mod sphinx;
pub mod surb;
pub mod topology;
pub mod tunnel;
