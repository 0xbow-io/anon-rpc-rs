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

#[cfg(feature = "sim")]
pub mod sim;

mod bounds;
mod client;
mod config;
mod dial;
mod event;
mod failure;
mod handle;
mod http;
mod kept;
mod nodes;
mod signed;
mod stream;
mod tunnel;

pub use anon_rpc_nym::kind::Kind;
pub use anon_rpc_nym::mix::Cover;
pub use bounds::STREAMS_MAX;
pub use config::{Config, Dirs};
pub use event::Event;
pub use failure::Failure;
pub use handle::{Directory, Events, Fetched, Nym};
pub use stream::NymStream;
