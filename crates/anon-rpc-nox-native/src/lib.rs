#![doc = include_str!("../README.md")]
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

mod bounds;
mod config;
mod driver;
mod event;
mod failure;
pub mod fetch;
mod handle;
pub mod https;
#[cfg(feature = "sim")]
pub mod sim;
mod storage;
mod stream;
mod transport;

pub use anon_rpc_nox::kind::Kind;
pub use bounds::{
    CLIENT_WAIT_MS, CLIENTS_MAX, EVENTS_QUEUE_MAX, MAILBOX_MAX, REFRESH_RETRY_MS, REFRESH_S,
    REST_MS_MAX, STREAMS_MAX, WRITE_BYTES_MAX,
};
pub use config::{Config, Dirs};
pub use event::Event;
pub use failure::Failure;
pub use handle::{Events, Nox};
pub use stream::NoxStream;
pub use transport::{Delivered, HttpsTransport, Transport};
