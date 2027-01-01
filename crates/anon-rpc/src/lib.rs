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
        clippy::unwrap_used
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

mod base;
mod body;
mod client;
mod coding;
mod error;
mod fetch;
mod host;
mod late;
mod log;
mod message;
mod multiplex;
mod network;
mod parked;
pub mod paths;
mod policy;
mod pool;
mod replacing;
mod rpc;
mod shelf;
#[cfg(feature = "sim")]
#[doc(hidden)]
pub mod sim;
#[expect(
    clippy::indexing_slicing,
    clippy::expect_used,
    clippy::format_collect,
    reason = "the specifier module belongs to the quorum branch, which clears these"
)]
pub mod specifier;
mod stall;
mod value;
mod worker;

pub use body::{Body, Stream};
pub use error::{Error, ErrorCode};
#[doc(hidden)]
pub use host::HostLoop;
pub use log::{LogArg, LogEntry, LogLevel};
pub use message::{Headers, Method, Parts, Redirect, Request, RequestFields, Response};
#[cfg(feature = "nox")]
pub use network::NoxConfig;
#[cfg(feature = "tor")]
pub use network::TorConfig;
#[cfg(feature = "nym")]
pub use network::{NymConfig, NymCover};
#[doc(hidden)]
pub use poll_loop::Net;
pub use pool::{GroupOptions, WorkerPool, WorkerPoolOptions};
pub use replacing::ReplacingOptions;
pub use rpc::{Address, BoxFuture, HttpRpcProvider, RpcProvider};
pub use value::Value;
pub use worker::{AnonRpcWorker, TlsRoots};

#[cfg(feature = "test-route")]
#[doc(hidden)]
pub mod vectors {
    pub use crate::error::TOR_EXIT_FAILURE_KINDS;
    pub use crate::network::{
        Clients, Events, Name, Network, NetworkError, NoEvents, SharedClients,
    };
    #[cfg(feature = "tor")]
    pub use crate::network::{failure_error, same_tor_client, tor_error};
    #[cfg(feature = "nox")]
    pub use crate::network::{nox_error, same_nox_client};
    #[cfg(feature = "nym")]
    pub use crate::network::{nym_error, same_nym_client};
    pub use crate::policy::is_global;
    pub use crate::replacing::{Outcome, RouteHealth, host_of};
}
