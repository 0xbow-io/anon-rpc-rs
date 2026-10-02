#![doc = include_str!("../README.md")]
#![forbid(unsafe_code)]

#[cfg(feature = "alloy")]
mod alloy;
mod body;
mod error;
mod fetch;
mod host;
mod kps;
mod log;
pub mod specifier;
mod tor;
mod worker;

#[cfg(test)]
mod tests;

#[cfg(feature = "alloy")]
pub use alloy::AnonRpcTransport;
pub use body::Body;
pub use error::{Error, ErrorCode};
pub use fetch::{Redirect, ResponseUrl};
pub use host::{Address, BundleInit, HttpRpcProvider, RpcProvider, Value, WorkerInit};
pub use log::{LogArg, LogEntry, LogLevel};
#[cfg(feature = "tor")]
pub use tor::TorConfig;
pub use worker::AnonRpcWorker;
