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
pub mod paths;
mod pool;
mod replacing;
pub mod specifier;
mod tor;
mod worker;

#[cfg(test)]
mod tests;

#[cfg(feature = "alloy")]
pub use alloy::AnonRpcTransport;
pub use body::Body;
pub use error::{Error, ErrorCode};
pub use fetch::{Redirect, RequestFields, ResponseUrl};
pub use host::{Address, BundleInit, HttpRpcProvider, RpcProvider, Value, WorkerInit};
pub use log::{LogArg, LogEntry, LogLevel};
pub use pool::{WorkerPool, WorkerPoolOptions};
pub use replacing::ReplacingOptions;
#[cfg(feature = "tor")]
pub use tor::TorConfig;
pub use worker::AnonRpcWorker;
