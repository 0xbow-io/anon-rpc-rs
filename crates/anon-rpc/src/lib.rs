#![doc = include_str!("../README.md")]
#![forbid(unsafe_code)]

#[cfg(feature = "alloy")]
mod alloy;
mod body;
mod error;
mod fetch;
mod log;
pub mod paths;
mod policy;
mod pool;
mod replacing;
mod rpc;
pub mod specifier;
mod tor;
mod value;
mod worker;

#[cfg(test)]
mod tests;

#[cfg(feature = "alloy")]
pub use alloy::AnonRpcTransport;
pub use body::Body;
pub use error::{Error, ErrorCode};
pub use fetch::{Redirect, RequestFields, ResponseUrl};
pub use log::{LogArg, LogEntry, LogLevel};
pub use pool::{WorkerPool, WorkerPoolOptions};
pub use replacing::ReplacingOptions;
pub use rpc::{Address, HttpRpcProvider, RpcProvider};
#[cfg(feature = "tor")]
pub use tor::TorConfig;
pub use value::Value;
pub use worker::AnonRpcWorker;
