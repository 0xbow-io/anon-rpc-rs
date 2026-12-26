#[expect(
    dead_code,
    reason = "the host module reads a body through its public surface, not anon-rpc's own helpers"
)]
#[path = "../../../anon-rpc/src/body.rs"]
mod body;
#[expect(
    dead_code,
    reason = "the host module builds errors through `Error::new` alone"
)]
#[path = "../../../anon-rpc/src/error.rs"]
mod error;
#[path = "../../../anon-rpc/src/value.rs"]
mod value;

use std::{future::Future, pin::Pin};

pub use body::{Body, Stream};
pub use error::{Error, ErrorCode};
pub use value::Value;

pub type BoxFuture<'a, T> = Pin<Box<dyn Future<Output = T> + Send + 'a>>;
