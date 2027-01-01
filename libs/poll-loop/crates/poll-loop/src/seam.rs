use core::{
    fmt,
    future::Future,
    pin::Pin,
    task::{Context, Poll},
};
use std::net::SocketAddr;
use std::path::Path;

pub type BoxFuture<T> = Pin<Box<dyn Future<Output = T> + Send + 'static>>;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Bound {
    Tasks,
    HostTasks,
    Timers,
    Sockets,
    Helpers,
    Addresses,
    StoredBytes,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NetError {
    Shutdown,
    Full(Bound),
    Timeout,
    Resolve,
    Refused,
    Reset,
    Unsent,
    Failed(&'static str),
    Io(std::io::ErrorKind),
    Storage(std::io::ErrorKind),
}

impl fmt::Display for NetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NetError::Shutdown => f.write_str("the network loop has stopped"),
            NetError::Full(bound) => write!(f, "the network loop is at its bound of {bound:?}"),
            NetError::Timeout => f.write_str("timed out"),
            NetError::Resolve => f.write_str("the name did not resolve"),
            NetError::Refused => f.write_str("the connection was refused"),
            NetError::Reset => f.write_str("the connection was reset"),
            NetError::Unsent => f.write_str("the connection closed before the request was sent"),
            NetError::Failed(cause) => write!(f, "the connection failed: {cause}"),
            NetError::Io(kind) => write!(f, "{kind}"),
            NetError::Storage(kind) => write!(f, "storage: {kind}"),
        }
    }
}

impl std::error::Error for NetError {}

pub trait ByteStream: Send + Unpin + 'static {
    fn poll_read(&mut self, cx: &mut Context<'_>, buf: &mut [u8]) -> Poll<Result<usize, NetError>>;

    fn poll_write(&mut self, cx: &mut Context<'_>, buf: &[u8]) -> Poll<Result<usize, NetError>>;

    fn poll_close(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), NetError>>;

    fn answered(&self) -> Option<bool> {
        None
    }

    fn rest(&mut self) -> bool {
        true
    }
}

impl ByteStream for Box<dyn ByteStream> {
    fn poll_read(&mut self, cx: &mut Context<'_>, buf: &mut [u8]) -> Poll<Result<usize, NetError>> {
        (**self).poll_read(cx, buf)
    }

    fn poll_write(&mut self, cx: &mut Context<'_>, buf: &[u8]) -> Poll<Result<usize, NetError>> {
        (**self).poll_write(cx, buf)
    }

    fn poll_close(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), NetError>> {
        (**self).poll_close(cx)
    }

    fn answered(&self) -> Option<bool> {
        (**self).answered()
    }

    fn rest(&mut self) -> bool {
        (**self).rest()
    }
}

pub trait Net: Send + Sync + 'static {
    fn now_ms(&self) -> u64;

    fn unix_time_s(&self) -> u64;

    fn fill_entropy(&self, out: &mut [u8]) -> Result<(), NetError>;

    fn sleep_until_ms(&self, deadline_ms: u64) -> BoxFuture<Result<(), NetError>>;

    fn spawn(&self, task: BoxFuture<()>) -> Result<(), NetError>;

    fn spawn_host(&self, task: BoxFuture<()>) -> Result<(), NetError>;

    fn poll_heavy(&self, _cx: &mut Context<'_>) -> Poll<()> {
        Poll::Ready(())
    }

    fn resolve(&self, host: &str, port: u16) -> BoxFuture<Result<Vec<SocketAddr>, NetError>>;

    fn connect(&self, address: SocketAddr) -> BoxFuture<Result<Box<dyn ByteStream>, NetError>>;

    fn load(&self, dir: &Path, key: &str) -> BoxFuture<Result<Option<Vec<u8>>, NetError>>;

    fn store(&self, dir: &Path, key: &str, bytes: Vec<u8>) -> BoxFuture<Result<(), NetError>>;
}
