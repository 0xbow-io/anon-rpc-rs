use std::{
    pin::Pin,
    sync::Arc,
    task::{Context, Poll},
};

use poll_loop::{BoxFuture, ByteStream};

use super::Name;
use crate::{ErrorCode, LogEntry, body::Stream};

#[derive(Clone, Debug)]
pub struct NetworkError {
    pub network: Name,
    pub code: ErrorCode,
    pub message: String,
    pub obsolete: bool,
    pub kind: Option<String>,
}

impl NetworkError {
    pub fn new(network: Name, code: ErrorCode, message: impl Into<String>) -> NetworkError {
        NetworkError {
            network,
            code,
            message: message.into(),
            obsolete: false,
            kind: None,
        }
    }

    pub fn corrupted(&self) -> bool {
        self.kind.as_deref() == Some("PersistentStateCorrupted")
    }
}

pub type Events = Pin<Box<dyn Stream<Item = Result<String, NetworkError>> + Send>>;

pub type Notes = Pin<Box<dyn Stream<Item = LogEntry> + Send>>;

pub trait Network: Send + Sync + 'static {
    fn name(&self) -> Name;

    fn isolated(&self) -> Arc<dyn Network>;

    fn bootstrap(&self) -> BoxFuture<Result<(), NetworkError>>;

    fn bootstrap_events(&self) -> Events;

    fn connect(
        &self,
        host: String,
        port: u16,
    ) -> BoxFuture<Result<Box<dyn ByteStream>, NetworkError>>;

    fn expect(&self, _host: &str) {}

    fn boot_waiting(&self) -> BoxFuture<Option<NetworkError>> {
        Box::pin(async { None })
    }

    fn notes(&self) -> Notes {
        Box::pin(NoNotes)
    }

    fn close(&self) -> BoxFuture<()> {
        Box::pin(async {})
    }

    fn ended(&self) -> bool {
        false
    }
}

pub struct NoEvents;

impl Stream for NoEvents {
    type Item = Result<String, NetworkError>;

    fn poll_next(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {
        Poll::Ready(None)
    }
}

pub struct NoNotes;

impl Stream for NoNotes {
    type Item = LogEntry;

    fn poll_next(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {
        Poll::Ready(None)
    }
}
