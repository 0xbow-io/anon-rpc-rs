use std::{
    pin::Pin,
    sync::Arc,
    task::{Context, Poll},
};

use poll_loop::{BoxFuture, ByteStream};

use crate::{ErrorCode, LogEntry, body::Stream};

#[derive(Clone, Debug)]
pub struct TorError {
    pub code: ErrorCode,
    pub message: String,
    pub obsolete: bool,
    pub kind: Option<String>,
}

impl TorError {
    pub fn new(code: ErrorCode, message: impl Into<String>) -> TorError {
        TorError {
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

pub type Events = Pin<Box<dyn Stream<Item = Result<String, TorError>> + Send>>;

pub type Notes = Pin<Box<dyn Stream<Item = LogEntry> + Send>>;

pub trait Tor: Send + Sync + 'static {
    fn isolated(&self) -> Arc<dyn Tor>;

    fn bootstrap(&self) -> BoxFuture<Result<(), TorError>>;

    fn bootstrap_events(&self) -> Events;

    fn connect(&self, host: String, port: u16) -> BoxFuture<Result<Box<dyn ByteStream>, TorError>>;

    fn boot_waiting(&self) -> BoxFuture<Option<TorError>> {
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
    type Item = Result<String, TorError>;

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
