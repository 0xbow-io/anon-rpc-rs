use std::{
    collections::VecDeque,
    fmt::Write as _,
    pin::pin,
    sync::{
        Mutex,
        atomic::{AtomicBool, Ordering},
    },
};

use tokio::sync::Notify;

use crate::Error;

/// How many undelivered entries a worker retains before dropping the oldest.
const LOG_RETENTION: usize = 1000;

/// One log entry, as [`AnonRpcWorker::accept_log`](crate::AnonRpcWorker::accept_log)
/// delivers it.
#[derive(Clone, Debug, PartialEq)]
pub struct LogEntry {
    /// The entry's severity.
    pub level: LogLevel,
    /// The logged values, in order.
    pub args: Vec<LogArg>,
}

/// The severity of a [`LogEntry`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LogLevel {
    /// Detail useful only when debugging.
    Debug,
    /// Routine progress.
    Info,
    /// Something unexpected that the worker survived.
    Warn,
    /// A failure.
    Error,
}

/// One logged value: the specification's `LogArg` (§13).
#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub enum LogArg {
    /// A string.
    String(String),
    /// A number.
    Number(f64),
    /// A boolean.
    Bool(bool),
    /// `null`.
    Null,
    /// `undefined`.
    Undefined,
    /// A `Uint8Array`.
    Bytes(Vec<u8>),
    /// An array.
    Array(Vec<LogArg>),
    /// An object's properties, in order.
    Object(Vec<(String, LogArg)>),
}

impl LogEntry {
    pub(crate) fn info(message: impl Into<String>) -> Self {
        Self {
            level: LogLevel::Info,
            args: vec![LogArg::String(message.into())],
        }
    }

    pub(crate) fn warn(message: impl Into<String>) -> Self {
        Self {
            level: LogLevel::Warn,
            args: vec![LogArg::String(message.into())],
        }
    }

    pub(crate) fn error(message: impl Into<String>) -> Self {
        Self {
            level: LogLevel::Error,
            args: vec![LogArg::String(message.into())],
        }
    }
}

/// The bounded, pull-based buffer that `accept_log` reads from.
///
/// Until the host first asks for an entry, each one is also emitted as a
/// `tracing` event, so a host that never reads its logs still sees them.
pub(crate) struct LogQueue {
    state: Mutex<QueueState>,
    pushed: Notify,
    claimed: AtomicBool,
}

#[derive(Default)]
struct QueueState {
    entries: VecDeque<LogEntry>,
    closed: Option<Error>,
}

impl LogQueue {
    pub(crate) fn new() -> Self {
        Self {
            state: Mutex::default(),
            pushed: Notify::new(),
            claimed: AtomicBool::new(false),
        }
    }

    /// Retain `entry`, dropping the oldest entry once the bound is reached.
    pub(crate) fn push(&self, entry: LogEntry) {
        let mut state = self.state.lock().expect("log queue lock");
        if state.closed.is_some() {
            return;
        }
        if !self.claimed.load(Ordering::Relaxed) {
            echo(&entry);
        }
        state.entries.push_back(entry);
        if state.entries.len() > LOG_RETENTION {
            state.entries.pop_front();
        }
        drop(state);
        self.pushed.notify_waiters();
    }

    /// The next entry, waiting for one if none is retained.
    ///
    /// An entry leaves the queue only in the poll that returns it, so
    /// dropping a pending call consumes nothing.
    pub(crate) async fn take(&self) -> Result<LogEntry, Error> {
        self.claimed.store(true, Ordering::Relaxed);
        loop {
            let mut pushed = pin!(self.pushed.notified());
            pushed.as_mut().enable();
            {
                let mut state = self.state.lock().expect("log queue lock");
                if let Some(entry) = state.entries.pop_front() {
                    return Ok(entry);
                }
                if let Some(error) = &state.closed {
                    return Err(error.clone());
                }
            }
            pushed.await;
        }
    }

    /// Stop accepting entries. Retained entries stay deliverable; after
    /// them, `take` fails with `error`.
    pub(crate) fn close(&self, error: Error) {
        let mut state = self.state.lock().expect("log queue lock");
        state.closed.get_or_insert(error);
        drop(state);
        self.pushed.notify_waiters();
    }
}

fn echo(entry: &LogEntry) {
    let mut message = String::new();
    for (i, arg) in entry.args.iter().enumerate() {
        if i > 0 {
            message.push(' ');
        }
        render(&mut message, arg);
    }
    match entry.level {
        LogLevel::Debug => tracing::debug!(target: "anon_rpc", "{message}"),
        LogLevel::Info => tracing::info!(target: "anon_rpc", "{message}"),
        LogLevel::Warn => tracing::warn!(target: "anon_rpc", "{message}"),
        LogLevel::Error => tracing::error!(target: "anon_rpc", "{message}"),
    }
}

fn render(out: &mut String, arg: &LogArg) {
    let _ = match arg {
        LogArg::String(s) => write!(out, "{s}"),
        LogArg::Number(n) => write!(out, "{n}"),
        LogArg::Bool(b) => write!(out, "{b}"),
        LogArg::Null => write!(out, "null"),
        LogArg::Undefined => write!(out, "undefined"),
        LogArg::Bytes(bytes) => write!(out, "Uint8Array({})", bytes.len()),
        LogArg::Array(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                render(out, item);
            }
            out.push(']');
            Ok(())
        }
        LogArg::Object(entries) => {
            out.push('{');
            for (i, (key, value)) in entries.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "{key}: ");
                render(out, value);
            }
            out.push('}');
            Ok(())
        }
    };
}

#[cfg(test)]
mod tests {
    use std::{sync::Arc, time::Duration};

    use super::*;
    use crate::ErrorCode;

    fn entry(n: usize) -> LogEntry {
        LogEntry {
            level: LogLevel::Info,
            args: vec![LogArg::Number(n as f64)],
        }
    }

    #[tokio::test]
    async fn delivers_in_order() {
        let queue = LogQueue::new();
        for n in 0..3 {
            queue.push(entry(n));
        }
        for n in 0..3 {
            assert_eq!(queue.take().await.unwrap(), entry(n));
        }
    }

    #[tokio::test]
    async fn retains_the_newest_thousand() {
        let queue = LogQueue::new();
        for n in 0..LOG_RETENTION + 5 {
            queue.push(entry(n));
        }
        queue.close(Error::closed());
        for n in 5..LOG_RETENTION + 5 {
            assert_eq!(queue.take().await.unwrap(), entry(n));
        }
        assert_eq!(queue.take().await.unwrap_err().code(), ErrorCode::Closed);
    }

    #[tokio::test]
    async fn a_dropped_take_consumes_nothing() {
        let queue = LogQueue::new();
        let pending = tokio::time::timeout(Duration::from_millis(20), queue.take()).await;
        assert!(pending.is_err());
        queue.push(entry(1));
        assert_eq!(queue.take().await.unwrap(), entry(1));
    }

    #[tokio::test]
    async fn a_waiting_take_receives_the_next_entry() {
        let queue = Arc::new(LogQueue::new());
        let taker = tokio::spawn({
            let queue = queue.clone();
            async move { queue.take().await }
        });
        tokio::task::yield_now().await;
        queue.push(entry(7));
        assert_eq!(taker.await.unwrap().unwrap(), entry(7));
    }

    #[tokio::test]
    async fn drains_after_close_then_fails() {
        let queue = LogQueue::new();
        queue.push(entry(1));
        queue.close(Error::closed());
        queue.push(entry(2));
        assert_eq!(queue.take().await.unwrap(), entry(1));
        assert_eq!(queue.take().await.unwrap_err().code(), ErrorCode::Closed);
    }
}
