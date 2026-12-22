use std::collections::VecDeque;

use channel::oneshot;

use crate::Error;

pub(crate) const LOG_RETENTION: usize = 1000;
pub(crate) const LOG_TAKERS_MAX: usize = 1024;

#[derive(Clone, Debug, PartialEq)]
pub struct LogEntry {
    pub level: LogLevel,
    pub args: Vec<LogArg>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LogLevel {
    Debug,
    Info,
    Warn,
    Error,
}

#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub enum LogArg {
    String(String),
    Number(f64),
    Bool(bool),
    Null,
    Undefined,
    Bytes(Vec<u8>),
    Array(Vec<LogArg>),
    Object(Vec<(String, LogArg)>),
}

impl LogEntry {
    fn text(level: LogLevel, message: impl Into<String>) -> LogEntry {
        LogEntry {
            level,
            args: vec![LogArg::String(message.into())],
        }
    }

    pub(crate) fn info(message: impl Into<String>) -> LogEntry {
        LogEntry::text(LogLevel::Info, message)
    }

    pub(crate) fn warn(message: impl Into<String>) -> LogEntry {
        LogEntry::text(LogLevel::Warn, message)
    }

    pub(crate) fn error(message: impl Into<String>) -> LogEntry {
        LogEntry::text(LogLevel::Error, message)
    }

    pub(crate) fn span(name: impl std::fmt::Display, elapsed_ms: u64) -> LogEntry {
        LogEntry::span_with(name, elapsed_ms, "")
    }

    pub(crate) fn span_with(
        name: impl std::fmt::Display,
        elapsed_ms: u64,
        detail: &str,
    ) -> LogEntry {
        #[expect(
            clippy::cast_precision_loss,
            reason = "an elapsed time in milliseconds stays far below 2^53"
        )]
        let elapsed = elapsed_ms as f64;
        let mut fields = vec![("elapsedMs".into(), LogArg::Number(elapsed))];
        if !detail.is_empty() {
            fields.push(("detail".into(), LogArg::String(detail.into())));
        }
        LogEntry {
            level: LogLevel::Debug,
            args: vec![
                LogArg::String(format!("span {name}")),
                LogArg::Object(fields),
            ],
        }
    }
}

pub(crate) type Taker = oneshot::Sender<Result<LogEntry, Error>>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Phase {
    Stream,
    Tls,
    Head,
    Body,
}

impl Phase {
    fn name(self) -> &'static str {
        match self {
            Phase::Stream => "stream",
            Phase::Tls => "tls",
            Phase::Head => "head",
            Phase::Body => "body",
        }
    }
}

pub(crate) enum Retained {
    Entry(Box<LogEntry>),
    Span(Phase, u64),
}

const _: () = assert!(size_of::<Retained>() <= 16);

impl Retained {
    fn entry(self) -> LogEntry {
        match self {
            Retained::Entry(entry) => *entry,
            Retained::Span(phase, elapsed_ms) => LogEntry::span(phase.name(), elapsed_ms),
        }
    }
}

#[derive(Default)]
pub(crate) struct Logs {
    entries: VecDeque<Retained>,
    takers: VecDeque<Taker>,
    closed: Option<Error>,
}

impl Logs {
    pub(crate) fn push(&mut self, entry: LogEntry) {
        self.retain(Retained::Entry(Box::new(entry)));
    }

    pub(crate) fn retain(&mut self, entry: Retained) {
        if self.closed.is_some() {
            return;
        }
        if self.entries.len() >= LOG_RETENTION {
            self.entries.pop_front();
        }
        self.entries.push_back(entry);
        assert!(self.entries.len() <= LOG_RETENTION);
        self.deliver();
    }

    pub(crate) fn take(&mut self, taker: Taker) {
        self.takers
            .retain_mut(|waiting| !crate::worker::is_canceled(waiting));
        if self.takers.len() >= LOG_TAKERS_MAX {
            let _ = taker.send(Err(Error::new(
                crate::ErrorCode::QueueFull,
                "too many log reads are waiting",
            )));
            return;
        }
        self.takers.push_back(taker);
        self.deliver();
    }

    pub(crate) fn close(&mut self, error: Error) {
        self.closed.get_or_insert(error);
        self.deliver();
    }

    fn deliver(&mut self) {
        // Bound: each turn removes one taker, and at most LOG_TAKERS_MAX wait.
        while let Some(taker) = self.takers.pop_front() {
            let next = if let Some(entry) = self.entries.pop_front() {
                Ok(entry.entry())
            } else {
                let Some(error) = &self.closed else {
                    self.takers.push_front(taker);
                    return;
                };
                Err(error.clone())
            };
            if let Err(Ok(entry)) = taker.send(next) {
                self.entries.push_front(Retained::Entry(Box::new(entry)));
            }
        }
    }
}
