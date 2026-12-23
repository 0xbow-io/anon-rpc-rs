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

const NOTE_MARK: u64 = 1 << 63;
const PHASE_BITS: u32 = 2;
const SPAN_MS_MAX: u64 = (NOTE_MARK >> PHASE_BITS) - 1;

const _: () = assert!(Phase::ALL.len() <= 1 << PHASE_BITS);

impl Phase {
    const ALL: [Phase; 4] = [Phase::Stream, Phase::Tls, Phase::Head, Phase::Body];

    fn packed(self, elapsed_ms: u64) -> u64 {
        let index = Phase::ALL.iter().position(|phase| *phase == self);
        let index = u64::try_from(index.unwrap_or_default()).unwrap_or_default();
        elapsed_ms.min(SPAN_MS_MAX) << PHASE_BITS | index
    }

    fn unpacked(packed: u64) -> LogEntry {
        let index = usize::try_from(packed & ((1 << PHASE_BITS) - 1)).unwrap_or_default();
        let phase = Phase::ALL.get(index).copied().unwrap_or(Phase::Stream);
        LogEntry::span(phase.name(), packed >> PHASE_BITS)
    }
}

#[derive(Default)]
pub(crate) struct Logs {
    order: VecDeque<u64>,
    notes: VecDeque<LogEntry>,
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
        if self.order.len() >= LOG_RETENTION && self.order.pop_front() == Some(NOTE_MARK) {
            let note = self.notes.pop_front();
            assert!(note.is_some(), "each note mark has its note");
        }
        match entry {
            Retained::Entry(entry) => {
                self.order.push_back(NOTE_MARK);
                self.notes.push_back(*entry);
            }
            Retained::Span(phase, elapsed_ms) => self.order.push_back(phase.packed(elapsed_ms)),
        }
        assert!(self.order.len() <= LOG_RETENTION);
        assert!(self.notes.len() <= self.order.len());
        self.deliver();
    }

    fn pop_front(&mut self) -> Option<LogEntry> {
        let packed = self.order.pop_front()?;
        if packed != NOTE_MARK {
            return Some(Phase::unpacked(packed));
        }
        let note = self.notes.pop_front();
        assert!(note.is_some(), "each note mark has its note");
        note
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
            let next = if let Some(entry) = self.pop_front() {
                Ok(entry)
            } else {
                let Some(error) = &self.closed else {
                    self.takers.push_front(taker);
                    return;
                };
                Err(error.clone())
            };
            if let Err(Ok(entry)) = taker.send(next) {
                self.order.push_front(NOTE_MARK);
                self.notes.push_front(entry);
            }
        }
    }
}
