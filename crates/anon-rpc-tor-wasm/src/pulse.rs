use alloc::vec::Vec;

use crate::driver::StreamId;

pub const SILENCE_MS_MAX: u64 = 5_000;
pub const ANSWER_MS_MAX: u64 = 10_000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum State {
    Quiet,
    Waiting { until_ms: u64 },
    Asked { stream: StreamId, until_ms: u64 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Due {
    Ask,
    HangUp { stream: StreamId },
}

#[derive(Debug)]
pub(crate) struct Pulse {
    pub(crate) gateway: u16,
    request: Vec<u8>,
    state: State,
}

impl Pulse {
    pub(crate) fn new(gateway: u16, request: Vec<u8>) -> Self {
        Self {
            gateway,
            request,
            state: State::Quiet,
        }
    }

    pub(crate) fn sent(&mut self, now_ms: u64) {
        if self.state == State::Quiet && !sim_canary!("wasm-dead-gateway-kept") {
            self.state = State::Waiting {
                until_ms: now_ms.saturating_add(SILENCE_MS_MAX),
            };
        }
    }

    pub(crate) fn heard(&mut self) -> Option<StreamId> {
        match core::mem::replace(&mut self.state, State::Quiet) {
            State::Asked { stream, .. } => Some(stream),
            State::Quiet | State::Waiting { .. } => None,
        }
    }

    pub(crate) fn asked(&mut self, stream: StreamId, now_ms: u64) {
        self.state = State::Asked {
            stream,
            until_ms: now_ms.saturating_add(ANSWER_MS_MAX),
        };
    }

    pub(crate) fn request(&self, opened: StreamId) -> Option<&[u8]> {
        matches!(self.state, State::Asked { stream, .. } if stream == opened)
            .then_some(self.request.as_slice())
    }

    pub(crate) fn wake_ms(&self) -> Option<u64> {
        match self.state {
            State::Quiet => None,
            State::Waiting { until_ms } | State::Asked { until_ms, .. } => Some(until_ms),
        }
    }

    pub(crate) fn due(&mut self, now_ms: u64, busy: bool) -> Option<Due> {
        if self.wake_ms().is_none_or(|until_ms| now_ms < until_ms) {
            return None;
        }
        let asked = self.heard();
        if asked.is_none() && busy && !sim_canary!("wasm-silence-hangs-up") {
            return Some(Due::Ask);
        }
        asked
            .or_else(|| sim_canary!("wasm-silence-hangs-up").then_some(0))
            .map(|stream| Due::HangUp { stream })
    }
}
