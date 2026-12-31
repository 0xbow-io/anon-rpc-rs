use core::net::IpAddr;

use crate::icmp::{ECHO_PAYLOAD_BYTES, ErrorKind};
use crate::ip::Refused;

pub const ECHOS_MAX: usize = 4;
pub const ECHO_TIMEOUT_MS: u64 = 30_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct EchoId {
    index: u8,
    generation: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EchoOutcome {
    Reply { rtt_ms: u64 },
    TimedOut,
    Error(ErrorKind),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PingError {
    Full,
    Destination,
}

#[derive(Debug, Clone, Copy)]
struct Echo {
    generation: u32,
    destination: IpAddr,
    id: u16,
    seq: u16,
    token: [u8; ECHO_PAYLOAD_BYTES],
    sent_ms: Option<u64>,
    outcome: Option<EchoOutcome>,
}

#[derive(Debug, Default)]
pub struct Echoes {
    table: [Option<Echo>; ECHOS_MAX],
    generation: u32,
}

impl Echoes {
    pub fn start(
        &mut self,
        destination: IpAddr,
        id: u16,
        token: [u8; ECHO_PAYLOAD_BYTES],
    ) -> Result<EchoId, PingError> {
        if destination.is_unspecified() || destination.is_multicast() {
            return Err(PingError::Destination);
        }
        let index = self
            .table
            .iter()
            .position(Option::is_none)
            .ok_or(PingError::Full)?;
        self.generation = self.generation.wrapping_add(1);
        let slot = self.table.get_mut(index).ok_or(PingError::Full)?;
        *slot = Some(Echo {
            generation: self.generation,
            destination,
            id,
            seq: u16::try_from(self.generation & 0xffff).unwrap_or(0),
            token,
            sent_ms: None,
            outcome: None,
        });
        Ok(EchoId {
            index: u8::try_from(index).map_err(|_| PingError::Full)?,
            generation: self.generation,
        })
    }

    pub fn reply(
        &mut self,
        source: IpAddr,
        id: u16,
        seq: u16,
        payload: &[u8],
        now_ms: u64,
    ) -> Result<(), Refused> {
        let echo = self
            .table
            .iter_mut()
            .flatten()
            .find(|echo| {
                echo.outcome.is_none()
                    && echo.sent_ms.is_some()
                    && (sim_canary!("echo-reply-unchecked")
                        || (echo.destination == source
                            && echo.id == id
                            && echo.seq == seq
                            && payload == echo.token))
            })
            .ok_or(Refused::Unmatched)?;
        let sent = echo.sent_ms.unwrap_or(now_ms);
        echo.outcome = Some(EchoOutcome::Reply {
            rtt_ms: now_ms.saturating_sub(sent),
        });
        Ok(())
    }

    pub fn error(
        &mut self,
        destination: IpAddr,
        quoted: &[u8],
        kind: ErrorKind,
    ) -> Result<(), Refused> {
        let word = |at: usize| -> Option<u16> {
            Some(u16::from_be_bytes([*quoted.get(at)?, *quoted.get(at + 1)?]))
        };
        let (Some(id), Some(seq)) = (word(4), word(6)) else {
            return Err(Refused::Truncated);
        };
        let echo = self
            .table
            .iter_mut()
            .flatten()
            .find(|echo| {
                echo.outcome.is_none()
                    && echo.sent_ms.is_some()
                    && echo.destination == destination
                    && echo.id == id
                    && echo.seq == seq
            })
            .ok_or(Refused::Unmatched)?;
        echo.outcome = Some(EchoOutcome::Error(kind));
        Ok(())
    }

    pub fn expire(&mut self, now_ms: u64) {
        for echo in self.table.iter_mut().flatten() {
            if echo.outcome.is_none()
                && echo
                    .sent_ms
                    .is_some_and(|sent| sent + ECHO_TIMEOUT_MS <= now_ms)
            {
                echo.outcome = Some(EchoOutcome::TimedOut);
            }
        }
    }

    pub fn deadline(&self) -> Option<u64> {
        self.table
            .iter()
            .flatten()
            .filter(|echo| echo.outcome.is_none())
            .map(|echo| echo.sent_ms.map_or(0, |sent| sent + ECHO_TIMEOUT_MS))
            .min()
    }

    pub fn next_due(
        &mut self,
        now_ms: u64,
    ) -> Option<(IpAddr, u16, u16, [u8; ECHO_PAYLOAD_BYTES])> {
        let echo = self
            .table
            .iter_mut()
            .flatten()
            .find(|echo| echo.sent_ms.is_none())?;
        echo.sent_ms = Some(now_ms);
        Some((echo.destination, echo.id, echo.seq, echo.token))
    }

    pub fn take_outcome(&mut self) -> Option<(EchoId, EchoOutcome)> {
        for (index, slot) in self.table.iter_mut().enumerate() {
            if let Some(echo) = slot
                && let Some(outcome) = echo.outcome
            {
                let id = EchoId {
                    index: u8::try_from(index).ok()?,
                    generation: echo.generation,
                };
                *slot = None;
                return Some((id, outcome));
            }
        }
        None
    }
}
