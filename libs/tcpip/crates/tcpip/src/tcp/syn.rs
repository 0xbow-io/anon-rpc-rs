use super::emit::{self, Extra, Outgoing};
use super::rtt::Rtt;
use super::wire::{self, ACK, RST, SYN, Segment, SynOptions};
use super::{CloseReason, SYN_RETRIES_MAX, Tuple};
use crate::icmp::ErrorKind;
use crate::ip::Refused;
use crate::ring::Ring;
use crate::seq::Seq;

#[derive(Debug)]
pub struct SynSent {
    pub tuple: Tuple,
    pub iss: Seq,
    pub tx: Ring,
    pub rx_limit: usize,
    pub window_bytes: u32,
    pub shift: u8,
    pub mss_local: u16,
    pub mtu: u16,
    pub rtt: Rtt,
    pub first_sent_ms: Option<u64>,
    pub rto_at: Option<u64>,
    pub retries: u8,
    pub syn_due: bool,
    pub close_requested: bool,
    pub soft_error: Option<ErrorKind>,
}

#[derive(Debug)]
pub enum SynInput {
    Ignored(Refused),
    Refused,
    Established { peer: PeerSyn, rtt_ms: Option<u64> },
}

#[derive(Debug, Clone, Copy)]
pub struct PeerSyn {
    pub irs: Seq,
    pub ack: Seq,
    pub window: u16,
    pub mss: Option<u16>,
    pub shift: Option<u8>,
    pub sack_permitted: bool,
}

impl SynSent {
    pub fn input(&mut self, segment: &Segment<'_>, now_ms: u64) -> SynInput {
        let expected = self.iss.add(1);
        if segment.has(ACK) && segment.ack != expected {
            return SynInput::Ignored(Refused::AckUnacceptable);
        }
        if segment.has(RST) {
            if segment.has(ACK) {
                return SynInput::Refused;
            }
            return SynInput::Ignored(Refused::Challenged);
        }
        if !segment.has(SYN) || !segment.has(ACK) {
            return SynInput::Ignored(Refused::Malformed);
        }
        let rtt_ms = match (self.retries, self.first_sent_ms) {
            (0, Some(sent)) => Some(now_ms.saturating_sub(sent)),
            _ => None,
        };
        SynInput::Established {
            peer: PeerSyn {
                irs: segment.seq,
                ack: segment.ack,
                window: segment.window,
                mss: segment.options.mss,
                shift: segment.options.window_shift,
                sack_permitted: segment.options.sack_permitted,
            },
            rtt_ms,
        }
    }

    pub fn on_timers(&mut self, now_ms: u64) -> Option<CloseReason> {
        let due = self.rto_at?;
        if due > now_ms {
            return None;
        }
        if self.retries >= SYN_RETRIES_MAX {
            return Some(CloseReason::TimedOut {
                soft_error: self.soft_error,
            });
        }
        self.retries += 1;
        self.rtt.back_off();
        self.syn_due = true;
        self.rto_at = None;
        None
    }

    pub fn deadline(&self) -> Option<u64> {
        self.rto_at
    }

    pub fn poll(&mut self, into: &mut [u8], now_ms: u64) -> Option<usize> {
        if !self.syn_due {
            return None;
        }
        let segment = Outgoing {
            seq: self.iss,
            ack: Seq(0),
            flags: SYN,
            window: u16::try_from(self.window_bytes.min(0xffff)).unwrap_or(u16::MAX),
            extra: Extra::Syn(SynOptions {
                mss: self.mss_local,
                window_shift: Some(self.shift),
                sack_permitted: true,
            }),
            payload: (&[], &[]),
        };
        let written = emit::write(into, &self.tuple, &segment)?;
        self.syn_due = false;
        if self.first_sent_ms.is_none() {
            self.first_sent_ms = Some(now_ms);
        }
        self.rto_at = Some(now_ms + self.rtt.rto_ms());
        Some(written)
    }

    pub fn quoted_matches(&self, seq: Seq) -> bool {
        seq == self.iss
    }

    pub fn window_shift_offered(&self) -> u8 {
        self.shift.min(wire::WINDOW_SHIFT_MAX)
    }
}
