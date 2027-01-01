use alloc::collections::VecDeque;
use alloc::string::String;
use alloc::vec::Vec;

use crate::exit_rules::{HELLO_MAX, Refusal, check_message, hello_prefix};
use crate::kind::{Error, Kind};
use crate::payload::{Fin, PART_DATA_MAX, RejectCode, TUNNEL_ID_LEN, TunnelReply};
use ecc_field::dit;

mod receive;

pub const SURBS_MIN: u32 = 8;
pub const SURBS_MAX: u32 = 16;
pub const HOLD_MS: u32 = 15_000;
pub const GRACE_MS: u64 = 10_000;
pub const COPIES_MAX: u32 = 6;
pub const OPEN_COPIES_MAX: u32 = 2;
pub const RELISTENS_MAX: u32 = 8;
pub const OPENS_MAX: u32 = 3;
pub const OUTBOX_MAX: usize = 256 * 1024;
pub const EXCHANGE_DATA_MAX: usize = 200 * 1024;
pub const NUDGE_MS: u64 = 1_500;
pub const NUDGE_HOLD_MS: u32 = 1_000;
pub const ASK_HOLD_MS: u32 = 1_000;
pub const RTT_FIRST_MS: u64 = 800;
pub const COPY_AFTER_MIN_MS: u64 = 1_500;
pub const TAIL_COPIES_MAX: u32 = 2;
pub const GAP_MIN_MS: u64 = 1_000;
pub const INBOX_MAX: usize = 1 << 20;
pub const HELD_MAX: usize = 64;
pub const COALESCE_MS: u64 = 3;
pub const LIFETIME_MS: u64 = 600_000;
pub const BYTES_MAX: u64 = 64 * 1024 * 1024;
pub const LINK_LOST_MS: u64 = 15_000;
pub const STUCK_COPIES: u32 = 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Again {
    First,
    NewMixes,
    NewGateway,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Exchange {
    pub seq: u32,
    pub open: bool,
    pub data: Vec<u8>,
    pub close: bool,
    pub ack_offset: u64,
    pub surbs: u32,
    pub hold_ms: u32,
    pub again: Again,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Heard {
    Nothing,
    Reopen,
    Failed(Error),
}

#[expect(
    clippy::struct_excessive_bools,
    reason = "each flag is one independent step of the tunnel's stop-and-wait exchange"
)]
pub struct Tunnel {
    pub id: [u8; TUNNEL_ID_LEN],
    pub host: String,
    pub port: u16,
    started_ms: u64,
    outbox: Vec<u8>,
    last_write_ms: u64,
    shutdown_wanted: bool,
    shutdown_sent: bool,
    sent: bool,
    seq: u32,
    in_flight: Vec<u8>,
    in_flight_close: bool,
    acked: bool,
    asked_ms: u64,
    first_asked_ms: u64,
    surbs_out: u32,
    surbs_next: u32,
    need_more: bool,
    more_waits: bool,
    starved: bool,
    accepted: bool,
    unaccepted: u32,
    lost_since: Option<u64>,
    ask_again: bool,
    copies: u32,
    relistens: u32,
    batch_data: bool,
    nudged: bool,
    rtt_ms: u64,
    gap_since: Option<u64>,
    delivered: u64,
    inbox: VecDeque<u8>,
    held: Vec<(u64, Vec<u8>)>,
    eof_at: Option<u64>,
    sent_bytes: u64,
    opens: u32,
    failed: Option<Error>,
}

fn fail(kind: Kind, detail: &'static str) -> Error {
    Error::new(kind, detail)
}

pub fn reject_kind(code: RejectCode) -> Kind {
    match code {
        RejectCode::Malformed
        | RejectCode::Disabled
        | RejectCode::PortNotAllowed
        | RejectCode::HostNotAllowed
        | RejectCode::NotTls
        | RejectCode::DestinationBlocked
        | RejectCode::ByteLimit => Kind::ExitRefused,
        RejectCode::Expired => Kind::StreamTimeout,
        RejectCode::DnsFailed
        | RejectCode::ConnectFailed
        | RejectCode::SessionLimit
        | RejectCode::RateLimited
        | RejectCode::UnknownSession
        | RejectCode::OutOfOrder
        | RejectCode::UpstreamClosed => Kind::ExitUnavailable,
    }
}

impl Tunnel {
    pub fn new(
        id: [u8; TUNNEL_ID_LEN],
        host: String,
        port: u16,
        rtt_ms: u64,
        now_ms: u64,
    ) -> Tunnel {
        Tunnel {
            id,
            host,
            port,
            started_ms: now_ms,
            outbox: Vec::new(),
            last_write_ms: now_ms,
            shutdown_wanted: false,
            shutdown_sent: false,
            sent: false,
            seq: 0,
            in_flight: Vec::new(),
            in_flight_close: false,
            acked: false,
            asked_ms: now_ms,
            first_asked_ms: now_ms,
            surbs_out: 0,
            surbs_next: SURBS_MIN,
            need_more: false,
            more_waits: false,
            starved: false,
            accepted: false,
            unaccepted: 0,
            lost_since: None,
            ask_again: false,
            copies: 0,
            relistens: 0,
            batch_data: false,
            nudged: false,
            rtt_ms,
            gap_since: None,
            delivered: 0,
            inbox: VecDeque::new(),
            held: Vec::new(),
            eof_at: None,
            sent_bytes: 0,
            opens: 1,
            failed: None,
        }
    }

    pub fn write(&mut self, bytes: &[u8], now_ms: u64) -> usize {
        let _dit = dit::Guard::set();
        if self.failed.is_some() || self.shutdown_wanted {
            return 0;
        }
        let room = OUTBOX_MAX.saturating_sub(self.outbox.len());
        let take = bytes.len().min(room);
        self.outbox
            .extend_from_slice(bytes.get(..take).unwrap_or_default());
        if take > 0 {
            self.last_write_ms = now_ms;
            self.relistens = 0;
        }
        take
    }

    pub fn shutdown(&mut self) {
        self.shutdown_wanted = true;
    }

    pub fn read(&mut self, out: &mut [u8]) -> usize {
        let _dit = dit::Guard::set();
        let take = out.len().min(self.inbox.len());
        for (slot, byte) in out.iter_mut().zip(self.inbox.drain(..take)) {
            *slot = byte;
        }
        take
    }

    pub fn readable(&self) -> usize {
        self.inbox.len()
    }

    pub fn at_eof(&self) -> bool {
        self.inbox.is_empty() && self.eof_at.is_some_and(|end| self.delivered >= end)
    }

    pub fn failure(&self) -> Option<Error> {
        self.failed
    }

    pub fn writable(&self) -> usize {
        OUTBOX_MAX.saturating_sub(self.outbox.len())
    }

    pub fn delivered(&self) -> u64 {
        self.delivered
    }

    pub fn opened(&self) -> bool {
        self.sent
    }

    pub fn opening_rtt_ms(&self) -> Option<u64> {
        (self.seq == 0 && self.acked).then_some(self.rtt_ms)
    }

    pub fn finished(&self) -> bool {
        self.failed.is_some() || (self.at_eof() && self.shutdown_sent && self.outbox.is_empty())
    }

    pub fn set_failed(&mut self, error: Error) {
        if self.failed.is_none() {
            self.failed = Some(error);
        }
    }

    fn take_outbox(&mut self) {
        let take = self.outbox.len().min(EXCHANGE_DATA_MAX);
        self.in_flight = self.outbox.drain(..take).collect();
        self.in_flight_close =
            self.shutdown_wanted && !self.shutdown_sent && self.outbox.is_empty();
        if self.in_flight_close {
            self.shutdown_sent = true;
        }
    }

    fn exchange(&mut self, now_ms: u64) -> Exchange {
        self.exchange_held(now_ms, HOLD_MS)
    }

    fn exchange_held(&mut self, now_ms: u64, hold_ms: u32) -> Exchange {
        self.asked_ms = now_ms;
        self.accepted = false;
        self.ask_again = false;
        self.surbs_out = self.surbs_next;
        self.need_more = false;
        self.more_waits = false;
        self.batch_data = false;
        self.sent_bytes = self.sent_bytes.saturating_add(self.in_flight.len() as u64);
        Exchange {
            seq: self.seq,
            open: self.seq == 0,
            data: self.in_flight.clone(),
            close: self.in_flight_close,
            ack_offset: self.delivered,
            surbs: self.surbs_next,
            hold_ms,
            again: Again::First,
        }
    }

    pub fn poll_exchange(&mut self, now_ms: u64) -> Option<Exchange> {
        if self.failed.is_some() {
            return None;
        }
        if now_ms.saturating_sub(self.started_ms) > LIFETIME_MS || self.sent_bytes > BYTES_MAX {
            self.failed = Some(fail(Kind::StreamTimeout, "the tunnel reached its lifetime"));
            return None;
        }
        if !self.sent {
            return self.poll_open(now_ms);
        }
        if self.ask_again && (!self.acked || self.listening()) {
            return Some(self.exchange(now_ms));
        }
        let silent = now_ms >= self.asked_ms + u64::from(HOLD_MS) + GRACE_MS;
        if !self.acked {
            return self.poll_unconfirmed(now_ms);
        }
        let flush = !self.outbox.is_empty() && now_ms >= self.last_write_ms + COALESCE_MS;
        let close = self.shutdown_wanted && !self.shutdown_sent && self.outbox.is_empty();
        let more = self.need_more
            && self.more_waits
            && !self.starved
            && self.listening()
            && !sim_canary!("tunnel-asks-by-copy");
        if flush || close || more {
            self.seq = self.seq.wrapping_add(1);
            self.take_outbox();
            self.acked = false;
            self.copies = 0;
            self.unaccepted = 0;
            self.nudged = false;
            self.first_asked_ms = now_ms;
            let hold_ms = if flush || close { HOLD_MS } else { ASK_HOLD_MS };
            return Some(self.exchange_held(now_ms, hold_ms));
        }
        if !self.listening() {
            return None;
        }
        let gap = self
            .gap_since
            .is_some_and(|since| now_ms >= since + self.gap_after());
        if gap {
            let again = !self.held.is_empty() || self.copies + 1 < TAIL_COPIES_MAX;
            self.gap_since = again.then_some(now_ms);
        }
        if self.need_more && !self.starved && !sim_canary!("tunnel-counts-asks-as-losses") {
            return Some(self.exchange(now_ms));
        }
        (self.need_more || silent || gap)
            .then(|| self.copy(now_ms))
            .flatten()
    }

    fn listening(&self) -> bool {
        self.eof_at.is_none_or(|end| self.delivered < end)
            && self.inbox.len() < INBOX_MAX
            && self.relistens <= RELISTENS_MAX
    }

    fn copy_after(&self) -> u64 {
        let most = u64::from(HOLD_MS) + GRACE_MS;
        if sim_canary!("tunnel-copies-late") {
            return most;
        }
        let first = (3 * self.rtt_ms).clamp(COPY_AFTER_MIN_MS, most);
        let waits = self.copies.saturating_add(self.unaccepted);
        (first << waits.min(COPIES_MAX)).min(most)
    }

    fn gap_after(&self) -> u64 {
        (2 * self.rtt_ms).max(GAP_MIN_MS) << self.copies.min(COPIES_MAX)
    }

    fn poll_unconfirmed(&mut self, now_ms: u64) -> Option<Exchange> {
        if !self.outbox.is_empty() && !self.nudged && now_ms >= self.asked_ms + NUDGE_MS {
            self.nudged = true;
            self.copies += u32::from(self.accepted);
            return Some(self.exchange_held(now_ms, NUDGE_HOLD_MS));
        }
        (now_ms >= self.asked_ms + self.copy_after())
            .then(|| self.copy(now_ms))
            .flatten()
    }

    fn poll_open(&mut self, now_ms: u64) -> Option<Exchange> {
        let hello = hello_prefix(&self.outbox)
            .and_then(|(message, used)| check_message(&message, &self.host).map(|()| used));
        let used = match hello {
            Ok(used) => used,
            Err(Refusal::Incomplete) if self.outbox.len() < HELLO_MAX => return None,
            Err(refusal) => {
                self.failed = Some(fail(Kind::ExitRefused, refusal.sentence()));
                return None;
            }
        };
        self.sent = true;
        self.seq = 0;
        self.in_flight = self.outbox.drain(..used).collect();
        self.in_flight_close = false;
        self.first_asked_ms = now_ms;
        Some(self.exchange(now_ms))
    }

    pub fn on_accepted(&mut self, now_ms: u64) {
        if !self.acked && !self.accepted {
            self.asked_ms = now_ms;
        }
        self.accepted = true;
    }

    pub fn on_queued(&mut self, now_ms: u64) {
        if self.sent && !self.acked {
            self.asked_ms = now_ms;
        }
    }

    pub fn on_lost(&mut self, now_ms: u64) {
        if self.sent && !self.acked {
            self.ask_again = !sim_canary!("lost-exchange-waits-for-its-copy");
            self.note_lost(now_ms, now_ms);
        }
    }

    pub fn on_deaf(&mut self) {
        self.accepted = false;
    }

    pub fn on_gateway_left(&mut self, now_ms: u64) {
        if self.sent && self.acked && self.listening() {
            self.ask_again = true;
            self.note_lost(now_ms, now_ms);
        }
    }

    fn note_lost(&mut self, since_ms: u64, now_ms: u64) {
        let since_ms = *self.lost_since.get_or_insert(since_ms);
        if now_ms >= since_ms.saturating_add(LINK_LOST_MS) {
            self.set_failed(fail(
                Kind::GatewayUnavailable,
                "no entry gateway took the packets in time",
            ));
        }
    }

    fn copy_unaccepted(&mut self, now_ms: u64) -> Option<Exchange> {
        self.unaccepted += 1;
        self.note_lost(self.asked_ms, now_ms);
        let again = if self.unaccepted >= STUCK_COPIES {
            Again::NewGateway
        } else {
            Again::First
        };
        let exchange = self.exchange(now_ms);
        self.failed
            .is_none()
            .then_some(Exchange { again, ..exchange })
    }

    fn copy(&mut self, now_ms: u64) -> Option<Exchange> {
        if !self.acked && !self.accepted && !sim_canary!("exit-blamed-for-a-stalled-link") {
            return self.copy_unaccepted(now_ms);
        }
        self.copies += 1;
        let opening = !self.acked && self.seq == 0;
        if self.copies > if opening { OPEN_COPIES_MAX } else { COPIES_MAX } {
            let error = if self.starved {
                fail(
                    Kind::ReplyBlocksExhausted,
                    "the exit kept asking for reply blocks",
                )
            } else if opening {
                fail(
                    Kind::ExitUnavailable,
                    "the exit never answered the tunnel open",
                )
            } else {
                fail(Kind::StreamTimeout, "the tunnel stopped answering")
            };
            self.failed = Some(error);
            return None;
        }
        let again = if self.acked {
            Again::First
        } else {
            Again::NewMixes
        };
        Some(Exchange {
            again,
            ..self.exchange(now_ms)
        })
    }

    pub fn reopen(&mut self, id: [u8; TUNNEL_ID_LEN], now_ms: u64) -> bool {
        if self.opens >= OPENS_MAX || self.delivered > 0 || self.seq != 0 {
            return false;
        }
        self.opens += 1;
        self.id = id;
        let mut first = core::mem::take(&mut self.in_flight);
        first.append(&mut self.outbox);
        self.outbox = first;
        self.shutdown_sent = false;
        self.sent = false;
        self.acked = false;
        self.ask_again = false;
        self.copies = 0;
        self.unaccepted = 0;
        self.started_ms = now_ms;
        true
    }

    pub fn deadline(&self) -> Option<u64> {
        if self.failed.is_some() {
            return None;
        }
        if self.ask_again && (!self.acked || self.listening()) {
            return Some(self.asked_ms);
        }
        let mut soonest = self.started_ms + LIFETIME_MS;
        if self.sent && !self.acked {
            soonest = soonest.min(self.asked_ms + self.copy_after());
            if !self.outbox.is_empty() && !self.nudged {
                soonest = soonest.min(self.asked_ms + NUDGE_MS);
            }
        } else if self.sent && (self.listening() || sim_canary!("tunnel-wakes-when-quiet")) {
            soonest = soonest.min(self.asked_ms + u64::from(HOLD_MS) + GRACE_MS);
            if let Some(since) = self.gap_since {
                soonest = soonest.min(since + self.gap_after());
            }
        }
        if !self.outbox.is_empty() && self.acked {
            soonest = soonest.min(self.last_write_ms + COALESCE_MS);
        }
        Some(soonest)
    }

    pub fn on_reply(&mut self, reply: &TunnelReply<'_>, now_ms: u64) -> Heard {
        if self.failed.is_some() {
            return Heard::Nothing;
        }
        match reply {
            TunnelReply::Rejected { seq, code, .. } => self.on_reject(*seq, *code),
            TunnelReply::Data {
                seq,
                offset,
                data,
                fin,
            } => {
                self.on_data(*seq, *offset, data, *fin, now_ms);
                Heard::Nothing
            }
        }
    }

    fn on_reject(&mut self, seq: u32, code: RejectCode) -> Heard {
        if seq != self.seq {
            return Heard::Nothing;
        }
        if seq == 0
            && code.retryable()
            && self.delivered == 0
            && self.opens < OPENS_MAX
            && !sim_canary!("tunnel-ignores-reopen")
        {
            return Heard::Reopen;
        }
        let error = fail(reject_kind(code), code.name());
        self.failed = Some(error);
        Heard::Failed(error)
    }

    fn on_data(&mut self, seq: u32, offset: u64, data: &[u8], fin: Option<Fin>, now_ms: u64) {
        if seq > self.seq {
            return;
        }
        self.lost_since = None;
        if seq == self.seq {
            if !self.acked {
                let waited = now_ms.saturating_sub(self.first_asked_ms);
                let sample = if self.copies == 0 {
                    waited
                } else {
                    waited.min(2 * self.rtt_ms)
                };
                self.rtt_ms = (3 * self.rtt_ms + sample) / 4;
            }
            self.acked = true;
            if seq > 0 && !sim_canary!("tunnel-uploads-again") {
                self.in_flight = Vec::new();
            }
            self.asked_ms = now_ms;
            self.surbs_out = self.surbs_out.saturating_sub(1);
        }
        let before = self.delivered;
        self.place(offset, data);
        self.gap_since = if !self.held.is_empty() {
            self.gap_since.or(Some(now_ms))
        } else if self.part_due(data, fin) {
            Some(now_ms)
        } else {
            None
        };
        if self.delivered > before {
            self.copies = 0;
            self.relistens = 0;
            self.batch_data = true;
            self.starved = false;
        }
        match fin {
            Some(Fin::Eof) => {
                let end = offset.saturating_add(data.len() as u64);
                self.eof_at = Some(self.eof_at.map_or(end, |known| known.min(end)));
            }
            Some(Fin::NeedSurbs | Fin::Expired) if seq != self.seq => {}
            Some(Fin::NeedSurbs) => {
                self.need_more = true;
                self.more_waits = data.len() == PART_DATA_MAX;
                self.starved = self.delivered == before && data.is_empty();
                self.surbs_next = SURBS_MAX;
            }
            Some(Fin::Expired) => {
                self.need_more = true;
                self.surbs_next = SURBS_MIN;
                if !self.batch_data {
                    self.relistens += 1;
                }
            }
            None => {}
        }
        if seq == self.seq && self.surbs_out == 0 {
            self.need_more = true;
        }
    }

    fn part_due(&self, data: &[u8], fin: Option<Fin>) -> bool {
        data.len() == PART_DATA_MAX
            && fin.is_none()
            && self.copies < TAIL_COPIES_MAX
            && !sim_canary!("tunnel-waits-out-a-lost-tail")
    }

    fn place(&mut self, offset: u64, data: &[u8]) {
        receive::place(
            &mut self.delivered,
            &mut self.inbox,
            &mut self.held,
            offset,
            data,
        );
    }

    pub fn teardown(&mut self) -> Option<Exchange> {
        if !self.sent || !self.acked || self.failed.is_some() {
            return None;
        }
        self.seq = self.seq.wrapping_add(1);
        self.in_flight.clear();
        self.in_flight_close = true;
        self.shutdown_sent = true;
        self.failed = Some(fail(Kind::StreamTimeout, "the tunnel was closed"));
        Some(Exchange {
            seq: self.seq,
            open: false,
            data: Vec::new(),
            close: true,
            ack_offset: self.delivered,
            surbs: 0,
            hold_ms: HOLD_MS,
            again: Again::First,
        })
    }
}
