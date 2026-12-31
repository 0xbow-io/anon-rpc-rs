use super::emit::{self, Extra, Outgoing};
use super::recv::{Arrival, Receiver};
use super::rtt::Rtt;
use super::send::{Next, Sender};
use super::syn::{PeerSyn, SynSent};
use super::wire::{ACK, Block, FIN, PSH, RST, SACK_BLOCKS_MAX, SYN, Segment};
use super::{
    CloseReason, DATA_RETRIES_MAX, KEEPALIVE_INTERVAL_MS, KEEPALIVE_PROBES_MAX, Limiter,
    MSS_IPV4_DEFAULT, MSS_IPV6_DEFAULT, MSS_MIN, State, Tuple, UNACCEPTABLE_ACKS_PER_SECOND,
    earliest, segment_bytes_max,
};
use crate::icmp::{self, ErrorKind};
use crate::ip::Refused;
use crate::ring::Ring;
use crate::seq::Seq;

#[derive(Debug)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each flag is one negotiated option or one pending probe, read on every segment"
)]
pub struct Conn {
    pub tuple: Tuple,
    pub snd: Sender,
    pub rcv: Receiver,
    pub rtt: Rtt,
    pub mtu: u16,
    pub peer_mss: u16,
    pub sack: bool,
    pub scaled: bool,
    pub passive_close: bool,
    pub keepalive_idle_ms: Option<u64>,
    pub keepalive_probes: u8,
    pub last_rx_ms: u64,
    pub probe_due: bool,
    pub limiter: Limiter,
    pub soft_error: Option<ErrorKind>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Emitted {
    Data,
    Retransmit,
    Probe,
}

#[derive(Debug, Clone, Copy, Default)]
pub struct Verdict {
    pub refused: Option<Refused>,
    pub closed: Option<CloseReason>,
    pub readable: bool,
    pub writable: bool,
    pub dropped: bool,
}

impl Verdict {
    fn refused(reason: Refused) -> Verdict {
        Verdict {
            refused: Some(reason),
            ..Verdict::default()
        }
    }
}

impl Conn {
    pub fn establish(
        syn: SynSent,
        peer: PeerSyn,
        rtt_ms: Option<u64>,
        now_ms: u64,
        keepalive_idle_ms: Option<u64>,
    ) -> Conn {
        let scaled = peer.shift.is_some();
        let default_mss = if syn.tuple.remote.is_ipv4() {
            MSS_IPV4_DEFAULT
        } else {
            MSS_IPV6_DEFAULT
        };
        let peer_mss = peer.mss.unwrap_or(default_mss).max(MSS_MIN);
        let mss = u32::from(
            peer_mss
                .min(segment_bytes_max(syn.mtu, syn.tuple.remote))
                .max(MSS_MIN),
        );
        let mut rtt = syn.rtt;
        rtt.clear_backoff();
        if let Some(sample) = rtt_ms {
            rtt.sample(sample);
        }
        let mut snd = Sender::new(syn.tx, syn.iss, mss);
        snd.shift = if scaled { peer.shift.unwrap_or(0) } else { 0 };
        snd.update_window(peer.irs, peer.ack, peer.window, false, true);
        snd.fin_queued = syn.close_requested;
        let (shift, window_bytes) = if scaled {
            (syn.shift, syn.window_bytes)
        } else {
            (0, syn.window_bytes.min(0xffff))
        };
        let rx_limit = usize::try_from(window_bytes).unwrap_or(usize::MAX) + (1usize << shift);
        let rcv = Receiver::new(
            Ring::new(rx_limit.min(syn.rx_limit)),
            peer.irs,
            window_bytes,
            shift,
            u32::from(syn.mss_local),
        );
        Conn {
            tuple: syn.tuple,
            snd,
            rcv,
            rtt,
            mtu: syn.mtu,
            peer_mss,
            sack: peer.sack_permitted,
            scaled,
            passive_close: false,
            keepalive_idle_ms,
            keepalive_probes: 0,
            last_rx_ms: now_ms,
            probe_due: false,
            limiter: Limiter::default(),
            soft_error: syn.soft_error,
        }
    }

    pub fn state(&self) -> State {
        match (self.snd.fin_sent, self.snd.fin_acked, self.rcv.fin_received) {
            (false, _, false) => State::Established,
            (false, _, true) => State::CloseWait,
            (true, false, false) => State::FinWait1,
            (true, true, false) => State::FinWait2,
            (true, false, true) if self.passive_close => State::LastAck,
            (true, false, true) => State::Closing,
            (true, true, true) if self.passive_close => State::Closed,
            (true, true, true) => State::TimeWait,
        }
    }

    pub fn finished(&self) -> bool {
        self.rcv.fin_received && self.snd.all_done()
    }

    fn answer_unacceptable(&mut self, now_ms: u64) {
        if self.limiter.allow(now_ms, UNACCEPTABLE_ACKS_PER_SECOND) {
            self.rcv.ack_now = true;
        }
    }

    pub fn input(&mut self, segment: &Segment<'_>, now_ms: u64) -> Verdict {
        let length =
            u32::try_from(segment.payload.len()).unwrap_or(u32::MAX) + u32::from(segment.has(FIN));
        if !self.rcv.acceptable(segment.seq, length) {
            if segment.has(RST) {
                return Verdict::refused(Refused::OutOfWindow);
            }
            let data = u32::try_from(segment.payload.len()).unwrap_or(u32::MAX);
            if data > 0 && segment.seq.add(data).le(self.rcv.nxt) {
                self.rcv.dsack = Some(Block {
                    start: segment.seq,
                    end: segment.seq.add(data),
                });
            }
            if segment.has(FIN) && segment.seq.add(length).le(self.rcv.nxt) {
                self.rcv.ack_now = true;
            } else if length > 0 && segment.seq.add(length).le(self.rcv.nxt) {
                self.rcv.schedule_ack(Arrival::Duplicate, now_ms);
            } else {
                self.answer_unacceptable(now_ms);
            }
            return Verdict::refused(Refused::OutOfWindow);
        }
        if segment.has(RST) {
            if segment.seq == self.rcv.nxt || sim_canary!("rst-in-window-accepted") {
                return Verdict {
                    closed: Some(CloseReason::Reset),
                    ..Verdict::default()
                };
            }
            self.answer_unacceptable(now_ms);
            return Verdict::refused(Refused::Challenged);
        }
        if segment.has(SYN) {
            if sim_canary!("syn-in-window-resets") {
                return Verdict {
                    closed: Some(CloseReason::Reset),
                    ..Verdict::default()
                };
            }
            self.answer_unacceptable(now_ms);
            return Verdict::refused(Refused::Challenged);
        }
        if !segment.has(ACK) {
            return Verdict::refused(Refused::Malformed);
        }
        let oldest = self.snd.una.sub(self.snd.window_max.max(1));
        let ack_bad = segment.ack.gt(self.snd.nxt) || segment.ack.lt(oldest);
        if ack_bad && !sim_canary!("ack-check-skipped") {
            self.answer_unacceptable(now_ms);
            return Verdict::refused(Refused::AckUnacceptable);
        }
        self.take_valid(segment, now_ms)
    }

    fn take_valid(&mut self, segment: &Segment<'_>, now_ms: u64) -> Verdict {
        let mut verdict = Verdict::default();
        self.last_rx_ms = now_ms;
        self.keepalive_probes = 0;
        self.snd.persist_probes = 0;
        let blocks = if self.sack {
            segment.options.sack_blocks()
        } else {
            &[]
        };
        let acked = self.snd.on_ack(segment.ack, blocks, now_ms, &mut self.rtt);
        self.snd.update_window(
            segment.seq,
            segment.ack,
            segment.window,
            self.scaled,
            acked.bytes > 0,
        );
        self.snd.detect_losses(now_ms, &self.rtt);
        verdict.writable = acked.bytes > 0;
        if !self.rcv.fin_received && (!segment.payload.is_empty() || segment.has(FIN)) {
            let arrival = self
                .rcv
                .take(segment.seq, segment.payload, segment.has(FIN));
            verdict.dropped = matches!(arrival, Arrival::Dropped) && !segment.payload.is_empty();
            if !segment.payload.is_empty() {
                self.rcv.schedule_ack(arrival, now_ms);
                verdict.readable = matches!(arrival, Arrival::InOrder | Arrival::Filled);
            }
            if self.rcv.settle_fin() {
                verdict.readable = true;
                if !self.snd.fin_sent {
                    self.passive_close = true;
                }
            }
        }
        self.snd.arm_persist(now_ms, &self.rtt);
        if self.finished() {
            verdict.closed = Some(CloseReason::Finished);
        }
        verdict
    }

    pub fn on_icmp(&mut self, kind: ErrorKind, seq: Seq) -> Result<(), Refused> {
        let outstanding = self.snd.nxt.since(self.snd.una);
        if !seq.within(self.snd.una, outstanding) && !sim_canary!("icmp-seq-unchecked") {
            return Err(Refused::Unmatched);
        }
        match kind {
            ErrorKind::TooBig(mtu) => {
                let floor = if self.tuple.remote.is_ipv4() {
                    icmp::IPV4_MTU_MIN
                } else {
                    icmp::IPV6_MTU_MIN
                };
                let mtu = mtu.max(floor);
                if mtu >= self.mtu || sim_canary!("packet-too-big-ignored") {
                    return Ok(());
                }
                self.mtu = mtu;
                let mss = u32::from(
                    self.peer_mss
                        .min(segment_bytes_max(mtu, self.tuple.remote))
                        .max(MSS_MIN),
                );
                self.snd.shrink_mss(mss);
            }
            ErrorKind::Unreachable(_) | ErrorKind::TimeExceeded => self.soft_error = Some(kind),
        }
        Ok(())
    }

    pub fn on_timers(&mut self, now_ms: u64) -> Option<CloseReason> {
        let timed_out = Some(CloseReason::TimedOut {
            soft_error: self.soft_error,
        });
        if self.snd.rto_at.is_some_and(|at| at <= now_ms) {
            if !self.snd.outstanding() {
                self.snd.rto_at = None;
            } else if self.snd.retries >= DATA_RETRIES_MAX && !sim_canary!("retries-unbounded") {
                return timed_out;
            } else {
                self.snd.on_rto(now_ms, &mut self.rtt);
            }
        }
        if self.snd.rack_at.is_some_and(|at| at <= now_ms) {
            self.snd.detect_losses(now_ms, &self.rtt);
        }
        if self.snd.persist_at.is_some_and(|at| at <= now_ms) {
            if self.snd.persist_exhausted() {
                return timed_out;
            }
            self.snd.persist_at = None;
            self.snd.persist_probes += 1;
            self.probe_due = !sim_canary!("zero-window-unprobed");
        }
        if let Some(at) = self.keepalive_at()
            && at <= now_ms
        {
            if self.keepalive_probes >= KEEPALIVE_PROBES_MAX {
                return timed_out;
            }
            self.keepalive_probes += 1;
            self.probe_due = !sim_canary!("keepalive-silent");
        }
        self.snd.arm_persist(now_ms, &self.rtt);
        None
    }

    fn keepalive_at(&self) -> Option<u64> {
        let idle = self.keepalive_idle_ms?;
        if self.snd.outstanding() || self.snd.unsent() > 0 || self.snd.persist_at.is_some() {
            return None;
        }
        Some(self.last_rx_ms + idle + u64::from(self.keepalive_probes) * KEEPALIVE_INTERVAL_MS)
    }

    pub fn deadline(&self) -> Option<u64> {
        let send = earliest(
            earliest(self.snd.rto_at, self.snd.rack_at),
            self.snd.persist_at,
        );
        let ack = if self.rcv.ack_now {
            Some(0)
        } else {
            self.rcv.ack_due_ms
        };
        let probe = if self.probe_due { Some(0) } else { None };
        earliest(earliest(send, ack), earliest(probe, self.keepalive_at()))
    }

    pub fn poll_data(&mut self, into: &mut [u8], now_ms: u64) -> Option<(usize, Emitted)> {
        let mut blocks = [Block::default(); SACK_BLOCKS_MAX];
        let count = if self.sack {
            self.rcv.sack_blocks(&mut blocks)
        } else {
            0
        };
        let blocks = blocks.get(..count).unwrap_or(&[]);
        let options = emit::options_bytes(&Extra::Sack(blocks));
        let room = u32::from(segment_bytes_max(self.mtu, self.tuple.remote))
            .saturating_sub(u32::try_from(options).unwrap_or(u32::MAX))
            .min(self.snd.mss);
        if let Some(next) = self.snd.next_segment() {
            let written = match next {
                Next::Retransmit(index) => self
                    .retransmit(into, index, room, blocks, now_ms)
                    .map(|length| (length, Emitted::Retransmit)),
                Next::Fresh { bytes, fin } => self
                    .transmit_fresh(into, bytes.min(room), fin, blocks, now_ms)
                    .map(|length| (length, Emitted::Data)),
            };
            if written.is_some() {
                return written;
            }
        }
        if self.probe_due {
            self.probe_due = false;
            return self
                .write(into, self.snd.una.sub(1), (0, 0), ACK, blocks)
                .map(|length| (length, Emitted::Probe));
        }
        None
    }

    pub fn poll_ack(&mut self, into: &mut [u8], now_ms: u64) -> Option<usize> {
        if !self.rcv.ack_wanted(now_ms) {
            return None;
        }
        let mut blocks = [Block::default(); SACK_BLOCKS_MAX];
        let count = if self.sack {
            self.rcv.sack_blocks(&mut blocks)
        } else {
            0
        };
        let blocks = blocks.get(..count).unwrap_or(&[]);
        self.write(into, self.snd.nxt, (0, 0), ACK, blocks)
    }

    fn retransmit(
        &mut self,
        into: &mut [u8],
        index: usize,
        room: u32,
        blocks: &[Block],
        now_ms: u64,
    ) -> Option<usize> {
        let mss = self.snd.mss;
        self.snd.mss = room.max(1);
        let record = self.snd.split_for(index);
        self.snd.mss = mss;
        let record = record?;
        let fin = record.fin;
        let data = record.bytes() - u32::from(fin);
        let offset = record.start.since(self.snd.una);
        let flags = ACK | if fin { FIN } else { 0 };
        let written = self.write(into, record.start, (offset, data), flags, blocks)?;
        self.snd.mark_retransmitted(index, now_ms);
        if self.snd.rto_at.is_none() {
            self.snd.rto_at = Some(now_ms + self.rtt.rto_ms());
        }
        Some(written)
    }

    fn transmit_fresh(
        &mut self,
        into: &mut [u8],
        bytes: u32,
        fin: bool,
        blocks: &[Block],
        now_ms: u64,
    ) -> Option<usize> {
        let fin = fin && (bytes == self.snd.unsent() || sim_canary!("fin-before-data"));
        let offset = self.snd.in_flight_data();
        let push = bytes > 0 && bytes == self.snd.unsent();
        let flags = ACK | if fin { FIN } else { 0 } | if push { PSH } else { 0 };
        let written = self.write(into, self.snd.nxt, (offset, bytes), flags, blocks)?;
        self.snd.record_fresh(bytes, fin, now_ms);
        if self.snd.rto_at.is_none() {
            self.snd.rto_at = Some(now_ms + self.rtt.rto_ms());
        }
        Some(written)
    }

    fn write(
        &mut self,
        into: &mut [u8],
        seq: Seq,
        data: (u32, u32),
        flags: u8,
        blocks: &[Block],
    ) -> Option<usize> {
        let window = self.rcv.window_field();
        let offset = usize::try_from(data.0).ok()?;
        let length = usize::try_from(data.1).ok()?;
        let payload = self.snd.tx.slices(offset, length);
        if payload.0.len() + payload.1.len() != length {
            return None;
        }
        let segment = Outgoing {
            seq,
            ack: self.rcv.nxt,
            flags,
            window,
            extra: Extra::Sack(blocks),
            payload,
        };
        let written = emit::write(into, &self.tuple, &segment)?;
        self.rcv.acked();
        Some(written)
    }

    pub fn send(&mut self, data: &[u8]) -> usize {
        if self.snd.fin_queued {
            return 0;
        }
        self.snd.tx.push(data)
    }

    pub fn readable(&self) -> &[u8] {
        self.rcv.rx.slices(0, self.rcv.rx.len()).0
    }

    pub fn consume(&mut self, count: usize) {
        self.rcv.consume(count);
        if count > 0 && self.rcv.wants_window_update() {
            self.rcv.ack_now = true;
        }
    }

    pub fn close(&mut self) {
        self.snd.fin_queued = true;
    }

    pub fn reset_segment(&self) -> Outgoing<'static> {
        Outgoing {
            seq: self.snd.nxt,
            ack: self.rcv.nxt,
            flags: RST | ACK,
            window: 0,
            extra: Extra::None,
            payload: (&[], &[]),
        }
    }

    pub fn last_window_field(&self) -> u16 {
        let span = if self.rcv.advertised.lt(self.rcv.nxt) {
            0
        } else {
            self.rcv.advertised.since(self.rcv.nxt)
        };
        u16::try_from(span.div_ceil(1 << self.rcv.shift)).unwrap_or(u16::MAX)
    }
}
