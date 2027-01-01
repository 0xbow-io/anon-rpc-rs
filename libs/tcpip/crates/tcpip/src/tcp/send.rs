use alloc::collections::VecDeque;

use super::rtt::Rtt;
use super::wire::Block;
use super::{
    INITIAL_WINDOW_SEGMENTS, PERSIST_PROBES_MAX, REORDER_RESET_RECOVERIES, REORDER_STEPS_MAX,
    SENT_SEGMENTS_MAX,
};
use crate::ring::Ring;
use crate::seq::Seq;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Sent {
    pub start: Seq,
    pub end: Seq,
    pub sent_ms: u64,
    pub transmissions: u8,
    pub sacked: bool,
    pub lost: bool,
    pub fin: bool,
}

impl Sent {
    pub fn bytes(&self) -> u32 {
        self.end.since(self.start)
    }
}

#[derive(Debug, Clone, Copy, Default)]
struct Rack {
    sent_ms: u64,
    end: Seq,
    rtt_ms: u64,
    valid: bool,
    reorder_steps: u32,
    recoveries_clean: u32,
    dsack_round_end: Option<Seq>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Next {
    Retransmit(usize),
    Fresh { bytes: u32, fin: bool },
}

#[derive(Debug, Clone, Copy, Default)]
pub struct Acked {
    pub bytes: u32,
    pub advanced: bool,
    pub fin_acked: bool,
}

#[derive(Debug)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "the FIN progress and the recovery kick are independent flags of one sender"
)]
pub struct Sender {
    pub tx: Ring,
    pub sent: VecDeque<Sent>,
    pub una: Seq,
    pub nxt: Seq,
    pub window: u32,
    pub window_max: u32,
    pub wl1: Seq,
    pub wl2: Seq,
    pub shift: u8,
    pub mss: u32,
    pub cwnd: u32,
    sacked_new: u32,
    pub ssthresh: u32,
    pub recovery_end: Option<Seq>,
    pub rto_end: Option<Seq>,
    pub recovery_kick: bool,
    pub fin_queued: bool,
    pub fin_sent: bool,
    pub fin_acked: bool,
    pub rto_at: Option<u64>,
    pub rack_at: Option<u64>,
    pub persist_at: Option<u64>,
    pub persist_probes: u8,
    pub retries: u8,
    rack: Rack,
}

impl Sender {
    pub fn new(tx: Ring, iss: Seq, mss: u32) -> Sender {
        let window = INITIAL_WINDOW_SEGMENTS * mss;
        Sender {
            tx,
            sent: VecDeque::new(),
            una: iss.add(1),
            nxt: iss.add(1),
            window: 0,
            window_max: 0,
            wl1: Seq(0),
            wl2: Seq(0),
            shift: 0,
            mss,
            cwnd: window.min(14_600.max(2 * mss)),
            sacked_new: 0,
            ssthresh: u32::MAX,
            recovery_end: None,
            rto_end: None,
            recovery_kick: false,
            fin_queued: false,
            fin_sent: false,
            fin_acked: false,
            rto_at: None,
            rack_at: None,
            persist_at: None,
            persist_probes: 0,
            retries: 0,
            rack: Rack {
                reorder_steps: 1,
                ..Rack::default()
            },
        }
    }

    pub fn in_flight_data(&self) -> u32 {
        let total = self.nxt.since(self.una);
        if self.fin_sent && !self.fin_acked {
            total.saturating_sub(1)
        } else {
            total
        }
    }

    pub fn unsent(&self) -> u32 {
        u32::try_from(self.tx.len())
            .unwrap_or(u32::MAX)
            .saturating_sub(self.in_flight_data())
    }

    pub fn outstanding(&self) -> bool {
        self.nxt != self.una
    }

    pub fn all_done(&self) -> bool {
        self.fin_acked && self.tx.is_empty()
    }

    pub fn pipe(&self) -> u32 {
        self.sent
            .iter()
            .filter(|sent| !sent.sacked && !sent.lost)
            .map(Sent::bytes)
            .sum()
    }

    pub fn update_window(&mut self, seq: Seq, ack: Seq, field: u16, scaled: bool, acked_new: bool) {
        let fresher = acked_new || self.wl1.lt(seq) || (self.wl1 == seq && self.wl2.le(ack));
        if !fresher && self.window_max != 0 {
            return;
        }
        let shift = if scaled { self.shift } else { 0 };
        self.window = u32::from(field) << shift;
        self.window_max = self.window_max.max(self.window);
        self.wl1 = seq;
        self.wl2 = ack;
        if self.window_open() {
            self.persist_at = None;
            self.persist_probes = 0;
        }
    }

    fn edge(&self) -> Seq {
        self.wl2.add(self.window)
    }

    fn window_open(&self) -> bool {
        self.una.lt(self.edge())
    }

    pub fn on_ack(&mut self, ack: Seq, blocks: &[Block], now_ms: u64, rtt: &mut Rtt) -> Acked {
        let mut acked = Acked::default();
        let mut newest: Option<Sent> = None;
        if self.una.lt(ack) {
            acked = self.take_cumulative(ack, &mut newest);
        }
        let dsack = self.read_sack(ack, blocks, &mut newest);
        if let Some(delivered) = newest {
            if delivered.transmissions == 1 {
                rtt.sample(now_ms.saturating_sub(delivered.sent_ms));
            }
            self.rack_note(delivered, now_ms, rtt);
        }
        if dsack {
            self.note_dsack(ack);
        }
        let sacked = core::mem::take(&mut self.sacked_new);
        if !acked.advanced
            && sacked > 0
            && self.rto_end.is_some()
            && !sim_canary!("rto-no-sack-growth")
        {
            self.grow_window(sacked);
        }
        if acked.advanced {
            self.retries = 0;
            rtt.clear_backoff();
            self.grow_window(acked.bytes);
            self.rto_at = if self.outstanding() {
                Some(now_ms + rtt.rto_ms())
            } else {
                None
            };
        }
        if let Some(end) = self.recovery_end
            && end.le(self.una)
        {
            self.recovery_end = None;
            self.cwnd = self.ssthresh.max(self.mss);
        }
        acked
    }

    fn take_cumulative(&mut self, ack: Seq, newest: &mut Option<Sent>) -> Acked {
        let mut acked = Acked {
            bytes: 0,
            advanced: true,
            fin_acked: false,
        };
        let data_end = self
            .una
            .add(u32::try_from(self.tx.len()).unwrap_or(u32::MAX));
        let fin_covered = self.fin_sent && data_end.lt(ack);
        let data_acked = if fin_covered {
            data_end.since(self.una)
        } else {
            ack.since(self.una)
        };
        self.tx
            .consume(usize::try_from(data_acked).unwrap_or(usize::MAX));
        acked.bytes = data_acked;
        if fin_covered {
            self.fin_acked = true;
            acked.fin_acked = true;
        }
        self.una = ack;
        // Bound: each record is popped once, at most `SENT_SEGMENTS_MAX`.
        while let Some(front) = self.sent.front_mut() {
            if front.end.le(ack) {
                let record = *front;
                if !record.sacked {
                    note_newest(newest, record);
                }
                self.sent.pop_front();
            } else {
                if front.start.lt(ack) {
                    front.start = ack;
                }
                break;
            }
        }
        if self.una.gt(self.nxt) {
            self.nxt = self.una;
        }
        acked
    }

    fn read_sack(&mut self, ack: Seq, blocks: &[Block], newest: &mut Option<Sent>) -> bool {
        let mut dsack = false;
        for (index, block) in blocks.iter().enumerate() {
            if !block.start.lt(block.end) || self.nxt.lt(block.end) {
                continue;
            }
            if block.end.le(ack) {
                dsack |= index == 0;
                continue;
            }
            if index == 0
                && blocks
                    .get(1)
                    .is_some_and(|second| second.start.le(block.start) && block.end.le(second.end))
            {
                dsack = true;
                continue;
            }
            for record in &mut self.sent {
                if record.sacked || !block.start.le(record.start) {
                    continue;
                }
                if record.end.le(block.end) {
                    record.sacked = true;
                    record.lost = false;
                    self.sacked_new = self.sacked_new.saturating_add(record.bytes());
                    note_newest(newest, *record);
                } else if record.fin && record.start.lt(block.end) && record.end.sub(1) == block.end
                {
                    note_newest(newest, *record);
                }
            }
        }
        dsack
    }

    fn rack_note(&mut self, delivered: Sent, now_ms: u64, rtt: &Rtt) {
        let elapsed = now_ms.saturating_sub(delivered.sent_ms);
        if delivered.transmissions > 1 && elapsed < rtt.min_ms {
            return;
        }
        let later = !self.rack.valid
            || delivered.sent_ms > self.rack.sent_ms
            || (delivered.sent_ms == self.rack.sent_ms && self.rack.end.lt(delivered.end));
        if later {
            self.rack.sent_ms = delivered.sent_ms;
            self.rack.end = delivered.end;
            self.rack.rtt_ms = elapsed;
            self.rack.valid = true;
        }
    }

    fn note_dsack(&mut self, ack: Seq) {
        if self.rack.dsack_round_end.is_some_and(|end| ack.lt(end)) {
            return;
        }
        self.rack.dsack_round_end = Some(self.nxt);
        self.rack.reorder_steps = (self.rack.reorder_steps + 1).min(REORDER_STEPS_MAX);
        self.rack.recoveries_clean = 0;
    }

    fn reorder_window_ms(&self, rtt: &Rtt) -> u64 {
        if !rtt.sampled {
            return 0;
        }
        (rtt.min_ms / 4 * u64::from(self.rack.reorder_steps)).min(rtt.srtt_ms)
    }

    pub fn detect_losses(&mut self, now_ms: u64, rtt: &Rtt) -> bool {
        self.rack_at = None;
        if !self.rack.valid || sim_canary!("rack-disabled") {
            return false;
        }
        let window = self.reorder_window_ms(rtt);
        let mut found = false;
        let mut wake: Option<u64> = None;
        for record in &mut self.sent {
            if record.sacked || record.lost {
                continue;
            }
            let earlier = record.sent_ms < self.rack.sent_ms
                || (record.sent_ms == self.rack.sent_ms && record.end.le(self.rack.end));
            if !earlier || record.end == self.rack.end {
                continue;
            }
            let due = record.sent_ms + self.rack.rtt_ms + window;
            if due <= now_ms {
                record.lost = true;
                found = true;
            } else {
                wake = Some(wake.map_or(due, |at| at.min(due)));
            }
        }
        self.rack_at = wake;
        if found {
            self.enter_recovery();
        }
        found
    }

    fn enter_recovery(&mut self) {
        if let Some(end) = self.rto_end {
            if self.una.lt(end) {
                return;
            }
            self.rto_end = None;
        }
        if self.recovery_end.is_some() {
            return;
        }
        self.recovery_end = Some(self.nxt);
        self.recovery_kick = true;
        let flight = self.nxt.since(self.una);
        self.ssthresh = (flight / 2).max(2 * self.mss);
        self.cwnd = self.ssthresh;
        self.rack.recoveries_clean += 1;
        if self.rack.recoveries_clean >= REORDER_RESET_RECOVERIES {
            self.rack.reorder_steps = 1;
            self.rack.recoveries_clean = 0;
        }
    }

    fn grow_window(&mut self, acked: u32) {
        if self.recovery_end.is_some() {
            return;
        }
        if self.cwnd < self.ssthresh {
            self.cwnd = self.cwnd.saturating_add(acked.min(2 * self.mss));
        } else {
            let step = (u64::from(self.mss) * u64::from(acked.min(self.mss))
                / u64::from(self.cwnd.max(1)))
            .max(1);
            self.cwnd = self
                .cwnd
                .saturating_add(u32::try_from(step).unwrap_or(u32::MAX));
        }
    }

    pub fn on_rto(&mut self, now_ms: u64, rtt: &mut Rtt) {
        self.retries = self.retries.saturating_add(1);
        rtt.back_off();
        let flight = self.nxt.since(self.una);
        self.ssthresh = (flight / 2).max(2 * self.mss);
        self.cwnd = self.mss;
        self.recovery_end = None;
        self.rto_end = Some(self.nxt);
        for record in &mut self.sent {
            if !record.sacked {
                record.lost = true;
            }
        }
        self.rto_at = Some(now_ms + rtt.rto_ms());
    }

    pub fn shrink_mss(&mut self, mss: u32) {
        if mss >= self.mss {
            return;
        }
        self.mss = mss;
        self.cwnd = self.cwnd.min(INITIAL_WINDOW_SEGMENTS * mss).max(mss);
        for record in &mut self.sent {
            if !record.sacked {
                record.lost = true;
            }
        }
    }

    pub fn next_segment(&mut self) -> Option<Next> {
        let pipe = self.pipe();
        let room = self.cwnd.saturating_sub(pipe);
        let lost = self
            .sent
            .iter()
            .position(|record| record.lost && !record.sacked);
        if let Some(index) = lost
            && (room > 0 || pipe == 0 || self.recovery_kick)
        {
            return Some(Next::Retransmit(index));
        }
        self.fresh(room)
    }

    fn fresh(&mut self, room: u32) -> Option<Next> {
        if self.sent.len() >= SENT_SEGMENTS_MAX / 4 {
            return None;
        }
        let unsent = self.unsent();
        let edge = self.edge();
        let window_room = if sim_canary!("window-overrun") {
            unsent
        } else if edge.lt(self.nxt) {
            0
        } else {
            edge.since(self.nxt)
        };
        let cwnd_room = if self.outstanding() {
            room
        } else {
            room.max(self.mss)
        };
        let bytes = unsent.min(self.mss).min(window_room).min(cwnd_room);
        let fin_ready =
            self.fin_queued && !self.fin_sent && bytes == unsent && !sim_canary!("fin-before-data");
        let fin_early = self.fin_queued && !self.fin_sent && sim_canary!("fin-before-data");
        if bytes == 0 {
            return (fin_ready || fin_early).then_some(Next::Fresh {
                bytes: 0,
                fin: true,
            });
        }
        let worthwhile = bytes == self.mss
            || bytes == unsent
            || bytes >= self.window_max / 2
            || !self.outstanding();
        worthwhile.then_some(Next::Fresh {
            bytes,
            fin: fin_ready || fin_early,
        })
    }

    pub fn record_fresh(&mut self, bytes: u32, fin: bool, now_ms: u64) -> Seq {
        let start = self.nxt;
        let end = start.add(bytes + u32::from(fin));
        self.sent.push_back(Sent {
            start,
            end,
            sent_ms: now_ms,
            transmissions: 1,
            sacked: false,
            lost: false,
            fin,
        });
        self.nxt = end;
        if fin {
            self.fin_sent = true;
        }
        start
    }

    pub fn split_for(&mut self, index: usize) -> Option<Sent> {
        let mss = self.mss;
        let record = *self.sent.get(index)?;
        let data = record.bytes() - u32::from(record.fin);
        if data <= mss {
            return Some(record);
        }
        let head = Sent {
            end: record.start.add(mss),
            fin: false,
            ..record
        };
        let tail = Sent {
            start: head.end,
            ..record
        };
        if self.sent.len() >= SENT_SEGMENTS_MAX {
            return None;
        }
        *self.sent.get_mut(index)? = head;
        self.sent.insert(index + 1, tail);
        Some(head)
    }

    pub fn mark_retransmitted(&mut self, index: usize, now_ms: u64) {
        self.recovery_kick = false;
        if let Some(record) = self.sent.get_mut(index) {
            record.lost = false;
            record.sent_ms = now_ms;
            record.transmissions = record.transmissions.saturating_add(1);
        }
    }

    pub fn arm_persist(&mut self, now_ms: u64, rtt: &Rtt) {
        if !self.window_open()
            && self.unsent() > 0
            && !self.outstanding()
            && self.persist_at.is_none()
        {
            let backoff = u32::from(self.persist_probes.min(6));
            let interval = (rtt.rto_ms().max(super::RTO_MIN_MS) << backoff).min(super::RTO_MAX_MS);
            self.persist_at = Some(now_ms + interval);
        }
        if self.window_open() || self.unsent() == 0 {
            self.persist_at = None;
        }
    }

    pub fn persist_exhausted(&self) -> bool {
        self.persist_probes >= PERSIST_PROBES_MAX
    }
}

fn note_newest(newest: &mut Option<Sent>, record: Sent) {
    let replace = newest.is_none_or(|current| {
        record.sent_ms > current.sent_ms
            || (record.sent_ms == current.sent_ms && current.end.lt(record.end))
    });
    if replace {
        *newest = Some(record);
    }
}
