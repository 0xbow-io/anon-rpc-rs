use super::wire::{Block, SACK_BLOCKS_MAX};
use super::{ACK_DELAY_MS, ACK_EVERY_SEGMENTS};
use crate::ranges::{Range, Ranges};
use crate::ring::Ring;
use crate::seq::Seq;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Arrival {
    InOrder,
    Filled,
    NewHole,
    Extended,
    Duplicate,
    Dropped,
}

#[derive(Debug)]
pub struct Receiver {
    pub rx: Ring,
    pub nxt: Seq,
    pub advertised: Seq,
    pub window_bytes: u32,
    pub shift: u8,
    pub mss: u32,
    pub fin_at: Option<Seq>,
    pub fin_received: bool,
    pub ooo: Ranges,
    pub dsack: Option<Block>,
    pub segments_unacked: u32,
    pub ack_due_ms: Option<u64>,
    pub ack_now: bool,
}

impl Receiver {
    pub fn new(rx: Ring, irs: Seq, window_bytes: u32, shift: u8, mss: u32) -> Receiver {
        let nxt = irs.add(1);
        Receiver {
            rx,
            nxt,
            advertised: nxt,
            window_bytes,
            shift,
            mss,
            fin_at: None,
            fin_received: false,
            ooo: Ranges::default(),
            dsack: None,
            segments_unacked: 0,
            ack_due_ms: None,
            ack_now: true,
        }
    }

    fn read_seq(&self) -> Seq {
        self.nxt
            .sub(u32::try_from(self.rx.len()).unwrap_or(u32::MAX))
    }

    pub fn accept_edge(&self) -> Seq {
        self.read_seq()
            .add(u32::try_from(self.rx.limit()).unwrap_or(u32::MAX))
    }

    pub fn window_now(&self) -> u32 {
        let edge = self.read_seq().add(self.window_bytes);
        if edge.lt(self.nxt) {
            0
        } else {
            edge.since(self.nxt)
        }
    }

    fn threshold(&self) -> u32 {
        (self.window_bytes / 2).min(self.mss).max(1)
    }

    pub fn window_field(&mut self) -> u16 {
        let possible = self.read_seq().add(self.window_bytes);
        let mut edge = self.advertised.max(self.nxt);
        if possible.gt(edge) && (possible.since(edge) >= self.threshold() || edge == self.nxt) {
            edge = possible;
        }
        if self.fin_received {
            edge = edge.max(self.nxt);
        }
        let span = edge.since(self.nxt);
        let unit = 1u32 << self.shift;
        let field = if sim_canary!("window-rounds-down") {
            span >> self.shift
        } else {
            span.div_ceil(unit)
        };
        let field = u16::try_from(field).unwrap_or(u16::MAX);
        self.advertised = self.nxt.add(u32::from(field) << self.shift);
        field
    }

    pub fn wants_window_update(&self) -> bool {
        let offered = if self.advertised.lt(self.nxt) {
            0
        } else {
            self.advertised.since(self.nxt)
        };
        let possible = self.window_now();
        offered < self.threshold() && possible.saturating_sub(offered) >= self.threshold()
    }

    pub fn acceptable(&self, seq: Seq, length: u32) -> bool {
        let edge = self.accept_edge();
        let window = if edge.lt(self.nxt) {
            0
        } else {
            edge.since(self.nxt)
        };
        if seq == self.nxt {
            return true;
        }
        if sim_canary!("seq-compare-unwrapped") {
            return seq.0 >= self.nxt.0 && seq.0 < self.nxt.0.wrapping_add(window);
        }
        if length == 0 {
            return seq.within(self.nxt, window);
        }
        let last = seq.add(length - 1);
        seq.within(self.nxt, window) || last.within(self.nxt, window)
    }

    pub fn take(&mut self, seq: Seq, payload: &[u8], fin: bool) -> Arrival {
        let length = u32::try_from(payload.len()).unwrap_or(u32::MAX);
        let end = seq.add(length);
        if fin && !self.fin_received && self.fin_at.is_none() && end.le(self.accept_edge()) {
            self.fin_at = Some(end);
        }
        if length == 0 {
            return Arrival::InOrder;
        }
        if end.le(self.nxt) {
            self.dsack = Some(Block { start: seq, end });
            return Arrival::Duplicate;
        }
        let (seq, payload) = if seq.lt(self.nxt) {
            let skip = usize::try_from(self.nxt.since(seq)).unwrap_or(usize::MAX);
            (self.nxt, payload.get(skip..).unwrap_or(&[]))
        } else {
            (seq, payload)
        };
        let edge = self
            .fin_at
            .map_or(self.accept_edge(), |fin| fin.min(self.accept_edge()));
        let room = if edge.lt(seq) { 0 } else { edge.since(seq) };
        let fits = payload
            .len()
            .min(usize::try_from(room).unwrap_or(usize::MAX));
        let Some(payload) = payload.get(..fits).filter(|kept| !kept.is_empty()) else {
            return Arrival::Dropped;
        };
        if seq == self.nxt {
            self.take_in_order(payload)
        } else {
            self.take_out_of_order(seq, payload)
        }
    }

    fn take_in_order(&mut self, payload: &[u8]) -> Arrival {
        if self.rx.write_at(self.rx.len(), payload).is_err() {
            return Arrival::Dropped;
        }
        let length = u32::try_from(payload.len()).unwrap_or(u32::MAX);
        self.rx.commit(payload.len());
        self.nxt = self.nxt.add(length);
        let mut filled = false;
        // Bound: each pass removes a range, at most `RANGES_MAX`.
        while let Some(end) = self.ooo.take_front_from(self.nxt) {
            let extra = end.since(self.nxt);
            self.rx.commit(usize::try_from(extra).unwrap_or(0));
            self.nxt = end;
            filled = true;
        }
        if filled && self.ooo.is_empty() {
            Arrival::Filled
        } else {
            Arrival::InOrder
        }
    }

    fn take_out_of_order(&mut self, seq: Seq, payload: &[u8]) -> Arrival {
        let length = u32::try_from(payload.len()).unwrap_or(u32::MAX);
        let end = seq.add(length);
        if self.ooo.covers(seq, end) {
            self.dsack = Some(Block { start: seq, end });
            return Arrival::Duplicate;
        }
        let gap = seq.since(self.nxt);
        let offset = if sim_canary!("reassembly-off-by-one") {
            self.rx.len() + usize::try_from(gap).unwrap_or(0) + 1
        } else {
            self.rx.len() + usize::try_from(gap).unwrap_or(0)
        };
        if self.rx.write_at(offset, payload).is_err() {
            return Arrival::Dropped;
        }
        let first_hole = self.ooo.is_empty();
        let Ok(fresh) = self.ooo.insert(seq, end) else {
            return Arrival::Dropped;
        };
        if fresh && first_hole {
            Arrival::NewHole
        } else {
            Arrival::Extended
        }
    }

    pub fn settle_fin(&mut self) -> bool {
        if self.fin_received {
            return false;
        }
        if self.fin_at == Some(self.nxt) {
            self.nxt = self.nxt.add(1);
            self.fin_received = true;
            self.ack_now = true;
            return true;
        }
        false
    }

    pub fn schedule_ack(&mut self, arrival: Arrival, now_ms: u64) {
        match arrival {
            Arrival::Filled | Arrival::NewHole | Arrival::Dropped => {
                self.ack_now = true;
            }
            Arrival::InOrder | Arrival::Extended | Arrival::Duplicate => {
                self.segments_unacked += 1;
                if self.segments_unacked >= ACK_EVERY_SEGMENTS || sim_canary!("ack-every-segment") {
                    self.ack_now = true;
                } else if self.ack_due_ms.is_none() && !sim_canary!("delayed-ack-never-fires") {
                    self.ack_due_ms = Some(now_ms + ACK_DELAY_MS);
                }
            }
        }
    }

    pub fn ack_wanted(&self, now_ms: u64) -> bool {
        self.ack_now || self.ack_due_ms.is_some_and(|due| due <= now_ms)
    }

    pub fn acked(&mut self) {
        self.segments_unacked = 0;
        self.ack_due_ms = None;
        self.ack_now = false;
        self.dsack = None;
    }

    pub fn sack_blocks(&self, into: &mut [Block; SACK_BLOCKS_MAX]) -> usize {
        let mut count = 0;
        if let Some(block) = self.dsack
            && let Some(slot) = into.first_mut()
        {
            *slot = block;
            count = 1;
        }
        let mut newest = [Range {
            start: Seq(0),
            end: Seq(0),
            stamp: 0,
        }; 4];
        let found = self.ooo.newest(SACK_BLOCKS_MAX - count, &mut newest);
        for range in newest.iter().take(found) {
            if let Some(slot) = into.get_mut(count) {
                *slot = if sim_canary!("sack-block-overstated") {
                    Block {
                        start: range.start,
                        end: range.end.add(1),
                    }
                } else {
                    Block {
                        start: range.start,
                        end: range.end,
                    }
                };
                count += 1;
            }
        }
        count
    }

    pub fn consume(&mut self, count: usize) {
        if sim_canary!("duplicate-delivered") && count > 1 {
            self.rx.consume(count - 1);
            return;
        }
        self.rx.consume(count);
    }
}
