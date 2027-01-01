use std::collections::BTreeMap;
use std::format;
use std::string::String;
use std::vec::Vec;

use crate::ip::{self, PROTOCOL_TCP};
use crate::seq::Seq;
use crate::tcp::wire::{self, ACK, FIN, RST, SYN};
use crate::tcp::{ACK_DELAY_MS, TIME_WAIT_MS};

pub const ACK_SLACK_MS: u64 = 60;
pub const SYN_FIRST_RETRY_MS_MIN: u64 = 2_500;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Key {
    pub local_port: u16,
    pub remote_port: u16,
}

#[derive(Debug, Clone, Copy)]
struct Sent {
    start: u32,
    end: u32,
    first_ms: u64,
    dropped: bool,
    covered_later_ms: Option<u64>,
    resent_ms: Option<u64>,
}

#[derive(Debug, Default)]
pub struct Flow {
    syn_times: Vec<u64>,
    client_iss: Option<Seq>,
    client_shift: u8,
    scaled: bool,
    peer_iss: Option<Seq>,
    edge: Option<Seq>,
    delivered: Vec<(u32, u32)>,
    prefix: u32,
    peer_fin: Option<u32>,
    obligations: Vec<(u32, u64)>,
    sent: Vec<Sent>,
    client_fin_ms: Option<u64>,
    peer_fin_seen_ms: Option<u64>,
    time_wait_until: Option<u64>,
    pub client_snd_max: Option<Seq>,
    pub ended: bool,
    resends: Vec<u64>,
}

impl Flow {
    pub fn rcv_nxt(&self) -> Option<Seq> {
        let base = self.peer_iss?.add(1);
        let fin = u32::from(self.peer_fin.is_some_and(|fin| fin == self.prefix));
        Some(base.add(self.prefix + fin))
    }

    pub fn peer_fin_reached(&self) -> bool {
        self.peer_fin.is_some_and(|fin| fin == self.prefix)
    }

    pub fn peer_iss(&self) -> Option<Seq> {
        self.peer_iss
    }

    fn covered(&self, start: u32, end: u32) -> bool {
        self.delivered
            .iter()
            .any(|(low, high)| *low <= start && end <= *high)
    }
}

#[derive(Debug, Default)]
pub struct Observer {
    pub flows: BTreeMap<Key, Flow>,
    pub retired: Vec<(Key, u64)>,
    pub pure_acks: u64,
    pub peer_data_segments: u64,
    pub steady_rtt_ms: Option<u64>,
    failures: Vec<String>,
}

fn insert_range(ranges: &mut Vec<(u32, u32)>, start: u32, end: u32) {
    ranges.push((start, end));
    ranges.sort_unstable();
    let mut merged: Vec<(u32, u32)> = Vec::new();
    for (low, high) in ranges.drain(..) {
        match merged.last_mut() {
            Some(last) if low <= last.1 => last.1 = last.1.max(high),
            _ => merged.push((low, high)),
        }
    }
    *ranges = merged;
}

impl Observer {
    pub fn fail(&mut self, failure: String) {
        if self.failures.len() < 8 {
            self.failures.push(failure);
        }
    }

    pub fn failures(&self) -> &[String] {
        &self.failures
    }

    pub fn flow(&mut self, key: Key) -> &mut Flow {
        self.flows.entry(key).or_default()
    }

    pub fn on_client_send(&mut self, packet: &[u8], now_ms: u64, dropped: bool) {
        let Ok(parsed) = ip::parse(packet, true) else {
            self.fail(String::from(
                "the client sent a packet it cannot parse itself",
            ));
            return;
        };
        if parsed.protocol != PROTOCOL_TCP {
            return;
        }
        let Ok(segment) = wire::parse(parsed.payload) else {
            return;
        };
        let key = Key {
            local_port: segment.source_port,
            remote_port: segment.destination_port,
        };
        if segment.has(SYN) {
            self.on_client_syn(key, &segment, now_ms);
            return;
        }
        let pure = segment.payload.is_empty() && !segment.has(FIN) && !segment.has(RST);
        if pure {
            self.pure_acks += 1;
        }
        let mut failures = Vec::new();
        let flow = self.flows.entry(key).or_default();
        if segment.has(ACK) && !segment.has(RST) {
            client_ack(flow, &segment, now_ms, &mut failures);
        }
        if let Some(iss) = flow.client_iss {
            client_data(flow, iss, &segment, now_ms, dropped);
        }
        for failure in failures {
            self.fail(failure);
        }
    }

    fn on_client_syn(&mut self, key: Key, segment: &wire::Segment<'_>, now_ms: u64) {
        if let Some(old) = self.flows.get(&key)
            && old.client_iss.is_some_and(|iss| iss != segment.seq)
            && let Some(until) = old.time_wait_until
        {
            self.retired.push((key, until));
        }
        let reused = self
            .retired
            .iter()
            .any(|(old, until)| *old == key && now_ms < *until);
        if reused {
            self.fail(format!(
                "the client reused port {} inside TIME-WAIT",
                key.local_port
            ));
        }
        let mut failures = Vec::new();
        let flow = self.flows.entry(key).or_default();
        if flow.client_iss.is_some_and(|iss| iss != segment.seq) {
            *flow = Flow::default();
        }
        flow.client_iss = Some(segment.seq);
        flow.client_shift = segment.options.window_shift.unwrap_or(0);
        flow.syn_times.push(now_ms);
        let times = &flow.syn_times;
        if let (Some(first), Some(second)) = (times.first(), times.get(1))
            && times.len() == 2
            && second - first < SYN_FIRST_RETRY_MS_MIN
        {
            failures.push(format!(
                "the first SYN retransmission came {} ms after the SYN",
                second - first
            ));
        }
        if let [.., a, b, c] = times.as_slice()
            && (c - b) * 2 < (b - a) * 3
            && b - a < 40_000
        {
            failures.push(format!(
                "SYN retransmissions did not back off: gaps {} and {} ms",
                b - a,
                c - b
            ));
        }
        for failure in failures {
            self.fail(failure);
        }
    }

    pub fn on_peer_delivered(&mut self, packet: &[u8], now_ms: u64) {
        let Ok(parsed) = ip::parse(packet, true) else {
            return;
        };
        if parsed.protocol != PROTOCOL_TCP {
            return;
        }
        let Ok(segment) = wire::parse(parsed.payload) else {
            return;
        };
        let key = Key {
            local_port: segment.destination_port,
            remote_port: segment.source_port,
        };
        let steady = self.steady_rtt_ms;
        let flow = self.flows.entry(key).or_default();
        if segment.has(SYN) {
            if flow.peer_iss.is_none() {
                flow.peer_iss = Some(segment.seq);
                flow.scaled = segment.options.window_shift.is_some();
            }
            return;
        }
        let Some(peer_iss) = flow.peer_iss else {
            return;
        };
        if !segment.payload.is_empty() {
            self.peer_data_segments += 1;
        }
        peer_data(flow, peer_iss, &segment, now_ms);
        if steady.is_some() && segment.has(ACK) {
            note_coverage(flow, &segment, now_ms);
        }
    }

    pub fn check(&mut self, now_ms: u64) {
        let mut failures = Vec::new();
        let steady = self.steady_rtt_ms;
        for (key, flow) in &mut self.flows {
            if flow.ended {
                continue;
            }
            if let Some((point, due)) = flow.obligations.first()
                && *due < now_ms
            {
                failures.push(format!(
                    "port {}: byte {point} arrived in order but was not acknowledged by {due} ms",
                    key.local_port
                ));
                flow.obligations.clear();
            }
            if let Some(rtt) = steady {
                for sent in &mut flow.sent {
                    let Some(covered) = sent.covered_later_ms else {
                        continue;
                    };
                    let due = covered + rtt + rtt / 4 + ACK_SLACK_MS;
                    let recovering = flow
                        .resends
                        .iter()
                        .any(|&resent| resent >= covered && resent <= due);
                    if sent.resent_ms.is_none_or(|resent| resent > due)
                        && now_ms > due
                        && !recovering
                    {
                        failures.push(format!("port {}: lost byte {} was resent only after {due} ms although later data was acknowledged at {covered} ms", key.local_port, sent.start));
                        sent.covered_later_ms = None;
                    }
                }
            }
        }
        for failure in failures {
            self.fail(failure);
        }
    }

    pub fn end_flow(&mut self, key: Key) {
        if let Some(flow) = self.flows.get_mut(&key) {
            flow.ended = true;
            flow.obligations.clear();
        }
    }
}

fn client_ack(
    flow: &mut Flow,
    segment: &wire::Segment<'_>,
    now_ms: u64,
    failures: &mut Vec<String>,
) {
    let Some(peer_iss) = flow.peer_iss else {
        return;
    };
    let base = peer_iss.add(1);
    let acked = segment.ack.since(base);
    let fin_bonus = u32::from(flow.peer_fin.is_some_and(|fin| fin == flow.prefix));
    if acked > flow.prefix + fin_bonus && acked < 0x8000_0000 {
        failures.push(format!(
            "the client acknowledged byte {acked} but only {} arrived in order",
            flow.prefix
        ));
    }
    flow.obligations.retain(|(point, _)| *point > acked);
    let shift = if flow.scaled { flow.client_shift } else { 0 };
    let edge = segment.ack.add(u32::from(segment.window) << shift);
    if let Some(previous) = flow.edge
        && edge.lt(previous)
    {
        failures.push(format!(
            "the client's window edge moved left by {}",
            previous.since(edge)
        ));
    }
    flow.edge = Some(flow.edge.map_or(edge, |previous| previous.max(edge)));
    for block in segment.options.sack_blocks() {
        let start = block.start.since(base);
        let end = block.end.since(base);
        if start >= end || !flow.covered(start, end) {
            failures.push(format!(
                "the client SACKed bytes {start}..{end} that never arrived"
            ));
        }
    }
    if segment.has(ACK)
        && flow.peer_fin.is_some()
        && acked == flow.prefix + fin_bonus
        && fin_bonus == 1
    {
        let active = match (flow.client_fin_ms, flow.peer_fin_seen_ms) {
            (Some(client), Some(peer)) => client < peer,
            _ => false,
        };
        if active {
            flow.time_wait_until = Some(now_ms + TIME_WAIT_MS);
        }
    }
}

fn client_data(flow: &mut Flow, iss: Seq, segment: &wire::Segment<'_>, now_ms: u64, dropped: bool) {
    let base = iss.add(1);
    let end_seq = segment.seq.add(segment.seq_len());
    flow.client_snd_max = Some(flow.client_snd_max.map_or(end_seq, |max| max.max(end_seq)));
    if segment.has(FIN) && flow.client_fin_ms.is_none() {
        flow.client_fin_ms = Some(now_ms);
    }
    if segment.payload.is_empty() {
        return;
    }
    let start = segment.seq.since(base);
    let end = start + segment.payload.len() as u32;
    if let Some(original) = flow.sent.iter_mut().find(|sent| sent.start == start) {
        original.resent_ms.get_or_insert(now_ms);
        flow.resends.push(now_ms);
        return;
    }
    flow.sent.push(Sent {
        start,
        end,
        first_ms: now_ms,
        dropped,
        covered_later_ms: None,
        resent_ms: None,
    });
}

fn peer_data(flow: &mut Flow, peer_iss: Seq, segment: &wire::Segment<'_>, now_ms: u64) {
    let base = peer_iss.add(1);
    let start = segment.seq.since(base);
    if start >= 0x8000_0000 {
        return;
    }
    let end = start + segment.payload.len() as u32;
    if segment.has(FIN) {
        flow.peer_fin = Some(end);
        flow.peer_fin_seen_ms.get_or_insert(now_ms);
    }
    let before = flow.prefix;
    if end > start {
        insert_range(&mut flow.delivered, start, end);
    }
    if let Some(&(low, high)) = flow.delivered.first()
        && low == 0
    {
        flow.prefix = high;
    }
    let fin_now = flow.peer_fin.is_some_and(|fin| fin == flow.prefix) && segment.has(FIN);
    let in_order = start <= before && (flow.prefix > before || fin_now);
    if in_order {
        let point = flow.prefix + u32::from(flow.peer_fin.is_some_and(|fin| fin == flow.prefix));
        flow.obligations
            .push((point, now_ms + ACK_DELAY_MS + ACK_SLACK_MS));
    }
}

fn note_coverage(flow: &mut Flow, segment: &wire::Segment<'_>, now_ms: u64) {
    let Some(iss) = flow.client_iss else {
        return;
    };
    let base = iss.add(1);
    let cumulative = segment.ack.since(base);
    let blocks: Vec<(u32, u32)> = segment
        .options
        .sack_blocks()
        .iter()
        .map(|block| (block.start.since(base), block.end.since(base)))
        .collect();
    let delivered: Vec<(u32, u32, u64)> = flow
        .sent
        .iter()
        .filter(|sent| {
            sent.end <= cumulative
                || blocks
                    .iter()
                    .any(|(low, high)| *low <= sent.start && sent.end <= *high)
        })
        .map(|sent| (sent.start, sent.end, sent.first_ms))
        .collect();
    for sent in &mut flow.sent {
        if !sent.dropped
            || sent.covered_later_ms.is_some()
            || sent.resent_ms.is_some()
            || sent.end <= cumulative
        {
            continue;
        }
        let later = delivered
            .iter()
            .any(|(start, _, sent_ms)| *sent_ms > sent.first_ms && *start > sent.start);
        if later {
            sent.covered_later_ms = Some(now_ms);
        }
    }
}
