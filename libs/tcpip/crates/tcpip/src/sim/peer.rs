use core::net::{IpAddr, Ipv4Addr, Ipv6Addr};
use std::collections::{BTreeMap, VecDeque};
use std::format;
use std::string::String;
use std::vec::Vec;

use crate::checksum;
use crate::icmp;
use crate::ip::{self, PROTOCOL_ICMP, PROTOCOL_ICMPV6, PROTOCOL_TCP, PROTOCOL_UDP};
use crate::seq::Seq;
use crate::tcp::Tuple;
use crate::tcp::emit::{self, Extra, Outgoing};
use crate::tcp::wire::{self, ACK, Block, FIN, RST, SYN, Segment, SynOptions};
use crate::udp;

pub const SERVE_HEADER_BYTES: usize = 16;
pub const FLAG_PEER_CLOSES: u32 = 1;
pub const PEER_RETRIES_MAX: u32 = 14;
pub const PEER_OOO_SEGMENTS_MAX: usize = 1024;
pub const PEER_FLIGHT_BYTES_MAX: u32 = 96 * 1024;
pub const PEER_OUTBOX_MAX: usize = 64;
const NANOS: u64 = 1_000_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Service {
    Echo,
    Serve,
}

#[derive(Debug, Clone, Copy)]
pub struct PeerConfig {
    pub ipv4: Ipv4Addr,
    pub ipv6: Ipv6Addr,
    pub mss: u16,
    pub window_bytes: u32,
    pub window_shift: Option<u8>,
    pub sack: bool,
    pub rto_ms: u64,
    pub flight_bytes: u32,
    pub isn_near_wrap: bool,
    pub udp_echo_port: Option<u16>,
    pub answers_ping: bool,
}

pub fn content(seed: u32, index: usize) -> u8 {
    let word = super::world::mix(u64::from(seed) << 32 ^ (index as u64 / 8));
    (word >> ((index % 8) * 8)) as u8
}

pub fn serve_request(
    response_bytes: u32,
    upload_bytes: u32,
    seed: u32,
    flags: u32,
) -> [u8; SERVE_HEADER_BYTES] {
    let mut header = [0u8; SERVE_HEADER_BYTES];
    for (chunk, value) in header
        .chunks_mut(4)
        .zip([response_bytes, upload_bytes, seed, flags])
    {
        chunk.copy_from_slice(&value.to_be_bytes());
    }
    header
}

#[derive(Debug)]
pub struct PeerConn {
    pub tuple: Tuple,
    pub service: Service,
    pub received: Vec<u8>,
    pub consumed: usize,
    pub fin_received: bool,
    pub fin_sent: bool,
    pub fin_acked: bool,
    pub reset: bool,
    pub aborted: bool,
    pub syn_count: u32,
    rcv_nxt: Seq,
    rcv_edge: Seq,
    fin_at: Option<Seq>,
    ooo: BTreeMap<usize, Vec<u8>>,
    irs: Seq,
    iss: Seq,
    snd_una: Seq,
    snd_nxt: Seq,
    data: Vec<u8>,
    fin_queued: bool,
    client_window: u32,
    client_edge: Seq,
    client_shift: u8,
    scaled: bool,
    client_mss: u32,
    sack: bool,
    sacked: Vec<(Seq, Seq)>,
    rto_at: Option<u64>,
    backoff: u32,
    probe_at: Option<u64>,
    ack_due: bool,
    synack_due: bool,
    flight_bytes: u32,
    window_small: bool,
    served: bool,
}

impl PeerConn {
    pub fn closed(&self) -> bool {
        self.reset || self.aborted || (self.fin_received && self.fin_sent && self.fin_acked)
    }

    pub fn sent_bytes(&self) -> usize {
        self.data.len()
    }

    fn sent_offset(&self, seq: Seq) -> usize {
        seq.since(self.iss.add(1)) as usize
    }

    fn window_field(&self, window_bytes: u32, shift: u8) -> u16 {
        let held = (self.received.len() - self.consumed) as u32;
        let window = window_bytes.saturating_sub(held);
        u16::try_from(window >> shift).unwrap_or(u16::MAX)
    }
}

#[derive(Debug)]
pub struct Peer {
    config: PeerConfig,
    state: u64,
    listeners: Vec<(u16, Service)>,
    conns: Vec<PeerConn>,
    outbox: VecDeque<Vec<u8>>,
    reading: bool,
    violations: Vec<String>,
}

impl Peer {
    pub fn new(config: PeerConfig, seed: u64) -> Peer {
        Peer {
            config,
            state: seed,
            listeners: Vec::new(),
            conns: Vec::new(),
            outbox: VecDeque::new(),
            reading: true,
            violations: Vec::new(),
        }
    }

    pub fn listen(&mut self, port: u16, service: Service) {
        self.listeners.push((port, service));
    }

    pub fn violations(&self) -> &[String] {
        &self.violations
    }

    pub fn connections(&self) -> &[PeerConn] {
        &self.conns
    }

    pub fn addresses(&self) -> (IpAddr, IpAddr) {
        (IpAddr::V4(self.config.ipv4), IpAddr::V6(self.config.ipv6))
    }

    fn random(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        super::world::mix(self.state)
    }

    fn ours(&self, address: IpAddr) -> bool {
        address == IpAddr::V4(self.config.ipv4) || address == IpAddr::V6(self.config.ipv6)
    }

    pub fn set_reading(&mut self, reading: bool) {
        self.reading = reading;
        if !reading {
            return;
        }
        for conn in &mut self.conns {
            conn.consumed = conn.received.len();
            if conn.window_small && !conn.closed() {
                conn.ack_due = true;
                conn.window_small = false;
            }
        }
        self.serve_all();
    }

    pub fn reset_all(&mut self) {
        let mut resets = Vec::new();
        for conn in self.conns.iter_mut().filter(|conn| !conn.closed()) {
            conn.reset = true;
            resets.push((conn.tuple, conn.snd_nxt, conn.rcv_nxt));
        }
        for (tuple, seq, ack) in resets {
            self.push_segment(&tuple, seq, ack, RST | ACK, 0, &[]);
        }
    }

    fn push_segment(
        &mut self,
        tuple: &Tuple,
        seq: Seq,
        ack: Seq,
        flags: u8,
        window: u16,
        payload: &[u8],
    ) {
        let blocks: Vec<Block> = Vec::new();
        self.push_with(
            tuple,
            seq,
            ack,
            flags,
            window,
            payload,
            Extra::Sack(&blocks),
        );
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "a segment's fields, written once"
    )]
    fn push_with(
        &mut self,
        tuple: &Tuple,
        seq: Seq,
        ack: Seq,
        flags: u8,
        window: u16,
        payload: &[u8],
        extra: Extra<'_>,
    ) {
        if self.outbox.len() >= PEER_OUTBOX_MAX {
            self.violations
                .push(String::from("the model peer's outbox overflowed"));
            return;
        }
        let mut buffer = std::vec![0u8; 9000];
        let segment = Outgoing {
            seq,
            ack,
            flags,
            window,
            extra,
            payload: (payload, &[]),
        };
        if let Some(length) = emit::write(&mut buffer, tuple, &segment) {
            buffer.truncate(length);
            self.outbox.push_back(buffer);
        }
    }

    pub fn receive(&mut self, packet: &[u8], now_nanos: u64) -> bool {
        let now_ms = now_nanos / NANOS;
        let Ok(parsed) = ip::parse(packet, true) else {
            return false;
        };
        if !self.ours(parsed.destination) {
            return false;
        }
        match parsed.protocol {
            PROTOCOL_TCP => {
                if !checksum::verifies(checksum::sum(parsed.payload, parsed.pseudo_sum())) {
                    self.violations.push(String::from(
                        "the client sent a TCP segment with a bad checksum",
                    ));
                    return false;
                }
                let Ok(segment) = wire::parse(parsed.payload) else {
                    self.violations
                        .push(String::from("the client sent a malformed TCP segment"));
                    return false;
                };
                self.input_tcp(parsed.source, parsed.destination, &segment, now_ms);
                true
            }
            PROTOCOL_UDP => self.input_udp(&parsed),
            PROTOCOL_ICMP | PROTOCOL_ICMPV6 => self.input_ping(&parsed),
            _ => false,
        }
    }

    fn input_udp(&mut self, parsed: &ip::Packet<'_>) -> bool {
        let Ok(datagram) = udp::parse(parsed) else {
            return false;
        };
        if Some(datagram.destination_port) != self.config.udp_echo_port {
            return false;
        }
        let mut buffer = std::vec![0u8; 9000];
        let written = udp::write(
            &mut buffer,
            (parsed.destination, datagram.destination_port),
            (parsed.source, datagram.source_port),
            datagram.payload,
        );
        if let Some(length) = written {
            buffer.truncate(length);
            self.outbox.push_back(buffer);
        }
        true
    }

    fn input_ping(&mut self, parsed: &ip::Packet<'_>) -> bool {
        let body = parsed.payload;
        let request = if parsed.protocol == PROTOCOL_ICMP {
            8
        } else {
            128
        };
        if !self.config.answers_ping || body.first() != Some(&request) || body.len() != 16 {
            return false;
        }
        let id = u16::from_be_bytes([
            body.get(4).copied().unwrap_or(0),
            body.get(5).copied().unwrap_or(0),
        ]);
        let seq = u16::from_be_bytes([
            body.get(6).copied().unwrap_or(0),
            body.get(7).copied().unwrap_or(0),
        ]);
        let mut token = [0u8; icmp::ECHO_PAYLOAD_BYTES];
        token.copy_from_slice(body.get(8..16).unwrap_or(&[0; 8]));
        let mut buffer = std::vec![0u8; 256];
        if let Some(length) = write_echo_reply(
            &mut buffer,
            parsed.destination,
            parsed.source,
            id,
            seq,
            &token,
        ) {
            buffer.truncate(length);
            self.outbox.push_back(buffer);
        }
        true
    }

    fn input_tcp(
        &mut self,
        source: IpAddr,
        destination: IpAddr,
        segment: &Segment<'_>,
        now_ms: u64,
    ) {
        let tuple = Tuple {
            local: destination,
            local_port: segment.destination_port,
            remote: source,
            remote_port: segment.source_port,
        };
        let fresh_syn = segment.has(SYN) && !segment.has(ACK);
        let found = self.conns.iter().rposition(|conn| {
            conn.tuple == tuple && !conn.reset && !conn.aborted && (!fresh_syn || !conn.closed())
        });
        match found {
            Some(index) => self.input_conn(index, segment, now_ms),
            None if segment.has(SYN) && !segment.has(ACK) => self.accept(tuple, segment, now_ms),
            None if segment.has(RST) => {}
            None => {
                self.push_segment(
                    &tuple,
                    segment.ack,
                    segment.seq.add(segment.seq_len()),
                    RST | ACK,
                    0,
                    &[],
                );
            }
        }
    }
}

pub fn write_echo_reply(
    into: &mut [u8],
    source: IpAddr,
    destination: IpAddr,
    id: u16,
    seq: u16,
    token: &[u8; icmp::ECHO_PAYLOAD_BYTES],
) -> Option<usize> {
    let written = icmp::write_echo(into, source, destination, id, seq, token)?;
    let header = ip::header_bytes(destination);
    let kind = if destination.is_ipv4() { 0 } else { 129 };
    let message = into.get_mut(header..written)?;
    *message.first_mut()? = kind;
    *message.get_mut(2)? = 0;
    *message.get_mut(3)? = 0;
    let protocol = if destination.is_ipv4() {
        PROTOCOL_ICMP
    } else {
        PROTOCOL_ICMPV6
    };
    let initial = if destination.is_ipv4() {
        0
    } else {
        ip::pseudo_sum(source, destination, protocol, message.len())
    };
    let [high, low] = checksum::finish(checksum::sum(message, initial)).to_be_bytes();
    *message.get_mut(2)? = high;
    *message.get_mut(3)? = low;
    Some(written)
}

impl Peer {
    fn accept(&mut self, tuple: Tuple, segment: &Segment<'_>, now_ms: u64) {
        let Some(&(_, service)) = self
            .listeners
            .iter()
            .find(|(port, _)| *port == tuple.local_port)
        else {
            self.push_segment(&tuple, Seq(0), segment.seq.add(1), RST | ACK, 0, &[]);
            return;
        };
        let random = self.random();
        let iss = if self.config.isn_near_wrap {
            Seq(u32::MAX - (random % 6000) as u32)
        } else {
            Seq(random as u32)
        };
        let scaled = segment.options.window_shift.is_some() && self.config.window_shift.is_some();
        let default_mss = if tuple.remote.is_ipv4() { 536 } else { 1220 };
        self.conns.push(PeerConn {
            tuple,
            service,
            flight_bytes: self.config.flight_bytes,
            received: Vec::new(),
            consumed: 0,
            fin_received: false,
            fin_sent: false,
            fin_acked: false,
            reset: false,
            aborted: false,
            syn_count: 1,
            rcv_nxt: segment.seq.add(1),
            rcv_edge: segment.seq.add(1),
            fin_at: None,
            ooo: BTreeMap::new(),
            irs: segment.seq,
            iss,
            snd_una: iss,
            snd_nxt: iss,
            data: Vec::new(),
            fin_queued: false,
            client_window: u32::from(segment.window),
            client_edge: Seq(0),
            client_shift: if scaled {
                segment.options.window_shift.unwrap_or(0)
            } else {
                0
            },
            scaled,
            client_mss: u32::from(
                segment
                    .options
                    .mss
                    .unwrap_or(default_mss)
                    .min(self.config.mss),
            ),
            sack: segment.options.sack_permitted && self.config.sack,
            sacked: Vec::new(),
            rto_at: None,
            backoff: 0,
            probe_at: None,
            ack_due: false,
            synack_due: true,
            window_small: false,
            served: false,
        });
        let _ = now_ms;
    }

    fn our_shift(&self, conn: &PeerConn) -> u8 {
        if conn.scaled {
            self.config.window_shift.unwrap_or(0)
        } else {
            0
        }
    }

    fn input_conn(&mut self, index: usize, segment: &Segment<'_>, now_ms: u64) {
        let window_bytes = self.config.window_bytes;
        let rto_ms = self.config.rto_ms;
        let mut violations = Vec::new();
        let Some(conn) = self.conns.get_mut(index) else {
            return;
        };
        if segment.has(RST) {
            let span = window_bytes.max(1);
            if segment.seq.within(conn.rcv_nxt, span) {
                conn.reset = true;
            }
            return;
        }
        if segment.has(SYN) {
            conn.syn_count += 1;
            if conn.snd_una == conn.iss {
                conn.synack_due = true;
            } else {
                conn.ack_due = true;
            }
            return;
        }
        let half_open = conn.snd_una == conn.iss;
        if half_open && segment.has(ACK) && segment.ack != conn.iss.add(1) {
            let tuple = conn.tuple;
            conn.aborted = true;
            self.push_segment(&tuple, segment.ack, Seq(0), RST, 0, &[]);
            return;
        }
        if segment.has(ACK) {
            take_ack(conn, segment, now_ms, rto_ms, &mut violations);
        }
        take_data(conn, segment, &mut violations);
        if self.reading {
            conn.consumed = conn.received.len();
        }
        let held = (conn.received.len() - conn.consumed) as u32;
        conn.window_small = window_bytes.saturating_sub(held) < conn.client_mss;
        self.violations.extend(violations);
        self.serve_all();
    }

    fn serve_all(&mut self) {
        for conn in &mut self.conns {
            serve(conn);
        }
    }

    pub fn next_deadline(&self) -> u64 {
        self.conns
            .iter()
            .filter(|conn| !conn.closed())
            .filter_map(|conn| match (conn.rto_at, conn.probe_at) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            })
            .min()
            .map_or(u64::MAX, |at| at * NANOS)
    }

    pub fn poll_transmit(&mut self, into: &mut [u8], now_nanos: u64) -> Option<usize> {
        let now_ms = now_nanos / NANOS;
        self.run_timers(now_ms);
        if let Some(packet) = self.outbox.pop_front() {
            let target = into.get_mut(..packet.len())?;
            target.copy_from_slice(&packet);
            return Some(packet.len());
        }
        for index in 0..self.conns.len() {
            if let Some(length) = self.transmit_conn(index, into, now_ms) {
                return Some(length);
            }
        }
        None
    }

    fn run_timers(&mut self, now_ms: u64) {
        let rto_ms = self.config.rto_ms;
        for conn in self.conns.iter_mut().filter(|conn| !conn.closed()) {
            if conn.rto_at.is_some_and(|at| at <= now_ms) {
                conn.backoff += 1;
                if conn.backoff > PEER_RETRIES_MAX {
                    conn.aborted = true;
                    continue;
                }
                conn.rto_at = Some(now_ms + (rto_ms << conn.backoff.min(5)).min(60_000));
                if conn.snd_una == conn.iss {
                    conn.synack_due = true;
                } else {
                    conn.snd_nxt = conn.snd_una;
                }
            }
            if conn.probe_at.is_some_and(|at| at <= now_ms) {
                conn.probe_at = None;
                conn.ack_due = true;
            }
        }
    }

    fn transmit_conn(&mut self, index: usize, into: &mut [u8], now_ms: u64) -> Option<usize> {
        let rto_ms = self.config.rto_ms;
        let window_bytes = self.config.window_bytes;
        let options = SynOptions {
            mss: self.config.mss,
            window_shift: self.config.window_shift,
            sack_permitted: self.config.sack,
        };
        let shift = self.conns.get(index).map_or(0, |conn| self.our_shift(conn));
        let conn = self.conns.get_mut(index)?;
        if conn.reset || conn.aborted {
            return None;
        }
        if conn.synack_due {
            conn.synack_due = false;
            conn.snd_nxt = conn.iss.add(1);
            conn.rto_at.get_or_insert(now_ms + rto_ms);
            let syn = SynOptions {
                window_shift: if conn.scaled {
                    options.window_shift
                } else {
                    None
                },
                sack_permitted: conn.sack,
                ..options
            };
            let window = u16::try_from(window_bytes.min(0xffff)).unwrap_or(u16::MAX);
            conn.rcv_edge = conn.rcv_edge.max(conn.rcv_nxt.add(u32::from(window)));
            let segment = Outgoing {
                seq: conn.iss,
                ack: conn.rcv_nxt,
                flags: SYN | ACK,
                window,
                extra: Extra::Syn(syn),
                payload: (&[], &[]),
            };
            return emit::write(into, &conn.tuple, &segment);
        }
        if conn.snd_una == conn.iss {
            return None;
        }
        let (seq, start, length, flags) = next_send(conn)?;
        let field = conn.window_field(window_bytes, shift);
        conn.rcv_edge = conn
            .rcv_edge
            .max(conn.rcv_nxt.add(u32::from(field) << shift));
        let blocks = sack_blocks(conn);
        let payload = conn.data.get(start..start + length).unwrap_or(&[]);
        let segment = Outgoing {
            seq,
            ack: conn.rcv_nxt,
            flags,
            window: field,
            extra: Extra::Sack(&blocks),
            payload: (payload, &[]),
        };
        let written = emit::write(into, &conn.tuple, &segment)?;
        conn.ack_due = false;
        if length > 0 || flags & FIN != 0 {
            conn.rto_at
                .get_or_insert(now_ms + (rto_ms << conn.backoff.min(5)).min(60_000));
        }
        if conn.client_window == 0
            && conn.data.len() > conn.sent_offset(conn.snd_nxt)
            && conn.snd_una == conn.snd_nxt
        {
            conn.probe_at.get_or_insert(now_ms + rto_ms);
        }
        Some(written)
    }
}

fn next_send(conn: &mut PeerConn) -> Option<(Seq, usize, usize, u8)> {
    let base = conn.iss.add(1);
    let data_end = base.add(conn.data.len() as u32);
    // Bound: each pass moves `snd_nxt` past one SACKed range, at most their count.
    while let Some(&(_, end)) = conn
        .sacked
        .iter()
        .find(|(start, end)| start.le(conn.snd_nxt) && conn.snd_nxt.lt(*end))
    {
        conn.snd_nxt = end.min(data_end);
        if conn.snd_nxt == data_end {
            break;
        }
    }
    let edge = conn.snd_una.add(conn.client_window);
    let flight = conn.snd_nxt.since(conn.snd_una);
    let window_room = if edge.lt(conn.snd_nxt) {
        0
    } else {
        edge.since(conn.snd_nxt)
    };
    let room = window_room.min(conn.flight_bytes.saturating_sub(flight));
    let next_hole = conn
        .sacked
        .iter()
        .filter(|(start, _)| conn.snd_nxt.lt(*start))
        .map(|(start, _)| *start)
        .reduce(Seq::min);
    let limit = next_hole.unwrap_or(data_end).min(data_end);
    let remaining = if limit.lt(conn.snd_nxt) {
        0
    } else {
        limit.since(conn.snd_nxt)
    };
    let length = remaining.min(conn.client_mss).min(room);
    let start = conn.sent_offset(conn.snd_nxt);
    let seq = conn.snd_nxt;
    if length > 0 {
        conn.snd_nxt = conn.snd_nxt.add(length);
        let fin = conn.fin_queued && conn.snd_nxt == data_end;
        if fin {
            conn.snd_nxt = conn.snd_nxt.add(1);
            conn.fin_sent = true;
        }
        return Some((seq, start, length as usize, ACK | if fin { FIN } else { 0 }));
    }
    if conn.fin_queued && conn.snd_nxt == data_end {
        conn.snd_nxt = conn.snd_nxt.add(1);
        conn.fin_sent = true;
        return Some((seq, start, 0, ACK | FIN));
    }
    if conn.ack_due {
        let seq =
            if conn.client_window == 0 && conn.snd_una == conn.snd_nxt && data_end.gt(conn.snd_nxt)
            {
                conn.snd_una.sub(1)
            } else {
                conn.snd_nxt
            };
        return Some((seq, 0, 0, ACK));
    }
    None
}

fn sack_blocks(conn: &PeerConn) -> Vec<Block> {
    let mut blocks: Vec<Block> = Vec::new();
    if !conn.sack {
        return blocks;
    }
    for (offset, bytes) in &conn.ooo {
        let start = conn.irs.add(1 + *offset as u32);
        let end = start.add(bytes.len() as u32);
        let full = blocks.len() >= 3;
        match blocks.last_mut() {
            Some(last) if last.end == start => last.end = end,
            _ if full => break,
            _ => blocks.push(Block { start, end }),
        }
    }
    blocks
}

fn take_ack(
    conn: &mut PeerConn,
    segment: &Segment<'_>,
    now_ms: u64,
    rto_ms: u64,
    violations: &mut Vec<String>,
) {
    let snd_max = conn
        .iss
        .add(1 + conn.data.len() as u32 + u32::from(conn.fin_sent));
    if segment.ack.gt(snd_max) {
        violations.push(format!(
            "the client acknowledged {} past what the peer sent at {now_ms} ms",
            segment.ack.since(snd_max)
        ));
        return;
    }
    if conn.snd_una.lt(segment.ack) {
        conn.snd_una = segment.ack;
        conn.backoff = 0;
        conn.rto_at = if conn.snd_una == snd_max {
            None
        } else {
            Some(now_ms + rto_ms)
        };
        if conn.snd_nxt.lt(conn.snd_una) {
            conn.snd_nxt = conn.snd_una;
        }
        if conn.fin_sent && conn.snd_una == snd_max {
            conn.fin_acked = true;
        }
    }
    let shift = if conn.scaled { conn.client_shift } else { 0 };
    let edge = segment.ack.add(u32::from(segment.window) << shift);
    if conn.client_edge == Seq(0) || conn.client_edge.lt(edge) {
        conn.client_edge = edge;
    }
    conn.client_window = if conn.client_edge.lt(conn.snd_una) {
        0
    } else {
        conn.client_edge.since(conn.snd_una)
    };
    if conn.client_window > 0 {
        conn.probe_at = None;
    }
    for block in segment.options.sack_blocks() {
        if conn.snd_una.lt(block.end) && block.start.lt(block.end) && block.end.le(snd_max) {
            conn.sacked.push((block.start.max(conn.snd_una), block.end));
        }
    }
    let una = conn.snd_una;
    conn.sacked.retain(|(_, end)| una.lt(*end));
}

fn take_data(conn: &mut PeerConn, segment: &Segment<'_>, violations: &mut Vec<String>) {
    let length = segment.payload.len() as u32;
    let end = segment.seq.add(length);
    if length == 0 && !segment.has(FIN) {
        if segment.seq != conn.rcv_nxt {
            conn.ack_due = true;
        }
        return;
    }
    if conn.rcv_edge.lt(end) && conn.rcv_edge.since(conn.rcv_nxt) < 0x8000_0000 {
        violations.push(format!(
            "the client sent {} bytes past the advertised window",
            end.since(conn.rcv_edge)
        ));
    }
    if let Some(fin) = conn.fin_at
        && fin.lt(end)
    {
        violations.push(String::from("the client sent data after its FIN"));
    }
    check_overlap(conn, segment.seq, segment.payload, violations);
    place(conn, segment.seq, segment.payload);
    if segment.has(FIN) {
        conn.fin_at = Some(end);
    }
    if !conn.fin_received && conn.fin_at == Some(conn.rcv_nxt) {
        conn.fin_received = true;
        conn.rcv_nxt = conn.rcv_nxt.add(1);
    }
    conn.ack_due = true;
}

fn check_overlap(conn: &PeerConn, seq: Seq, payload: &[u8], violations: &mut Vec<String>) {
    let base = conn.irs.add(1);
    for (index, byte) in payload.iter().enumerate() {
        let at = seq.add(index as u32);
        if at.lt(conn.rcv_nxt) && base.le(at) {
            let offset = at.since(base) as usize;
            if conn.received.get(offset).is_some_and(|known| known != byte) {
                violations.push(format!(
                    "the client resent different bytes at offset {offset}"
                ));
                return;
            }
        }
    }
}

fn place(conn: &mut PeerConn, seq: Seq, payload: &[u8]) {
    if conn.fin_received {
        return;
    }
    let offset = seq.since(conn.irs.add(1)) as usize;
    if offset > (1 << 30) {
        return;
    }
    insert_at(conn, offset, payload);
    // Bound: each pass removes one stored segment, at most `PEER_OOO_SEGMENTS_MAX`.
    while let Some((&first, _)) = conn.ooo.first_key_value() {
        if first > conn.received.len() {
            break;
        }
        if let Some(bytes) = conn.ooo.remove(&first) {
            insert_at(conn, first, &bytes);
        }
    }
    conn.rcv_nxt = conn.irs.add(1 + conn.received.len() as u32);
}

fn insert_at(conn: &mut PeerConn, offset: usize, payload: &[u8]) {
    let have = conn.received.len();
    if offset <= have {
        let skip = have - offset;
        conn.received
            .extend_from_slice(payload.get(skip..).unwrap_or(&[]));
    } else if conn.ooo.len() < PEER_OOO_SEGMENTS_MAX {
        conn.ooo.entry(offset).or_insert_with(|| payload.to_vec());
    }
}

fn serve(conn: &mut PeerConn) {
    if conn.closed() {
        return;
    }
    match conn.service {
        Service::Echo => {
            if conn.consumed > conn.data.len() {
                let fresh = conn
                    .received
                    .get(conn.data.len()..conn.consumed)
                    .unwrap_or(&[])
                    .to_vec();
                conn.data.extend_from_slice(&fresh);
            }
            if conn.fin_received
                && conn.consumed == conn.received.len()
                && conn.data.len() == conn.received.len()
            {
                conn.fin_queued = true;
            }
        }
        Service::Serve => serve_request_bytes(conn),
    }
}

fn serve_request_bytes(conn: &mut PeerConn) {
    let Some(header) = conn
        .received
        .get(..SERVE_HEADER_BYTES)
        .filter(|_| conn.consumed >= SERVE_HEADER_BYTES)
    else {
        return;
    };
    let field = |at: usize| {
        u32::from_be_bytes([
            header.get(at).copied().unwrap_or(0),
            header.get(at + 1).copied().unwrap_or(0),
            header.get(at + 2).copied().unwrap_or(0),
            header.get(at + 3).copied().unwrap_or(0),
        ])
    };
    let (response, upload, seed, flags) = (field(0), field(4), field(8), field(12));
    if !conn.served && conn.consumed >= SERVE_HEADER_BYTES + upload as usize {
        conn.served = true;
        conn.data = (0..response as usize)
            .map(|index| content(seed, index))
            .collect();
    }
    if conn.served && (flags & FLAG_PEER_CLOSES != 0 || conn.fin_received) {
        conn.fin_queued = true;
    }
}
