use alloc::boxed::Box;
use alloc::collections::VecDeque;
#[cfg(feature = "sim")]
use alloc::string::String;
use alloc::vec::Vec;
use core::net::{IpAddr, SocketAddr};

use crate::checksum;
use crate::config::{Addresses, Config, ConfigError};
use crate::echo::{EchoId, EchoOutcome, Echoes, PingError};
use crate::icmp::{self, ErrorKind, Message, Unreachable};
use crate::ip::{self, PROTOCOL_ICMP, PROTOCOL_ICMPV6, PROTOCOL_TCP, PROTOCOL_UDP, Refused};
use crate::ring::{self, Ring};
use crate::rng::{Rng, SEED_BYTES};
use crate::seq::Seq;
use crate::tcp::conn::{Conn, Emitted};
use crate::tcp::emit::{self, Extra, Outgoing};
use crate::tcp::rtt::Rtt;
use crate::tcp::syn::{SynInput, SynSent};
use crate::tcp::wire::{self, ACK, FIN, RST, Segment};
use crate::tcp::{
    CloseReason, Limiter, State, TIME_WAIT_MS, Tuple, earliest, segment_bytes_max, window_shift_for,
};
use crate::udp::{self, Sockets, UdpError, UdpId};

pub const TIME_WAIT_MAX: usize = 64;
pub const CONTROL_MAX: usize = 8;
pub const RESETS_PER_SECOND: u8 = 5;
pub const NANOS_PER_MS: u64 = 1_000_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct StreamId {
    index: u16,
    generation: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StreamState {
    Connecting,
    Open,
    PeerClosed,
    Closed,
    Refused,
    Reset,
    Unreachable(Unreachable),
    TimedOut { soft_error: Option<ErrorKind> },
    AddressChanged,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConnectError {
    StreamsFull,
    PortsExhausted,
    Remote,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StreamError {
    Unknown,
    Finishing,
    Closed(StreamState),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Accepted {
    Tcp,
    Udp,
    Icmp,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Stats {
    pub packets_sent: u64,
    pub data_segments_sent: u64,
    pub retransmissions: u64,
    pub pure_acks_sent: u64,
    pub probes_sent: u64,
    pub control_sent: u64,
    pub packets_received: u64,
    pub packets_refused: u64,
    pub segments_dropped: u64,
}

#[derive(Debug)]
struct Done {
    rx: Ring,
    reason: CloseReason,
}

#[derive(Debug)]
enum Tcb {
    Connecting(SynSent),
    Open(Box<Conn>),
    Done(Done),
}

#[derive(Debug)]
struct Slot {
    generation: u32,
    tuple: Tuple,
    tcb: Tcb,
    released: bool,
    queued: bool,
}

#[derive(Debug, Clone, Copy)]
struct TimeWait {
    tuple: Tuple,
    rcv_nxt: Seq,
    snd_nxt: Seq,
    until_ms: u64,
    ack_due: bool,
    window: u16,
}

#[derive(Debug, Clone, Copy)]
struct Control {
    tuple: Tuple,
    seq: Seq,
    ack: Seq,
    flags: u8,
}

#[derive(Debug)]
pub struct Stack {
    config: Config,
    addresses: Addresses,
    rng: Rng,
    slots: Vec<Option<Slot>>,
    generation: u32,
    changed: VecDeque<u16>,
    time_wait: VecDeque<TimeWait>,
    control: VecDeque<Control>,
    resets: Limiter,
    cursor: usize,
    udp: Sockets,
    echoes: Echoes,
    stats: Stats,
}

fn millis(now_nanos: u64) -> u64 {
    now_nanos / NANOS_PER_MS
}

fn reason_state(reason: CloseReason) -> StreamState {
    match reason {
        CloseReason::Finished => StreamState::Closed,
        CloseReason::Reset | CloseReason::Aborted => StreamState::Reset,
        CloseReason::Refused => StreamState::Refused,
        CloseReason::TimedOut { soft_error } => StreamState::TimedOut { soft_error },
        CloseReason::Unreachable(reason) => StreamState::Unreachable(reason),
        CloseReason::AddressChanged => StreamState::AddressChanged,
    }
}

impl Stack {
    pub fn new(
        config: Config,
        addresses: Addresses,
        seed: &[u8; SEED_BYTES],
        now_nanos: u64,
    ) -> Result<Stack, ConfigError> {
        config.check()?;
        addresses.check()?;
        let _ = now_nanos;
        let mut slots = Vec::new();
        slots
            .try_reserve_exact(config.streams_max)
            .map_err(|_| ConfigError::Streams)?;
        slots.resize_with(config.streams_max, || None);
        let mut changed = VecDeque::new();
        changed
            .try_reserve_exact(config.streams_max)
            .map_err(|_| ConfigError::Streams)?;
        Ok(Stack {
            config,
            addresses,
            rng: Rng::new(seed),
            slots,
            generation: 0,
            changed,
            time_wait: VecDeque::new(),
            control: VecDeque::new(),
            resets: Limiter::default(),
            cursor: 0,
            udp: Sockets::default(),
            echoes: Echoes::default(),
            stats: Stats::default(),
        })
    }

    pub fn config(&self) -> &Config {
        &self.config
    }

    pub fn addresses(&self) -> &Addresses {
        &self.addresses
    }

    pub fn stats(&self) -> &Stats {
        &self.stats
    }

    fn local_for(&self, remote: IpAddr) -> IpAddr {
        match remote {
            IpAddr::V4(_) => IpAddr::V4(self.addresses.ipv4),
            IpAddr::V6(_) => IpAddr::V6(self.addresses.ipv6),
        }
    }

    fn mark(&mut self, index: usize) {
        let Some(Some(slot)) = self.slots.get_mut(index) else {
            return;
        };
        if slot.queued || slot.released {
            return;
        }
        if let Ok(index) = u16::try_from(index) {
            slot.queued = true;
            self.changed.push_back(index);
        }
    }

    pub fn poll_changed(&mut self) -> Option<StreamId> {
        // Bound: each slot is queued at most once, at most `streams_max` entries.
        while let Some(index) = self.changed.pop_front() {
            if let Some(Some(slot)) = self.slots.get_mut(usize::from(index)) {
                slot.queued = false;
                if !slot.released {
                    return Some(StreamId {
                        index,
                        generation: slot.generation,
                    });
                }
            }
        }
        None
    }

    fn port_taken(&self, port: u16, remote: IpAddr, remote_port: u16) -> bool {
        let live = self
            .slots
            .iter()
            .flatten()
            .any(|slot| slot.tuple.local_port == port);
        let waiting = self.time_wait.iter().any(|entry| {
            entry.tuple.local_port == port
                && entry.tuple.remote == remote
                && entry.tuple.remote_port == remote_port
                && !sim_canary!("time-wait-port-reused")
        });
        live || waiting || self.udp.port_taken(port)
    }

    fn pick_port(&mut self, remote: IpAddr, remote_port: u16) -> Option<u16> {
        let count = u32::from(self.config.port_count);
        let start = u32::from(self.rng.next_u16()) % count;
        for step in 0..count {
            let port =
                u16::try_from(u32::from(self.config.port_first) + (start + step) % count).ok()?;
            if !self.port_taken(port, remote, remote_port) {
                return Some(port);
            }
        }
        None
    }

    pub fn connect(
        &mut self,
        remote: SocketAddr,
        now_nanos: u64,
    ) -> Result<StreamId, ConnectError> {
        let _ = now_nanos;
        let address = remote.ip();
        if remote.port() == 0 || address.is_unspecified() || address.is_multicast() {
            return Err(ConnectError::Remote);
        }
        let index = self
            .slots
            .iter()
            .position(Option::is_none)
            .ok_or(ConnectError::StreamsFull)?;
        let local_port = self
            .pick_port(address, remote.port())
            .ok_or(ConnectError::PortsExhausted)?;
        let tuple = Tuple {
            local: self.local_for(address),
            local_port,
            remote: address,
            remote_port: remote.port(),
        };
        let iss = Seq(self.rng.next_u32());
        let syn = self.syn_for(tuple, iss);
        self.generation = self.generation.wrapping_add(1);
        let generation = self.generation;
        let slot = self.slots.get_mut(index).ok_or(ConnectError::StreamsFull)?;
        *slot = Some(Slot {
            generation,
            tuple,
            tcb: Tcb::Connecting(syn),
            released: false,
            queued: false,
        });
        Ok(StreamId {
            index: u16::try_from(index).map_err(|_| ConnectError::StreamsFull)?,
            generation,
        })
    }

    fn syn_for(&self, tuple: Tuple, iss: Seq) -> SynSent {
        let window_bytes = self.config.recv_window_bytes;
        let shift = window_shift_for(window_bytes);
        SynSent {
            tuple,
            iss,
            tx: Ring::new(
                usize::try_from(self.config.send_buffer_bytes).unwrap_or(ring::RING_BYTES_MIN),
            ),
            rx_limit: usize::try_from(window_bytes).unwrap_or(0) + (1usize << shift),
            window_bytes,
            shift,
            mss_local: segment_bytes_max(self.addresses.mtu, tuple.remote),
            mtu: self.addresses.mtu,
            rtt: Rtt::default(),
            first_sent_ms: None,
            rto_at: None,
            retries: 0,
            syn_due: true,
            close_requested: false,
            soft_error: None,
        }
    }

    fn slot_mut(&mut self, id: StreamId) -> Result<&mut Slot, StreamError> {
        self.slots
            .get_mut(usize::from(id.index))
            .and_then(Option::as_mut)
            .filter(|slot| slot.generation == id.generation && !slot.released)
            .ok_or(StreamError::Unknown)
    }

    fn slot(&self, id: StreamId) -> Result<&Slot, StreamError> {
        self.slots
            .get(usize::from(id.index))
            .and_then(Option::as_ref)
            .filter(|slot| slot.generation == id.generation && !slot.released)
            .ok_or(StreamError::Unknown)
    }

    pub fn stream_state(&self, id: StreamId) -> Result<StreamState, StreamError> {
        Ok(match &self.slot(id)?.tcb {
            Tcb::Connecting(_) => StreamState::Connecting,
            Tcb::Open(conn) if conn.rcv.fin_received => StreamState::PeerClosed,
            Tcb::Open(_) => StreamState::Open,
            Tcb::Done(done) => reason_state(done.reason),
        })
    }

    pub fn local_port(&self, id: StreamId) -> Result<u16, StreamError> {
        Ok(self.slot(id)?.tuple.local_port)
    }

    #[cfg(feature = "sim")]
    pub fn sender_summary(&self, id: StreamId) -> Option<String> {
        let Tcb::Open(conn) = &self.slot(id).ok()?.tcb else {
            return None;
        };
        Some(alloc::format!(
            "una {} nxt {} window {} unsent {} rto_at {:?} persist_at {:?} probes {} retries {} keepalive {}",
            conn.snd.una.0,
            conn.snd.nxt.0,
            conn.snd.window,
            conn.snd.unsent(),
            conn.snd.rto_at,
            conn.snd.persist_at,
            conn.snd.persist_probes,
            conn.snd.retries,
            conn.keepalive_probes
        ))
    }

    pub fn tcp_state(&self, id: StreamId) -> Result<State, StreamError> {
        Ok(match &self.slot(id)?.tcb {
            Tcb::Connecting(_) => State::SynSent,
            Tcb::Open(conn) => conn.state(),
            Tcb::Done(_) => State::Closed,
        })
    }

    pub fn send(&mut self, id: StreamId, data: &[u8]) -> Result<usize, StreamError> {
        match &mut self.slot_mut(id)?.tcb {
            Tcb::Connecting(syn) if syn.close_requested => Err(StreamError::Finishing),
            Tcb::Connecting(syn) => Ok(syn.tx.push(data)),
            Tcb::Open(conn) if conn.snd.fin_queued => Err(StreamError::Finishing),
            Tcb::Open(conn) => Ok(conn.send(data)),
            Tcb::Done(done) => Err(StreamError::Closed(reason_state(done.reason))),
        }
    }

    pub fn send_capacity(&self, id: StreamId) -> Result<usize, StreamError> {
        match &self.slot(id)?.tcb {
            Tcb::Connecting(syn) => Ok(syn.tx.free()),
            Tcb::Open(conn) => Ok(conn.snd.tx.free()),
            Tcb::Done(done) => Err(StreamError::Closed(reason_state(done.reason))),
        }
    }

    pub fn recv(&self, id: StreamId) -> Result<&[u8], StreamError> {
        match &self.slot(id)?.tcb {
            Tcb::Connecting(_) => Ok(&[]),
            Tcb::Open(conn) => Ok(conn.readable()),
            Tcb::Done(done) => Ok(done.rx.slices(0, done.rx.len()).0),
        }
    }

    pub fn consume(&mut self, id: StreamId, count: usize) -> Result<(), StreamError> {
        match &mut self.slot_mut(id)?.tcb {
            Tcb::Connecting(_) => {}
            Tcb::Open(conn) => conn.consume(count),
            Tcb::Done(done) => done.rx.consume(count),
        }
        Ok(())
    }

    pub fn finish(&mut self, id: StreamId) -> Result<(), StreamError> {
        match &mut self.slot_mut(id)?.tcb {
            Tcb::Connecting(syn) => syn.close_requested = true,
            Tcb::Open(conn) => conn.close(),
            Tcb::Done(_) => {}
        }
        Ok(())
    }

    pub fn close(&mut self, id: StreamId) -> Result<(), StreamError> {
        self.finish(id)?;
        let index = usize::from(id.index);
        if let Some(Some(slot)) = self.slots.get_mut(index) {
            slot.released = true;
        }
        self.reclaim(index);
        Ok(())
    }

    pub fn reset(&mut self, id: StreamId) -> Result<(), StreamError> {
        let index = usize::from(id.index);
        let control = match &self.slot(id)?.tcb {
            Tcb::Open(conn) => {
                let segment = conn.reset_segment();
                Some(Control {
                    tuple: conn.tuple,
                    seq: segment.seq,
                    ack: segment.ack,
                    flags: segment.flags,
                })
            }
            Tcb::Connecting(_) | Tcb::Done(_) => None,
        };
        if let Some(slot) = self.slots.get_mut(index) {
            *slot = None;
        }
        if let Some(control) = control {
            self.queue_control(control);
        }
        Ok(())
    }

    fn queue_control(&mut self, control: Control) {
        if self.control.len() < CONTROL_MAX {
            self.control.push_back(control);
        }
    }

    fn reclaim(&mut self, index: usize) {
        let Some(entry) = self.slots.get_mut(index) else {
            return;
        };
        if entry
            .as_ref()
            .is_some_and(|slot| slot.released && matches!(slot.tcb, Tcb::Done(_)))
        {
            *entry = None;
        }
    }

    pub fn set_addresses(
        &mut self,
        addresses: Addresses,
        now_nanos: u64,
    ) -> Result<(), ConfigError> {
        addresses.check()?;
        let old = self.addresses;
        self.addresses = addresses;
        let moved = old.ipv4 != addresses.ipv4 || old.ipv6 != addresses.ipv6;
        if !moved || sim_canary!("address-change-keeps-streams") {
            return Ok(());
        }
        for index in 0..self.slots.len() {
            self.end(index, CloseReason::AddressChanged, millis(now_nanos));
        }
        self.time_wait.clear();
        self.control.clear();
        Ok(())
    }

    pub fn memory_bytes(&self, id: StreamId) -> Result<usize, StreamError> {
        let fixed = size_of::<Option<Slot>>() + size_of::<Conn>();
        Ok(fixed
            + match &self.slot(id)?.tcb {
                Tcb::Connecting(syn) => syn.tx.allocated(),
                Tcb::Open(conn) => {
                    conn.snd.tx.allocated()
                        + conn.rcv.rx.allocated()
                        + conn.snd.sent.capacity() * size_of::<crate::tcp::send::Sent>()
                }
                Tcb::Done(done) => done.rx.allocated(),
            })
    }
}

impl Stack {
    fn end(&mut self, index: usize, reason: CloseReason, now_ms: u64) {
        let Some(Some(slot)) = self.slots.get_mut(index) else {
            return;
        };
        if matches!(slot.tcb, Tcb::Done(_)) {
            return;
        }
        let placeholder = Tcb::Done(Done {
            rx: Ring::new(0),
            reason,
        });
        let previous = core::mem::replace(&mut slot.tcb, placeholder);
        if let Tcb::Open(conn) = previous {
            let finished = reason == CloseReason::Finished;
            if finished && conn.state() == State::TimeWait {
                if self.time_wait.len() >= TIME_WAIT_MAX {
                    self.time_wait.pop_front();
                }
                self.time_wait.push_back(TimeWait {
                    tuple: conn.tuple,
                    rcv_nxt: conn.rcv.nxt,
                    snd_nxt: conn.snd.nxt,
                    until_ms: now_ms + TIME_WAIT_MS,
                    ack_due: conn.rcv.ack_wanted(now_ms),
                    window: conn.last_window_field(),
                });
            }
            if finished {
                slot.tcb = Tcb::Done(Done {
                    rx: conn.rcv.rx,
                    reason,
                });
            }
        }
        self.mark(index);
        self.reclaim(index);
    }

    pub fn receive(&mut self, packet: &[u8], now_nanos: u64) -> Result<Accepted, Refused> {
        self.stats.packets_received += 1;
        let outcome = self.dispatch(packet, millis(now_nanos));
        if outcome.is_err() {
            self.stats.packets_refused += 1;
        }
        outcome
    }

    fn dispatch(&mut self, packet: &[u8], now_ms: u64) -> Result<Accepted, Refused> {
        let parsed = ip::parse(packet, true)?;
        if parsed.destination != self.local_for(parsed.source)
            || parsed.destination.is_ipv4() != parsed.source.is_ipv4()
        {
            return Err(Refused::NotForUs);
        }
        let icmp = if parsed.source.is_ipv4() {
            PROTOCOL_ICMP
        } else {
            PROTOCOL_ICMPV6
        };
        match parsed.protocol {
            PROTOCOL_TCP => {
                let verified =
                    checksum::verifies(checksum::sum(parsed.payload, parsed.pseudo_sum()));
                if !verified && !sim_canary!("tcp-checksum-ignored") {
                    return Err(Refused::Checksum);
                }
                let segment = wire::parse(parsed.payload)?;
                self.input_tcp(parsed.source, parsed.destination, &segment, now_ms)
                    .map(|()| Accepted::Tcp)
            }
            PROTOCOL_UDP => {
                let datagram = udp::parse(&parsed)?;
                let from = SocketAddr::new(parsed.source, datagram.source_port);
                self.udp
                    .deliver(from, datagram.destination_port, datagram.payload)
                    .map(|()| Accepted::Udp)
            }
            protocol if protocol == icmp => {
                let message = icmp::parse(&parsed)?;
                self.input_icmp(parsed.source, &message, now_ms)
                    .map(|()| Accepted::Icmp)
            }
            _ => Err(Refused::Protocol),
        }
    }

    fn find(
        &self,
        local: IpAddr,
        local_port: u16,
        remote: IpAddr,
        remote_port: u16,
    ) -> Option<usize> {
        self.slots.iter().position(|entry| {
            entry.as_ref().is_some_and(|slot| {
                slot.tuple.local == local
                    && slot.tuple.local_port == local_port
                    && slot.tuple.remote == remote
                    && slot.tuple.remote_port == remote_port
                    && !matches!(slot.tcb, Tcb::Done(_))
            })
        })
    }

    fn input_tcp(
        &mut self,
        source: IpAddr,
        destination: IpAddr,
        segment: &Segment<'_>,
        now_ms: u64,
    ) -> Result<(), Refused> {
        let Some(index) = self.find(
            destination,
            segment.destination_port,
            source,
            segment.source_port,
        ) else {
            return self.input_unmatched(source, destination, segment, now_ms);
        };
        let keepalive = self.config.keepalive_idle_ms;
        let Some(Some(slot)) = self.slots.get_mut(index) else {
            return Err(Refused::NoListener);
        };
        let mut syn_reset = None;
        let (refused, closed, changed) = match &mut slot.tcb {
            Tcb::Connecting(syn) => match syn.input(segment, now_ms) {
                SynInput::Ignored(reason) => {
                    if reason == Refused::AckUnacceptable
                        && !segment.has(RST)
                        && !sim_canary!("syn-sent-bad-ack-silent")
                    {
                        syn_reset = Some(slot.tuple);
                    }
                    (Some(reason), None, false)
                }
                SynInput::Refused => (None, Some(CloseReason::Refused), true),
                SynInput::Established { peer, rtt_ms } => {
                    let placeholder = Tcb::Done(Done {
                        rx: Ring::new(0),
                        reason: CloseReason::Aborted,
                    });
                    if let Tcb::Connecting(syn) = core::mem::replace(&mut slot.tcb, placeholder) {
                        let conn = Conn::establish(syn, peer, rtt_ms, now_ms, keepalive);
                        slot.tcb = Tcb::Open(Box::new(conn));
                    }
                    (None, None, true)
                }
            },
            Tcb::Open(conn) => {
                let verdict = conn.input(segment, now_ms);
                self.stats.segments_dropped += u64::from(verdict.dropped);
                (
                    verdict.refused,
                    verdict.closed,
                    verdict.readable || verdict.writable || verdict.closed.is_some(),
                )
            }
            Tcb::Done(_) => (Some(Refused::NoListener), None, false),
        };
        if let Some(tuple) = syn_reset {
            self.reset_bad_ack(tuple, segment.ack, now_ms);
        }
        if changed {
            self.mark(index);
        }
        if let Some(reason) = closed {
            self.end(index, reason, now_ms);
        }
        refused.map_or(Ok(()), Err)
    }

    fn reset_bad_ack(&mut self, tuple: Tuple, ack: Seq, now_ms: u64) {
        if self.resets.allow(now_ms, RESETS_PER_SECOND) {
            self.queue_control(Control {
                tuple,
                seq: ack,
                ack: Seq(0),
                flags: RST,
            });
        }
    }

    fn input_unmatched(
        &mut self,
        source: IpAddr,
        destination: IpAddr,
        segment: &Segment<'_>,
        now_ms: u64,
    ) -> Result<(), Refused> {
        let tuple = Tuple {
            local: destination,
            local_port: segment.destination_port,
            remote: source,
            remote_port: segment.source_port,
        };
        if let Some(entry) = self.time_wait.iter_mut().find(|entry| entry.tuple == tuple) {
            let retransmitted_fin =
                segment.has(FIN) && segment.seq.add(segment.seq_len()) == entry.rcv_nxt;
            if retransmitted_fin && !sim_canary!("time-wait-silent") {
                entry.ack_due = true;
                entry.until_ms = now_ms + TIME_WAIT_MS;
            }
            return Err(Refused::TimeWait);
        }
        if !segment.has(RST) && self.resets.allow(now_ms, RESETS_PER_SECOND) {
            let reply = if segment.has(ACK) {
                Control {
                    tuple,
                    seq: segment.ack,
                    ack: Seq(0),
                    flags: RST,
                }
            } else {
                Control {
                    tuple,
                    seq: Seq(0),
                    ack: segment.seq.add(segment.seq_len()),
                    flags: RST | ACK,
                }
            };
            self.queue_control(reply);
        }
        Err(Refused::NoListener)
    }

    fn input_icmp(
        &mut self,
        source: IpAddr,
        message: &Message<'_>,
        now_ms: u64,
    ) -> Result<(), Refused> {
        let (kind, quoted, transport) = match *message {
            Message::EchoReply { id, seq, payload } => {
                return self.echoes.reply(source, id, seq, payload, now_ms);
            }
            Message::Error {
                kind,
                quoted,
                transport,
            } => (kind, quoted, transport),
            Message::Ignored => return Err(Refused::Unmatched),
        };
        if quoted.source != self.local_for(quoted.destination) {
            return Err(Refused::Unmatched);
        }
        if quoted.protocol == PROTOCOL_ICMP || quoted.protocol == PROTOCOL_ICMPV6 {
            return self.echoes.error(quoted.destination, transport, kind);
        }
        if quoted.protocol != PROTOCOL_TCP {
            return Err(Refused::Unmatched);
        }
        let word = |at: usize| -> Option<u16> {
            Some(u16::from_be_bytes([
                *transport.get(at)?,
                *transport.get(at + 1)?,
            ]))
        };
        let (Some(local_port), Some(remote_port), Some(high), Some(low)) =
            (word(0), word(2), word(4), word(6))
        else {
            return Err(Refused::Truncated);
        };
        let seq = Seq(u32::from(high) << 16 | u32::from(low));
        let index = self
            .find(quoted.source, local_port, quoted.destination, remote_port)
            .ok_or(Refused::Unmatched)?;
        self.icmp_for(index, kind, seq, now_ms)
    }

    fn icmp_for(
        &mut self,
        index: usize,
        kind: ErrorKind,
        seq: Seq,
        now_ms: u64,
    ) -> Result<(), Refused> {
        let Some(Some(slot)) = self.slots.get_mut(index) else {
            return Err(Refused::Unmatched);
        };
        let closed = match &mut slot.tcb {
            Tcb::Connecting(syn) => {
                if !syn.quoted_matches(seq) && !sim_canary!("icmp-seq-unchecked") {
                    return Err(Refused::Unmatched);
                }
                match kind {
                    ErrorKind::Unreachable(reason) => Some(CloseReason::Unreachable(reason)),
                    ErrorKind::TooBig(mtu) => {
                        let floor = if syn.tuple.remote.is_ipv4() {
                            icmp::IPV4_MTU_MIN
                        } else {
                            icmp::IPV6_MTU_MIN
                        };
                        syn.mtu = syn.mtu.min(mtu.max(floor));
                        syn.mss_local = syn
                            .mss_local
                            .min(segment_bytes_max(syn.mtu, syn.tuple.remote));
                        None
                    }
                    ErrorKind::TimeExceeded => {
                        syn.soft_error = Some(kind);
                        None
                    }
                }
            }
            Tcb::Open(conn) => {
                conn.on_icmp(kind, seq)?;
                None
            }
            Tcb::Done(_) => return Err(Refused::Unmatched),
        };
        if let Some(reason) = closed {
            self.end(index, reason, now_ms);
        }
        Ok(())
    }
}

impl Stack {
    fn run_timers(&mut self, now_ms: u64) {
        for index in 0..self.slots.len() {
            let Some(Some(slot)) = self.slots.get_mut(index) else {
                continue;
            };
            let closed = match &mut slot.tcb {
                Tcb::Connecting(syn) => syn.on_timers(now_ms),
                Tcb::Open(conn) => conn.on_timers(now_ms),
                Tcb::Done(_) => None,
            };
            if let Some(reason) = closed {
                self.end(index, reason, now_ms);
            }
        }
        self.time_wait.retain(|entry| entry.until_ms > now_ms);
        self.echoes.expire(now_ms);
    }

    pub fn next_deadline(&self) -> u64 {
        let mut deadline = None;
        for slot in self.slots.iter().flatten() {
            let due = match &slot.tcb {
                Tcb::Connecting(syn) if syn.syn_due => Some(0),
                Tcb::Connecting(syn) => syn.deadline(),
                Tcb::Open(conn) => conn.deadline(),
                Tcb::Done(_) => None,
            };
            deadline = earliest(deadline, due);
        }
        for entry in &self.time_wait {
            deadline = earliest(
                deadline,
                Some(if entry.ack_due { 0 } else { entry.until_ms }),
            );
        }
        if !self.control.is_empty() || self.udp.has_outgoing() {
            deadline = Some(0);
        }
        earliest(deadline, self.echoes.deadline())
            .map_or(u64::MAX, |at| at.saturating_mul(NANOS_PER_MS))
    }

    pub fn poll_transmit(&mut self, into: &mut [u8], now_nanos: u64) -> Option<usize> {
        let now_ms = millis(now_nanos);
        let into = into.get_mut(..usize::from(self.addresses.mtu))?;
        self.run_timers(now_ms);
        let written = self
            .transmit_control(into)
            .or_else(|| self.transmit_streams(into, now_ms))
            .or_else(|| self.transmit_udp(into))
            .or_else(|| self.transmit_echo(into, now_ms))
            .or_else(|| self.transmit_acks(into, now_ms))
            .or_else(|| self.transmit_time_wait(into));
        if written.is_some() {
            self.stats.packets_sent += 1;
        }
        written
    }

    fn transmit_control(&mut self, into: &mut [u8]) -> Option<usize> {
        let control = self.control.pop_front()?;
        let segment = Outgoing {
            seq: control.seq,
            ack: control.ack,
            flags: control.flags,
            window: 0,
            extra: Extra::None,
            payload: (&[], &[]),
        };
        self.stats.control_sent += 1;
        emit::write(into, &control.tuple, &segment)
    }

    fn transmit_time_wait(&mut self, into: &mut [u8]) -> Option<usize> {
        let entry = self.time_wait.iter_mut().find(|entry| entry.ack_due)?;
        entry.ack_due = false;
        let segment = Outgoing {
            seq: entry.snd_nxt,
            ack: entry.rcv_nxt,
            flags: ACK,
            window: entry.window,
            extra: Extra::None,
            payload: (&[], &[]),
        };
        self.stats.pure_acks_sent += 1;
        emit::write(into, &entry.tuple, &segment)
    }

    fn transmit_streams(&mut self, into: &mut [u8], now_ms: u64) -> Option<usize> {
        let count = self.slots.len();
        for step in 0..count {
            let index = (self.cursor + step) % count;
            let Some(Some(slot)) = self.slots.get_mut(index) else {
                continue;
            };
            let written = match &mut slot.tcb {
                Tcb::Connecting(syn) => {
                    syn.poll(into, now_ms).map(|length| (length, Emitted::Data))
                }
                Tcb::Open(conn) => conn.poll_data(into, now_ms),
                Tcb::Done(_) => None,
            };
            let Some((length, emitted)) = written else {
                continue;
            };
            match emitted {
                Emitted::Data => self.stats.data_segments_sent += 1,
                Emitted::Retransmit => self.stats.retransmissions += 1,
                Emitted::Probe => self.stats.probes_sent += 1,
            }
            self.cursor = (index + 1) % count;
            self.settle(index, now_ms);
            return Some(length);
        }
        None
    }

    fn transmit_acks(&mut self, into: &mut [u8], now_ms: u64) -> Option<usize> {
        for index in 0..self.slots.len() {
            let Some(Some(slot)) = self.slots.get_mut(index) else {
                continue;
            };
            let Tcb::Open(conn) = &mut slot.tcb else {
                continue;
            };
            if let Some(length) = conn.poll_ack(into, now_ms) {
                self.stats.pure_acks_sent += 1;
                self.settle(index, now_ms);
                return Some(length);
            }
        }
        None
    }

    fn settle(&mut self, index: usize, now_ms: u64) {
        let finished = matches!(self.slots.get(index), Some(Some(Slot { tcb: Tcb::Open(conn), .. })) if conn.finished());
        if finished {
            self.end(index, CloseReason::Finished, now_ms);
        }
    }

    fn transmit_udp(&mut self, into: &mut [u8]) -> Option<usize> {
        let (local_port, remote, payload) = self.udp.next_outgoing()?;
        let local = self.local_for(remote.ip());
        let written = udp::write(
            into,
            (local, local_port),
            (remote.ip(), remote.port()),
            payload,
        );
        self.udp.pop_outgoing();
        written
    }

    fn transmit_echo(&mut self, into: &mut [u8], now_ms: u64) -> Option<usize> {
        let (destination, id, seq, token) = self.echoes.next_due(now_ms)?;
        let source = self.local_for(destination);
        icmp::write_echo(into, source, destination, id, seq, &token)
    }

    pub fn ping(&mut self, destination: IpAddr, now_nanos: u64) -> Result<EchoId, PingError> {
        let _ = now_nanos;
        let id = self.rng.next_u16();
        let mut token = [0u8; icmp::ECHO_PAYLOAD_BYTES];
        let (first, second) = token.split_at_mut(4);
        first.copy_from_slice(&self.rng.next_u32().to_be_bytes());
        second.copy_from_slice(&self.rng.next_u32().to_be_bytes());
        self.echoes.start(destination, id, token)
    }

    pub fn poll_echo(&mut self) -> Option<(EchoId, EchoOutcome)> {
        self.echoes.take_outcome()
    }

    pub fn udp_bind(&mut self) -> Result<UdpId, UdpError> {
        let count = u32::from(self.config.port_count);
        let start = u32::from(self.rng.next_u16()) % count;
        for step in 0..count {
            let Ok(port) =
                u16::try_from(u32::from(self.config.port_first) + (start + step) % count)
            else {
                continue;
            };
            let live = self
                .slots
                .iter()
                .flatten()
                .any(|slot| slot.tuple.local_port == port);
            if !live && !self.udp.port_taken(port) {
                return self.udp.bind(port);
            }
        }
        Err(UdpError::PortsExhausted)
    }

    pub fn udp_send(
        &mut self,
        id: UdpId,
        remote: SocketAddr,
        payload: &[u8],
    ) -> Result<(), UdpError> {
        let headers = ip::header_bytes(remote.ip()) + udp::UDP_HEADER_BYTES;
        if payload.len() + headers > usize::from(self.addresses.mtu) {
            return Err(UdpError::TooLarge);
        }
        self.udp.queue(id, remote, payload)
    }

    pub fn udp_recv(
        &mut self,
        id: UdpId,
        into: &mut [u8],
    ) -> Result<Option<(usize, SocketAddr)>, UdpError> {
        self.udp.take(id, into)
    }

    pub fn udp_close(&mut self, id: UdpId) -> Result<(), UdpError> {
        self.udp.close(id)
    }
}
