use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::net::SocketAddr;

use super::pad::Padding;
use super::span::Component;
use super::{Client, ConnId, Output, Transport};
use crate::channel::{Clock, Skew, Target};
use crate::conn::{Conn, ConnError, Tls};
use crate::kind::Kind;
use crate::link::NetAddress;
use crate::mux::Note;
use crate::path::relay::RelayIds;

pub(crate) const CHANNELS_MAX: usize = 32;
pub(crate) const NOTES_PER_INPUT_MAX: usize = 8_192;
pub(crate) const CONN_ID_ATTEMPTS: u32 = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ChanError {
    TooMany,
    IdsExhausted,
}

pub(crate) struct Connecting {
    target: Target,
    address: SocketAddr,
}

impl Connecting {
    fn connected<S: Tls>(self, tls: S) -> Conn<S> {
        Conn::new(tls, self.target)
    }
}

pub(crate) enum Phase<S: Tls> {
    Connecting(Connecting),
    Linked(Box<Conn<S>>),
}

pub(crate) struct Chan<S: Tls> {
    pub(crate) relay: RelayIds,
    pub(crate) phase: Phase<S>,
    pub(crate) open: bool,
    pub(crate) padding: Padding,
}

impl<S: Tls> Chan<S> {
    pub(crate) fn conn(&mut self) -> Option<&mut Conn<S>> {
        match &mut self.phase {
            Phase::Linked(conn) => Some(conn.as_mut()),
            Phase::Connecting(_) => None,
        }
    }
}

pub(crate) struct Chans<S: Tls> {
    map: BTreeMap<ConnId, Chan<S>>,
    next_id: u32,
}

impl<S: Tls> Chans<S> {
    pub(crate) fn new() -> Self {
        Self {
            map: BTreeMap::new(),
            next_id: 1,
        }
    }

    pub(crate) fn get_mut(&mut self, conn: ConnId) -> Option<&mut Chan<S>> {
        self.map.get_mut(&conn)
    }

    pub(crate) fn open_ids(&self) -> Vec<ConnId> {
        self.map
            .iter()
            .filter(|(_, chan)| chan.open)
            .map(|(id, _)| *id)
            .collect()
    }

    pub(crate) fn open_relays(&self) -> impl Iterator<Item = &RelayIds> {
        self.map
            .values()
            .filter(|chan| chan.open)
            .map(|chan| &chan.relay)
    }

    pub(crate) fn paddings(&self) -> impl Iterator<Item = Padding> + '_ {
        self.map.values().map(|chan| chan.padding)
    }

    pub(crate) fn is_open(&self, conn: ConnId) -> bool {
        self.map.get(&conn).is_some_and(|chan| chan.open)
    }

    pub(crate) fn find(&self, relay: &RelayIds) -> Option<ConnId> {
        self.map
            .iter()
            .find(|(_, chan)| chan.relay.rsa == relay.rsa && chan.relay.ed25519 == relay.ed25519)
            .map(|(id, _)| *id)
    }

    fn insert(&mut self, relay: RelayIds, address: SocketAddr) -> Result<ConnId, ChanError> {
        if self.map.len() >= CHANNELS_MAX {
            return Err(ChanError::TooMany);
        }
        for _ in 0..CONN_ID_ATTEMPTS {
            let id = ConnId(self.next_id);
            self.next_id = self.next_id.wrapping_add(1).max(1);
            if self.map.contains_key(&id) {
                continue;
            }
            let target = Target {
                ed_id: Some(relay.ed25519),
                rsa_id: Some(relay.rsa),
                address: match address {
                    SocketAddr::V4(v4) => NetAddress::V4(v4.ip().octets()),
                    SocketAddr::V6(v6) => NetAddress::V6(v6.ip().octets()),
                },
            };
            let chan = Chan {
                relay,
                phase: Phase::Connecting(Connecting { target, address }),
                open: false,
                padding: Padding::Unused,
            };
            self.map.insert(id, chan);
            assert!(self.map.len() <= CHANNELS_MAX);
            return Ok(id);
        }
        Err(ChanError::IdsExhausted)
    }

    fn restore(&mut self, conn: ConnId, chan: Chan<S>) {
        assert!(self.map.len() < CHANNELS_MAX);
        assert!(self.map.insert(conn, chan).is_none());
    }

    pub(crate) fn remove(&mut self, conn: ConnId) -> Option<Chan<S>> {
        self.map.remove(&conn)
    }

    pub(crate) fn ids(&self) -> ([ConnId; CHANNELS_MAX], usize) {
        let mut ids = [ConnId(0); CHANNELS_MAX];
        let mut len = 0;
        for (slot, id) in ids.iter_mut().zip(self.map.keys()) {
            *slot = *id;
            len += 1;
        }
        (ids, len)
    }
}

impl<T: Transport> Client<T> {
    pub(crate) fn clock(&self) -> Clock {
        Clock {
            monotonic_ms: self.now.mono_ms,
            wall_ms: self.now.wall_s.saturating_mul(1_000),
        }
    }

    pub(crate) fn channel_to(
        &mut self,
        relay: RelayIds,
        address: SocketAddr,
    ) -> Result<ConnId, Kind> {
        if let Some(conn) = self.chans.find(&relay) {
            return Ok(conn);
        }
        let conn = self
            .chans
            .insert(relay, address)
            .map_err(|_| Kind::TransientFailure)?;
        self.span(Component::Channel, "connect", "");
        self.emit(Output::Connect { conn, address });
        Ok(conn)
    }

    pub(crate) fn on_connected(&mut self, conn: ConnId) {
        let wall_s = self.now.wall_s;
        let Some(chan) = self.chans.get_mut(conn) else {
            return;
        };
        let Phase::Connecting(connecting) = &chan.phase else {
            return;
        };
        let address = connecting.address;
        let Ok(tls) = self.transport.start(address, &mut self.rng, wall_s) else {
            self.chan_failed(conn, Kind::Internal);
            return;
        };
        let Some(chan) = self.chans.remove(conn) else {
            return;
        };
        let phase = match chan.phase {
            Phase::Connecting(connecting) => Phase::Linked(Box::new(connecting.connected(tls))),
            linked @ Phase::Linked(_) => linked,
        };
        self.chans.restore(
            conn,
            Chan {
                relay: chan.relay,
                phase,
                open: chan.open,
                padding: chan.padding,
            },
        );
        self.span(Component::Channel, "tcp-open", "");
        self.on_received(conn, &[]);
    }

    pub(crate) fn on_conn_lost(&mut self, conn: ConnId) {
        let kind = self
            .chans
            .get_mut(conn)
            .and_then(|chan| chan.conn().and_then(|link| link.failed()))
            .map_or(Kind::TorAccessFailed, ConnError::kind);
        self.chan_failed(conn, kind);
    }

    pub(crate) fn close_idle_channels(&mut self) {
        if sim_canary!("client-keeps-idle-channels") {
            return;
        }
        let idle: Vec<super::circ::CircId> = self
            .circs
            .iter()
            .filter(|(id, circ)| {
                circ.purpose == super::circ::Purpose::Dir
                    && circ.is_built()
                    && circ.streams == 0
                    && !self.fetches.uses(*id)
            })
            .map(|(id, _)| id)
            .collect();
        for id in idle {
            self.retire_circuit(id);
        }
        self.close_empty_channels();
    }

    pub(crate) fn close_empty_channels(&mut self) {
        for conn in self.chans.open_ids() {
            if self.circs.on_conn(conn).is_empty() && self.chans.remove(conn).is_some() {
                self.span(Component::Channel, "closed", "idle");
                self.emit(Output::Close { conn });
            }
        }
    }

    pub(crate) fn chan_failed(&mut self, conn: ConnId, kind: Kind) {
        let Some(chan) = self.chans.remove(conn) else {
            return;
        };
        self.span(Component::Channel, "failed", kind.name());
        self.emit(Output::Close { conn });
        self.boot_note_channel(chan.open, kind, chan.relay.rsa);
        let collapsed = chan.open
            && kind == Kind::TorAccessFailed
            && !sim_canary!("client-lost-channel-reads-unreached");
        let circuit_kind = if collapsed {
            Kind::CircuitCollapse
        } else {
            kind
        };
        self.circuits_lost(conn, kind, circuit_kind);
    }

    pub(crate) fn on_received(&mut self, conn: ConnId, bytes: &[u8]) {
        let clock = self.clock();
        let Some(chan) = self.chans.get_mut(conn) else {
            return;
        };
        let was_open = chan.open;
        let Some(link) = chan.conn() else {
            return;
        };
        if let Err(error) = link.receive(bytes, clock) {
            self.chan_failed(conn, error.kind());
            return;
        }
        let skew = link.opened().map(|opened| opened.skew);
        if let (false, Some(skew)) = (was_open, skew) {
            if let Some(chan) = self.chans.get_mut(conn) {
                chan.open = true;
            }
            self.on_chan_open(conn, skew);
        }
        self.drain_notes(conn);
    }

    fn on_chan_open(&mut self, conn: ConnId, skew: Skew) {
        self.span(Component::Channel, "open", "");
        self.boot_note_skew(skew);
        self.start_waiting_circuits(conn);
    }

    fn drain_notes(&mut self, conn: ConnId) {
        for _ in 0..NOTES_PER_INPUT_MAX {
            let Some(link) = self.chans.get_mut(conn).and_then(Chan::conn) else {
                return;
            };
            match link.next_note() {
                Ok(Some(note)) => self.on_note(conn, note),
                Ok(None) => return,
                Err(error) => {
                    self.chan_failed(conn, error.kind());
                    return;
                }
            }
        }
    }

    fn on_note(&mut self, conn: ConnId, note: Note) {
        match note {
            Note::Extended {
                circ_id,
                hop,
                server_message,
            } => self.on_extended(conn, circ_id, hop, &server_message),
            Note::Closed {
                circ_id,
                hops,
                cause,
            } => self.on_circuit_closed(
                conn,
                circ_id,
                cause.kind(hops),
                cause.destroy_reason(),
                hops,
            ),
            Note::Connected {
                circ_id, stream_id, ..
            } => self.on_stream_connected(conn, circ_id, stream_id),
            Note::Data {
                circ_id,
                stream_id,
                hop,
                tag,
                ..
            } => self.on_stream_data(conn, circ_id, stream_id, hop, &tag),
            Note::HalfClosedData { circ_id, hop, tag } => {
                if let Some(circ) = self.circs.by_wire(conn, circ_id) {
                    self.note_cell_received(circ, hop, &tag);
                }
            }
            Note::Ended {
                circ_id,
                stream_id,
                reason,
                kind,
            } => self.on_stream_ended(conn, circ_id, stream_id, reason, kind),
            Note::Relay {
                circ_id,
                hop,
                command,
                stream_id,
                data,
                ..
            } => self.on_relay(conn, circ_id, hop, command, stream_id, &data),
            Note::Resolved { .. } => {}
        }
    }

    pub(crate) fn flush_conn(&mut self, conn: ConnId) {
        let Some(link) = self.chans.get_mut(conn).and_then(Chan::conn) else {
            return;
        };
        let mut bytes = Vec::new();
        if let Err(error) = link.flush(&mut bytes) {
            self.chan_failed(conn, error.kind());
            return;
        }
        if bytes.is_empty() {
            return;
        }
        self.emit(Output::Send { conn, bytes });
        self.padding_note_sent(conn);
    }

    pub(crate) fn flush_all(&mut self) {
        let (ids, len) = self.chans.ids();
        for &conn in ids.iter().take(len) {
            self.flush_conn(conn);
        }
    }
}
