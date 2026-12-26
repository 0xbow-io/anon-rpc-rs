use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use super::netdir::{HopKind, HopSpec, NetDir};
use super::span::{Component, Scope};
use super::{Client, ConnId, IsolationKey, StreamId, Transport, Work};
use crate::circuit::{HopKey, Ntor3Request, hop_format};
use crate::congestion::CongestionControl;
use crate::congestion::negotiate;
use crate::congestion::params::{CircuitParams, NetParams as CcParams, PathKind};
use crate::congestion::vegas::Signals;
use crate::kind::Kind;
use crate::path::cbt::{Action, Timeouts};
use crate::path::manager::{GuardStatus, RequestId as GuardRequest};
use crate::path::relay::PortRange;
use crate::relay::{self, RelayCommand, RelayFormat};

pub(crate) const CIRCUITS_MAX: usize = 128;
pub(crate) const HOPS_MAX: usize = 4;
pub(crate) const EMPTY_EXTENSIONS: [u8; 1] = [0];
pub(crate) const DIRTY_MS_MAX: u64 = 600_000;
pub(crate) const STREAMS_PER_CIRCUIT_MAX: u32 = 256;
pub(crate) const LATE_CIRCUITS_MAX: usize = 16;
pub(crate) const CHANNEL_WAIT_MS_MAX: u64 = crate::path::cbt::FALLBACK_MS;
pub(crate) const LATE_PER_KEY_MAX: usize = 2;

const _: () = assert!(LATE_CIRCUITS_MAX < CIRCUITS_MAX);
const _: () = assert!(LATE_PER_KEY_MAX <= LATE_CIRCUITS_MAX);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct CircId(pub(crate) u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Purpose {
    Dir,
    Exit,
    HsDir,
    Intro,
    Rend,
}

const HOP_EVENTS: [&str; HOPS_MAX] = ["hop-1", "hop-2", "hop-3", "hop-4"];

pub(crate) struct Waiting {
    since_ms: u64,
}

pub(crate) struct Building {
    pub(crate) wire: u32,
    pub(crate) hops_done: u8,
    hop_started_ms: u64,
    started_ms: u64,
}

pub(crate) struct Built {
    pub(crate) wire: u32,
}

pub(crate) enum Phase {
    Waiting(Waiting),
    Building(Building),
    Built(Built),
}

impl Waiting {
    fn created(self, wire: u32, now_ms: u64) -> (Building, u64) {
        let next = Building {
            wire,
            hops_done: 0,
            hop_started_ms: now_ms,
            started_ms: now_ms,
        };
        (next, now_ms.saturating_sub(self.since_ms))
    }
}

impl Building {
    fn hop_done(self, now_ms: u64) -> (Self, u64, u64) {
        let delay_ms = now_ms.saturating_sub(self.hop_started_ms);
        let built_ms = now_ms.saturating_sub(self.started_ms);
        let next = Self {
            wire: self.wire,
            hops_done: self.hops_done + 1,
            hop_started_ms: now_ms,
            started_ms: self.started_ms,
        };
        (next, delay_ms, built_ms)
    }

    fn finish(self) -> Built {
        Built { wire: self.wire }
    }
}

pub(crate) struct Circ {
    pub(crate) conn: ConnId,
    pub(crate) purpose: Purpose,
    pub(crate) hops: Vec<HopSpec>,
    pub(crate) phase: Phase,
    pub(crate) guard: Option<GuardRequest>,
    pub(crate) launched_ms: u64,
    pub(crate) timeouts: Timeouts,
    pub(crate) params: CircuitParams,
    pub(crate) cc: Option<CongestionControl>,
    pub(crate) isolation: Option<IsolationKey>,
    pub(crate) exit_ports: Vec<PortRange>,
    pub(crate) dirty_since_ms: Option<u64>,
    pub(crate) streams: u32,
    pub(crate) last_served: Option<StreamId>,
    pub(crate) window_wait_since_ms: Option<u64>,
    pub(crate) joined: bool,
    pub(crate) onion: Option<[u8; 32]>,
    pub(crate) exit_stalled: bool,
    pub(crate) late: bool,
    pub(crate) spent: bool,
}

impl Circ {
    pub(crate) fn is_building(&self) -> bool {
        !self.is_built() && !self.late
    }

    /// When a circuit is spent: its first stream is then too old for it to take another, and it
    /// closes once its last stream ends. A spare that no key has taken has no such end.
    fn spent_at_ms(&self) -> Option<u64> {
        if !self.is_built() {
            return None;
        }
        let since_ms = match self.purpose {
            Purpose::Exit => {
                let kept_for_key_ms = self.isolation.map(|_| self.launched_ms);
                self.dirty_since_ms.or(kept_for_key_ms)
            }
            Purpose::Rend => self.dirty_since_ms.filter(|_| self.joined),
            _ => None,
        };
        since_ms.map(|since_ms| since_ms.saturating_add(DIRTY_MS_MAX))
    }

    fn due_ms(&self) -> Option<u64> {
        match &self.phase {
            Phase::Built(_) => self.spent_at_ms().filter(|_| !self.spent),
            Phase::Building(building) => {
                let after_ms = if self.late {
                    self.timeouts.abandon_ms
                } else {
                    self.timeouts.close_ms
                };
                Some(building.started_ms.saturating_add(after_ms))
            }
            Phase::Waiting(_) => Some(self.launched_ms.saturating_add(CHANNEL_WAIT_MS_MAX)),
        }
    }

    pub(crate) fn wire(&self) -> Option<u32> {
        match &self.phase {
            Phase::Waiting(_) => None,
            Phase::Building(building) => Some(building.wire),
            Phase::Built(built) => Some(built.wire),
        }
    }

    pub(crate) fn is_built(&self) -> bool {
        matches!(self.phase, Phase::Built(_))
    }

    pub(crate) fn format(&self, hop: usize) -> RelayFormat {
        self.hops.get(hop).map_or(RelayFormat::V0, |spec| {
            hop_format(&hop_key(spec.kind), &spec.message)
        })
    }

    pub(crate) fn last_hop(&self) -> usize {
        assert!(!self.hops.is_empty());
        self.hops.len() - 1 + usize::from(self.joined)
    }

    pub(crate) fn serves_onion(
        &self,
        identity: &[u8; 32],
        isolation: IsolationKey,
        now_ms: u64,
    ) -> bool {
        let fresh = self
            .dirty_since_ms
            .is_none_or(|since_ms| now_ms.saturating_sub(since_ms) < DIRTY_MS_MAX);
        self.purpose == Purpose::Rend
            && self.joined
            && self.onion.as_ref() == Some(identity)
            && self.isolation.is_none_or(|key| key == isolation)
            && fresh
            && self.streams < STREAMS_PER_CIRCUIT_MAX
    }

    pub(crate) fn allows_port(&self, port: u16) -> bool {
        self.exit_ports
            .iter()
            .any(|range| range.low <= port && port <= range.high)
    }

    pub(crate) fn takes(&self, isolation: IsolationKey, port: u16, now_ms: u64) -> bool {
        let fresh = self
            .dirty_since_ms
            .is_none_or(|since_ms| now_ms.saturating_sub(since_ms) < DIRTY_MS_MAX);
        self.purpose == Purpose::Exit
            && (self.isolation.is_none_or(|key| key == isolation)
                || sim_canary!("client-isolation-ignored"))
            && self.allows_port(port)
            && fresh
            && !self.exit_stalled
            && self.streams < STREAMS_PER_CIRCUIT_MAX
    }
}

pub(crate) struct Circs {
    map: BTreeMap<CircId, Circ>,
    by_wire: BTreeMap<(ConnId, u32), CircId>,
    next_id: u32,
}

impl Circs {
    pub(crate) fn new() -> Self {
        Self {
            map: BTreeMap::new(),
            by_wire: BTreeMap::new(),
            next_id: 1,
        }
    }

    pub(crate) fn get(&self, id: CircId) -> Option<&Circ> {
        self.map.get(&id)
    }

    pub(crate) fn get_mut(&mut self, id: CircId) -> Option<&mut Circ> {
        self.map.get_mut(&id)
    }

    pub(crate) fn data_max(&self, id: CircId, hop: usize, command: RelayCommand) -> usize {
        self.map
            .get(&id)
            .map_or(RelayFormat::V1, |circ| circ.format(hop))
            .data_max(command)
    }

    pub(crate) fn window_open(&mut self, id: CircId, now_ms: u64) -> bool {
        let Some(circ) = self.map.get_mut(&id) else {
            return false;
        };
        let open = circ.cc.as_ref().is_some_and(CongestionControl::can_send);
        if !open {
            circ.window_wait_since_ms.get_or_insert(now_ms);
        }
        open
    }

    pub(crate) fn by_wire(&self, conn: ConnId, wire: u32) -> Option<CircId> {
        self.by_wire.get(&(conn, wire)).copied()
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = (CircId, &Circ)> + '_ {
        self.map.iter().map(|(id, circ)| (*id, circ))
    }

    pub(crate) fn on_conn(&self, conn: ConnId) -> Vec<CircId> {
        self.map
            .iter()
            .filter(|(_, circ)| circ.conn == conn)
            .map(|(id, _)| *id)
            .collect()
    }

    fn is_full(&self) -> bool {
        self.map.len() >= CIRCUITS_MAX
    }

    /// Circuits that have an end, the first to be spent first.
    fn by_end(&self) -> Vec<CircId> {
        let ends = self.map.iter();
        let mut ends: Vec<(u64, CircId)> = ends
            .filter_map(|(id, circ)| Some((circ.spent_at_ms()?, *id)))
            .collect();
        ends.sort_unstable();
        ends.into_iter().map(|(_, id)| id).collect()
    }

    fn insert(&mut self, circ: Circ) -> Option<CircId> {
        if self.map.len() >= CIRCUITS_MAX {
            return None;
        }
        let id = CircId(self.next_id);
        self.next_id = self.next_id.wrapping_add(1).max(1);
        if self.map.contains_key(&id) {
            return None;
        }
        self.map.insert(id, circ);
        Some(id)
    }

    fn bind(&mut self, id: CircId, conn: ConnId, wire: u32) {
        assert!(self.by_wire.insert((conn, wire), id).is_none());
    }

    pub(crate) fn remove(&mut self, id: CircId) -> Option<Circ> {
        let circ = self.map.remove(&id)?;
        if let Some(wire) = circ.wire() {
            self.by_wire.remove(&(circ.conn, wire));
        }
        Some(circ)
    }

    pub(crate) fn next_deadline_ms(&self) -> Option<u64> {
        self.map.values().filter_map(Circ::due_ms).min()
    }
}

pub(crate) struct Launch {
    pub(crate) purpose: Purpose,
    pub(crate) hops: Vec<HopSpec>,
    pub(crate) guard: Option<GuardRequest>,
    pub(crate) params: CircuitParams,
    pub(crate) isolation: Option<IsolationKey>,
    pub(crate) exit_ports: Vec<PortRange>,
}

pub(crate) fn hop_key(kind: HopKind) -> HopKey {
    match kind {
        HopKind::Fast => HopKey::Fast,
        HopKind::Ntor(key) => HopKey::Ntor(key),
        HopKind::Ntor3(key) => HopKey::Ntor3(key),
    }
}

pub(crate) fn circuit_params(net_params: &[(&str, i32)], negotiate_cc: bool) -> CircuitParams {
    let cc = CcParams::from_pairs(net_params).unwrap_or(CcParams::DEFAULTS);
    let mut params = CircuitParams::new(&cc, PathKind::Exit);
    if !negotiate_cc {
        params.use_fixed_window();
    }
    params
}

pub(crate) fn request_hops(hops: &mut [HopSpec], net_params: &[(&str, i32)]) {
    let vegas = circuit_params(net_params, true).congestion_control();
    // Bound: a circuit has at most HOPS_MAX hops.
    for spec in hops.iter_mut() {
        spec.message = hop_request(vegas, spec).message().to_vec();
    }
}

fn hop_request(vegas: bool, spec: &HopSpec) -> Ntor3Request {
    if !(vegas && spec.flow_control && matches!(spec.kind, HopKind::Ntor3(_))) {
        return Ntor3Request::Plain;
    }
    if spec.cgo && !sim_canary!("client-never-requests-cgo") {
        Ntor3Request::Cgo
    } else {
        Ntor3Request::CongestionControl
    }
}

pub(crate) fn requested(spec: &HopSpec) -> Ntor3Request {
    match spec.kind {
        HopKind::Ntor3(_) => Ntor3Request::of(&spec.message).unwrap_or(Ntor3Request::Plain),
        HopKind::Fast | HopKind::Ntor(_) => Ntor3Request::Plain,
    }
}

impl<T: Transport> Client<T> {
    pub(crate) fn launch(&mut self, launch: Launch) -> Result<CircId, Kind> {
        assert!(!launch.hops.is_empty());
        assert!(launch.hops.len() <= HOPS_MAX);
        let first = launch.hops.first().ok_or(Kind::Internal)?;
        let conn = self.channel_to(first.ids, first.address)?;
        let length = u8::try_from(launch.hops.len()).unwrap_or(u8::MAX);
        let timeouts = self.cbt.timeouts(Action::BuildCircuit { length });
        let circ = Circ {
            conn,
            purpose: launch.purpose,
            hops: launch.hops,
            phase: Phase::Waiting(Waiting {
                since_ms: self.now.mono_ms,
            }),
            guard: launch.guard,
            launched_ms: self.now.mono_ms,
            timeouts,
            params: launch.params,
            cc: None,
            isolation: launch.isolation,
            exit_ports: launch.exit_ports,
            dirty_since_ms: None,
            streams: 0,
            last_served: None,
            window_wait_since_ms: None,
            joined: false,
            onion: None,
            exit_stalled: false,
            late: false,
            spent: false,
        };
        if self.circs.is_full() {
            self.retire_oldest_idle();
        }
        let id = self.circs.insert(circ).ok_or(Kind::TransientFailure)?;
        let channel = if self.chans.is_open(conn) {
            "open"
        } else {
            "waiting"
        };
        self.span_in(
            self.circ_isolation(id),
            Component::Circuit,
            "launch",
            0,
            channel,
        );
        if self.chans.is_open(conn) {
            self.create(id);
        }
        Ok(id)
    }

    pub(crate) fn start_waiting_circuits(&mut self, conn: ConnId) {
        for id in self.circs.on_conn(conn) {
            if matches!(
                self.circs.get(id).map(|circ| &circ.phase),
                Some(Phase::Waiting(_))
            ) {
                self.create(id);
            }
        }
    }

    fn create(&mut self, id: CircId) {
        let Some(circ) = self.circs.get(id) else {
            return;
        };
        let conn = circ.conn;
        let Some(first) = circ.hops.first() else {
            return;
        };
        let key = hop_key(first.kind);
        let message = first.message.clone();
        let created = self
            .chans
            .get_mut(conn)
            .and_then(super::chan::Chan::conn)
            .and_then(crate::conn::Conn::split)
            .map(|(mux, out)| mux.create(key, &message, &mut self.rng, out));
        let wire = match created {
            Some(Ok(Ok(wire))) => wire,
            Some(Ok(Err(error))) => return self.close_circuit(id, error.kind()),
            Some(Err(error)) => return self.close_circuit(id, error.kind()),
            None => return self.close_circuit(id, Kind::Internal),
        };
        let now_ms = self.now.mono_ms;
        let Some(circ) = self.circs.get_mut(id) else {
            return;
        };
        let phase = core::mem::replace(&mut circ.phase, Phase::Waiting(Waiting { since_ms: 0 }));
        let Phase::Waiting(waiting) = phase else {
            circ.phase = phase;
            return;
        };
        let (building, waited_ms) = waiting.created(wire, now_ms);
        circ.phase = Phase::Building(building);
        self.circs.bind(id, conn, wire);
        let isolation = self.circ_isolation(id);
        self.span_in(isolation, Component::Circuit, "channel-wait", waited_ms, "");
    }

    pub(crate) fn on_extended(&mut self, conn: ConnId, wire: u32, hop: usize, reply: &[u8]) {
        let Some(id) = self.circs.by_wire(conn, wire) else {
            return;
        };
        let pairs = self.boot.net.as_ref().map(NetDir::param_pairs);
        let mut scratch = circuit_params(pairs.as_deref().unwrap_or_default(), true);
        let now_ms = self.now.mono_ms;
        let Some(circ) = self.circs.get_mut(id) else {
            return;
        };
        let total = circ.hops.len();
        let is_last = hop + 1 == total;
        if is_last && circ.params.congestion_control() {
            let flow_control = circ.hops.get(hop).is_some_and(|spec| spec.flow_control);
            if flow_control && negotiate::accept_reply(&mut circ.params, reply).is_err() {
                return self.close_circuit(id, Kind::TorProtocolViolation);
            }
        }
        let middle_cc = circ
            .hops
            .get(hop)
            .is_some_and(|spec| requested(spec).congestion_control());
        if !is_last && middle_cc && negotiate::accept_reply(&mut scratch, reply).is_err() {
            return self.close_circuit(id, Kind::TorProtocolViolation);
        }
        let phase = core::mem::replace(&mut circ.phase, Phase::Waiting(Waiting { since_ms: 0 }));
        let Phase::Building(building) = phase else {
            circ.phase = phase;
            return self.close_circuit(id, Kind::TorProtocolViolation);
        };
        let (building, delay_ms, built_ms) = building.hop_done(now_ms);
        assert_eq!(usize::from(building.hops_done), hop + 1);
        let measured = circ.purpose == Purpose::Exit;
        if is_last {
            circ.phase = Phase::Built(building.finish());
            circ.cc = Some(CongestionControl::new(&circ.params));
        } else {
            circ.phase = Phase::Building(building);
        }
        if measured {
            let hop_u8 = u8::try_from(hop).unwrap_or(u8::MAX);
            let sample_ms = if sim_canary!("client-cbt-hop-time") {
                delay_ms
            } else {
                built_ms
            };
            self.cbt.note_hop_completed(hop_u8, sample_ms, is_last);
        }
        let event = HOP_EVENTS.get(hop).copied().unwrap_or("hop");
        let detail = if is_last && measured {
            alloc::format!("build {built_ms}")
        } else {
            alloc::string::String::new()
        };
        let isolation = self.circ_isolation(id);
        self.span_in(isolation, Component::Circuit, event, delay_ms, &detail);
        if is_last {
            self.on_built(id);
        } else {
            self.extend(id, hop + 1);
        }
    }

    fn extend(&mut self, id: CircId, next: usize) {
        let Some(circ) = self.circs.get(id) else {
            return;
        };
        let (conn, wire) = (circ.conn, circ.wire());
        let Some(spec) = circ.hops.get(next) else {
            return;
        };
        let specifiers = spec.specifiers();
        let key = hop_key(spec.kind);
        let message = spec.message.clone();
        let Some(wire) = wire else {
            return;
        };
        let rng = &mut self.rng;
        let result = self
            .chans
            .get_mut(conn)
            .and_then(super::chan::Chan::conn)
            .and_then(crate::conn::Conn::split)
            .and_then(|(mux, out)| {
                let tunnel = mux.tunnel(wire)?;
                Some(tunnel.circuit.extend(&specifiers, key, &message, rng, out))
            });
        match result {
            Some(Ok(())) => {}
            Some(Err(error)) => self.close_circuit(id, error.kind()),
            None => self.close_circuit(id, Kind::CircuitCollapse),
        }
    }

    fn on_built(&mut self, id: CircId) {
        let launched_ms = self
            .circs
            .get(id)
            .map_or(self.now.mono_ms, |circ| circ.launched_ms);
        let built_ms = self.now.mono_ms.saturating_sub(launched_ms);
        let late = self.circs.get(id).is_some_and(|circ| circ.late);
        let detail = if late { "late" } else { "" };
        let isolation = self.circ_isolation(id);
        self.span_in(isolation, Component::Circuit, "built", built_ms, detail);
        if let Some(request) = self.circs.get(id).and_then(|circ| circ.guard) {
            let now = self.now;
            let reported = self
                .guards
                .report(&mut self.rng, request, GuardStatus::Success, now);
            self.note_guard_report(reported);
            self.store_guards();
            self.store_cbt();
        }
        self.preemptive_built(id);
        self.serve_fetches();
        self.onion_circuit_built(id);
        self.serve_pending();
    }

    pub(crate) fn on_circuit_closed(
        &mut self,
        conn: ConnId,
        wire: u32,
        kind: Kind,
        destroy_reason: Option<u8>,
        hops: usize,
    ) {
        if let Some(id) = self.circs.by_wire(conn, wire) {
            let detail = match destroy_reason {
                Some(reason) => alloc::format!("{} destroy {reason} hops {hops}", kind.name()),
                None => alloc::format!("{} hops {hops}", kind.name()),
            };
            self.drop_circuit(id, kind, false, &detail);
        }
    }

    pub(crate) fn close_circuit(&mut self, id: CircId, kind: Kind) {
        self.drop_circuit(id, kind, true, kind.name());
    }

    #[cfg(feature = "sim")]
    pub(crate) fn close_unused_exits(&mut self) -> usize {
        let exits: Vec<(ConnId, u32)> = self
            .circs
            .iter()
            .filter(|(_, circ)| {
                circ.purpose == Purpose::Exit && circ.is_built() && circ.streams == 0
            })
            .filter_map(|(_, circ)| circ.wire().map(|wire| (circ.conn, wire)))
            .collect();
        for (conn, wire) in &exits {
            let split = self
                .chans
                .get_mut(*conn)
                .and_then(super::chan::Chan::conn)
                .and_then(crate::conn::Conn::split);
            if let Some(tunnel) = split.and_then(|(mux, out)| Some((mux.tunnel(*wire)?, out))) {
                tunnel.0.circuit.destroy(0, tunnel.1);
            }
        }
        exits.len()
    }

    pub(crate) fn circ_isolation(&self, id: CircId) -> Option<IsolationKey> {
        self.circs.get(id).and_then(|circ| circ.isolation)
    }

    pub(crate) fn retire_circuit(&mut self, id: CircId) {
        let Some(circ) = self.circs.remove(id) else {
            return;
        };
        self.span_in(circ.isolation, Component::Circuit, "retired", 0, "");
        let out = circ.wire().and_then(|wire| {
            let (mux, out) = self
                .chans
                .get_mut(circ.conn)
                .and_then(super::chan::Chan::conn)
                .and_then(crate::conn::Conn::split)?;
            Some((mux, out, wire))
        });
        if let Some((mux, out, wire)) = out {
            mux.close(wire, out);
        }
    }

    pub(crate) fn note_guard_report(&mut self, reported: Result<(), crate::rng::RetriesExhausted>) {
        if let Err(error) = reported {
            let kind = error.kind().name();
            self.span_scoped(Scope::Shared, Component::Circuit, "guard-report", 0, kind);
        }
    }

    fn drop_circuit(&mut self, id: CircId, kind: Kind, send_destroy: bool, detail: &str) {
        let Some(circ) = self.circs.remove(id) else {
            return;
        };
        self.span_in(circ.isolation, Component::Circuit, "closed", 0, detail);
        if send_destroy && let Some(wire) = circ.wire() {
            let out = self
                .chans
                .get_mut(circ.conn)
                .and_then(super::chan::Chan::conn)
                .and_then(crate::conn::Conn::split);
            if let Some((mux, out)) = out {
                mux.close(wire, out);
            }
        }
        if let Some(request) = circ.guard
            && !circ.is_built()
        {
            let status = match &circ.phase {
                Phase::Building(building) if building.hops_done > 0 => GuardStatus::Indeterminate,
                Phase::Building(_) if sim_canary!("client-create-failure-spares-guard") => {
                    GuardStatus::Indeterminate
                }
                _ => GuardStatus::Failure,
            };
            let now = self.now;
            let reported = self.guards.report(&mut self.rng, request, status, now);
            self.note_guard_report(reported);
            self.store_guards();
        }
        self.opens_lost(id, kind);
        self.defer(Work::CircuitLost(id, kind));
    }

    pub(crate) fn circuits_lost(&mut self, conn: ConnId, channel_kind: Kind, circuit_kind: Kind) {
        for id in self.circs.on_conn(conn) {
            let directory = self
                .circs
                .get(id)
                .is_some_and(|circ| circ.purpose == Purpose::Dir);
            let kind = if directory {
                channel_kind
            } else {
                circuit_kind
            };
            self.drop_circuit(id, kind, false, &alloc::format!("{} channel", kind.name()));
        }
    }

    pub(crate) fn expire_circuits(&mut self) {
        let now_ms = self.now.mono_ms;
        let expired: Vec<CircId> = self
            .circs
            .iter()
            .filter(|(_, circ)| circ.due_ms().is_some_and(|due_ms| due_ms <= now_ms))
            .filter(|_| !sim_canary!("client-circuit-never-times-out"))
            .map(|(id, _)| id)
            .collect();
        for id in expired {
            match self.circs.get_mut(id) {
                Some(circ) if circ.is_built() => {
                    circ.spent = true;
                    self.retire_if_spent(id);
                }
                _ => self.expire_circuit(id, now_ms),
            }
        }
    }

    pub(crate) fn retire_if_spent(&mut self, id: CircId) {
        let spent = self.circs.get(id).is_some_and(|circ| circ.spent);
        if spent && !self.carries_streams(id) && !sim_canary!("client-keeps-spent-circuits") {
            self.retire_circuit(id);
            self.close_empty_channels();
        }
    }

    fn retire_oldest_idle(&mut self) {
        if sim_canary!("client-full-table-refuses-opens") {
            return;
        }
        let ends = self.circs.by_end();
        let idle = ends
            .into_iter()
            .find(|id| !self.carries_streams(*id) && !self.open_waits_on(*id));
        if let Some(id) = idle {
            self.retire_circuit(id);
        }
    }

    fn expire_circuit(&mut self, id: CircId, now_ms: u64) {
        let Some(circ) = self.circs.get(id) else {
            return;
        };
        let Phase::Building(building) = &circ.phase else {
            return self.close_circuit(id, Kind::TorNetworkTimeout);
        };
        if circ.late {
            return self.close_circuit(id, Kind::TorNetworkTimeout);
        }
        let abandoned = now_ms >= building.started_ms.saturating_add(circ.timeouts.abandon_ms);
        let (hops_done, elapsed_ms) = (
            building.hops_done,
            now_ms.saturating_sub(building.started_ms),
        );
        let isolation = circ.isolation;
        let measured = circ.purpose == Purpose::Exit;
        if measured {
            let detail = alloc::format!("hops {hops_done}");
            self.span_in(isolation, Component::Circuit, "timeout", 0, &detail);
        }
        let reset = measured && self.cbt.note_circ_timeout(hops_done, elapsed_ms, None);
        if reset {
            self.span_scoped(Scope::Shared, Component::Circuit, "timeouts-reset", 0, "");
        }
        let late = self.circs.iter().filter(|(_, circ)| circ.late);
        let (total, same_key) = late.fold((0, 0), |(total, same), (_, circ)| {
            (total + 1, same + usize::from(circ.isolation == isolation))
        });
        let keep = !abandoned
            && measured
            && total < LATE_CIRCUITS_MAX
            && same_key < LATE_PER_KEY_MAX
            && !sim_canary!("client-late-circuit-dropped");
        if !keep {
            return self.close_circuit(id, Kind::TorNetworkTimeout);
        }
        if let Some(circ) = self.circs.get_mut(id) {
            circ.late = true;
        }
        self.opens_lost(id, Kind::TorNetworkTimeout);
        self.span_in(self.circ_isolation(id), Component::Circuit, "late", 0, "");
        self.serve_pending();
    }

    pub(crate) fn send_relay(
        &mut self,
        id: CircId,
        hop: usize,
        command: RelayCommand,
        stream_id: u16,
        data: &[u8],
    ) -> Result<crate::crypt::SendmeTag, Kind> {
        let circ = self.circs.get(id).ok_or(Kind::CircuitCollapse)?;
        let (conn, wire) = (circ.conn, circ.wire().ok_or(Kind::CircuitCollapse)?);
        let rng = &mut self.rng;
        self.chans
            .get_mut(conn)
            .and_then(super::chan::Chan::conn)
            .and_then(crate::conn::Conn::split)
            .and_then(|(mux, out)| {
                let tunnel = mux.tunnel(wire)?;
                Some(
                    tunnel
                        .circuit
                        .send(hop, command, stream_id, data, rng, out)
                        .map_err(|error| error.kind()),
                )
            })
            .unwrap_or(Err(Kind::CircuitCollapse))
    }

    pub(crate) fn on_relay(
        &mut self,
        conn: ConnId,
        wire: u32,
        hop: usize,
        command: u8,
        stream_id: u16,
        data: &[u8],
    ) {
        let Some(id) = self.circs.by_wire(conn, wire) else {
            return;
        };
        let command = RelayCommand::from_u8(command);
        if stream_id != 0 {
            return self.on_stream_relay(id, hop, command, stream_id, data);
        }
        if self.onion_relay(id, command, data) {
            return;
        }
        match command {
            Some(RelayCommand::Sendme) => self.on_circuit_sendme(id, data),
            Some(RelayCommand::Drop) => {}
            _ => self.close_circuit(id, Kind::TorProtocolViolation),
        }
    }

    fn on_circuit_sendme(&mut self, id: CircId, data: &[u8]) {
        let now_us = self.now_us();
        let Some(cc) = self.circs.get_mut(id).and_then(|circ| circ.cc.as_mut()) else {
            return self.close_circuit(id, Kind::TorProtocolViolation);
        };
        let signals = Signals {
            channel_blocked: false,
            channel_outbound_cells: 0,
        };
        if cc.sendme_received(data, signals, now_us).is_err() {
            return self.close_circuit(id, Kind::TorProtocolViolation);
        }
        self.trace_window_wait(id);
        self.pump_streams(id);
    }

    fn trace_window_wait(&mut self, id: CircId) {
        let now_ms = self.now.mono_ms;
        let Some(since_ms) = self
            .circs
            .get_mut(id)
            .and_then(|circ| circ.window_wait_since_ms.take())
        else {
            return;
        };
        let detail = self.circuit_detail(id);
        self.span_in(
            self.circ_isolation(id),
            Component::Circuit,
            "window-wait",
            now_ms.saturating_sub(since_ms),
            &detail,
        );
    }

    pub(crate) fn note_cell_received(
        &mut self,
        id: CircId,
        hop: usize,
        tag: &crate::crypt::SendmeTag,
    ) {
        let Some(circ) = self.circs.get_mut(id) else {
            return;
        };
        if hop != circ.last_hop() {
            return;
        }
        let Some(cc) = circ.cc.as_mut() else {
            return;
        };
        if cc.data_received() {
            let data = relay::sendme(tag);
            if let Err(kind) = self.send_relay(id, hop, RelayCommand::Sendme, 0, &data) {
                self.close_circuit(id, kind);
            }
        }
    }
}
