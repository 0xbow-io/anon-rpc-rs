use alloc::collections::{BTreeMap, VecDeque};
use alloc::vec::Vec;

use super::circ::{CircId, EMPTY_EXTENSIONS, Launch, Purpose, circuit_params, last_hop_message};
use super::span::Component;
use super::{Client, ConnId, IsolationKey, Output, RequestId, StreamId, Target, Transport};
use crate::congestion::bucket::Admission;
use crate::congestion::flow::StreamFlow;
use crate::kind::Kind;
use crate::path::build::{ExitRequest, PathError, exit_path};
use crate::path::guard::{GuardUsage, GuardUsageKind};
use crate::path::manager::PickError;
use crate::path::select::TargetPort;
use crate::relay::{self, RELAY_DATA_MAX, RelayCommand};
use crate::rng::RetriesExhausted;
use crate::stream::Kind as StreamKind;

pub(crate) const STREAMS_MAX: usize = 1_024;
pub(crate) const PENDING_MAX: usize = 256;
pub(crate) const OPEN_ATTEMPTS_MAX: u8 = 4;
pub(crate) const OPEN_TIMEOUT_MS: u64 = 60_000;
pub(crate) const GUARD_WAIT_MS: u64 = 1_000;
pub(crate) const OUTBOX_LEN_MAX: usize = 1 << 20;
pub(crate) const HOST_LEN_MAX: usize = 255;
pub(crate) const BEGIN_FLAGS: u32 = 1;
pub(crate) const CELLS_PER_PUMP_MAX: u32 = 4_096;

pub(crate) struct PendingOpen {
    pub(crate) request: RequestId,
    pub(crate) isolation: IsolationKey,
    pub(crate) target: Target,
    pub(crate) attempts: u8,
    pub(crate) worst: Option<Kind>,
    circ: Option<CircId>,
    pub(crate) deadline_ms: Option<u64>,
    pub(crate) requested_ms: u64,
    wake_ms: Option<u64>,
}

pub(crate) struct Connecting {
    pending: PendingOpen,
    early: Option<StreamFlow>,
}

pub(crate) struct Open {
    flow: StreamFlow,
    retry_at_ms: Option<u64>,
}

pub(crate) enum StreamPhase {
    Connecting(Connecting),
    Open(Open),
    Ended,
}

impl Connecting {
    fn connected(self, flow: StreamFlow) -> (Open, Option<RequestId>) {
        let announced = self.early.is_some();
        (
            Open {
                flow: self.early.unwrap_or(flow),
                retry_at_ms: None,
            },
            (!announced).then_some(self.pending.request),
        )
    }
}

impl StreamPhase {
    fn writable(&self) -> bool {
        match self {
            Self::Open(_) => true,
            Self::Connecting(connecting) => connecting.early.is_some(),
            Self::Ended => false,
        }
    }

    fn announced(&self) -> bool {
        matches!(self, Self::Connecting(Connecting { early: Some(_), .. }))
    }

    fn flow_mut(&mut self) -> Option<&mut StreamFlow> {
        match self {
            Self::Open(open) => Some(&mut open.flow),
            Self::Connecting(connecting) => connecting.early.as_mut(),
            Self::Ended => None,
        }
    }
}

pub(crate) struct AppStream {
    circ: CircId,
    stream_id: u16,
    hop: usize,
    phase: StreamPhase,
    outbox: VecDeque<u8>,
    shutdown: bool,
}

pub(crate) struct Streams {
    map: BTreeMap<StreamId, AppStream>,
    pending: VecDeque<PendingOpen>,
    next_id: u32,
    outbox_len_max: usize,
}

impl Streams {
    pub(crate) fn new() -> Self {
        Self {
            map: BTreeMap::new(),
            pending: VecDeque::new(),
            next_id: 1,
            outbox_len_max: OUTBOX_LEN_MAX,
        }
    }

    #[cfg(feature = "sim")]
    pub(crate) fn set_outbox_len_max(&mut self, outbox_len_max: usize) {
        assert!((1..=OUTBOX_LEN_MAX).contains(&outbox_len_max));
        self.outbox_len_max = outbox_len_max;
    }

    pub(crate) fn outbox_room(&self, id: StreamId) -> Option<usize> {
        let stream = self.map.get(&id)?;
        if !stream.phase.writable() || stream.shutdown {
            return None;
        }
        if sim_canary!("client-outbox-room-ignores-queue") {
            return Some(self.outbox_len_max);
        }
        Some(self.outbox_len_max.saturating_sub(stream.outbox.len()))
    }

    pub(crate) fn next_deadline_ms(&self) -> Option<u64> {
        let pending = self
            .pending
            .iter()
            .flat_map(|open| [open.deadline_ms, open.wake_ms])
            .flatten();
        let retries = self.map.values().filter_map(|stream| match &stream.phase {
            StreamPhase::Open(open) => open.retry_at_ms,
            StreamPhase::Connecting(connecting) => connecting.pending.deadline_ms,
            StreamPhase::Ended => None,
        });
        pending.chain(retries).min()
    }

    fn find(&self, circ: CircId, stream_id: u16) -> Option<StreamId> {
        self.map
            .iter()
            .find(|(_, stream)| stream.circ == circ && stream.stream_id == stream_id)
            .map(|(id, _)| *id)
    }

    fn on_circuit(&self, circ: CircId) -> Vec<StreamId> {
        self.map
            .iter()
            .filter(|(_, stream)| stream.circ == circ)
            .map(|(id, _)| *id)
            .collect()
    }
}

pub(crate) fn guard_pick_kind(error: PickError) -> Kind {
    match error {
        PickError::AllGuardsDown { .. } | PickError::TooManyPending => Kind::TransientFailure,
        PickError::NeedFallback => Kind::NoPath,
        PickError::RetriesExhausted => Kind::Internal,
    }
}

pub(crate) fn path_kind(error: PathError) -> Kind {
    match error {
        PathError::RetriesExhausted => Kind::Internal,
        _ => Kind::NoPath,
    }
}

pub(crate) fn is_onion(host: &str) -> bool {
    host.rsplit_once('.')
        .is_some_and(|(_, tld)| tld.eq_ignore_ascii_case("onion"))
}

fn worse(current: Option<Kind>, next: Kind) -> Kind {
    match current {
        Some(kind) if severity(kind) > severity(next) => kind,
        _ => next,
    }
}

fn severity(kind: Kind) -> u8 {
    match kind {
        Kind::TransientFailure => 10,
        Kind::TorNetworkTimeout => 30,
        Kind::NoPath | Kind::TorAccessFailed | Kind::CircuitRefused | Kind::CircuitCollapse => 40,
        Kind::TorProtocolViolation => 45,
        _ => 50,
    }
}

impl<T: Transport> Client<T> {
    pub(crate) fn open(&mut self, request: RequestId, isolation: IsolationKey, target: &Target) {
        if target.host.is_empty() || target.host.len() > HOST_LEN_MAX || target.port == 0 {
            return self.fail(Some(request), Kind::InvalidStreamTarget, "bad target");
        }
        if self.streams.pending.len() >= PENDING_MAX {
            return self.fail(Some(request), Kind::TransientFailure, "too many pending");
        }
        self.streams.pending.push_back(PendingOpen {
            request,
            isolation,
            target: target.clone(),
            attempts: 0,
            worst: None,
            circ: None,
            deadline_ms: None,
            requested_ms: self.now.mono_ms,
            wake_ms: None,
        });
        assert!(self.streams.pending.len() <= PENDING_MAX);
        self.bootstrap();
        self.serve_pending();
    }

    pub(crate) fn serve_pending(&mut self) {
        if !self.boot.is_usable() {
            return;
        }
        let count = self.streams.pending.len();
        for _ in 0..count {
            let Some(pending) = self.streams.pending.pop_front() else {
                return;
            };
            self.serve_one(pending);
        }
    }

    pub(crate) fn fail_pending(&mut self, kind: Kind) {
        let count = self.streams.pending.len();
        for _ in 0..count {
            let Some(pending) = self.streams.pending.pop_front() else {
                return;
            };
            self.fail(Some(pending.request), kind, "Tor could not bootstrap");
        }
    }

    pub(crate) fn hold_pending(&mut self, pending: PendingOpen) {
        assert!(self.streams.pending.len() < PENDING_MAX);
        self.streams.pending.push_back(pending);
    }

    pub(crate) fn onion_pending_failed(
        &mut self,
        identity: &[u8; 32],
        isolation: IsolationKey,
        kind: Kind,
    ) {
        for pending in &mut self.streams.pending {
            let same = crate::onion::address::OnionAddress::from_host(&pending.target.host)
                .is_ok_and(|address| address.identity == *identity);
            if same && pending.isolation == isolation {
                pending.worst = Some(worse(pending.worst, kind));
            }
        }
    }

    fn serve_one(&mut self, mut pending: PendingOpen) {
        if is_onion(&pending.target.host) {
            return self.onion_serve(pending);
        }
        let now_ms = self.now.mono_ms;
        let deadline_ms = *pending
            .deadline_ms
            .get_or_insert(now_ms.saturating_add(OPEN_TIMEOUT_MS));
        if deadline_ms <= now_ms {
            let kind = pending.worst.unwrap_or(Kind::TorNetworkTimeout);
            return self.fail(Some(pending.request), kind, "open timed out");
        }
        pending.wake_ms = None;
        let ready = self.circs.iter().find(|(_, circ)| {
            circ.is_built() && circ.takes(pending.isolation, pending.target.port, now_ms)
        });
        if let Some((circ, _)) = ready {
            return self.begin(pending, circ);
        }
        let building = pending
            .circ
            .is_some_and(|circ| self.circs.get(circ).is_some_and(|circ| !circ.is_built()));
        if !building {
            if pending.attempts >= OPEN_ATTEMPTS_MAX {
                let kind = pending.worst.unwrap_or(Kind::TransientFailure);
                return self.fail(Some(pending.request), kind, "no circuit");
            }
            match self.launch_exit(Some(pending.isolation), pending.target.port) {
                Ok(circ) => {
                    pending.attempts += 1;
                    pending.circ = Some(circ);
                }
                Err(Kind::NoPath)
                    if self.boot.md.remaining()
                        && !sim_canary!("client-no-path-while-fetching-fails") => {}
                Err(Kind::TransientFailure) if !sim_canary!("client-guards-down-fails-open") => {
                    pending.worst = Some(worse(pending.worst, Kind::TransientFailure));
                    pending.wake_ms = Some(now_ms.saturating_add(GUARD_WAIT_MS));
                }
                Err(kind) => {
                    return self.fail(Some(pending.request), kind, "cannot build a circuit");
                }
            }
        }
        self.streams.pending.push_back(pending);
    }

    pub(crate) fn launch_exit(
        &mut self,
        isolation: Option<IsolationKey>,
        port: u16,
    ) -> Result<CircId, Kind> {
        let now = self.now;
        let net = self.boot.net.as_ref().ok_or(Kind::BootstrapRequired)?;
        let guards = &mut self.guards;
        let rng = &mut self.rng;
        let chosen = net
            .with_directory(|dir| {
                guards
                    .update(rng, Some(dir), now)
                    .map_err(RetriesExhausted::kind)?;
                let usage = GuardUsage {
                    kind: GuardUsageKind::Data,
                    avoid: &[],
                };
                let pick = guards
                    .select_guard(rng, Some(dir), &usage, None, now)
                    .map_err(guard_pick_kind)?;
                let guard = dir.by_ids(&pick.ids).ok_or(Kind::NoPath)?;
                let ports = [TargetPort { ipv6: false, port }];
                let path =
                    exit_path(rng, dir, guard, ExitRequest::Ports(&ports)).map_err(path_kind)?;
                Ok::<_, Kind>((path, pick.request))
            })
            .map_err(|_| Kind::TorDirectoryError)??;
        let (path, request) = chosen;
        let params_pairs = net.param_pairs();
        let exit_spec = net.hop(path[2], None).ok_or(Kind::NoPath)?;
        let negotiate =
            exit_spec.flow_control && matches!(exit_spec.kind, super::netdir::HopKind::Ntor3(_));
        let params = circuit_params(&params_pairs, negotiate);
        let message = last_hop_message(&params, negotiate);
        let mut hops = Vec::new();
        for (position, &index) in path.iter().enumerate() {
            let message = if position == 2 {
                message.as_slice()
            } else {
                EMPTY_EXTENSIONS.as_slice()
            };
            hops.push(net.hop(index, Some(message)).ok_or(Kind::NoPath)?);
        }
        let exit_ports = net.exit_ranges(path[2]);
        self.store_guards();
        self.launch(Launch {
            purpose: Purpose::Exit,
            hops,
            guard: Some(request),
            params,
            isolation,
            exit_ports,
        })
    }

    pub(crate) fn begin(&mut self, pending: PendingOpen, circ: CircId) {
        let Some(hop) = self.circs.get(circ).map(super::circ::Circ::last_hop) else {
            return self.streams.pending.push_back(pending);
        };
        if self.streams.map.len() >= STREAMS_MAX {
            return self.fail(
                Some(pending.request),
                Kind::TransientFailure,
                "too many streams",
            );
        }
        let Some(stream_id) = self.open_stream_id(circ, StreamKind::Data, hop) else {
            return self.fail(
                Some(pending.request),
                Kind::TransientFailure,
                "no stream id",
            );
        };
        let host = if is_onion(&pending.target.host) {
            &[][..]
        } else {
            pending.target.host.as_bytes()
        };
        let begin = relay::begin(host, pending.target.port, BEGIN_FLAGS);
        if let Err(kind) = self.send_relay(circ, hop, RelayCommand::Begin, stream_id, &begin) {
            return self.close_circuit(circ, kind);
        }
        let now_ms = self.now.mono_ms;
        if let Some(circ) = self.circs.get_mut(circ) {
            circ.isolation = Some(pending.isolation);
            circ.streams += 1;
            circ.dirty_since_ms.get_or_insert(now_ms);
        }
        let id = StreamId(self.streams.next_id);
        self.streams.next_id = self.streams.next_id.wrapping_add(1).max(1);
        self.span(Component::Stream, "begin", "");
        let early = self.early_flow(circ, &pending);
        let request = early.is_some().then_some(pending.request);
        self.streams.map.insert(
            id,
            AppStream {
                circ,
                stream_id,
                hop,
                phase: StreamPhase::Connecting(Connecting { pending, early }),
                outbox: VecDeque::new(),
                shutdown: false,
            },
        );
        assert!(self.streams.map.len() <= STREAMS_MAX);
        if let Some(request) = request {
            self.emit(Output::Opened {
                request,
                stream: id,
            });
        }
    }

    fn early_flow(&self, circ: CircId, pending: &PendingOpen) -> Option<StreamFlow> {
        if is_onion(&pending.target.host) || sim_canary!("client-waits-for-connected") {
            return None;
        }
        let circ = self.circs.get(circ)?;
        Some(StreamFlow::new(
            circ.cc.as_ref()?,
            &circ.params,
            self.now_us(),
        ))
    }

    pub(crate) fn open_stream_id(
        &mut self,
        circ: CircId,
        kind: StreamKind,
        hop: usize,
    ) -> Option<u16> {
        let circ = self.circs.get(circ)?;
        let (conn, wire) = (circ.conn, circ.wire()?);
        let (mux, _) = self.chans.get_mut(conn)?.conn()?.split()?;
        mux.tunnel(wire)?.streams.open(kind, hop).ok()
    }

    fn tunnel_streams(&mut self, conn: ConnId, wire: u32) -> Option<&mut crate::stream::StreamMap> {
        let (mux, _) = self.chans.get_mut(conn)?.conn()?.split()?;
        Some(&mut mux.tunnel(wire)?.streams)
    }

    pub(crate) fn read_stream(&mut self, circ: CircId, stream_id: u16, out: &mut Vec<u8>) {
        let Some((conn, wire)) = self.circs.get(circ).and_then(|c| Some((c.conn, c.wire()?)))
        else {
            return;
        };
        if let Some(streams) = self.tunnel_streams(conn, wire) {
            streams.read(stream_id, out, usize::MAX);
        }
    }

    pub(crate) fn forget_stream(&mut self, circ: CircId, stream_id: u16) -> bool {
        let Some((conn, wire)) = self.circs.get(circ).and_then(|c| Some((c.conn, c.wire()?)))
        else {
            return false;
        };
        self.tunnel_streams(conn, wire)
            .is_some_and(|streams| streams.close(stream_id))
    }

    pub(crate) fn on_stream_connected(&mut self, conn: ConnId, wire: u32, stream_id: u16) {
        let Some(circ) = self.circs.by_wire(conn, wire) else {
            return;
        };
        if self.fetch_connected(circ, stream_id) {
            return;
        }
        let Some(id) = self.streams.find(circ, stream_id) else {
            return;
        };
        let now_us = self.now_us();
        let flow = self
            .circs
            .get(circ)
            .and_then(|circ| Some(StreamFlow::new(circ.cc.as_ref()?, &circ.params, now_us)));
        let Some(stream) = self.streams.map.get_mut(&id) else {
            return;
        };
        let phase = core::mem::replace(&mut stream.phase, StreamPhase::Ended);
        let (StreamPhase::Connecting(connecting), Some(flow)) = (phase, flow) else {
            return self.end_stream(id, Some(Kind::TorProtocolViolation));
        };
        let requested_ms = connecting.pending.requested_ms;
        let (open, request) = connecting.connected(flow);
        stream.phase = StreamPhase::Open(open);
        let open_ms = self.now.mono_ms.saturating_sub(requested_ms);
        self.span_elapsed(Component::Stream, "open", open_ms, "");
        if let Some(request) = request {
            self.emit(Output::Opened {
                request,
                stream: id,
            });
        }
        self.pump_stream(id);
    }

    pub(crate) fn on_stream_data(
        &mut self,
        conn: ConnId,
        wire: u32,
        stream_id: u16,
        hop: usize,
        tag: &crate::crypt::SendmeTag,
    ) {
        let Some(circ) = self.circs.by_wire(conn, wire) else {
            return;
        };
        self.note_cell_received(circ, hop, tag);
        if self.fetch_data(circ, stream_id) {
            return;
        }
        let Some(id) = self.streams.find(circ, stream_id) else {
            return;
        };
        let tail =
            matches!(self.outputs.back(), Some(Output::Data { stream, .. }) if *stream == id);
        let mut bytes = match self.outputs.back_mut() {
            Some(Output::Data { bytes, .. }) if tail => core::mem::take(bytes),
            _ => Vec::new(),
        };
        let kept = bytes.len();
        self.read_stream(circ, stream_id, &mut bytes);
        let sendme = match self
            .streams
            .map
            .get_mut(&id)
            .map(|stream| &mut stream.phase)
        {
            Some(phase) => phase.flow_mut().is_some_and(StreamFlow::data_received),
            None => false,
        };
        let failed = if sendme {
            self.send_relay(circ, hop, RelayCommand::Sendme, stream_id, &[])
                .err()
        } else {
            None
        };
        if failed.is_some() {
            bytes.truncate(kept);
        }
        self.put_data(id, tail, bytes);
        if let Some(kind) = failed {
            self.close_circuit(circ, kind);
        }
    }

    fn put_data(&mut self, id: StreamId, tail: bool, bytes: Vec<u8>) {
        if tail {
            if let Some(Output::Data { bytes: slot, .. }) = self.outputs.back_mut() {
                *slot = bytes;
            }
        } else if !bytes.is_empty() {
            self.emit(Output::Data { stream: id, bytes });
        }
    }

    pub(crate) fn on_stream_ended(
        &mut self,
        conn: ConnId,
        wire: u32,
        stream_id: u16,
        reason: u8,
        kind: Kind,
    ) {
        let Some(circ) = self.circs.by_wire(conn, wire) else {
            return;
        };
        if self.fetch_ended(circ, stream_id, reason) {
            return;
        }
        let Some(id) = self.streams.find(circ, stream_id) else {
            return;
        };
        self.forget_stream(circ, stream_id);
        let phase = self
            .streams
            .map
            .get_mut(&id)
            .map(|stream| core::mem::replace(&mut stream.phase, StreamPhase::Ended));
        match phase {
            Some(StreamPhase::Connecting(Connecting { early: Some(_), .. })) => {
                self.emit(Output::Ended {
                    stream: id,
                    kind: Some(kind),
                });
            }
            Some(StreamPhase::Connecting(connecting)) => {
                self.streams.map.remove(&id);
                self.fail(
                    Some(connecting.pending.request),
                    kind,
                    "the exit refused the stream",
                );
            }
            Some(StreamPhase::Open(_)) => {
                let kind = (reason != relay::END_REASON_DONE).then_some(kind);
                self.emit(Output::Ended { stream: id, kind });
            }
            Some(StreamPhase::Ended) | None => {}
        }
    }

    pub(crate) fn on_stream_relay(
        &mut self,
        circ: CircId,
        _hop: usize,
        command: Option<RelayCommand>,
        stream_id: u16,
        data: &[u8],
    ) {
        let Some(id) = self.streams.find(circ, stream_id) else {
            if command == Some(RelayCommand::Sendme) && self.fetches.owns(circ, stream_id) {
                return;
            }
            return self.close_circuit(circ, Kind::TorProtocolViolation);
        };
        let Some(StreamPhase::Open(open)) = self
            .streams
            .map
            .get_mut(&id)
            .map(|stream| &mut stream.phase)
        else {
            return self.close_circuit(circ, Kind::TorProtocolViolation);
        };
        let result = match command {
            Some(RelayCommand::Sendme) => open.flow.sendme_received(data),
            Some(RelayCommand::Xon) => open.flow.xon_received(data),
            Some(RelayCommand::Xoff) => open.flow.xoff_received(data),
            _ => return self.close_circuit(circ, Kind::TorProtocolViolation),
        };
        if result.is_err() {
            return self.close_circuit(circ, Kind::TorProtocolViolation);
        }
        self.pump_stream(id);
    }

    pub(crate) fn streams_lost(&mut self, circ: CircId, kind: Kind) {
        for id in self.streams.on_circuit(circ) {
            let Some(stream) = self.streams.map.remove(&id) else {
                continue;
            };
            match stream.phase {
                StreamPhase::Connecting(Connecting {
                    early: None,
                    pending,
                }) => {
                    let mut pending = pending;
                    pending.worst = Some(worse(pending.worst, kind));
                    pending.circ = None;
                    self.streams.pending.push_back(pending);
                }
                StreamPhase::Open(_) | StreamPhase::Connecting(_) => {
                    self.emit(Output::Ended {
                        stream: id,
                        kind: Some(kind),
                    });
                    self.streams.map.insert(
                        id,
                        AppStream {
                            phase: StreamPhase::Ended,
                            ..stream
                        },
                    );
                }
                StreamPhase::Ended => {
                    self.streams.map.insert(id, stream);
                }
            }
        }
        for pending in &mut self.streams.pending {
            if pending.circ == Some(circ) {
                pending.circ = None;
                pending.worst = Some(worse(pending.worst, kind));
            }
        }
    }

    pub(crate) fn expire_streams(&mut self) {
        let now_ms = self.now.mono_ms;
        let mut expired = Vec::new();
        let mut due = Vec::new();
        for (id, stream) in &self.streams.map {
            match &stream.phase {
                StreamPhase::Connecting(connecting)
                    if connecting
                        .pending
                        .deadline_ms
                        .is_some_and(|at| at <= now_ms) =>
                {
                    expired.push(*id);
                }
                StreamPhase::Open(open) if open.retry_at_ms.is_some_and(|at| at <= now_ms) => {
                    due.push(*id);
                }
                _ => {}
            }
        }
        for id in expired {
            let Some(stream) = self.streams.map.remove(&id) else {
                continue;
            };
            self.send_end(stream.circ, stream.hop, stream.stream_id);
            if let StreamPhase::Connecting(connecting) = stream.phase {
                let kind = connecting.pending.worst.unwrap_or(Kind::TorNetworkTimeout);
                if connecting.early.is_some() {
                    self.emit(Output::Ended {
                        stream: id,
                        kind: Some(kind),
                    });
                    self.streams.map.insert(
                        id,
                        AppStream {
                            phase: StreamPhase::Ended,
                            ..stream
                        },
                    );
                    continue;
                }
                self.fail(
                    Some(connecting.pending.request),
                    kind,
                    "the exit did not answer",
                );
            }
        }
        for id in due {
            self.pump_stream(id);
        }
    }

    pub(crate) fn write(&mut self, id: StreamId, bytes: &[u8]) {
        let Some(stream) = self.streams.map.get_mut(&id) else {
            return;
        };
        if !stream.phase.writable() || stream.shutdown {
            return self.emit(Output::Ended {
                stream: id,
                kind: Some(Kind::BadApiUsage),
            });
        }
        if stream.outbox.len() + bytes.len() > self.streams.outbox_len_max {
            return self.end_stream(id, Some(Kind::BadApiUsage));
        }
        stream.outbox.extend(bytes);
        self.pump_stream(id);
    }

    pub(crate) fn shutdown(&mut self, id: StreamId) {
        if let Some(stream) = self.streams.map.get_mut(&id) {
            stream.shutdown = true;
        }
        self.pump_stream(id);
    }

    pub(crate) fn release(&mut self, id: StreamId) {
        let Some(stream) = self.streams.map.remove(&id) else {
            return;
        };
        if matches!(stream.phase, StreamPhase::Open(_)) || stream.phase.announced() {
            self.send_end(stream.circ, stream.hop, stream.stream_id);
        }
    }

    fn send_end(&mut self, circ: CircId, hop: usize, stream_id: u16) {
        if self.forget_stream(circ, stream_id)
            && let Err(kind) = self.send_relay(
                circ,
                hop,
                RelayCommand::End,
                stream_id,
                &[relay::END_REASON_DONE],
            )
        {
            self.close_circuit(circ, kind);
        }
    }

    fn end_stream(&mut self, id: StreamId, kind: Option<Kind>) {
        let Some(stream) = self.streams.map.get_mut(&id) else {
            return;
        };
        let was_open = matches!(stream.phase, StreamPhase::Open(_)) || stream.phase.announced();
        stream.phase = StreamPhase::Ended;
        let (circ, hop, stream_id) = (stream.circ, stream.hop, stream.stream_id);
        if was_open {
            self.send_end(circ, hop, stream_id);
        }
        self.emit(Output::Ended { stream: id, kind });
    }

    pub(crate) fn pump_streams(&mut self, circ: CircId) {
        for id in self.streams.on_circuit(circ) {
            self.pump_stream(id);
        }
    }

    pub(crate) fn pump_stream(&mut self, id: StreamId) {
        for _ in 0..CELLS_PER_PUMP_MAX {
            match self.pump_cell(id) {
                Ok(true) => {}
                Ok(false) => break,
                Err(kind) => return self.end_stream(id, Some(kind)),
            }
        }
        let Some(stream) = self.streams.map.get(&id) else {
            return;
        };
        if stream.shutdown
            && stream.outbox.is_empty()
            && matches!(stream.phase, StreamPhase::Open(_))
        {
            self.end_stream(id, None);
        }
    }

    fn pump_cell(&mut self, id: StreamId) -> Result<bool, Kind> {
        let now_us = self.now_us();
        let Some(stream) = self.streams.map.get_mut(&id) else {
            return Ok(false);
        };
        let phase = &mut stream.phase;
        let Some(flow) = phase.flow_mut() else {
            return Ok(false);
        };
        if stream.outbox.is_empty() || !flow.can_send_data() {
            return Ok(false);
        }
        let circ_ok = self
            .circs
            .get(stream.circ)
            .and_then(|circ| circ.cc.as_ref())
            .is_some_and(crate::congestion::CongestionControl::can_send);
        if !circ_ok {
            return Ok(false);
        }
        let wanted = u64::try_from(stream.outbox.len().min(RELAY_DATA_MAX)).unwrap_or(0);
        let granted = match flow.admit(now_us, wanted) {
            Admission::Bytes(bytes) => bytes,
            Admission::RetryAtUs(at_us) => {
                if let StreamPhase::Open(open) = phase {
                    open.retry_at_ms = Some(at_us / 1_000 + 1);
                }
                return Ok(false);
            }
            Admission::Blocked => return Ok(false),
        };
        if let StreamPhase::Open(open) = phase {
            open.retry_at_ms = None;
        }
        let take = usize::try_from(granted)
            .unwrap_or(0)
            .min(RELAY_DATA_MAX)
            .min(stream.outbox.len());
        if take == 0 {
            return Ok(false);
        }
        let mut cell = [0u8; RELAY_DATA_MAX];
        let chunk = cell.get_mut(..take).ok_or(Kind::Internal)?;
        let (front, back) = stream.outbox.as_slices();
        let from_front = front.len().min(take);
        let (into_front, into_back) = chunk.split_at_mut(from_front);
        into_front.copy_from_slice(front.get(..from_front).ok_or(Kind::Internal)?);
        into_back.copy_from_slice(back.get(..take - from_front).ok_or(Kind::Internal)?);
        stream.outbox.drain(..take);
        crate::wire::release_deque(&mut stream.outbox);
        let chunk = &*chunk;
        let len = u16::try_from(take).unwrap_or(0);
        stream
            .phase
            .flow_mut()
            .ok_or(Kind::Internal)?
            .data_sent(len)
            .map_err(|_| Kind::Internal)?;
        let (circ, hop, stream_id) = (stream.circ, stream.hop, stream.stream_id);
        let tag = self.send_relay(circ, hop, RelayCommand::Data, stream_id, chunk)?;
        if let Some(cc) = self.circs.get_mut(circ).and_then(|circ| circ.cc.as_mut()) {
            cc.data_sent(&tag, now_us).map_err(|_| Kind::Internal)?;
        }
        Ok(true)
    }
}
