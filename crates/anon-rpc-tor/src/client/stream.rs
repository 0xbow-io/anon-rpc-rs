use alloc::collections::{BTreeMap, VecDeque};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::num::NonZeroU32;

use super::circ::{
    Circ, CircId, Launch, Purpose, STREAMS_PER_CIRCUIT_MAX, circuit_params, request_hops,
};
use super::paced::{Paced, Signals};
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
pub(crate) const PENDING_MAX: usize = STREAMS_MAX;
pub(crate) const OPEN_ATTEMPTS_MAX: u8 = 16;
pub(crate) const RELAUNCH_WAIT_MS: u64 = 1_000;
pub(crate) const RELAUNCH_JITTER_MS: u64 = 2 * RELAUNCH_WAIT_MS;
pub(crate) const OPEN_TIMEOUT_MS: u64 = 60_000;
pub(crate) const CONNECT_TIMEOUT_MS: u64 = 10_000;
pub(crate) const STREAM_ATTEMPTS_MAX: u64 = OPEN_TIMEOUT_MS / CONNECT_TIMEOUT_MS;
pub(crate) const GUARD_WAIT_MS: u64 = 1_000;
pub(crate) const OUTBOX_LEN_MAX: usize = 1 << 20;
pub(crate) const BEGIN_FLAGS: u32 = 1;
pub(crate) const CELLS_PER_PUMP_MAX: u32 = 4_096;
pub(crate) const TURNS_PER_PUMP_MAX: u32 = CELLS_PER_PUMP_MAX;

const _: () = assert!(PENDING_MAX <= STREAMS_MAX);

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
    retry_at_ms: Option<u64>,
    begins: u8,
    resume: Option<NonZeroU32>,
}

impl PendingOpen {
    fn resumed(&self) -> Option<StreamId> {
        self.resume.map(|id| StreamId(id.get()))
    }
}

pub(crate) struct Connecting {
    pending: PendingOpen,
    early: Option<StreamFlow>,
    sent: u32,
}

pub(crate) struct Open {
    flow: StreamFlow,
    retry_at_ms: Option<u64>,
}

pub(crate) enum StreamPhase {
    Connecting(Connecting),
    Detached,
    Open(Open),
    Ended,
}

impl Connecting {
    fn connected(self, flow: StreamFlow) -> (Open, Option<RequestId>, usize) {
        let announced = self.early.is_some();
        (
            Open {
                flow: self.early.unwrap_or(flow),
                retry_at_ms: None,
            },
            (!announced).then_some(self.pending.request),
            usize::try_from(self.sent).unwrap_or(usize::MAX),
        )
    }
}

impl StreamPhase {
    fn writable(&self) -> bool {
        match self {
            Self::Open(_) | Self::Detached => true,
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
            Self::Detached | Self::Ended => None,
        }
    }

    fn sending(&mut self) -> Option<(&mut StreamFlow, usize)> {
        match self {
            Self::Open(open) => Some((&mut open.flow, 0)),
            Self::Connecting(connecting) => {
                let sent = usize::try_from(connecting.sent).ok()?;
                Some((connecting.early.as_mut()?, sent))
            }
            Self::Detached | Self::Ended => None,
        }
    }
}

pub(crate) struct AppStream {
    circ: CircId,
    stream_id: u16,
    hop: u8,
    phase: StreamPhase,
    outbox: VecDeque<u8>,
    shutdown: bool,
    paced: Option<Paced>,
}

impl AppStream {
    fn attached_to(&self, circ: CircId) -> bool {
        self.circ == circ && !matches!(self.phase, StreamPhase::Detached)
    }

    fn on_cell(&mut self, len: usize) -> Option<Signals> {
        let Some(flow) = self.phase.flow_mut() else {
            return Some(Signals::default());
        };
        match self.paced.as_mut() {
            Some(paced) => paced.arrived(flow, len).ok(),
            None => Some(Signals::on_arrival(flow)),
        }
    }

    fn on_read(&mut self, bytes: u64) -> Signals {
        match (self.phase.flow_mut(), self.paced.as_mut()) {
            (Some(flow), Some(paced)) => paced.read(flow, bytes),
            _ => Signals::default(),
        }
    }

    fn pace(&mut self) {
        let Some(flow) = self.phase.flow_mut() else {
            return;
        };
        if sim_canary!("client-sendme-on-arrival") && !flow.uses_xon_xoff() {
            return;
        }
        self.paced.get_or_insert_with(Paced::default);
    }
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

    pub(crate) fn outbox_len_max(&self) -> usize {
        self.outbox_len_max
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
            StreamPhase::Connecting(connecting) => connecting.pending.wake_ms,
            StreamPhase::Detached | StreamPhase::Ended => None,
        });
        pending.chain(retries).min()
    }

    fn find(&self, circ: CircId, stream_id: u16) -> Option<StreamId> {
        self.map
            .iter()
            .find(|(_, stream)| stream.attached_to(circ) && stream.stream_id == stream_id)
            .map(|(id, _)| *id)
    }

    fn on_circuit(&self, circ: CircId) -> Vec<StreamId> {
        self.map
            .iter()
            .filter(|(_, stream)| stream.attached_to(circ))
            .map(|(id, _)| *id)
            .collect()
    }

    fn detached(&self, id: StreamId) -> bool {
        self.map
            .get(&id)
            .is_some_and(|stream| matches!(stream.phase, StreamPhase::Detached))
    }
}

fn answer_by_ms(pending: &PendingOpen, now_ms: u64) -> u64 {
    let deadline_ms = pending
        .deadline_ms
        .unwrap_or(now_ms.saturating_add(OPEN_TIMEOUT_MS));
    if is_onion(&pending.target.host) || sim_canary!("client-stream-waits-one-circuit") {
        return deadline_ms;
    }
    deadline_ms.min(now_ms.saturating_add(CONNECT_TIMEOUT_MS))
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

fn copy_out(outbox: &VecDeque<u8>, from: usize, out: &mut [u8]) -> Option<()> {
    let (front, back) = outbox.as_slices();
    let Some(rest) = front.get(from..) else {
        let back = back.get(from - front.len()..)?;
        out.copy_from_slice(back.get(..out.len())?);
        return Some(());
    };
    let from_front = rest.len().min(out.len());
    let (into_front, into_back) = out.split_at_mut(from_front);
    into_front.copy_from_slice(rest.get(..from_front)?);
    into_back.copy_from_slice(back.get(..into_back.len())?);
    Some(())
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
        if let Some(kind) = crate::target::refusal(&target.host, target.port)
            && !sim_canary!("client-local-target-reaches-exit")
        {
            let detail = match kind {
                Kind::ForbiddenStreamTarget => "local target",
                _ => "bad target",
            };
            return self.fail(Some(request), kind, detail);
        }
        let bound = if sim_canary!("client-opens-fit-one-circuit") {
            STREAMS_PER_CIRCUIT_MAX as usize
        } else {
            PENDING_MAX
        };
        if self.streams.pending.len() >= bound {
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
            retry_at_ms: None,
            begins: 0,
            resume: None,
        });
        assert!(self.streams.pending.len() <= PENDING_MAX);
        self.bootstrap();
        self.expire_held();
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

    pub(crate) fn expire_held(&mut self) {
        let Some((kind, detail)) = self.boot.waiting() else {
            return;
        };
        if sim_canary!("client-held-open-outlives-wait") {
            return;
        }
        let now_ms = self.now.mono_ms;
        let count = self.streams.pending.len();
        for _ in 0..count {
            let Some(mut pending) = self.streams.pending.pop_front() else {
                return;
            };
            let deadline_ms = *pending
                .deadline_ms
                .get_or_insert(pending.requested_ms.saturating_add(OPEN_TIMEOUT_MS));
            if deadline_ms <= now_ms {
                self.give_up(&pending, kind, detail);
            } else {
                if !sim_canary!("client-held-open-forgets-boot-failure") {
                    pending.worst = Some(worse(pending.worst, kind));
                }
                self.streams.pending.push_back(pending);
            }
        }
    }

    pub(crate) fn fail_pending(&mut self, kind: Kind) {
        let count = self.streams.pending.len();
        for _ in 0..count {
            let Some(pending) = self.streams.pending.pop_front() else {
                return;
            };
            self.give_up(&pending, kind, "Tor could not bootstrap");
        }
    }

    pub(crate) fn hold_pending(&mut self, pending: PendingOpen) {
        assert!(self.streams.pending.len() < PENDING_MAX);
        self.streams.pending.push_back(pending);
    }

    pub(crate) fn opens_lost(&mut self, circ: CircId, kind: Kind) {
        let wait = kind != Kind::TorNetworkTimeout && !sim_canary!("client-relaunch-without-wait");
        let now_ms = self.now.mono_ms;
        for pending in &mut self.streams.pending {
            if pending.circ == Some(circ) {
                pending.worst = Some(worse(pending.worst, kind));
                let jitter_ms = self.rng.below(RELAUNCH_JITTER_MS + 1).unwrap_or(0);
                let retry_at_ms = now_ms.saturating_add(RELAUNCH_WAIT_MS + jitter_ms);
                pending.retry_at_ms = wait.then_some(retry_at_ms);
            }
        }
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

    fn stream_span(&mut self, isolation: IsolationKey, event: &'static str, detail: &str) {
        self.span_in(Some(isolation), Component::Stream, event, 0, detail);
    }

    fn give_up(&mut self, pending: &PendingOpen, kind: Kind, detail: &str) {
        let Some(id) = pending.resumed() else {
            return self.fail(Some(pending.request), kind, detail);
        };
        if self.streams.detached(id) {
            self.stream_span(pending.isolation, "failed", kind.name());
            if let Some(stream) = self.streams.map.get_mut(&id) {
                stream.phase = StreamPhase::Ended;
            }
            self.emit(Output::Ended {
                stream: id,
                kind: Some(kind),
            });
        }
    }

    fn serve_one(&mut self, mut pending: PendingOpen) {
        if pending
            .resumed()
            .is_some_and(|id| !self.streams.detached(id))
        {
            return;
        }
        if is_onion(&pending.target.host) {
            return self.onion_serve(pending);
        }
        let now_ms = self.now.mono_ms;
        let deadline_ms = *pending
            .deadline_ms
            .get_or_insert(now_ms.saturating_add(OPEN_TIMEOUT_MS));
        if deadline_ms <= now_ms {
            let kind = pending.worst.unwrap_or(Kind::TorNetworkTimeout);
            return self.give_up(&pending, kind, "open timed out");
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
            .is_some_and(|circ| self.circs.get(circ).is_some_and(Circ::is_building));
        if !building {
            if let Some(retry_at_ms) = pending.retry_at_ms.filter(|at_ms| *at_ms > now_ms) {
                pending.wake_ms = Some(retry_at_ms);
                return self.streams.pending.push_back(pending);
            }
            if pending.attempts >= OPEN_ATTEMPTS_MAX {
                let kind = pending.worst.unwrap_or(Kind::TransientFailure);
                return self.give_up(&pending, kind, "no circuit");
            }
            // Bound: at most PENDING_MAX opens wait; those past a circuit's stream cap launch the next.
            let shared = self.circs.iter().find(|(_, circ)| {
                circ.is_building()
                    && circ.isolation == Some(pending.isolation)
                    && circ.takes(pending.isolation, pending.target.port, now_ms)
            });
            let launched = match shared {
                Some((circ, _)) => Ok(circ),
                None => self.launch_exit(Some(pending.isolation), pending.target.port),
            };
            match launched {
                Ok(circ) => {
                    if pending.attempts > 0 {
                        let attempt = alloc::format!("{}", pending.attempts + 1);
                        self.stream_span(pending.isolation, "relaunch", &attempt);
                    }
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
                    return self.give_up(&pending, kind, "cannot build a circuit");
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
        let mut hops = Vec::new();
        // Bound: an exit path has three hops.
        for &index in &path {
            hops.push(net.hop(index, None).ok_or(Kind::NoPath)?);
        }
        request_hops(&mut hops, &params_pairs);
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

    pub(crate) fn begin(&mut self, mut pending: PendingOpen, circ: CircId) {
        let Some(hop) = self.circs.get(circ).map(Circ::last_hop) else {
            return self.streams.pending.push_back(pending);
        };
        if pending.resume.is_none() && self.streams.map.len() >= STREAMS_MAX {
            return self.give_up(&pending, Kind::TransientFailure, "too many streams");
        }
        let Ok(hop_index) = u8::try_from(hop) else {
            return self.give_up(&pending, Kind::Internal, "no such hop");
        };
        let Some(stream_id) = self.open_stream_id(circ, StreamKind::Data, hop) else {
            return self.give_up(&pending, Kind::TransientFailure, "no stream id");
        };
        let host = pending.target.host.as_str();
        let begin = if is_onion(host) {
            relay::begin(&[], pending.target.port, BEGIN_FLAGS)
        } else if sim_canary!("client-begin-sends-host-as-given") {
            relay::begin(host.as_bytes(), pending.target.port, BEGIN_FLAGS)
        } else {
            relay::begin_target(host, pending.target.port, BEGIN_FLAGS)
        };
        if let Err(kind) = self.send_relay(circ, hop, RelayCommand::Begin, stream_id, &begin) {
            if !sim_canary!("client-unsent-begin-drops-open") {
                pending.attempts = pending.attempts.saturating_add(1);
                pending.worst = Some(worse(pending.worst, kind));
                pending.circ = Some(circ);
                self.hold_pending(pending);
            }
            return self.close_circuit(circ, kind);
        }
        let now_ms = self.now.mono_ms;
        if let Some(circ) = self.circs.get_mut(circ) {
            circ.isolation = Some(pending.isolation);
            circ.streams += 1;
            circ.dirty_since_ms.get_or_insert(now_ms);
        }
        let detail = self.circuit_detail(circ);
        self.stream_span(pending.isolation, "begin", &detail);
        let early = self.early_flow(circ, &pending);
        pending.wake_ms = Some(answer_by_ms(&pending, now_ms));
        pending.begins = pending.begins.saturating_add(1);
        let resume = pending.resumed();
        let connecting = Connecting {
            pending,
            early,
            sent: 0,
        };
        let attached = AppStream {
            circ,
            stream_id,
            hop: hop_index,
            phase: StreamPhase::Connecting(connecting),
            outbox: VecDeque::new(),
            shutdown: false,
            paced: None,
        };
        match resume {
            Some(id) => self.reattach(id, attached),
            None => self.attach(attached),
        }
    }

    fn attach(&mut self, stream: AppStream) {
        let request = match &stream.phase {
            StreamPhase::Connecting(Connecting {
                pending,
                early: Some(_),
                ..
            }) => Some(pending.request),
            _ => None,
        };
        let id = StreamId(self.streams.next_id);
        self.streams.next_id = self.streams.next_id.wrapping_add(1).max(1);
        self.streams.map.insert(id, stream);
        assert!(self.streams.map.len() <= STREAMS_MAX);
        if let Some(request) = request {
            self.emit(Output::Opened {
                request,
                stream: id,
            });
        }
    }

    fn reattach(&mut self, id: StreamId, attached: AppStream) {
        let (circ, hop, stream_id) = (attached.circ, attached.hop, attached.stream_id);
        let announced = attached.phase.announced();
        let Some(stream) = self
            .streams
            .map
            .get_mut(&id)
            .filter(|stream| matches!(stream.phase, StreamPhase::Detached) && announced)
        else {
            self.send_end(circ, usize::from(hop), stream_id, relay::END_REASON_DONE);
            return self.end_stream(id, Some(Kind::Internal));
        };
        assert!(stream.outbox.len() <= self.streams.outbox_len_max);
        stream.circ = circ;
        stream.hop = hop;
        stream.stream_id = stream_id;
        stream.phase = attached.phase;
        stream.paced = stream.paced.take().map(|_| Paced::default());
        self.pump_stream(id);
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

    pub(crate) fn circuit_detail(&mut self, circ: CircId) -> String {
        let streams = self
            .circs
            .get(circ)
            .and_then(|c| Some((c.conn, c.wire()?)))
            .and_then(|(conn, wire)| self.tunnel_streams(conn, wire))
            .map_or(0, |streams| streams.len());
        format!("streams={streams}")
    }

    /// A built circuit whose open has not begun on it yet carries no stream but isn't idle.
    pub(crate) fn open_waits_on(&self, circ: CircId) -> bool {
        self.streams
            .pending
            .iter()
            .any(|pending| pending.circ == Some(circ))
    }

    pub(crate) fn carries_streams(&mut self, circ: CircId) -> bool {
        self.circs
            .get(circ)
            .and_then(|circ| Some((circ.conn, circ.wire()?)))
            .and_then(|(conn, wire)| self.tunnel_streams(conn, wire))
            .is_some_and(|streams| !streams.is_empty())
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
        let Some((conn, wire, spent)) = self
            .circs
            .get(circ)
            .and_then(|c| Some((c.conn, c.wire()?, c.spent)))
        else {
            return false;
        };
        if spent {
            self.defer(super::Work::StreamLeft(circ));
        }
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
        let (requested_ms, isolation) = (
            connecting.pending.requested_ms,
            connecting.pending.isolation,
        );
        let (open, request, sent) = connecting.connected(flow);
        stream.phase = StreamPhase::Open(open);
        assert!(sent <= stream.outbox.len());
        stream.outbox.drain(..sent);
        crate::wire::release_deque(&mut stream.outbox);
        let open_ms = self.now.mono_ms.saturating_sub(requested_ms);
        self.span_in(Some(isolation), Component::Stream, "open", open_ms, "");
        if let Some(request) = request {
            self.emit(Output::Opened {
                request,
                stream: id,
            });
        }
        self.emit(Output::Connected { stream: id });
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
        let signals = self
            .streams
            .map
            .get_mut(&id)
            .map_or(Some(Signals::default()), |stream| {
                stream.on_cell(bytes.len() - kept)
            });
        let failed = match signals {
            Some(signals) => self.send_signals(circ, hop, stream_id, signals).err(),
            None => Some(Kind::TorProtocolViolation),
        };
        if failed.is_some() {
            bytes.truncate(kept);
        }
        self.put_data(id, tail, bytes);
        if let Some(kind) = failed {
            self.close_circuit(circ, kind);
        }
    }

    fn send_signals(
        &mut self,
        circ: CircId,
        hop: usize,
        stream_id: u16,
        signals: Signals,
    ) -> Result<(), Kind> {
        // Bound: a read pops at most PACED_CELLS_MAX cells, each worth one SENDME at most.
        for _ in 0..signals.sendmes {
            self.send_relay(circ, hop, RelayCommand::Sendme, stream_id, &[])?;
        }
        if let Some(xoff) = signals.xoff {
            self.send_relay(circ, hop, RelayCommand::Xoff, stream_id, &xoff)?;
        }
        if let Some(xon) = signals.xon {
            self.send_relay(circ, hop, RelayCommand::Xon, stream_id, &xon)?;
        }
        Ok(())
    }

    pub(crate) fn pace(&mut self, id: StreamId) {
        if let Some(stream) = self.streams.map.get_mut(&id) {
            stream.pace();
        }
    }

    pub(crate) fn read(&mut self, id: StreamId, bytes: u64) -> bool {
        let Some(stream) = self.streams.map.get_mut(&id) else {
            return false;
        };
        let signals = stream.on_read(bytes);
        if signals == Signals::default() {
            return false;
        }
        let (circ, hop, stream_id) = (stream.circ, usize::from(stream.hop), stream.stream_id);
        if let Err(kind) = self.send_signals(circ, hop, stream_id, signals) {
            self.close_circuit(circ, kind);
        }
        true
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
            Some(StreamPhase::Detached | StreamPhase::Ended) | None => {}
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
                    ..
                }) => {
                    let mut pending = pending;
                    pending.worst = Some(worse(pending.worst, kind));
                    pending.circ = None;
                    pending.wake_ms = None;
                    self.streams.pending.push_back(pending);
                }
                StreamPhase::Open(_) | StreamPhase::Connecting(_) => {
                    self.emit(Output::Ended {
                        stream: id,
                        kind: (!sim_canary!("client-lost-stream-ends-clean")).then_some(kind),
                    });
                    self.streams.map.insert(
                        id,
                        AppStream {
                            phase: StreamPhase::Ended,
                            ..stream
                        },
                    );
                }
                StreamPhase::Detached | StreamPhase::Ended => {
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
        self.expire_held();
        let now_ms = self.now.mono_ms;
        let mut late = Vec::new();
        let mut due = Vec::new();
        for (id, stream) in &self.streams.map {
            match &stream.phase {
                StreamPhase::Connecting(connecting)
                    if connecting.pending.wake_ms.is_some_and(|at| at <= now_ms) =>
                {
                    late.push(*id);
                }
                StreamPhase::Open(open) if open.retry_at_ms.is_some_and(|at| at <= now_ms) => {
                    due.push(*id);
                }
                _ => {}
            }
        }
        for id in late {
            self.stream_late(id);
        }
        for id in due {
            self.pump_stream(id);
        }
    }

    fn stream_late(&mut self, id: StreamId) {
        let now_ms = self.now.mono_ms;
        let Some(mut stream) = self.streams.map.remove(&id) else {
            return;
        };
        let phase = core::mem::replace(&mut stream.phase, StreamPhase::Ended);
        let StreamPhase::Connecting(connecting) = phase else {
            stream.phase = phase;
            self.streams.map.insert(id, stream);
            return;
        };
        self.send_end(
            stream.circ,
            usize::from(stream.hop),
            stream.stream_id,
            relay::END_REASON_TIMEOUT,
        );
        let pending = &connecting.pending;
        let expired = pending.deadline_ms.is_none_or(|at| at <= now_ms);
        let exhausted = u64::from(pending.begins) >= STREAM_ATTEMPTS_MAX;
        let full = self.streams.pending.len() >= PENDING_MAX;
        let (kind, detail) = match (expired, exhausted, full) {
            (true, _, _) => (
                pending.worst.unwrap_or(Kind::TorNetworkTimeout),
                "the exit did not answer",
            ),
            (false, true, _) => (Kind::RemoteNetworkTimeout, "no exit answered"),
            (false, false, true) => (Kind::TransientFailure, "too many pending"),
            (false, false, false) => return self.retry_stream(id, stream, connecting),
        };
        let announced = connecting.early.is_some();
        if !announced {
            return self.fail(Some(connecting.pending.request), kind, detail);
        }
        self.emit(Output::Ended {
            stream: id,
            kind: Some(kind),
        });
        self.streams.map.insert(id, stream);
    }

    fn retry_stream(&mut self, id: StreamId, mut stream: AppStream, connecting: Connecting) {
        if let Some(circ) = self.circs.get_mut(stream.circ) {
            circ.exit_stalled = true;
        }
        self.stream_span(connecting.pending.isolation, "exit-timeout", "");
        let Connecting {
            mut pending, early, ..
        } = connecting;
        pending.worst = Some(worse(pending.worst, Kind::RemoteNetworkTimeout));
        pending.circ = None;
        pending.wake_ms = None;
        if early.is_some() {
            pending.resume = NonZeroU32::new(id.0);
            stream.phase = StreamPhase::Detached;
            self.streams.map.insert(id, stream);
        }
        assert!(self.streams.pending.len() < PENDING_MAX);
        self.streams.pending.push_back(pending);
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
            self.send_end(
                stream.circ,
                usize::from(stream.hop),
                stream.stream_id,
                relay::END_REASON_DONE,
            );
        }
    }

    fn send_end(&mut self, circ: CircId, hop: usize, stream_id: u16, reason: u8) {
        if self.forget_stream(circ, stream_id)
            && let Err(kind) = self.send_relay(circ, hop, RelayCommand::End, stream_id, &[reason])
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
        let (circ, hop, stream_id) = (stream.circ, usize::from(stream.hop), stream.stream_id);
        if was_open {
            self.send_end(circ, hop, stream_id, relay::END_REASON_DONE);
        }
        self.emit(Output::Ended { stream: id, kind });
    }

    pub(crate) fn pump_streams(&mut self, circ: CircId) {
        let mut waiting = self.streams.on_circuit(circ);
        if sim_canary!("client-oldest-stream-drains-first") {
            return waiting.into_iter().for_each(|id| self.pump_stream(id));
        }
        if let Some(last) = self.circs.get(circ).and_then(|circ| circ.last_served) {
            let next = waiting.partition_point(|id| *id <= last);
            waiting.rotate_left(next);
        }
        for _ in 0..TURNS_PER_PUMP_MAX {
            if waiting.is_empty() {
                return;
            }
            waiting.retain(|id| self.take_turn(circ, *id));
        }
    }

    fn take_turn(&mut self, circ: CircId, id: StreamId) -> bool {
        match self.pump_cell(id) {
            Ok(true) => {
                if let Some(circ) = self.circs.get_mut(circ) {
                    circ.last_served = Some(id);
                }
                true
            }
            Ok(false) => {
                self.finish_stream(id);
                false
            }
            Err(kind) => {
                self.end_stream(id, Some(kind));
                false
            }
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
        self.finish_stream(id);
    }

    fn finish_stream(&mut self, id: StreamId) {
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
        forget_retry(&mut stream.phase);
        let phase = &mut stream.phase;
        let Some((flow, sent)) = phase.sending() else {
            return Ok(false);
        };
        let unsent = stream.outbox.len().saturating_sub(sent);
        if unsent == 0 || !flow.can_send_data() {
            return Ok(false);
        }
        if !self.circs.window_open(stream.circ, now_us / 1_000) {
            return Ok(false);
        }
        let data_max =
            self.circs
                .data_max(stream.circ, usize::from(stream.hop), RelayCommand::Data);
        let wanted = u64::try_from(unsent.min(data_max)).unwrap_or(0);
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
            .min(data_max)
            .min(unsent);
        if take == 0 {
            return Ok(false);
        }
        let mut cell = [0u8; RELAY_DATA_MAX];
        let chunk = cell.get_mut(..take).ok_or(Kind::Internal)?;
        copy_out(&stream.outbox, sent, chunk).ok_or(Kind::Internal)?;
        let flow = match &mut stream.phase {
            StreamPhase::Connecting(connecting) => {
                connecting.sent += u32::try_from(take).map_err(|_| Kind::Internal)?;
                connecting.early.as_mut()
            }
            StreamPhase::Open(open) => {
                stream.outbox.drain(..take);
                crate::wire::release_deque(&mut stream.outbox);
                Some(&mut open.flow)
            }
            StreamPhase::Detached | StreamPhase::Ended => None,
        };
        let chunk = &*chunk;
        let len = u16::try_from(take).unwrap_or(0);
        flow.ok_or(Kind::Internal)?
            .data_sent(len)
            .map_err(|_| Kind::Internal)?;
        let (circ, hop, stream_id) = (stream.circ, usize::from(stream.hop), stream.stream_id);
        let tag = self.send_relay(circ, hop, RelayCommand::Data, stream_id, chunk)?;
        if let Some(cc) = self.circs.get_mut(circ).and_then(|circ| circ.cc.as_mut()) {
            cc.data_sent(&tag, now_us).map_err(|_| Kind::Internal)?;
        }
        Ok(true)
    }
}

fn forget_retry(phase: &mut StreamPhase) {
    if let StreamPhase::Open(open) = phase
        && !sim_canary!("client-stale-retry-kept")
    {
        open.retry_at_ms = None;
    }
}
