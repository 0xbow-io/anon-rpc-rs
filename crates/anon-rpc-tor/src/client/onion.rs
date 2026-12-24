use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::net::{IpAddr, SocketAddr};

use super::circ::{CircId, EMPTY_EXTENSIONS, Launch, Purpose, request_hops, requested};
use super::fetch::{Doc, FetchError, Source};
use super::netdir::{FLOWCTRL_CC, HopKind, HopSpec, NetDir, RELAY_NTOR_V3, supports};
use super::span::{Component, Scope};
use super::stream::{PendingOpen, guard_pick_kind, path_kind};
use super::{Client, IsolationKey, Transport, Work};
use crate::congestion::CongestionControl;
use crate::congestion::params::{CircuitParams, NetParams as CcParams, PathKind};
use crate::handshake::{Ntor3Key, NtorKey};
use crate::kind::Kind;
use crate::onion::address::OnionAddress;
use crate::onion::choose::{self, AttemptFailure, FetchFailure, RetryTime};
use crate::onion::crypt::MATERIAL_LEN;
use crate::onion::desc::{self, Descriptor};
use crate::onion::hsdir::{self, ConsensusTimes, HsDirRing};
use crate::onion::inner::IntroPoint;
use crate::onion::keys::{self, Blinded, KEY_LEN};
use crate::onion::ntor::{HsNtorClient, HsNtorSent, ServiceKeys};
use crate::onion::rend::{self, AckStatus, COOKIE_LEN, RendError, RendezvousPoint};
use crate::path::build::{HsTerminal, hs_path};
use crate::path::cbt::Action;
use crate::path::guard::{GuardUsage, GuardUsageKind};
use crate::path::relay::RelayIds;
use crate::path::select::{Directory, DirectoryError, ImpossibleIds, RelayId};
use crate::relay::{LinkSpecifier, RelayCommand};
use crate::rng::RetriesExhausted;

pub(crate) const CONNECTS_MAX: usize = 64;
const TARGET_HOP: usize = 3;
const REND_HOP: usize = 2;
const TARGET_HOPS: u8 = 4;
const REND_HOPS: u8 = 3;
const PEER_REND_HOPS_MAX: u8 = 5;
const PEER_CIRC_RETRIES_MAX: u64 = 3;
const ATTEMPT_FAILURES_MAX: usize = choose::INTRO_REND_ATTEMPTS + 1;
const PARAM_INTERVAL: &str = "hsdir_interval";
const PARAM_N_REPLICAS: &str = "hsdir_n_replicas";
const PARAM_SPREAD_FETCH: &str = "hsdir_spread_fetch";

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct ConnectId(pub(crate) u32);

struct Usable {
    hops: Vec<Option<HopSpec>>,
    order: Vec<usize>,
    unusable: Option<RendError>,
}

pub(crate) struct Describing {
    hsdirs: Vec<[u8; KEY_LEN]>,
    tried: usize,
    circ: Option<CircId>,
    failures: Vec<FetchFailure>,
    started_ms: u64,
}

struct RendPoint {
    onion_key: [u8; KEY_LEN],
    link_specifiers: Vec<LinkSpecifier>,
}

enum RendStep {
    Building,
    Establishing { deadline_ms: u64 },
    Established { early: Option<Vec<u8>> },
    Joining { deadline_ms: u64, sent: HsNtorSent },
}

struct Rend {
    circ: CircId,
    cookie: [u8; COOKIE_LEN],
    point: Option<RendPoint>,
    step: RendStep,
    started_ms: u64,
}

enum IntroStep {
    Building,
    AwaitAck { deadline_ms: u64, sent: HsNtorSent },
}

struct Intro {
    circ: CircId,
    step: IntroStep,
    started_ms: u64,
}

pub(crate) struct Introducing {
    intros: Vec<IntroPoint>,
    hops: Vec<Option<HopSpec>>,
    order: Vec<usize>,
    tried: usize,
    current: Option<usize>,
    rend: Option<Rend>,
    intro: Option<Intro>,
    failures: Vec<AttemptFailure>,
}

pub(crate) enum Phase {
    Describing(Describing),
    Introducing(Box<Introducing>),
}

pub(crate) struct Connect {
    identity: [u8; KEY_LEN],
    isolation: IsolationKey,
    blinded: Blinded,
    phase: Phase,
    started_ms: u64,
}

impl Describing {
    fn described(self, descriptor: Descriptor, usable: Usable) -> (Introducing, u64) {
        let next = Introducing {
            intros: descriptor.intro_points,
            hops: usable.hops,
            order: usable.order,
            tried: 0,
            current: None,
            rend: None,
            intro: None,
            failures: usable
                .unusable
                .map(AttemptFailure::UnusableIntro)
                .into_iter()
                .collect(),
        };
        (next, self.started_ms)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Role {
    Describe,
    Rend,
    Intro,
}

pub(crate) struct Onions {
    map: BTreeMap<ConnectId, Connect>,
    next_id: u32,
}

impl Onions {
    pub(crate) fn new() -> Self {
        Self {
            map: BTreeMap::new(),
            next_id: 1,
        }
    }

    fn find(&self, identity: &[u8; KEY_LEN], isolation: IsolationKey) -> Option<ConnectId> {
        self.map
            .iter()
            .find(|(_, connect)| connect.identity == *identity && connect.isolation == isolation)
            .map(|(id, _)| *id)
    }

    fn by_circ(&self, circ: CircId) -> Option<(ConnectId, Role)> {
        self.map.iter().find_map(|(id, connect)| {
            let role = match &connect.phase {
                Phase::Describing(describing) => {
                    (describing.circ == Some(circ)).then_some(Role::Describe)
                }
                Phase::Introducing(introducing) => {
                    if introducing
                        .rend
                        .as_ref()
                        .is_some_and(|rend| rend.circ == circ)
                    {
                        Some(Role::Rend)
                    } else if introducing.intro.as_ref().is_some_and(|i| i.circ == circ) {
                        Some(Role::Intro)
                    } else {
                        None
                    }
                }
            };
            role.map(|role| (*id, role))
        })
    }

    pub(crate) fn next_deadline_ms(&self) -> Option<u64> {
        self.map
            .values()
            .filter_map(|connect| match &connect.phase {
                Phase::Describing(_) => None,
                Phase::Introducing(introducing) => {
                    let rend = introducing.rend.as_ref().and_then(|rend| match rend.step {
                        RendStep::Establishing { deadline_ms }
                        | RendStep::Joining { deadline_ms, .. } => Some(deadline_ms),
                        RendStep::Building | RendStep::Established { .. } => None,
                    });
                    let intro = introducing
                        .intro
                        .as_ref()
                        .and_then(|intro| match intro.step {
                            IntroStep::AwaitAck { deadline_ms, .. } => Some(deadline_ms),
                            IntroStep::Building => None,
                        });
                    rend.into_iter().chain(intro).min()
                }
            })
            .min()
    }
}

fn param(net: &NetDir, name: &str) -> Option<i32> {
    net.param_pairs()
        .into_iter()
        .find(|(key, _)| *key == name)
        .map(|(_, value)| value)
}

fn fetch_failure(error: FetchError) -> FetchFailure {
    match error {
        FetchError::Timeout => FetchFailure::Timeout,
        FetchError::Circuit(kind) => FetchFailure::Circuit(kind),
        FetchError::Ended(_) | FetchError::Encoding | FetchError::Decode => {
            FetchFailure::Stream(Kind::TorDirectoryError)
        }
        FetchError::TooLarge => FetchFailure::Descriptor(desc::DescError::TooLong),
        FetchError::Head(error) => FetchFailure::Head(error),
        FetchError::Status(status) => FetchFailure::HttpStatus(status),
    }
}

pub(super) fn hsdir_ring(
    net: &NetDir,
    blinded: &[u8; KEY_LEN],
) -> Result<Vec<[u8; KEY_LEN]>, Kind> {
    let times = ConsensusTimes {
        valid_after_s: net.valid_after_s(),
        fresh_until_s: net.fresh_until_s,
    };
    let interval = hsdir::interval_minutes(param(net, PARAM_INTERVAL));
    let current = net.shared_random_current;
    let previous = if sim_canary!("client-onion-hsdir-ignores-srv") {
        current
    } else {
        net.shared_random_previous
    };
    let params =
        hsdir::params(&times, interval, current, previous).map_err(|_| Kind::TorDirectoryError)?;
    let ids = net
        .with_directory(hsdir::ring_members)
        .map_err(|_| Kind::TorDirectoryError)?;
    let ring = HsDirRing::new(params, &ids).map_err(|_| Kind::TorDirectoryError)?;
    let n_replicas = hsdir::n_replicas(param(net, PARAM_N_REPLICAS));
    let spread = hsdir::spread_fetch(param(net, PARAM_SPREAD_FETCH));
    Ok(ring
        .fetch_order(blinded, n_replicas, spread)
        .into_iter()
        .filter_map(|position| ids.get(usize::try_from(position).ok()?).copied())
        .collect())
}

fn period_blinded(net: &NetDir, identity: &[u8; KEY_LEN]) -> Result<Blinded, Kind> {
    let times = ConsensusTimes {
        valid_after_s: net.valid_after_s(),
        fresh_until_s: net.fresh_until_s,
    };
    let interval = hsdir::interval_minutes(param(net, PARAM_INTERVAL));
    let params = hsdir::params(
        &times,
        interval,
        net.shared_random_current,
        net.shared_random_previous,
    )
    .map_err(|_| Kind::TorDirectoryError)?;
    keys::blind(identity, &params.period).map_err(|_| Kind::InvalidStreamTarget)
}

fn ipv4_of(specifiers: &[LinkSpecifier]) -> Option<SocketAddr> {
    specifiers.iter().find_map(|specifier| match specifier {
        LinkSpecifier::Ipv4(address, port) => Some(SocketAddr::new(IpAddr::from(*address), *port)),
        _ => None,
    })
}

fn intro_targets(
    net: &NetDir,
    intros: &[IntroPoint],
) -> Result<Vec<Result<HopSpec, RendError>>, DirectoryError> {
    net.with_directory(|dir| {
        intros
            .iter()
            .map(|intro| intro_hop(net, dir, intro))
            .collect()
    })
}

fn intro_hop(net: &NetDir, dir: &Directory<'_>, intro: &IntroPoint) -> Result<HopSpec, RendError> {
    let target = rend::intro_target(&intro.link_specifiers)?;
    let onion_key = intro.onion_key;
    let ids = RelayIds {
        ed25519: target.ed_id,
        rsa: target.rsa_id,
    };
    let listed = dir
        .lookup(&ids)
        .map_err(|ImpossibleIds| RendError::ImpossibleIds)?;
    let (relay_mask, flowctrl_mask) = match listed {
        Some(index) => net
            .relays()
            .get(index)
            .map_or((0, 0), |relay| (relay.relay_mask, relay.flowctrl_mask)),
        None => (net.required_relay_mask, 0),
    };
    let address = ipv4_of(&target.link_specifiers).ok_or(RendError::MissingIpv4)?;
    let kind = if supports(relay_mask, RELAY_NTOR_V3) {
        HopKind::Ntor3(Ntor3Key {
            ed_id: target.ed_id,
            onion_key,
        })
    } else {
        HopKind::Ntor(NtorKey {
            rsa_id: target.rsa_id,
            onion_key,
        })
    };
    Ok(HopSpec {
        ids,
        address,
        kind,
        message: EMPTY_EXTENSIONS.to_vec(),
        flow_control: supports(flowctrl_mask, FLOWCTRL_CC),
        cgo: crate::circuit::relay_supports_cgo(relay_mask),
        verbatim: target.link_specifiers,
    })
}

fn onion_key_of(spec: &HopSpec) -> [u8; KEY_LEN] {
    match spec.kind {
        HopKind::Ntor3(key) => key.onion_key,
        HopKind::Ntor(key) => key.onion_key,
        HopKind::Fast => [0; KEY_LEN],
    }
}

fn onion_params(net: &NetDir, last: Option<&HopSpec>) -> CircuitParams {
    let cc = CcParams::from_pairs(&net.param_pairs()).unwrap_or(CcParams::DEFAULTS);
    let mut params = CircuitParams::new(&cc, PathKind::Onion);
    let negotiated = last.is_some_and(|spec| requested(spec).congestion_control());
    if !negotiated || sim_canary!("client-onion-keeps-fixed-window") {
        params.use_fixed_window();
    }
    params
}

fn cc_sendme_inc(net: &NetDir) -> u8 {
    let cc = CcParams::from_pairs(&net.param_pairs()).unwrap_or(CcParams::DEFAULTS);
    CircuitParams::new(&cc, PathKind::Onion)
        .cwnd()
        .sendme_inc_cells
}

impl<T: Transport> Client<T> {
    fn onion_isolation(&self, id: ConnectId) -> Option<IsolationKey> {
        self.onions.map.get(&id).map(|connect| connect.isolation)
    }

    pub(crate) fn onion_scope(&self, connect: u32) -> Scope {
        self.onion_isolation(ConnectId(connect))
            .map_or(Scope::Unattributed, Scope::Isolation)
    }

    pub(crate) fn onion_serve(&mut self, mut pending: PendingOpen) {
        let Ok(address) = OnionAddress::from_host(&pending.target.host) else {
            return self.fail(
                Some(pending.request),
                Kind::InvalidStreamTarget,
                "a malformed onion address",
            );
        };
        let identity = address.identity;
        let joined = self
            .circs
            .iter()
            .find(|(_, circ)| circ.serves_onion(&identity, pending.isolation, self.now.mono_ms));
        if let Some((circ, _)) = joined {
            pending.deadline_ms = Some(
                self.now
                    .mono_ms
                    .saturating_add(super::stream::OPEN_TIMEOUT_MS),
            );
            return self.begin(pending, circ);
        }
        if self.onions.find(&identity, pending.isolation).is_some() {
            return self.hold_pending(pending);
        }
        if pending.attempts >= 1 {
            let kind = pending.worst.unwrap_or(Kind::OnionServiceConnectionFailed);
            return self.fail(
                Some(pending.request),
                kind,
                "the onion service is unreachable",
            );
        }
        let ring_by_ms = pending
            .requested_ms
            .saturating_add(super::stream::OPEN_TIMEOUT_MS);
        let partial = self.boot.md.remaining() && self.now.mono_ms < ring_by_ms;
        if partial && !sim_canary!("client-onion-before-every-microdesc") {
            return self.hold_pending(pending);
        }
        pending.attempts += 1;
        if let Err(kind) = self.start_connect(identity, pending.isolation) {
            return self.fail(
                Some(pending.request),
                kind,
                "cannot reach the onion service",
            );
        }
        self.hold_pending(pending);
    }

    fn start_connect(
        &mut self,
        identity: [u8; KEY_LEN],
        isolation: IsolationKey,
    ) -> Result<(), Kind> {
        if self.onions.map.len() >= CONNECTS_MAX {
            return Err(Kind::TransientFailure);
        }
        let net = self.boot.net.as_ref().ok_or(Kind::BootstrapRequired)?;
        let blinded = period_blinded(net, &identity)?;
        let mut ring = hsdir_ring(net, &blinded.key)?;
        hsdir::shuffle(&mut ring, &mut self.rng).map_err(RetriesExhausted::kind)?;
        let hsdirs = choose::hsdir_attempts(&ring, &BTreeMap::new(), self.now.wall_s)
            .map_err(|error| error.kind())?;
        let id = ConnectId(self.onions.next_id);
        self.onions.next_id = self.onions.next_id.wrapping_add(1).max(1);
        let started_ms = self.now.mono_ms;
        let connect = Connect {
            identity,
            isolation,
            blinded,
            phase: Phase::Describing(Describing {
                hsdirs,
                tried: 0,
                circ: None,
                failures: Vec::new(),
                started_ms,
            }),
            started_ms,
        };
        if self.onions.map.insert(id, connect).is_some() {
            return Err(Kind::Internal);
        }
        assert!(self.onions.map.len() <= CONNECTS_MAX);
        self.span_in(Some(isolation), Component::Onion, "start", 0, "");
        self.defer(Work::OnionDescribe(id));
        Ok(())
    }

    pub(crate) fn describe_next(&mut self, id: ConnectId) {
        let Some(Connect {
            phase: Phase::Describing(describing),
            blinded,
            ..
        }) = self.onions.map.get_mut(&id)
        else {
            return;
        };
        let key = blinded.key;
        let Some(&hsdir) = describing.hsdirs.get(describing.tried) else {
            let kind = choose::fetch_failures_kind(&describing.failures)
                .unwrap_or(Kind::OnionServiceConnectionFailed);
            return self.connect_failed(id, kind);
        };
        describing.tried += 1;
        let target = self
            .boot
            .net
            .as_ref()
            .and_then(|net| net.hop(net.by_ed(&hsdir)?, Some(&EMPTY_EXTENSIONS)));
        let Some(target) = target else {
            return self.describe_failed(id, FetchFailure::Circuit(Kind::NoPath));
        };
        let source = Source {
            ids: target.ids,
            address: target.address,
            guard: None,
        };
        let launched = self.launch_onion(Purpose::HsDir, HsTerminal::Intermediate, Some(target));
        let circ = match launched {
            Ok(circ) => circ,
            Err(kind) => return self.describe_failed(id, FetchFailure::Circuit(kind)),
        };
        if let Some(Phase::Describing(describing)) = self
            .onions
            .map
            .get_mut(&id)
            .map(|connect| &mut connect.phase)
        {
            describing.circ = Some(circ);
        }
        let doc = Doc::OnionDescriptor(key, id.0);
        if let Err(kind) = self.start_fetch_on(doc, source, circ, TARGET_HOP) {
            self.retire_circuit(circ);
            self.describe_failed(id, FetchFailure::Circuit(kind));
        }
    }

    fn describe_failed(&mut self, id: ConnectId, failure: FetchFailure) {
        let kind = failure.kind().name();
        self.span_in(
            self.onion_isolation(id),
            Component::Onion,
            "descriptor-failed",
            0,
            kind,
        );
        if let Some(Phase::Describing(describing)) = self
            .onions
            .map
            .get_mut(&id)
            .map(|connect| &mut connect.phase)
        {
            describing.circ = None;
            if describing.failures.len() < choose::DESC_FETCH_ATTEMPTS {
                describing.failures.push(failure);
            }
        }
        self.defer(Work::OnionDescribe(id));
    }

    pub(crate) fn descriptor_fetched(&mut self, doc: &Doc, result: Result<Vec<u8>, FetchError>) {
        let Doc::OnionDescriptor(_, connect) = doc else {
            return;
        };
        let id = ConnectId(*connect);
        let Some(connect) = self.onions.map.get_mut(&id) else {
            return;
        };
        let Phase::Describing(describing) = &mut connect.phase else {
            return;
        };
        if let Some(circ) = describing.circ.take() {
            self.retire_circuit(circ);
        }
        let body = match result {
            Ok(body) => body,
            Err(error) => return self.describe_failed(id, fetch_failure(error)),
        };
        let Some(net) = self.boot.net.as_ref() else {
            return self.connect_failed(id, Kind::BootstrapRequired);
        };
        let sendme_inc = cc_sendme_inc(net);
        let len_max = desc::desc_len_max(net.param(desc::DESC_LEN_PARAM));
        let Some(connect) = self.onions.map.get(&id) else {
            return;
        };
        let now_s = self.now.wall_s;
        match desc::decode_within(&body, &connect.blinded, now_s, sendme_inc, len_max) {
            Ok(descriptor) => self.described(id, descriptor),
            Err(error) => self.describe_failed(id, FetchFailure::Descriptor(error)),
        }
    }

    fn described(&mut self, id: ConnectId, descriptor: Descriptor) {
        let targets = self
            .boot
            .net
            .as_ref()
            .map(|net| intro_targets(net, &descriptor.intro_points));
        let Some(Ok(targets)) = targets else {
            return self.connect_failed(id, Kind::TorDirectoryError);
        };
        let usable: Vec<usize> = (0..targets.len())
            .filter(|&index| targets.get(index).is_some_and(Result::is_ok))
            .collect();
        let unusable = targets
            .iter()
            .find_map(|target| target.as_ref().err().copied());
        let experiences = alloc::vec![None; usable.len()];
        let order = choose::intro_attempts(&experiences, &mut self.rng)
            .into_iter()
            .filter_map(|index| usable.get(index).copied())
            .collect();
        let usable = Usable {
            hops: targets.into_iter().map(Result::ok).collect(),
            order,
            unusable,
        };
        let Some(connect) = self.onions.map.get_mut(&id) else {
            return;
        };
        let phase = core::mem::replace(
            &mut connect.phase,
            Phase::Describing(Describing {
                hsdirs: Vec::new(),
                tried: 0,
                circ: None,
                failures: Vec::new(),
                started_ms: 0,
            }),
        );
        let Phase::Describing(describing) = phase else {
            connect.phase = phase;
            return;
        };
        let (introducing, started_ms) = describing.described(descriptor, usable);
        connect.phase = Phase::Introducing(Box::new(introducing));
        let elapsed_ms = self.now.mono_ms.saturating_sub(started_ms);
        let isolation = self.onion_isolation(id);
        self.span_in(isolation, Component::Onion, "descriptor", elapsed_ms, "");
        self.attempt_next(id);
    }

    fn introducing(&mut self, id: ConnectId) -> Option<&mut Introducing> {
        match &mut self.onions.map.get_mut(&id)?.phase {
            Phase::Introducing(introducing) => Some(&mut **introducing),
            Phase::Describing(_) => None,
        }
    }

    pub(crate) fn attempt_next(&mut self, id: ConnectId) {
        let Some(introducing) = self.introducing(id) else {
            return;
        };
        let Some(&index) = introducing.order.get(introducing.tried) else {
            let kind = choose::attempt_failures_kind(&introducing.failures)
                .unwrap_or(Kind::OnionServiceConnectionFailed);
            return self.connect_failed(id, kind);
        };
        introducing.tried += 1;
        introducing.current = Some(index);
        self.attempt_step(id);
    }

    fn attempt_failed(&mut self, id: ConnectId, failure: AttemptFailure, retry: bool) {
        let kind = failure.kind().name();
        self.span_in(
            self.onion_isolation(id),
            Component::Onion,
            "attempt-failed",
            0,
            kind,
        );
        let Some(introducing) = self.introducing(id) else {
            return;
        };
        if introducing.failures.len() < ATTEMPT_FAILURES_MAX {
            introducing.failures.push(failure);
        }
        introducing.current = None;
        let intro = introducing.intro.take();
        if let Some(intro) = intro {
            self.retire_circuit(intro.circ);
        }
        if retry {
            self.defer(Work::OnionAttempt(id));
        }
    }

    fn drop_rend(&mut self, id: ConnectId) {
        let rend = self
            .introducing(id)
            .and_then(|introducing| introducing.rend.take());
        if let Some(rend) = rend {
            self.retire_circuit(rend.circ);
        }
    }

    fn attempt_step(&mut self, id: ConnectId) {
        let Some(introducing) = self.introducing(id) else {
            return;
        };
        let established = match &introducing.rend {
            None => false,
            Some(rend) => matches!(rend.step, RendStep::Established { .. }),
        };
        if introducing.rend.is_none() {
            return self.launch_rend(id);
        }
        if established && introducing.intro.is_none() {
            self.launch_intro(id);
        }
    }

    fn launch_rend(&mut self, id: ConnectId) {
        let cookie = self.rng.array::<COOKIE_LEN>();
        match self.launch_onion(Purpose::Rend, HsTerminal::RendPoint, None) {
            Ok(circ) => {
                let started_ms = self.now.mono_ms;
                let point = self.circs.get(circ).and_then(|circ| {
                    let spec = circ.hops.get(REND_HOP)?;
                    Some(RendPoint {
                        onion_key: onion_key_of(spec),
                        link_specifiers: spec.specifiers(),
                    })
                });
                if let Some(introducing) = self.introducing(id) {
                    introducing.rend = Some(Rend {
                        circ,
                        cookie,
                        point,
                        step: RendStep::Building,
                        started_ms,
                    });
                }
            }
            Err(kind) => {
                let failure =
                    AttemptFailure::RendezvousCircuitObtain(kind, RetryTime::AfterWaiting);
                self.attempt_failed(id, failure, true);
            }
        }
    }

    fn launch_intro(&mut self, id: ConnectId) {
        let hop = self.introducing(id).and_then(|introducing| {
            let hop = introducing.hops.get(introducing.current?)?;
            hop.clone()
        });
        let Some(hop) = hop else {
            let failure = AttemptFailure::IntroductionCircuitObtain(Kind::NoPath, RetryTime::Never);
            return self.attempt_failed(id, failure, true);
        };
        match self.launch_onion(Purpose::Intro, HsTerminal::Intermediate, Some(hop)) {
            Ok(circ) => {
                let started_ms = self.now.mono_ms;
                if let Some(introducing) = self.introducing(id) {
                    introducing.intro = Some(Intro {
                        circ,
                        step: IntroStep::Building,
                        started_ms,
                    });
                }
            }
            Err(kind) => {
                let failure =
                    AttemptFailure::IntroductionCircuitObtain(kind, RetryTime::AfterWaiting);
                self.attempt_failed(id, failure, true);
            }
        }
    }

    fn launch_onion(
        &mut self,
        purpose: Purpose,
        terminal: HsTerminal,
        target: Option<HopSpec>,
    ) -> Result<CircId, Kind> {
        let now = self.now;
        let net = self.boot.net.as_ref().ok_or(Kind::BootstrapRequired)?;
        let guards = &mut self.guards;
        let vanguards = &mut self.vanguards;
        let rng = &mut self.rng;
        let target_ids = target.as_ref().map(|spec| spec.ids);
        let avoid: Vec<RelayId> = target_ids
            .map(|ids| alloc::vec![RelayId::Ed25519(ids.ed25519), RelayId::Rsa(ids.rsa)])
            .unwrap_or_default();
        let chosen = net
            .with_directory(|dir| {
                guards
                    .update(rng, Some(dir), now)
                    .map_err(RetriesExhausted::kind)?;
                vanguards
                    .update(rng, dir, now.wall_s)
                    .map_err(RetriesExhausted::kind)?;
                let usage = GuardUsage {
                    kind: GuardUsageKind::Data,
                    avoid: &avoid,
                };
                let pick = guards
                    .select_guard(rng, Some(dir), &usage, None, now)
                    .map_err(guard_pick_kind)?;
                let guard = dir.by_ids(&pick.ids).ok_or(Kind::NoPath)?;
                let path = hs_path(rng, dir, guard, Some(vanguards), terminal, target_ids)
                    .map_err(path_kind)?;
                Ok::<_, Kind>((path, pick.request))
            })
            .map_err(|_| Kind::TorDirectoryError)??;
        let (path, request) = chosen;
        let mut hops = Vec::new();
        for index in path {
            hops.push(
                net.hop(index, Some(&EMPTY_EXTENSIONS))
                    .ok_or(Kind::NoPath)?,
            );
        }
        hops.extend(target);
        request_hops(&mut hops, &net.param_pairs());
        let params = onion_params(net, hops.last());
        self.store_guards();
        self.launch(Launch {
            purpose,
            hops,
            guard: Some(request),
            params,
            isolation: None,
            exit_ports: Vec::new(),
        })
    }

    pub(crate) fn onion_circuit_built(&mut self, circ: CircId) {
        match self.onions.by_circ(circ) {
            Some((id, Role::Rend)) => self.establish_rendezvous(id, circ),
            Some((id, Role::Intro)) => self.introduce(id, circ),
            Some((_, Role::Describe)) | None => {}
        }
    }

    fn establish_rendezvous(&mut self, id: ConnectId, circ: CircId) {
        let timeout_ms = self
            .cbt
            .timeouts(Action::RoundTrip { length: REND_HOPS })
            .close_ms;
        let deadline_ms = self.now.mono_ms.saturating_add(timeout_ms);
        let Some(rend) = self.introducing(id).and_then(|i| i.rend.as_mut()) else {
            return;
        };
        let cookie = rend.cookie;
        rend.step = RendStep::Establishing { deadline_ms };
        let sent = self.send_relay(
            circ,
            REND_HOP,
            RelayCommand::EstablishRendezvous,
            0,
            &cookie,
        );
        if let Err(kind) = sent {
            self.drop_rend(id);
            self.attempt_failed(id, AttemptFailure::RendezvousEstablish(kind), true);
        }
    }

    fn introduce(&mut self, id: ConnectId, circ: CircId) {
        let entropy = self.rng.array::<KEY_LEN>();
        let timeout_ms = self
            .cbt
            .timeouts(Action::RoundTrip {
                length: TARGET_HOPS,
            })
            .close_ms;
        let deadline_ms = self.now.mono_ms.saturating_add(timeout_ms);
        let Some(Connect {
            phase: Phase::Introducing(introducing),
            blinded,
            ..
        }) = self.onions.map.get_mut(&id)
        else {
            return;
        };
        let built = introducing_message(introducing, blinded, entropy);
        let Some((body, sent)) = built else {
            return self.attempt_failed(
                id,
                AttemptFailure::IntroductionExchange(Kind::Internal),
                true,
            );
        };
        if let Some(intro) = introducing.intro.as_mut() {
            intro.step = IntroStep::AwaitAck { deadline_ms, sent };
        }
        let result = self.send_relay(circ, TARGET_HOP, RelayCommand::Introduce1, 0, &body);
        if let Err(kind) = result {
            self.attempt_failed(id, AttemptFailure::IntroductionExchange(kind), true);
        }
    }

    pub(crate) fn onion_relay(
        &mut self,
        circ: CircId,
        command: Option<RelayCommand>,
        data: &[u8],
    ) -> bool {
        let Some((id, role)) = self.onions.by_circ(circ) else {
            return false;
        };
        match (role, command) {
            (Role::Rend, Some(RelayCommand::RendezvousEstablished)) => {
                self.rendezvous_established(id);
            }
            (Role::Intro, Some(RelayCommand::IntroduceAck)) => self.introduce_acked(id, data),
            (Role::Rend, Some(RelayCommand::Rendezvous2)) => self.rendezvous(id, circ, data),
            _ => return false,
        }
        true
    }

    fn rendezvous_established(&mut self, id: ConnectId) {
        let now_ms = self.now.mono_ms;
        let Some(rend) = self.introducing(id).and_then(|i| i.rend.as_mut()) else {
            return;
        };
        if !matches!(rend.step, RendStep::Establishing { .. }) {
            self.drop_rend(id);
            let failure = AttemptFailure::RendezvousEstablish(Kind::TorProtocolViolation);
            return self.attempt_failed(id, failure, true);
        }
        rend.step = RendStep::Established { early: None };
        let elapsed_ms = now_ms.saturating_sub(rend.started_ms);
        let isolation = self.onion_isolation(id);
        self.span_in(
            isolation,
            Component::Onion,
            "rendezvous-established",
            elapsed_ms,
            "",
        );
        self.attempt_step(id);
    }

    fn introduce_acked(&mut self, id: ConnectId, data: &[u8]) {
        let timeout_ms = self.rendezvous_timeout_ms();
        let now_ms = self.now.mono_ms;
        let Some(introducing) = self.introducing(id) else {
            return;
        };
        let Some(intro) = introducing.intro.take() else {
            return;
        };
        let IntroStep::AwaitAck { sent, .. } = intro.step else {
            self.retire_circuit(intro.circ);
            let failure = AttemptFailure::IntroductionExchange(Kind::TorProtocolViolation);
            return self.attempt_failed(id, failure, true);
        };
        self.retire_circuit(intro.circ);
        let Ok(status) = rend::introduce_ack(data) else {
            let failure = AttemptFailure::IntroductionExchange(Kind::TorProtocolViolation);
            return self.attempt_failed(id, failure, true);
        };
        let accepted = status == AckStatus::Success || sim_canary!("client-onion-ack-ignored");
        if !accepted {
            return self.attempt_failed(id, AttemptFailure::IntroductionFailed(status), true);
        }
        self.span_in(
            self.onion_isolation(id),
            Component::Onion,
            "intro",
            now_ms.saturating_sub(intro.started_ms),
            "",
        );
        let Some(rend) = self.introducing(id).and_then(|i| i.rend.as_mut()) else {
            return;
        };
        let deadline_ms = now_ms.saturating_add(timeout_ms);
        let step = core::mem::replace(&mut rend.step, RendStep::Joining { deadline_ms, sent });
        let circ = rend.circ;
        if let RendStep::Established { early: Some(early) } = step {
            self.rendezvous(id, circ, &early);
        }
    }

    fn rendezvous_timeout_ms(&mut self) -> u64 {
        let build_ms = self
            .cbt
            .timeouts(Action::BuildCircuit {
                length: PEER_REND_HOPS_MAX,
            })
            .close_ms;
        let one_way_ms = self
            .cbt
            .timeouts(Action::OneWay {
                length: PEER_REND_HOPS_MAX + REND_HOPS - 1,
            })
            .close_ms;
        build_ms
            .saturating_mul(PEER_CIRC_RETRIES_MAX)
            .saturating_add(one_way_ms)
    }

    fn rendezvous(&mut self, id: ConnectId, circ: CircId, data: &[u8]) {
        let Some(rend) = self.introducing(id).and_then(|i| i.rend.as_mut()) else {
            return;
        };
        if let RendStep::Established {
            early: early @ None,
        } = &mut rend.step
        {
            *early = Some(data.to_vec());
            return;
        }
        let Some(rend) = self.introducing(id).and_then(|i| i.rend.take()) else {
            return;
        };
        let RendStep::Joining { sent, .. } = rend.step else {
            self.retire_circuit(rend.circ);
            let failure =
                AttemptFailure::RendezvousCompletionCircuitError(Kind::TorProtocolViolation);
            return self.attempt_failed(id, failure, true);
        };
        let Ok(mut reader) = sent.finish(data) else {
            self.retire_circuit(rend.circ);
            return self.attempt_failed(id, AttemptFailure::RendezvousCompletionHandshake, true);
        };
        let mut material = [0u8; MATERIAL_LEN];
        reader.squeeze(&mut material);
        let joined = self.join_virtual(circ, &material);
        material.fill(0);
        if let Err(kind) = joined {
            self.retire_circuit(rend.circ);
            let failure = AttemptFailure::RendezvousCompletionCircuitError(kind);
            return self.attempt_failed(id, failure, true);
        }
        let Some(connect) = self.onions.map.remove(&id) else {
            return;
        };
        if let Some(circ) = self.circs.get_mut(circ) {
            circ.onion = Some(connect.identity);
            circ.isolation = Some(connect.isolation);
        }
        let elapsed_ms = self.now.mono_ms.saturating_sub(connect.started_ms);
        let isolation = Some(connect.isolation);
        self.span_in(isolation, Component::Onion, "rendezvous", elapsed_ms, "");
        self.serve_pending();
    }

    fn join_virtual(&mut self, id: CircId, material: &[u8; MATERIAL_LEN]) -> Result<(), Kind> {
        let circ = self.circs.get(id).ok_or(Kind::CircuitCollapse)?;
        let (conn, wire) = (circ.conn, circ.wire().ok_or(Kind::CircuitCollapse)?);
        self.chans
            .get_mut(conn)
            .and_then(super::chan::Chan::conn)
            .and_then(crate::conn::Conn::split)
            .and_then(|(mux, _)| mux.tunnel(wire))
            .ok_or(Kind::CircuitCollapse)?
            .circuit
            .join_virtual(material)
            .map_err(|error| error.kind())?;
        if let Some(circ) = self.circs.get_mut(id) {
            circ.joined = true;
            circ.params.use_fixed_window();
            circ.cc = Some(CongestionControl::new(&circ.params));
        }
        Ok(())
    }

    fn connect_failed(&mut self, id: ConnectId, kind: Kind) {
        let Some(connect) = self.onions.map.remove(&id) else {
            return;
        };
        let isolation = Some(connect.isolation);
        self.span_in(isolation, Component::Onion, "failed", 0, kind.name());
        match connect.phase {
            Phase::Describing(describing) => {
                if let Some(circ) = describing.circ {
                    self.retire_circuit(circ);
                }
            }
            Phase::Introducing(introducing) => {
                for circ in introducing
                    .rend
                    .map(|rend| rend.circ)
                    .into_iter()
                    .chain(introducing.intro.map(|intro| intro.circ))
                {
                    self.retire_circuit(circ);
                }
            }
        }
        self.onion_pending_failed(&connect.identity, connect.isolation, kind);
        self.defer(Work::ServePending);
    }

    pub(crate) fn onions_lost(&mut self, circ: CircId, kind: Kind) {
        let Some((id, role)) = self.onions.by_circ(circ) else {
            return;
        };
        let Some(introducing) = self.introducing(id) else {
            return;
        };
        let failure = match role {
            Role::Describe => return,
            Role::Rend => {
                let Some(rend) = introducing.rend.take() else {
                    return;
                };
                match rend.step {
                    RendStep::Building => {
                        AttemptFailure::RendezvousCircuitObtain(kind, RetryTime::AfterWaiting)
                    }
                    RendStep::Establishing { .. } => AttemptFailure::RendezvousEstablish(kind),
                    RendStep::Established { .. } if introducing.intro.is_none() => {
                        return self.attempt_step(id);
                    }
                    RendStep::Established { .. } | RendStep::Joining { .. } => {
                        AttemptFailure::RendezvousCompletionCircuitError(kind)
                    }
                }
            }
            Role::Intro => {
                let Some(intro) = introducing.intro.take() else {
                    return;
                };
                match intro.step {
                    IntroStep::Building => {
                        AttemptFailure::IntroductionCircuitObtain(kind, RetryTime::AfterWaiting)
                    }
                    IntroStep::AwaitAck { .. } => AttemptFailure::IntroductionExchange(kind),
                }
            }
        };
        self.attempt_failed(id, failure, true);
    }

    pub(crate) fn expire_onions(&mut self) {
        let now_ms = self.now.mono_ms;
        let mut expired: Vec<(ConnectId, AttemptFailure)> = Vec::new();
        for (id, connect) in &self.onions.map {
            let Phase::Introducing(introducing) = &connect.phase else {
                continue;
            };
            match introducing.rend.as_ref().map(|rend| &rend.step) {
                Some(RendStep::Establishing { deadline_ms }) if *deadline_ms <= now_ms => {
                    expired.push((*id, AttemptFailure::RendezvousEstablishTimeout));
                }
                Some(RendStep::Joining { deadline_ms, .. })
                    if *deadline_ms <= now_ms
                        && !sim_canary!("client-onion-rend-never-expires") =>
                {
                    expired.push((*id, AttemptFailure::RendezvousCompletionTimeout));
                }
                _ => {}
            }
            if let Some(IntroStep::AwaitAck { deadline_ms, .. }) =
                introducing.intro.as_ref().map(|intro| &intro.step)
                && *deadline_ms <= now_ms
            {
                expired.push((*id, AttemptFailure::IntroductionTimeout));
            }
        }
        for (id, failure) in expired {
            if failure != AttemptFailure::IntroductionTimeout {
                self.drop_rend(id);
            }
            self.attempt_failed(id, failure, true);
        }
    }
}

fn introducing_message(
    introducing: &Introducing,
    blinded: &Blinded,
    entropy: [u8; KEY_LEN],
) -> Option<(Vec<u8>, HsNtorSent)> {
    let intro = introducing.intros.get(introducing.current?)?;
    let rend = introducing.rend.as_ref()?;
    let point = rend.point.as_ref()?;
    let client = HsNtorClient::start(
        ServiceKeys {
            enc_key: intro.enc_key,
            auth_key: intro.auth_key,
            subcredential: blinded.subcredential,
        },
        entropy,
    );
    let rendezvous = RendezvousPoint {
        onion_key: point.onion_key,
        link_specifiers: &point.link_specifiers,
    };
    rend::introduce1(client, &intro.auth_key, &rend.cookie, &rendezvous).ok()
}
