use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use core::cell::Cell;
use core::net::{IpAddr, SocketAddr};

use super::fetch::{Doc, FetchError, Source};
use super::mdfetch::MdFetch;
use super::netdir::{HeldMd, NetDir, NetMd, md_of};
use super::preemptive::Preemptive;
use super::progress::{self, ConnStatus, DirStatus, SKEW_NOTEWORTHY_MS};
use super::span::Component;
use super::{Client, Key, Now, Output, Transport};
use crate::channel::Skew;
use crate::dir::{
    self, AuthCert, Consensus, MD_DIGEST_LEN, ProtoKind, Protocols, VerifiedAuthCert, VerifyError,
};
use crate::kind::Kind;
use crate::path::guard::{GuardUsage, GuardUsageKind};
use crate::path::manager::PickError;
use crate::path::relay::RelayIds;
use crate::rng::RetriesExhausted;

pub(crate) const DIR_ATTEMPTS_MAX: u32 = 8;
pub(crate) const TEXT_LEN_MAX: usize = dir::DOCUMENTS_LEN_MAX;
const MD_TEXT_MARGIN_DIVISOR: usize = 4;
const LOADED_MDS_CHUNK_LEN: usize = 512;
pub(crate) const CERTS_MAX: usize = dir::AUTHORITY_ENTRIES_MAX;
pub(crate) const CONSENSUS_RACE_MAX: usize = 3;
pub(crate) const TRIED_SOURCES_MAX: usize = 64;
pub(crate) const DIR_REFUNDS_MAX: u32 = 32;
pub(crate) const REFRESH_RETRY_S: u64 = 60;
pub const BOOT_RESTARTS_MAX: u32 = 128;
pub const SKEW_RELAYS_MIN: usize = 3;
pub(crate) const RESTART_DELAY_MIN_MS: u64 = 1_000;
const RESTART_DELAY_GROWTH: u64 = 3;
pub(crate) const RESTART_DELAY_MAX_MS: u64 = REFRESH_RETRY_S * MS_PER_S;
const MS_PER_S: u64 = 1_000;
pub const ATTEMPT_OUTLIVED: &str = "a bootstrap attempt's directory work outlived it";

const SUPPORTED: [(ProtoKind, u64); 11] = [
    (ProtoKind::Link, 0b11_0000),
    (ProtoKind::LinkAuth, 0b1000),
    (ProtoKind::Relay, crate::circuit::RELAY_PROTOCOLS),
    (ProtoKind::HSIntro, 0b11_0000),
    (ProtoKind::HSRend, 0b100),
    (ProtoKind::HSDir, 0b100),
    (ProtoKind::DirCache, 0b100),
    (ProtoKind::Desc, 0b1_1100),
    (ProtoKind::Microdesc, 0b1100),
    (ProtoKind::Cons, 0b100),
    (ProtoKind::FlowCtrl, 0b110),
];

pub(crate) struct Idle {
    started_ms: u64,
}
pub(crate) struct Loading {
    started_ms: u64,
}
pub(crate) struct FetchConsensus {
    started_ms: u64,
}
pub(crate) struct FetchCerts {
    started_ms: u64,
    want: u16,
}
pub(crate) struct FetchMicrodescs {
    started_ms: u64,
    want: u32,
}
pub(crate) struct Ready {
    started_ms: u64,
    refresh_at: Deadline,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Deadline {
    wall_s: u64,
    mono_ms: u64,
}

impl Deadline {
    fn after_s(now: Now, delay_s: u64) -> Self {
        Self {
            wall_s: now.wall_s.saturating_add(delay_s),
            mono_ms: now.mono_ms.saturating_add(delay_s.saturating_mul(MS_PER_S)),
        }
    }

    fn passed(self, now: Now) -> bool {
        now.wall_s >= self.wall_s || now.mono_ms >= self.mono_ms
    }
}
pub(crate) struct Blocked {
    started_ms: u64,
}
pub(crate) struct Waiting {
    started_ms: u64,
    restart_at_ms: u64,
    kind: Kind,
    detail: &'static str,
}

#[derive(Clone, Copy)]
struct Retry {
    restarts: u32,
    delay_ms: u64,
    kind: Kind,
    detail: &'static str,
}

pub(crate) enum Phase {
    Idle(Idle),
    Loading(Loading),
    Consensus(FetchConsensus),
    Certs(FetchCerts),
    Microdescs(FetchMicrodescs),
    Ready(Ready),
    Waiting(Waiting),
    Blocked(Blocked),
}

impl Phase {
    fn name(&self) -> &'static str {
        match self {
            Self::Idle(_) => "idle",
            Self::Loading(_) => "load-state",
            Self::Consensus(_) => "consensus",
            Self::Certs(_) => "authority-certs",
            Self::Microdescs(_) => "microdescs",
            Self::Ready(_) => "ready",
            Self::Waiting(_) => "waiting",
            Self::Blocked(_) => "blocked",
        }
    }

    fn started_ms(&self) -> u64 {
        match self {
            Self::Idle(Idle { started_ms })
            | Self::Loading(Loading { started_ms })
            | Self::Consensus(FetchConsensus { started_ms })
            | Self::Certs(FetchCerts { started_ms, .. })
            | Self::Microdescs(FetchMicrodescs { started_ms, .. })
            | Self::Ready(Ready { started_ms, .. })
            | Self::Waiting(Waiting { started_ms, .. })
            | Self::Blocked(Blocked { started_ms }) => *started_ms,
        }
    }

    fn block(self, now_ms: u64) -> (Blocked, u64) {
        let elapsed_ms = now_ms.saturating_sub(self.started_ms());
        (Blocked { started_ms: now_ms }, elapsed_ms)
    }

    fn wait(self, now_ms: u64, retry: Retry) -> (Waiting, u64) {
        let elapsed_ms = now_ms.saturating_sub(self.started_ms());
        let waiting = Waiting {
            started_ms: now_ms,
            restart_at_ms: now_ms.saturating_add(retry.delay_ms),
            kind: retry.kind,
            detail: retry.detail,
        };
        (waiting, elapsed_ms)
    }
}

fn elapsed(started_ms: u64, now_ms: u64) -> u64 {
    now_ms.saturating_sub(started_ms)
}

impl Idle {
    fn load(self, now_ms: u64) -> (Loading, u64) {
        (
            Loading { started_ms: now_ms },
            elapsed(self.started_ms, now_ms),
        )
    }
}

impl Blocked {
    fn load(self, now_ms: u64) -> (Loading, u64) {
        (
            Loading { started_ms: now_ms },
            elapsed(self.started_ms, now_ms),
        )
    }
}

impl Waiting {
    fn load(self, now_ms: u64) -> (Loading, u64) {
        (
            Loading { started_ms: now_ms },
            elapsed(self.started_ms, now_ms),
        )
    }
}

impl Loading {
    fn fetch(self, now_ms: u64) -> (FetchConsensus, u64) {
        let next = FetchConsensus { started_ms: now_ms };
        (next, elapsed(self.started_ms, now_ms))
    }
}

impl FetchConsensus {
    fn need_certs(self, want: u16, now_ms: u64) -> (FetchCerts, u64) {
        let next = FetchCerts {
            started_ms: now_ms,
            want,
        };
        (next, elapsed(self.started_ms, now_ms))
    }

    fn accepted(self, want: u32, now_ms: u64) -> (FetchMicrodescs, u64) {
        let next = FetchMicrodescs {
            started_ms: now_ms,
            want,
        };
        (next, elapsed(self.started_ms, now_ms))
    }
}

impl FetchCerts {
    fn refetch(self, now_ms: u64) -> (FetchConsensus, u64) {
        let next = FetchConsensus { started_ms: now_ms };
        (next, elapsed(self.started_ms, now_ms))
    }

    fn accepted(self, want: u32, now_ms: u64) -> (FetchMicrodescs, u64) {
        FetchConsensus {
            started_ms: self.started_ms,
        }
        .accepted(want, now_ms)
    }
}

impl FetchMicrodescs {
    fn ready(self, now_ms: u64, refresh_at: Deadline) -> (Ready, u64) {
        let next = Ready {
            started_ms: now_ms,
            refresh_at,
        };
        (next, elapsed(self.started_ms, now_ms))
    }
}

impl FetchConsensus {
    fn unchanged(self, now_ms: u64, refresh_at: Deadline) -> (Ready, u64) {
        let next = Ready {
            started_ms: now_ms,
            refresh_at,
        };
        (next, elapsed(self.started_ms, now_ms))
    }
}

impl Ready {
    fn refresh(self, now_ms: u64) -> (FetchConsensus, u64) {
        let next = FetchConsensus { started_ms: now_ms };
        (next, elapsed(self.started_ms, now_ms))
    }
}

#[derive(Default)]
struct SkewSeen {
    relays: Vec<[u8; 20]>,
    untimely_certs: bool,
}

pub(crate) struct Boot {
    phase: Phase,
    pub(crate) net: Option<NetDir>,
    consensus_text: String,
    pending_consensus: Option<String>,
    pending_net: Option<NetDir>,
    certs_text: String,
    mds_text: String,
    loaded_mds: Option<String>,
    pub(super) mds_whole: bool,
    pub(super) md: MdFetch,
    pub(super) attempts: u32,
    pub(super) refunds: u32,
    pub(super) tried: Vec<[u8; 20]>,
    retry: Option<Retry>,
    pub(super) attempt_failure: Option<Kind>,
    conn: ConnStatus,
    skew: Skew,
    skew_seen: SkewSeen,
    pub(super) announced: bool,
    usable: bool,
    in_use: Option<DirStatus>,
    began_ms: u64,
    pub(super) preemptive: Preemptive,
    last_text: String,
}

impl Boot {
    pub(crate) fn new() -> Self {
        Self {
            phase: Phase::Idle(Idle { started_ms: 0 }),
            net: None,
            consensus_text: String::new(),
            pending_consensus: None,
            pending_net: None,
            certs_text: String::new(),
            mds_text: String::new(),
            loaded_mds: None,
            mds_whole: false,
            md: MdFetch::new(),
            attempts: 0,
            refunds: 0,
            tried: Vec::new(),
            retry: None,
            attempt_failure: None,
            conn: ConnStatus::Unknown,
            skew: Skew::None,
            skew_seen: SkewSeen::default(),
            announced: false,
            usable: false,
            in_use: None,
            began_ms: 0,
            preemptive: Preemptive::new(),
            last_text: String::new(),
        }
    }

    pub(crate) fn preemptive_wake_ms(&self) -> Option<u64> {
        self.usable.then(|| self.preemptive.wake_ms())
    }

    pub(crate) fn is_usable(&self) -> bool {
        self.usable
    }

    pub(crate) fn restart_at_ms(&self) -> Option<u64> {
        match &self.phase {
            Phase::Waiting(waiting) => Some(waiting.restart_at_ms),
            _ => None,
        }
    }

    pub(crate) fn waiting(&self) -> Option<(Kind, &'static str)> {
        let waited = !self.usable || sim_canary!("client-keeps-boot-reason");
        self.retry
            .filter(|_| waited)
            .map(|retry| (retry.kind, retry.detail))
    }

    #[cfg(feature = "sim")]
    pub(crate) fn restarts(&self) -> u32 {
        self.retry.map_or(0, |retry| retry.restarts)
    }

    pub(crate) fn refresh_at_ms(&self) -> Option<u64> {
        match &self.phase {
            Phase::Ready(ready) => Some(ready.refresh_at.mono_ms),
            _ => None,
        }
    }

    pub(super) fn fetching_microdescs(&self) -> bool {
        matches!(self.phase, Phase::Microdescs(_))
    }

    fn refreshing(&self) -> bool {
        self.usable
            && !matches!(
                self.phase,
                Phase::Ready(_) | Phase::Waiting(_) | Phase::Blocked(_)
            )
    }

    pub(crate) fn consensus_text(&self) -> &str {
        &self.consensus_text
    }

    pub(crate) fn take_consensus_text(&mut self) -> String {
        core::mem::take(&mut self.consensus_text)
    }

    pub(crate) fn certs_text(&self) -> &str {
        &self.certs_text
    }

    pub(crate) fn mds_text(&self) -> &str {
        &self.mds_text
    }

    pub(crate) fn take_mds_text(&mut self) -> String {
        core::mem::take(&mut self.mds_text)
    }

    pub(crate) fn set_whole_mds(&mut self, text: String) {
        self.mds_text = text;
        self.mds_whole = true;
    }

    pub(crate) fn reloading(&self) -> bool {
        self.pending_net.is_some()
    }

    fn dir_status(&self) -> DirStatus {
        match &self.phase {
            Phase::Waiting(waiting) if !sim_canary!("client-wait-status-silent") => {
                DirStatus::Waiting {
                    kind: waiting.kind,
                    detail: waiting.detail,
                }
            }
            Phase::Idle(_) | Phase::Loading(_) | Phase::Waiting(_) | Phase::Blocked(_) => {
                DirStatus::Idle
            }
            Phase::Consensus(_) => DirStatus::Consensus,
            Phase::Certs(certs) => DirStatus::Certs {
                have: 0,
                want: certs.want,
            },
            Phase::Microdescs(mds) => DirStatus::Microdescs {
                have: self
                    .net
                    .as_ref()
                    .map_or(0, |net| u32::try_from(net.md_count()).unwrap_or(u32::MAX)),
                want: mds.want,
            },
            Phase::Ready(_) => self.net_status(),
        }
    }

    fn net_status(&self) -> DirStatus {
        self.net
            .as_ref()
            .map_or(DirStatus::Idle, |net| DirStatus::Usable {
                fresh_until_s: net.fresh_until_s,
                valid_until_s: net.valid_until_s,
            })
    }

    fn dir_statuses(&self) -> (DirStatus, Option<DirStatus>) {
        let phase = self.dir_status();
        match self.in_use {
            Some(in_use) if self.refreshing() && !sim_canary!("client-refresh-hides-directory") => {
                (in_use, Some(phase))
            }
            _ => (phase, None),
        }
    }
}

fn missing_protocols(required: &Protocols<'_>) -> bool {
    if !required.unknown().is_empty() {
        return true;
    }
    SUPPORTED
        .iter()
        .map(|(kind, _)| *kind)
        .chain([ProtoKind::Padding, ProtoKind::Conflux])
        .any(|kind| {
            let ours = SUPPORTED
                .iter()
                .find(|(supported, _)| *supported == kind)
                .map_or(0, |(_, mask)| *mask);
            required.known_mask(kind) & !ours != 0
        })
}

fn verified_certs<'a>(
    text: &'a str,
    authorities: &[[u8; 20]],
    now_s: u64,
) -> Vec<VerifiedAuthCert<'a>> {
    dir::authcerts(text)
        .filter_map(|document| document.parsed.ok())
        .filter_map(|cert: AuthCert<'_>| cert.verify_by(now_s, authorities).ok())
        .take(CERTS_MAX)
        .collect()
}

fn untimely_certs(text: &str, authorities: &[[u8; 20]], now_s: u64) -> bool {
    dir::authcerts(text)
        .filter_map(|document| document.parsed.ok())
        .take(CERTS_MAX)
        .any(|cert: AuthCert<'_>| {
            matches!(
                cert.verify_by(now_s, authorities),
                Err(VerifyError::NotYetValid | VerifyError::Expired)
            )
        })
}

pub(super) fn judge(
    text: &str,
    certs_text: &str,
    authorities: &[[u8; 20]],
    now_s: u64,
    skew: Skew,
    untimely: bool,
) -> Verdict {
    let Ok(consensus) = Consensus::parse(text) else {
        return Verdict::Rejected(Kind::TorDirectoryError);
    };
    let certs = verified_certs(certs_text, authorities, now_s);
    match consensus.verify_signatures_by(&certs, authorities) {
        Ok(()) => {}
        Err(_) if sim_canary!("client-skip-signatures") => {}
        Err(VerifyError::InsufficientSignatures { .. })
            if skew.magnitude_ms() > SKEW_NOTEWORTHY_MS
                && untimely
                && !sim_canary!("client-slow-clock-waits-for-certs") =>
        {
            return Verdict::Rejected(Kind::ClockSkew);
        }
        Err(VerifyError::InsufficientSignatures { .. }) => {
            let missing: Vec<([u8; 20], [u8; 20])> = consensus
                .signatures
                .iter()
                .filter(|signature| authorities.contains(&signature.identity))
                .filter(|signature| {
                    !certs.iter().any(|cert| {
                        cert.identity() == signature.identity
                            && cert.signing_key_digest() == signature.signing_key_digest
                    })
                })
                .map(|signature| (signature.identity, signature.signing_key_digest))
                .take(CERTS_MAX)
                .collect();
            if missing.is_empty() {
                return Verdict::Rejected(Kind::TorDirectoryError);
            }
            return Verdict::NeedCerts(missing);
        }
        Err(_) => return Verdict::Rejected(Kind::TorDirectoryError),
    }
    if consensus.check_lifetime(now_s).is_err() && !sim_canary!("client-skip-lifetime") {
        let skewed = skew.magnitude_ms() > SKEW_NOTEWORTHY_MS
            && !sim_canary!("client-skew-reads-directory-error");
        return Verdict::Rejected(if skewed {
            Kind::ClockSkew
        } else {
            Kind::TorDirectoryError
        });
    }
    if missing_protocols(&consensus.required_client_protocols())
        && !sim_canary!("client-ignore-protocols")
    {
        return Verdict::Rejected(Kind::SoftwareDeprecated);
    }
    Verdict::Accepted(NetDir::new(&consensus))
}

#[expect(
    clippy::large_enum_variant,
    reason = "a verdict is matched as soon as it is returned and never stored"
)]
pub(super) enum Verdict {
    Accepted(NetDir),
    NeedCerts(Vec<([u8; 20], [u8; 20])>),
    Rejected(Kind),
}

impl<T: Transport> Client<T> {
    fn take_phase(&mut self) -> Phase {
        core::mem::replace(&mut self.boot.phase, Phase::Idle(Idle { started_ms: 0 }))
    }

    fn enter(&mut self, left: &'static str, elapsed_ms: u64, phase: Phase) {
        self.span_elapsed(Component::Boot, left, elapsed_ms, "");
        self.boot.phase = phase;
        self.progress();
    }

    pub(crate) fn bootstrap(&mut self) {
        match self.boot.phase {
            Phase::Waiting(_) if !sim_canary!("client-open-cuts-boot-wait") => return,
            Phase::Idle(_) | Phase::Blocked(_) => self.boot.retry = None,
            _ => {}
        }
        self.begin_boot();
    }

    fn begin_boot(&mut self) {
        let now_ms = self.now.mono_ms;
        let phase = self.take_phase();
        let left = phase.name();
        let (loading, elapsed_ms) = match phase {
            Phase::Idle(idle) => idle.load(now_ms),
            Phase::Blocked(blocked) => blocked.load(now_ms),
            Phase::Waiting(waiting) => {
                assert!(!self.fetches.has_boot_docs(), "{ATTEMPT_OUTLIVED}");
                assert!(!self.boot.md.remaining(), "{ATTEMPT_OUTLIVED}");
                waiting.load(now_ms)
            }
            other => {
                self.boot.phase = other;
                return;
            }
        };
        self.boot.attempts = 0;
        self.boot.refunds = 0;
        self.boot.tried.clear();
        self.boot.attempt_failure = None;
        if !self.boot.announced {
            self.boot.began_ms = now_ms;
        }
        self.enter(left, elapsed_ms, Phase::Loading(loading));
        self.load_all();
    }

    pub(crate) fn boot_block(&mut self, kind: Kind, detail: &str) {
        if matches!(self.boot.phase, Phase::Blocked(_)) {
            return;
        }
        let phase = self.take_phase();
        let left = phase.name();
        let (blocked, elapsed_ms) = phase.block(self.now.mono_ms);
        self.boot.usable = false;
        self.enter(left, elapsed_ms, Phase::Blocked(blocked));
        self.fail(None, kind, detail);
        self.fail_pending(kind);
    }

    pub(super) fn boot_retry_later(&mut self, kind: Kind, detail: &'static str) {
        let kind = self.boot.attempt_failure.unwrap_or(kind);
        let restarts = self.boot.retry.map_or(0, |retry| retry.restarts);
        if restarts >= self.config.boot_restarts_max || sim_canary!("client-boot-blocks-at-once") {
            return self.boot_block(kind, detail);
        }
        let Some(delay_ms) = self.restart_delay_ms() else {
            return self.boot_block(kind, detail);
        };
        let retry = Retry {
            restarts: restarts + 1,
            delay_ms,
            kind,
            detail,
        };
        self.boot.retry = Some(retry);
        if !sim_canary!("client-wait-keeps-fetches") {
            self.cancel_boot_fetches();
            self.md_drop();
        }
        let phase = self.take_phase();
        let left = phase.name();
        let (waiting, elapsed_ms) = phase.wait(self.now.mono_ms, retry);
        self.span(Component::Boot, "restart-wait", kind.name());
        self.enter(left, elapsed_ms, Phase::Waiting(waiting));
        self.expire_held();
    }

    fn restart_delay_ms(&mut self) -> Option<u64> {
        let low_ms = RESTART_DELAY_MIN_MS;
        let last_ms = self.boot.retry.map_or(0, |retry| retry.delay_ms);
        let grown_ms = (low_ms + 1).max(last_ms.saturating_mul(RESTART_DELAY_GROWTH));
        let high_ms = if sim_canary!("client-boot-wait-uncapped") {
            grown_ms
        } else {
            grown_ms.min(RESTART_DELAY_MAX_MS + 1)
        };
        let offset_ms = self.rng.below(high_ms - low_ms).ok()?;
        if sim_canary!("client-boot-restarts-without-wait") {
            return Some(0);
        }
        Some(low_ms + offset_ms)
    }

    pub(crate) fn boot_loaded(&mut self, key: Key, bytes: Vec<u8>) {
        let result = match key {
            Key::Guards => self.decode_guards(&bytes),
            Key::Cbt => self.decode_cbt(&bytes),
            Key::Consensus => {
                self.boot.pending_consensus = String::from_utf8(bytes).ok();
                Ok(())
            }
            Key::AuthCerts => {
                self.boot.certs_text = String::from_utf8(bytes).unwrap_or_default();
                Ok(())
            }
            Key::Microdescs => {
                self.boot.loaded_mds = Some(self.read_md_file(bytes));
                Ok(())
            }
        };
        if let Err(kind) = result {
            self.boot_block(kind, "Tor state is corrupted");
        }
    }

    pub(crate) fn boot_start(&mut self) {
        let phase = self.take_phase();
        let Phase::Loading(loading) = phase else {
            self.boot.phase = phase;
            return;
        };
        let (consensus, elapsed_ms) = loading.fetch(self.now.mono_ms);
        self.enter("load-state", elapsed_ms, Phase::Consensus(consensus));
        if let Some(text) = self.boot.pending_consensus.take() {
            match self.judge_consensus(&text) {
                Verdict::Accepted(net) => {
                    if sim_canary!("client-keeps-loaded-consensus-text") {
                        self.boot.consensus_text = text;
                    } else {
                        drop(text);
                    }
                    return self.install(net);
                }
                Verdict::Rejected(kind) if sim_canary!("client-bad-stored-consensus-blocks") => {
                    return self.boot_block(kind, "the stored consensus is unusable");
                }
                _ => {}
            }
        }
        self.fetch_doc(Doc::Consensus);
    }

    pub(super) fn pick_source(&mut self, avoid: &[RelayIds]) -> Result<Option<Source>, Kind> {
        if !sim_canary!("client-dir-uses-fallback") {
            match self.guard_source() {
                Ok(source) => return Ok(Some(source)),
                Err(PickError::NeedFallback) => {}
                Err(PickError::RetriesExhausted) => return Err(Kind::Internal),
                Err(PickError::AllGuardsDown { .. } | PickError::TooManyPending) => {
                    return Err(Kind::TransientFailure);
                }
            }
        }
        self.fallback_source(avoid).map_err(RetriesExhausted::kind)
    }

    fn guard_source(&mut self) -> Result<Source, PickError> {
        let usage = GuardUsage {
            kind: GuardUsageKind::OneHopDirectory,
            avoid: &[],
        };
        let now = self.now;
        let guards = &mut self.guards;
        let rng = &mut self.rng;
        let net = self.boot.net.as_ref().filter(|_| self.boot.announced);
        let pick = match net {
            Some(net) => net
                .with_directory(|dir| guards.select_guard(rng, Some(dir), &usage, None, now))
                .unwrap_or(Err(PickError::NeedFallback))?,
            None => guards.select_guard(rng, None, &usage, None, now)?,
        };
        let Some(guard) = self.guards.guards().get(&pick.ids) else {
            return Err(PickError::NeedFallback);
        };
        let (octets, port) = guard.addrs.ipv4;
        Ok(Source {
            ids: pick.ids,
            address: SocketAddr::new(IpAddr::from(octets), port),
            guard: Some(pick.request),
        })
    }

    fn fallback_source(&mut self, avoid: &[RelayIds]) -> Result<Option<Source>, RetriesExhausted> {
        let tried = &self.boot.tried;
        let avoided =
            |fallback: &&super::Fallback| avoid.iter().any(|ids| ids.rsa == fallback.rsa_id);
        let untried = |fallback: &&super::Fallback| !tried.contains(&fallback.rsa_id);
        let mut candidates: Vec<&super::Fallback> = self
            .config
            .fallbacks
            .iter()
            .filter(untried)
            .filter(|fallback| !avoided(fallback))
            .collect();
        if candidates.is_empty() {
            candidates = self.config.fallbacks.iter().filter(untried).collect();
        }
        let Some(count) = u64::try_from(candidates.len())
            .ok()
            .filter(|count| *count > 0)
        else {
            return Ok(None);
        };
        let index = self.rng.below(count)?;
        let fallback = usize::try_from(index)
            .ok()
            .and_then(|index| candidates.get(index));
        Ok(fallback.map(|fallback| Source {
            ids: RelayIds {
                ed25519: fallback.ed_id,
                rsa: fallback.rsa_id,
            },
            address: fallback.address,
            guard: None,
        }))
    }

    fn fetch_doc(&mut self, doc: Doc) {
        if self.boot.attempts >= DIR_ATTEMPTS_MAX && self.boot.refreshing() {
            return self.end_refresh("no directory cache answered");
        }
        let attempts_max = if sim_canary!("client-boot-restarts-early") {
            2
        } else {
            DIR_ATTEMPTS_MAX
        };
        if self.boot.attempts >= attempts_max {
            return self.boot_retry_later(Kind::TorDirectoryError, "no directory cache answered");
        }
        self.boot.attempts += 1;
        let race = doc == Doc::Consensus;
        let picked = if self.boot.announced {
            self.pick_source(&[])
        } else {
            self.md_source(&[], false)
        };
        let started = match picked {
            Ok(Some(source)) => self.start_fetch(doc, source).map(|()| source),
            Ok(None) => Err(Kind::TorDirectoryError),
            Err(kind) => Err(kind),
        };
        let started = match started {
            Ok(source) if race => {
                self.race_consensus(source);
                Ok(())
            }
            other => other.map(drop),
        };
        match started {
            Ok(()) => {}
            Err(_) if self.boot.refreshing() => {
                self.end_refresh("no directory cache can be reached");
            }
            Err(kind) => self.boot_retry_later(kind, "no directory cache can be reached"),
        }
    }

    fn race_consensus(&mut self, first: Source) {
        let fallback = |source: &Source| {
            self.config
                .fallbacks
                .iter()
                .any(|fallback| fallback.rsa_id == source.ids.rsa)
        };
        if !fallback(&first) || sim_canary!("client-consensus-from-one-fallback") {
            return;
        }
        let mut racing = alloc::vec![first.ids];
        for _ in 1..CONSENSUS_RACE_MAX {
            let Ok(Some(source)) = self.fallback_source(&racing) else {
                return;
            };
            if racing.contains(&source.ids) {
                return;
            }
            racing.push(source.ids);
            if self.start_fetch(Doc::Consensus, source).is_err() {
                return;
            }
        }
    }

    pub(crate) fn fetch_done(
        &mut self,
        doc: Doc,
        source: Source,
        result: Result<Vec<u8>, FetchError>,
    ) {
        if let Doc::OnionDescriptor(..) = doc {
            return self.descriptor_fetched(&doc, result);
        }
        if matches!(self.boot.phase, Phase::Waiting(_) | Phase::Blocked(_)) {
            return;
        }
        let body = match result {
            Ok(body) => body,
            Err(error) => return self.fetch_retry(doc, source, error.kind()),
        };
        self.note_dir_cache(&source, true);
        let Ok(text) = String::from_utf8(body) else {
            return self.fetch_retry(doc, source, Kind::TorDirectoryError);
        };
        match doc {
            Doc::Consensus => self.on_consensus(text, source),
            Doc::Certs(_) => self.on_certs(&text, source),
            Doc::CurrentCerts(_) => self.on_prefetched_certs(&text, source),
            Doc::Microdescs(digests) => self.on_microdescs(&text, &digests, source),
            Doc::OnionDescriptor(..) => {}
        }
    }

    pub(super) fn note_dir_cache(&mut self, source: &Source, ok: bool) {
        let now = self.now;
        self.guards
            .note_dir_cache_result(&mut self.rng, &source.ids, ok, now);
        self.store_guards();
    }

    fn fetch_retry(&mut self, doc: Doc, source: Source, kind: Kind) {
        self.span(Component::Boot, "retry", kind.name());
        self.boot.attempt_failure = Some(kind);
        let unreached_guard = kind == Kind::TorAccessFailed
            && (source.guard.is_some() || !sim_canary!("client-unreached-fallback-spends-attempt"));
        let refund = unreached_guard && !sim_canary!("client-unreached-guard-spends-attempt");
        if refund && self.boot.refunds < DIR_REFUNDS_MAX {
            self.boot.refunds += 1;
            self.boot.attempts = self.boot.attempts.saturating_sub(1);
        }
        self.note_dir_cache(&source, false);
        if self.boot.tried.len() < TRIED_SOURCES_MAX {
            self.boot.tried.push(source.ids.rsa);
        }
        match &doc {
            Doc::Microdescs(digests) => return self.md_failed(digests, &source),
            Doc::CurrentCerts(_) => return,
            _ => {}
        }
        if self.fetches.has_doc(&doc) {
            return;
        }
        self.fetch_doc(doc);
    }

    fn is_newer(&self, net: &NetDir) -> bool {
        self.boot
            .net
            .as_ref()
            .is_none_or(|current| net.valid_after_s() > current.valid_after_s())
    }

    fn judge_consensus(&self, text: &str) -> Verdict {
        let now_s = self.now.wall_s;
        let skew = self.boot.skew;
        judge(
            text,
            &self.boot.certs_text,
            &self.config.authorities,
            now_s,
            skew,
            self.boot.skew_seen.untimely_certs,
        )
    }

    fn on_consensus(&mut self, text: String, source: Source) {
        match self.judge_consensus(&text) {
            Verdict::Accepted(net) if self.boot.refreshing() && !self.is_newer(&net) => {
                self.end_refresh("the cache had no newer consensus");
            }
            Verdict::Accepted(net) => {
                self.boot.consensus_text = text;
                self.store_key(Key::Consensus);
                self.install(net);
            }
            Verdict::NeedCerts(missing) => {
                let want = u16::try_from(missing.len()).unwrap_or(u16::MAX);
                let phase = self.take_phase();
                let Phase::Consensus(consensus) = phase else {
                    self.boot.phase = phase;
                    return;
                };
                let (certs, elapsed_ms) = consensus.need_certs(want, self.now.mono_ms);
                self.boot.pending_consensus = Some(text);
                self.enter("consensus", elapsed_ms, Phase::Certs(certs));
                self.fetch_doc(Doc::Certs(missing));
            }
            Verdict::Rejected(kind @ (Kind::SoftwareDeprecated | Kind::ClockSkew)) => {
                self.boot_block(kind, "the consensus cannot be used");
            }
            Verdict::Rejected(kind) => self.fetch_retry(Doc::Consensus, source, kind),
        }
    }

    pub(super) fn certs_unknown(&self) -> Vec<[u8; 20]> {
        let known = verified_certs(
            &self.boot.certs_text,
            &self.config.authorities,
            self.now.wall_s,
        );
        self.config
            .authorities
            .iter()
            .filter(|identity| !known.iter().any(|cert| cert.identity() == **identity))
            .copied()
            .collect()
    }

    fn add_certs(&mut self, text: &str) {
        let authorities = self.config.authorities.clone();
        let now_s = self.now.wall_s;
        let known: Vec<([u8; 20], [u8; 20])> =
            verified_certs(&self.boot.certs_text, &authorities, now_s)
                .iter()
                .map(|cert| (cert.identity(), cert.signing_key_digest()))
                .collect();
        self.boot.skew_seen.untimely_certs |= untimely_certs(text, &authorities, now_s);
        let mut added = String::new();
        for cert in verified_certs(text, &authorities, now_s) {
            if !known.contains(&(cert.identity(), cert.signing_key_digest())) {
                added.push_str(cert_text(text, &cert));
            }
        }
        if self.boot.certs_text.len() + added.len() > TEXT_LEN_MAX {
            self.boot.certs_text.clear();
        }
        self.boot.certs_text.push_str(&added);
        self.store_key(Key::AuthCerts);
    }

    fn on_prefetched_certs(&mut self, text: &str, source: Source) {
        self.add_certs(text);
        if let Some(consensus) = self.boot.pending_consensus.take() {
            self.settle_certs(consensus, source, true);
        }
    }

    fn on_certs(&mut self, text: &str, source: Source) {
        self.add_certs(text);
        let Some(consensus) = self.boot.pending_consensus.take() else {
            return self.refetch_consensus();
        };
        self.settle_certs(consensus, source, false);
    }

    fn settle_certs(&mut self, consensus: String, source: Source, prefetched: bool) {
        match self.judge_consensus(&consensus) {
            Verdict::Accepted(net) => {
                self.boot.consensus_text = consensus;
                self.store_key(Key::Consensus);
                self.cancel_cert_fetches();
                self.install(net);
            }
            Verdict::NeedCerts(missing) if prefetched => {
                self.boot.pending_consensus = Some(consensus);
                if !self.fetches.has_certs() {
                    self.fetch_doc(Doc::Certs(missing));
                }
            }
            Verdict::NeedCerts(missing) => {
                self.boot.pending_consensus = Some(consensus);
                self.fetch_retry(Doc::Certs(missing), source, Kind::TorDirectoryError);
            }
            Verdict::Rejected(kind @ (Kind::SoftwareDeprecated | Kind::ClockSkew)) => {
                self.boot_block(kind, "the consensus cannot be used");
            }
            Verdict::Rejected(kind) => {
                self.refetch_consensus();
                self.span(Component::Boot, "retry", kind.name());
            }
        }
    }

    fn refetch_consensus(&mut self) {
        let phase = self.take_phase();
        let Phase::Certs(certs) = phase else {
            self.boot.phase = phase;
            return;
        };
        let (consensus, elapsed_ms) = certs.refetch(self.now.mono_ms);
        self.enter("authority-certs", elapsed_ms, Phase::Consensus(consensus));
        self.fetch_doc(Doc::Consensus);
    }

    fn install(&mut self, mut net: NetDir) {
        if self.adopt_held(&mut net) {
            return self.install_loaded(net);
        }
        let reload = self.store_loaded() && !sim_canary!("client-skips-stored-microdescs");
        if reload && !self.boot.mds_whole {
            self.boot.pending_net = Some(net);
            return self.load_key(Key::Microdescs);
        }
        self.install_loaded(net);
    }

    fn adopt_held(&mut self, net: &mut NetDir) -> bool {
        let Some(old) = self.boot.net.as_ref() else {
            return false;
        };
        if sim_canary!("client-refresh-forgets-microdescs") {
            return true;
        }
        let adoptable = net.adoptable(old);
        let held = old.md_count();
        if !self.store.md_file_keeps(adoptable.len(), held) {
            return false;
        }
        net.adopt(old, &adoptable);
        true
    }

    pub(crate) fn install_reloaded(&mut self) {
        if let Some(net) = self.boot.pending_net.take() {
            self.install_loaded(net);
        }
    }

    fn install_loaded(&mut self, mut net: NetDir) {
        if let Some(loaded) = self.boot.loaded_mds.take() {
            let kept = add_loaded_mds(&mut net, &loaded);
            self.settle_md_file(&loaded, &kept);
        }
        add_loaded_mds(&mut net, &self.boot.mds_text);
        let missing = net.missing_by_bandwidth();
        let want = u32::try_from(net.relays().len()).unwrap_or(u32::MAX);
        let enough = net.has_enough_paths(self.first_paths_pct())
            && !sim_canary!("client-waits-for-every-microdescriptor");
        self.boot.net = Some(net);
        if self.boot.is_usable() && !sim_canary!("client-refresh-keeps-dropped-guards") {
            self.refresh_guards();
        }
        self.boot.attempts = 0;
        self.boot.refunds = 0;
        self.boot.tried.clear();
        let now_ms = self.now.mono_ms;
        let phase = self.take_phase();
        let left = phase.name();
        let (mds, elapsed_ms) = match phase {
            Phase::Consensus(consensus) => consensus.accepted(want, now_ms),
            Phase::Certs(certs) => certs.accepted(want, now_ms),
            other => {
                self.boot.phase = other;
                return;
            }
        };
        self.enter(left, elapsed_ms, Phase::Microdescs(mds));
        if missing.is_empty() || enough {
            self.boot_ready();
        }
        self.md_begin(&missing);
        if !sim_canary!("client-install-keeps-dir-channels") {
            self.dir_work_done();
        }
    }

    pub(super) fn first_paths_pct(&self) -> u32 {
        if self.boot.is_usable() {
            0
        } else {
            self.config.first_paths_pct
        }
    }

    fn reserve_mds_text(&mut self, added_len: usize, added_count: usize) {
        let needed = self.boot.mds_text.len() + added_len;
        if needed <= self.boot.mds_text.capacity() {
            return;
        }
        let per_md = added_len / added_count.max(1);
        let projected = self.boot.md.digests_left().saturating_mul(per_md);
        let margin = projected / MD_TEXT_MARGIN_DIVISOR;
        let target = needed.saturating_add(projected).saturating_add(margin);
        let target = needed.max(target.min(TEXT_LEN_MAX));
        self.boot
            .mds_text
            .reserve_exact(target - self.boot.mds_text.len());
        assert!(self.boot.mds_text.capacity() >= needed);
    }

    fn on_microdescs(&mut self, text: &str, digests: &[[u8; MD_DIGEST_LEN]], source: Source) {
        let found = parse_mds(text, Some(digests));
        if found.is_empty() {
            return self.md_unanswered(digests, &source);
        }
        let mut added = String::new();
        for document in dir::microdescs(text) {
            if document.parsed.is_ok() && found.contains_key(&dir::microdesc_digest(document.text))
            {
                added.push_str(document.text);
            }
        }
        if self.boot.mds_text.len() + added.len() > TEXT_LEN_MAX {
            self.boot.mds_text.clear();
        }
        self.reserve_mds_text(added.len(), found.len());
        self.boot.mds_text.push_str(&added);
        if let Some(net) = self.boot.net.as_mut() {
            net.add_microdescs(&found);
        }
        self.boot.attempts = 0;
        let unanswered: Vec<[u8; MD_DIGEST_LEN]> = digests
            .iter()
            .filter(|digest| !found.contains_key(*digest))
            .copied()
            .collect();
        self.progress();
        self.md_answered(digests, unanswered);
    }

    pub(super) fn boot_ready(&mut self) {
        let phase = self.take_phase();
        let Phase::Microdescs(mds) = phase else {
            self.boot.phase = phase;
            return;
        };
        let refresh_at = self.pick_refresh_at();
        let (ready, elapsed_ms) = mds.ready(self.now.mono_ms, refresh_at);
        self.boot.usable = true;
        self.boot.in_use = Some(self.boot.net_status());
        self.refresh_guards();
        self.enter("microdescs", elapsed_ms, Phase::Ready(ready));
        if !self.boot.announced {
            self.boot.announced = true;
            let boot_ms = self.now.mono_ms.saturating_sub(self.boot.began_ms);
            self.span_elapsed(Component::Boot, "bootstrap", boot_ms, "");
            self.emit(Output::Bootstrapped);
        }
        self.keep_preemptive();
        self.serve_pending();
    }

    pub(super) fn refresh_guards(&mut self) {
        let now = self.now;
        if let Some(net) = self.boot.net.as_ref() {
            let guards = &mut self.guards;
            let rng = &mut self.rng;
            let updated = net.with_directory(|dir| guards.update(rng, Some(dir), now));
            if let Ok(Err(error)) = updated {
                self.span(Component::Boot, "guards", error.kind().name());
            }
        }
        self.store_guards();
    }

    pub(crate) fn boot_tick(&mut self) {
        if self
            .boot
            .restart_at_ms()
            .is_some_and(|at_ms| self.now.mono_ms >= at_ms)
        {
            self.begin_boot();
        }
        self.md_hedge();
        if !self.boot.is_usable() {
            return;
        }
        let due =
            matches!(&self.boot.phase, Phase::Ready(ready) if ready.refresh_at.passed(self.now));
        if due && !sim_canary!("client-never-refreshes") {
            self.start_refresh();
        }
        if self.now.mono_ms >= self.boot.preemptive.wake_ms() {
            self.keep_preemptive();
        }
    }

    fn pick_refresh_at(&mut self) -> Deadline {
        let Some(net) = self.boot.net.as_ref() else {
            return Deadline::after_s(self.now, REFRESH_RETRY_S);
        };
        let voting_s = net.fresh_until_s.saturating_sub(net.valid_after_s());
        let whole_s = net.valid_until_s.saturating_sub(net.valid_after_s());
        let low_s = voting_s + voting_s * 3 / 4;
        let uncertainty_s = whole_s.saturating_sub(low_s) * 7 / 8;
        let start_s = net.valid_after_s().saturating_add(low_s);
        let Ok(offset_s) = self.rng.below(uncertainty_s.saturating_add(1)) else {
            return Deadline::after_s(self.now, REFRESH_RETRY_S);
        };
        let at_s = start_s.saturating_add(offset_s);
        Deadline::after_s(self.now, at_s.saturating_sub(self.now.wall_s))
    }

    fn start_refresh(&mut self) {
        let phase = self.take_phase();
        let Phase::Ready(ready) = phase else {
            self.boot.phase = phase;
            return;
        };
        let (consensus, elapsed_ms) = ready.refresh(self.now.mono_ms);
        self.boot.attempts = 0;
        self.boot.refunds = 0;
        self.boot.tried.clear();
        self.enter("ready", elapsed_ms, Phase::Consensus(consensus));
        self.fetch_doc(Doc::Consensus);
    }

    fn end_refresh(&mut self, reason: &str) {
        let phase = self.take_phase();
        let Phase::Consensus(consensus) = phase else {
            self.boot.phase = phase;
            return;
        };
        let refresh_at = Deadline::after_s(self.now, REFRESH_RETRY_S);
        let (ready, elapsed_ms) = consensus.unchanged(self.now.mono_ms, refresh_at);
        self.span(Component::Boot, "refresh-deferred", reason);
        self.enter("consensus", elapsed_ms, Phase::Ready(ready));
        if !sim_canary!("client-refresh-keeps-dir-channels") {
            self.dir_work_done();
        }
    }

    pub(crate) fn boot_note_skew(&mut self, skew: Skew) {
        self.boot.skew = skew;
        self.boot.conn = ConnStatus::Working;
        self.progress();
    }

    pub(crate) fn boot_note_channel(&mut self, was_open: bool, kind: Kind, rsa_id: [u8; 20]) {
        if !was_open && self.boot.conn == ConnStatus::Unknown {
            self.boot.conn = ConnStatus::Handshaking;
        }
        if kind != Kind::ClockSkew {
            return;
        }
        let skewed_by = &mut self.boot.skew_seen.relays;
        if !skewed_by.contains(&rsa_id) && skewed_by.len() < SKEW_RELAYS_MIN {
            skewed_by.push(rsa_id);
        }
        let agreed =
            skewed_by.len() >= SKEW_RELAYS_MIN || sim_canary!("client-skew-blocks-on-one-relay");
        let unproven = !self.boot.is_usable() || self.boot.conn != ConnStatus::Working;
        if agreed && unproven {
            self.boot_block(Kind::ClockSkew, "Tor cannot bootstrap: Clock is skewed.");
        }
    }

    pub(crate) fn progress(&mut self) {
        let (dir, next) = self.boot.dir_statuses();
        let text = progress::text(self.boot.conn, dir, next, self.boot.skew);
        if text != self.boot.last_text {
            self.boot.last_text.clone_from(&text);
            self.emit(Output::Progress { text });
        }
    }
}

fn cert_text<'a>(text: &'a str, cert: &VerifiedAuthCert<'_>) -> &'a str {
    dir::authcerts(text)
        .find(|document| {
            document.parsed.as_ref().is_ok_and(|parsed| {
                parsed.fingerprint == cert.identity()
                    && parsed.signing_key_digest() == cert.signing_key_digest()
            })
        })
        .map_or("", |document| document.text)
}

pub(super) struct Kept {
    pub(super) live_bytes: u64,
    pub(super) spans: Vec<(usize, usize)>,
}

fn add_loaded_mds(net: &mut NetDir, text: &str) -> Kept {
    let mut kept = Kept {
        live_bytes: 0,
        spans: Vec::new(),
    };
    let mut documents = dir::microdescs(text).take(super::netdir::MICRODESCS_MAX);
    for _ in 0..super::netdir::MICRODESCS_MAX.div_ceil(LOADED_MDS_CHUNK_LEN) {
        let mut found = BTreeMap::new();
        let mut taken = 0usize;
        for document in documents.by_ref().take(LOADED_MDS_CHUNK_LEN) {
            taken += 1;
            let Ok(md) = document.parsed else {
                continue;
            };
            let loaded = LoadedMd {
                md: md_of(&md),
                start: document.text.as_ptr().addr() - text.as_ptr().addr(),
                len: document.text.len(),
                added: Cell::new(false),
            };
            found.insert(dir::microdesc_digest(document.text), loaded);
        }
        if taken == 0 {
            return kept;
        }
        if sim_canary!("client-skip-md-digest") {
            found = take_strays(found, &net.missing_digests());
        }
        net.add_microdescs(&found);
        for loaded in found.values().filter(|loaded| loaded.added.get()) {
            kept.spans.push((loaded.start, loaded.len));
            kept.live_bytes += u64::try_from(loaded.len).unwrap_or(u64::MAX);
        }
    }
    kept
}

struct LoadedMd {
    md: NetMd,
    start: usize,
    len: usize,
    added: Cell<bool>,
}

impl HeldMd for LoadedMd {
    fn md(&self) -> &NetMd {
        &self.md
    }

    fn mark_added(&self) {
        self.added.set(true);
    }
}

fn take_strays<M>(
    found: BTreeMap<[u8; MD_DIGEST_LEN], M>,
    listed: &[[u8; MD_DIGEST_LEN]],
) -> BTreeMap<[u8; MD_DIGEST_LEN], M> {
    let (kept, strays): (BTreeMap<_, _>, BTreeMap<_, _>) = found
        .into_iter()
        .partition(|(digest, _)| listed.contains(digest));
    let unanswered: Vec<[u8; MD_DIGEST_LEN]> = listed
        .iter()
        .filter(|digest| !kept.contains_key(*digest))
        .copied()
        .collect();
    let mut taken = kept;
    taken.extend(unanswered.into_iter().zip(strays.into_values()));
    taken
}

pub(super) fn parse_mds(
    text: &str,
    wanted: Option<&[[u8; MD_DIGEST_LEN]]>,
) -> BTreeMap<[u8; MD_DIGEST_LEN], NetMd> {
    let mut found = BTreeMap::new();
    let mut strays = Vec::new();
    let sorted = wanted.map(|wanted| {
        let mut sorted = wanted.to_vec();
        crate::order::sort_by_prefix(&mut sorted, crate::order::digest_prefix, |digest| *digest);
        sorted
    });
    for document in dir::microdescs(text).take(super::netdir::MICRODESCS_MAX) {
        let Ok(md) = document.parsed else {
            continue;
        };
        let digest = dir::microdesc_digest(document.text);
        if sorted
            .as_ref()
            .is_some_and(|sorted| sorted.binary_search(&digest).is_err())
        {
            if sim_canary!("client-skip-md-digest") {
                strays.push(md_of(&md));
            }
            continue;
        }
        found.insert(digest, md_of(&md));
    }
    if let Some(wanted) = wanted
        && !strays.is_empty()
    {
        let unanswered: Vec<[u8; MD_DIGEST_LEN]> = wanted
            .iter()
            .filter(|digest| !found.contains_key(*digest))
            .copied()
            .collect();
        found.extend(unanswered.into_iter().zip(strays));
    }
    found
}
