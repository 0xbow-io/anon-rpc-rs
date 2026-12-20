use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;

use super::fetch::{Doc, FetchError, Source};
use super::netdir::{NetDir, NetMd, md_of};
use super::progress::{self, ConnStatus, DirStatus, SKEW_NOTEWORTHY_MS};
use super::span::Component;
use super::{Client, Key, Output, Transport};
use crate::channel::Skew;
use crate::dir::{
    self, AuthCert, Consensus, MD_DIGEST_LEN, ProtoKind, Protocols, VerifiedAuthCert, VerifyError,
};
use crate::kind::Kind;
use crate::path::relay::RelayIds;
use crate::rng::RetriesExhausted;

pub(crate) const DIR_ATTEMPTS_MAX: u32 = 8;
pub(crate) const MD_BATCH_MAX: usize = 500;
pub(crate) const MD_FETCHES_PARALLEL_MAX: usize = 4;
pub(crate) const TEXT_LEN_MAX: usize = dir::DOCUMENTS_LEN_MAX;
pub(crate) const CERTS_MAX: usize = dir::AUTHORITY_ENTRIES_MAX;
pub(crate) const PREEMPTIVE_CIRCUITS: usize = 2;
pub(crate) const PREEMPTIVE_PORT: u16 = 443;
pub(crate) const PREEMPTIVE_INTERVAL_MS: u64 = 10_000;
pub(crate) const TRIED_SOURCES_MAX: usize = 64;

const SUPPORTED: [(ProtoKind, u64); 11] = [
    (ProtoKind::Link, 0b11_0000),
    (ProtoKind::LinkAuth, 0b1000),
    (ProtoKind::Relay, 0b111_1100),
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
    queued: Vec<Vec<[u8; MD_DIGEST_LEN]>>,
    in_flight: usize,
}
pub(crate) struct Ready {
    started_ms: u64,
}
pub(crate) struct Blocked {
    started_ms: u64,
}

pub(crate) enum Phase {
    Idle(Idle),
    Loading(Loading),
    Consensus(FetchConsensus),
    Certs(FetchCerts),
    Microdescs(FetchMicrodescs),
    Ready(Ready),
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
            | Self::Ready(Ready { started_ms })
            | Self::Blocked(Blocked { started_ms }) => *started_ms,
        }
    }

    fn block(self, now_ms: u64) -> (Blocked, u64) {
        let elapsed_ms = now_ms.saturating_sub(self.started_ms());
        (Blocked { started_ms: now_ms }, elapsed_ms)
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

    fn accepted(
        self,
        want: u32,
        queued: Vec<Vec<[u8; MD_DIGEST_LEN]>>,
        now_ms: u64,
    ) -> (FetchMicrodescs, u64) {
        let next = FetchMicrodescs {
            started_ms: now_ms,
            want,
            queued,
            in_flight: 0,
        };
        (next, elapsed(self.started_ms, now_ms))
    }
}

impl FetchCerts {
    fn refetch(self, now_ms: u64) -> (FetchConsensus, u64) {
        let next = FetchConsensus { started_ms: now_ms };
        (next, elapsed(self.started_ms, now_ms))
    }

    fn accepted(
        self,
        want: u32,
        queued: Vec<Vec<[u8; MD_DIGEST_LEN]>>,
        now_ms: u64,
    ) -> (FetchMicrodescs, u64) {
        FetchConsensus {
            started_ms: self.started_ms,
        }
        .accepted(want, queued, now_ms)
    }
}

impl FetchMicrodescs {
    fn ready(self, now_ms: u64) -> (Ready, u64) {
        (
            Ready { started_ms: now_ms },
            elapsed(self.started_ms, now_ms),
        )
    }
}

pub(crate) struct Boot {
    phase: Phase,
    pub(crate) net: Option<NetDir>,
    consensus_text: String,
    pending_consensus: Option<String>,
    certs_text: String,
    mds_text: String,
    attempts: u32,
    tried: Vec<[u8; 20]>,
    conn: ConnStatus,
    skew: Skew,
    announced: bool,
    began_ms: u64,
    preemptive_next_ms: u64,
    last_text: String,
}

impl Boot {
    pub(crate) fn new() -> Self {
        Self {
            phase: Phase::Idle(Idle { started_ms: 0 }),
            net: None,
            consensus_text: String::new(),
            pending_consensus: None,
            certs_text: String::new(),
            mds_text: String::new(),
            attempts: 0,
            tried: Vec::new(),
            conn: ConnStatus::Unknown,
            skew: Skew::None,
            announced: false,
            began_ms: 0,
            preemptive_next_ms: 0,
            last_text: String::new(),
        }
    }

    pub(crate) fn preemptive_wake_ms(&self) -> Option<u64> {
        self.is_ready().then_some(self.preemptive_next_ms)
    }

    pub(crate) fn is_ready(&self) -> bool {
        matches!(self.phase, Phase::Ready(_))
    }

    pub(crate) fn consensus_text(&self) -> &str {
        &self.consensus_text
    }

    pub(crate) fn certs_text(&self) -> &str {
        &self.certs_text
    }

    pub(crate) fn mds_text(&self) -> &str {
        &self.mds_text
    }

    fn dir_status(&self) -> DirStatus {
        match &self.phase {
            Phase::Idle(_) | Phase::Loading(_) | Phase::Blocked(_) => DirStatus::Idle,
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
            Phase::Ready(_) => self
                .net
                .as_ref()
                .map_or(DirStatus::Idle, |net| DirStatus::Usable {
                    fresh_until_s: net.fresh_until_s,
                    valid_until_s: net.valid_until_s,
                }),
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

fn judge(
    text: &str,
    certs_text: &str,
    authorities: &[[u8; 20]],
    now_s: u64,
    skew: Skew,
) -> Verdict {
    let Ok(consensus) = Consensus::parse(text) else {
        return Verdict::Rejected(Kind::TorDirectoryError);
    };
    let certs = verified_certs(certs_text, authorities, now_s);
    match consensus.verify_signatures_by(&certs, authorities) {
        Ok(()) => {}
        Err(_) if sim_canary!("client-skip-signatures") => {}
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
        let skewed = skew.magnitude_ms() > SKEW_NOTEWORTHY_MS;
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

enum Verdict {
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
        let now_ms = self.now.mono_ms;
        let phase = self.take_phase();
        let left = phase.name();
        let (loading, elapsed_ms) = match phase {
            Phase::Idle(idle) => idle.load(now_ms),
            Phase::Blocked(blocked) => blocked.load(now_ms),
            other => {
                self.boot.phase = other;
                return;
            }
        };
        self.boot.attempts = 0;
        self.boot.tried.clear();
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
        self.enter(left, elapsed_ms, Phase::Blocked(blocked));
        self.fail(None, kind, detail);
        self.fail_pending(kind);
    }

    pub(crate) fn boot_loaded(&mut self, key: Key, bytes: &[u8]) {
        let text = core::str::from_utf8(bytes).ok();
        let result = match key {
            Key::Guards => self.decode_guards(bytes),
            Key::Cbt => self.decode_cbt(bytes),
            Key::Consensus => {
                self.boot.pending_consensus = text.map(String::from);
                Ok(())
            }
            Key::AuthCerts => {
                self.boot.certs_text = text.map(String::from).unwrap_or_default();
                Ok(())
            }
            Key::Microdescs => {
                self.boot.mds_text = text.map(String::from).unwrap_or_default();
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
        if let Some(text) = self.boot.pending_consensus.take()
            && let Verdict::Accepted(net) = self.judge_consensus(&text)
        {
            self.boot.consensus_text = text;
            return self.install(net);
        }
        self.fetch_doc(Doc::Consensus);
    }

    fn pick_source(&mut self) -> Result<Option<Source>, RetriesExhausted> {
        let tried = &self.boot.tried;
        let candidates: Vec<&super::Fallback> = self
            .config
            .fallbacks
            .iter()
            .filter(|fallback| !tried.contains(&fallback.rsa_id))
            .collect();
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
        }))
    }

    fn fetch_doc(&mut self, doc: Doc) {
        if self.boot.attempts >= DIR_ATTEMPTS_MAX {
            return self.boot_block(Kind::TorDirectoryError, "no directory cache answered");
        }
        self.boot.attempts += 1;
        let source = match self.pick_source() {
            Ok(Some(source)) => source,
            Ok(None) => return self.boot_block(Kind::TorDirectoryError, "no directory cache left"),
            Err(error) => return self.boot_block(error.kind(), "the random source gave no draw"),
        };
        if let Err(kind) = self.start_fetch(doc, source) {
            self.boot_block(kind, "cannot reach a directory cache");
        }
    }

    pub(crate) fn fetch_done(
        &mut self,
        doc: Doc,
        source: Source,
        result: Result<Vec<u8>, FetchError>,
    ) {
        if matches!(self.boot.phase, Phase::Blocked(_)) {
            return;
        }
        let body = match result {
            Ok(body) => body,
            Err(error) => return self.fetch_retry(doc, source, error.kind()),
        };
        let Ok(text) = String::from_utf8(body) else {
            return self.fetch_retry(doc, source, Kind::TorDirectoryError);
        };
        match doc {
            Doc::Consensus => self.on_consensus(text, source),
            Doc::Certs(_) => self.on_certs(&text, source),
            Doc::Microdescs(digests) => self.on_microdescs(&text, &digests, source),
        }
    }

    fn fetch_retry(&mut self, doc: Doc, source: Source, kind: Kind) {
        self.span(Component::Boot, "retry", kind.name());
        if self.boot.tried.len() < TRIED_SOURCES_MAX {
            self.boot.tried.push(source.ids.rsa);
        }
        if let Doc::Microdescs(_) = &doc
            && let Phase::Microdescs(mds) = &mut self.boot.phase
        {
            mds.in_flight = mds.in_flight.saturating_sub(1);
        }
        self.fetch_doc(doc);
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
        )
    }

    fn on_consensus(&mut self, text: String, source: Source) {
        match self.judge_consensus(&text) {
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

    fn on_certs(&mut self, text: &str, source: Source) {
        let authorities = self.config.authorities.clone();
        let now_s = self.now.wall_s;
        let known: Vec<([u8; 20], [u8; 20])> =
            verified_certs(&self.boot.certs_text, &authorities, now_s)
                .iter()
                .map(|cert| (cert.identity(), cert.signing_key_digest()))
                .collect();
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
        let Some(consensus) = self.boot.pending_consensus.take() else {
            return self.refetch_consensus();
        };
        match self.judge_consensus(&consensus) {
            Verdict::Accepted(net) => {
                self.boot.consensus_text = consensus;
                self.store_key(Key::Consensus);
                self.install(net);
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
        let mut found = parse_mds(&self.boot.mds_text, None);
        if sim_canary!("client-skip-md-digest") {
            found = take_strays(found, &net.missing_digests());
        }
        net.add_microdescs(&found);
        let missing = net.missing_digests();
        let want = u32::try_from(net.relays.len()).unwrap_or(u32::MAX);
        let queued: Vec<Vec<[u8; MD_DIGEST_LEN]>> =
            missing.chunks(MD_BATCH_MAX).map(<[_]>::to_vec).collect();
        self.boot.net = Some(net);
        self.boot.attempts = 0;
        self.boot.tried.clear();
        let now_ms = self.now.mono_ms;
        let phase = self.take_phase();
        let left = phase.name();
        let (mds, elapsed_ms) = match phase {
            Phase::Consensus(consensus) => consensus.accepted(want, queued, now_ms),
            Phase::Certs(certs) => certs.accepted(want, queued, now_ms),
            other => {
                self.boot.phase = other;
                return;
            }
        };
        let done = mds.queued.is_empty();
        self.enter(left, elapsed_ms, Phase::Microdescs(mds));
        if done {
            return self.boot_ready();
        }
        self.fetch_microdescs();
    }

    fn fetch_microdescs(&mut self) {
        for _ in 0..MD_FETCHES_PARALLEL_MAX {
            let Phase::Microdescs(mds) = &mut self.boot.phase else {
                return;
            };
            if mds.in_flight >= MD_FETCHES_PARALLEL_MAX {
                return;
            }
            let Some(batch) = mds.queued.pop() else {
                return;
            };
            mds.in_flight += 1;
            self.fetch_doc(Doc::Microdescs(batch));
        }
    }

    fn on_microdescs(&mut self, text: &str, digests: &[[u8; MD_DIGEST_LEN]], source: Source) {
        let found = parse_mds(text, Some(digests));
        if found.is_empty() {
            return self.fetch_retry(
                Doc::Microdescs(digests.to_vec()),
                source,
                Kind::TorDirectoryError,
            );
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
        self.boot.mds_text.push_str(&added);
        if let Some(net) = self.boot.net.as_mut() {
            net.add_microdescs(&found);
        }
        let Phase::Microdescs(mds) = &mut self.boot.phase else {
            return;
        };
        mds.in_flight = mds.in_flight.saturating_sub(1);
        let unanswered: Vec<[u8; MD_DIGEST_LEN]> = digests
            .iter()
            .filter(|digest| !found.contains_key(*digest))
            .copied()
            .collect();
        if !unanswered.is_empty() {
            mds.queued.push(unanswered);
        }
        let done = mds.in_flight == 0 && mds.queued.is_empty();
        self.progress();
        if done {
            self.store_key(Key::Microdescs);
            self.boot_ready();
        } else {
            self.fetch_microdescs();
        }
    }

    fn boot_ready(&mut self) {
        let phase = self.take_phase();
        let Phase::Microdescs(mds) = phase else {
            self.boot.phase = phase;
            return;
        };
        let (ready, elapsed_ms) = mds.ready(self.now.mono_ms);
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

    pub(crate) fn keep_preemptive(&mut self) {
        if !self.boot.is_ready() {
            return;
        }
        let now_ms = self.now.mono_ms;
        self.boot.preemptive_next_ms = now_ms.saturating_add(PREEMPTIVE_INTERVAL_MS);
        let spare = self
            .circs
            .iter()
            .filter(|(_, circ)| circ.isolation.is_none() && circ.streams == 0)
            .filter(|(_, circ)| circ.purpose == super::circ::Purpose::Exit)
            .filter(|(_, circ)| circ.dirty_since_ms.is_none_or(|since| now_ms >= since))
            .count();
        for _ in spare..PREEMPTIVE_CIRCUITS {
            if self.launch_exit(None, PREEMPTIVE_PORT).is_err() {
                return;
            }
        }
    }

    pub(crate) fn boot_tick(&mut self) {
        if self.boot.is_ready() && self.now.mono_ms >= self.boot.preemptive_next_ms {
            self.keep_preemptive();
        }
    }

    pub(crate) fn boot_note_skew(&mut self, skew: Skew) {
        self.boot.skew = skew;
        self.boot.conn = ConnStatus::Working;
        self.progress();
    }

    pub(crate) fn boot_note_channel(&mut self, was_open: bool, kind: Kind) {
        if !was_open && self.boot.conn == ConnStatus::Unknown {
            self.boot.conn = ConnStatus::Handshaking;
        }
        if kind == Kind::ClockSkew && !self.boot.is_ready() {
            self.boot_block(Kind::ClockSkew, "Tor cannot bootstrap: Clock is skewed.");
        }
    }

    pub(crate) fn progress(&mut self) {
        let text = progress::text(self.boot.conn, self.boot.dir_status(), self.boot.skew);
        if text != self.boot.last_text {
            self.boot.last_text.clone_from(&text);
            self.emit(Output::Progress { text });
        }
    }
}

pub fn process_directory(
    authorities: &[[u8; 20]],
    consensus: &str,
    certs: &str,
    microdescs: &str,
    now_s: u64,
) -> Result<usize, Kind> {
    let mut net = match judge(consensus, certs, authorities, now_s, Skew::None) {
        Verdict::Accepted(net) => net,
        Verdict::NeedCerts(_) => return Err(Kind::TorDirectoryError),
        Verdict::Rejected(kind) => return Err(kind),
    };
    net.add_microdescs(&parse_mds(microdescs, None));
    let usable = net.md_count();
    net.with_directory(|_| ())
        .map_err(|_| Kind::TorDirectoryError)?;
    Ok(usable)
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

fn take_strays(
    found: BTreeMap<[u8; MD_DIGEST_LEN], NetMd>,
    listed: &[[u8; MD_DIGEST_LEN]],
) -> BTreeMap<[u8; MD_DIGEST_LEN], NetMd> {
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

fn parse_mds(
    text: &str,
    wanted: Option<&[[u8; MD_DIGEST_LEN]]>,
) -> BTreeMap<[u8; MD_DIGEST_LEN], NetMd> {
    let mut found = BTreeMap::new();
    let mut strays = Vec::new();
    for document in dir::microdescs(text).take(super::netdir::MICRODESCS_MAX) {
        let Ok(md) = document.parsed else {
            continue;
        };
        let digest = dir::microdesc_digest(document.text);
        if wanted.is_some_and(|wanted| !wanted.contains(&digest)) {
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
